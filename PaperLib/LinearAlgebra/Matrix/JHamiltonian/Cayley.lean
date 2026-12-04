module

public import PaperLib.LinearAlgebra.Matrix.JHamiltonian.Basic

/-!
# Involutive Cayley Transform and Normal $J$-Symplectic / $J$-Hamiltonian Duality

Theory of the involutive Cayley transform $\mathcal{F}(A) = (1 - A)(1 + A)^{-1}$
(`PaperLib.Matrix.invCayley`) on complex square matrices and its structure-preserving duality
between normal $J$-symplectic and normal $J$-Hamiltonian matrices, following Fallat–Tsatsomeros
(2002) and Ikramov (2001):

1. **Fallat–Tsatsomeros algebraic identities**: `PaperLib.Matrix.invCayley`, unconditional factor
   commutativity $\mathcal{F}(A) = (1 + A)^{-1}(1 - A)$, centralizer preservation
   `Commute A (invCayley A)`, adjoint equivariance `(invCayley A)ᴴ = invCayley Aᴴ`, rectangular
   similarity naturality `invCayley (P * A * Q) = P * invCayley A * Q`, diagonal entrywise formula,
   and—whenever `IsUnit (1 + A)` (equivalently `(1 + A).det ≠ 0`)—the resolvent identity
   $(1 + \mathcal{F}(A))(1 + A) = 2 I$, invertibility `IsUnit (1 + invCayley A)`, and exact
   involution `invCayley (invCayley A) = A`.
2. **Normal $J$-symplectic / normal $J$-Hamiltonian Cayley duality**: for $J \in M_n(\mathbb{C})$
   with $J^2 = -1$ and $J^{\mathsf{H}} = -J$ and $A \in M_n(\mathbb{C})$ with `IsUnit (1 + A)`,
   `IsStarNormal A ↔ IsStarNormal (invCayley A)`,
   `IsJSymplectic J A ↔ IsJHamiltonian J (invCayley A)`, and full-column-rank eigenmatrix
   equivalence `A * X = X * D ↔ invCayley A * X = X * invCayley D`.
3. **Concrete $2 \times 2$ spectral and sharpness witnesses**: standard symplectic structure
   `PaperLib.Matrix.stdSympJ2` / `PaperLib.Matrix.stdSympJ2Complex`, non-Hermitian normal
   $J$-Hamiltonian witness `PaperLib.Matrix.normalJHamWitness` whose Cayley transform is a
   non-unitary normal $J$-symplectic matrix, non-Hermitian normal skew-$J$-Hamiltonian witness
   `PaperLib.Matrix.normalSkewJHamWitness`, and $-I_2$ demonstrating sharpness of the spectral
   condition $-1 \notin \mathrm{spec}(A)$.

## Main definitions

* `PaperLib.Matrix.invCayley`, `PaperLib.Matrix.stdSympJ2`, `PaperLib.Matrix.stdSympJ2Complex`,
  `PaperLib.Matrix.normalJHamWitness`, `PaperLib.Matrix.normalSkewJHamWitness`.

## Main results

* `PaperLib.Matrix.isUnit_one_add_iff_det_ne_zero`, `PaperLib.Matrix.invCayley_eq_inv_mul`,
  `PaperLib.Matrix.one_add_invCayley_mul_one_add`, `PaperLib.Matrix.isUnit_one_add_invCayley`,
  `PaperLib.Matrix.invCayley_invCayley`, `PaperLib.Matrix.eq_invCayley_and_isUnit_iff`,
  `PaperLib.Matrix.commute_invCayley`, `PaperLib.Matrix.conjTranspose_invCayley`,
  `PaperLib.Matrix.invCayley_conj`, `PaperLib.Matrix.invCayley_conj_unitary`,
  `PaperLib.Matrix.isUnit_one_add_diagonal_iff`, `PaperLib.Matrix.invCayley_diagonal`.
* `PaperLib.Matrix.IsStarNormal.invCayley`, `PaperLib.Matrix.isStarNormal_invCayley_iff`,
  `PaperLib.Matrix.isJSymplectic_iff_isJHamiltonian_invCayley`,
  `PaperLib.Matrix.isStarNormal_and_isJSymplectic_iff_invCayley`,
  `PaperLib.Matrix.isUnit_one_add_of_mul_eq_mul_of_injective`,
  `PaperLib.Matrix.invCayley_mul_eq_mul_invCayley_of_injective`,
  `PaperLib.Matrix.mul_eq_mul_iff_invCayley_mul_eq_mul_invCayley`.
* `PaperLib.Matrix.isJSymplectic_invCayley_normalJHamWitness`,
  `PaperLib.Matrix.not_mem_unitaryGroup_invCayley_normalJHamWitness`,
  `PaperLib.Matrix.not_isUnit_one_add_neg_one_fin_two`,
  `PaperLib.Matrix.invCayley_invCayley_neg_one_ne_self`.

## References

* S. M. Fallat and M. J. Tsatsomeros, *On the Cayley transform of positivity classes of matrices*,
  Electronic Journal of Linear Algebra 9 (2002), 190–196, doi:10.13001/1081-3810.1086.
* H. Faßbender, *Symplectic Methods for the Symplectic Eigenproblem*, Springer, 2002,
  doi:10.1007/b115227.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* Kh. D. Ikramov, *Hamiltonian square roots of skew-Hamiltonian matrices revisited*, Linear Algebra
  and its Applications 325 (2001), 101–107, doi:10.1016/s0024-3795(00)00304-9.
* D. S. Mackey, N. Mackey, and F. Tisseur, *Structured Factorizations in Scalar Product Spaces*,
  SIAM Journal on Matrix Analysis and Applications 27 (2005), 821–850, doi:10.1137/040619363.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Part 1: Involutive Cayley Transform `(1 - A) * (1 + A)⁻¹` -/

section InvCayley

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **involutive Cayley transform** `(1 - A) * (1 + A)⁻¹` of a square complex matrix `A`
(Fallat–Tsatsomeros, 2002). Here `Matrix.cayley` in `TauCeti` is `(1 + i • A)(1 - i • A)⁻¹`. -/
@[expose] noncomputable def invCayley (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - A) * (1 + A)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.invCayley`. -/
theorem invCayley_def (A : Matrix n n ℂ) :
    invCayley A = (1 - A) * (1 + A)⁻¹ := rfl

/-- The involutive Cayley transform maps `0` to `1`. -/
@[simp]
theorem invCayley_zero : invCayley (0 : Matrix n n ℂ) = 1 := by
  simp [invCayley_def]

/-- The involutive Cayley transform maps `1` to `0`. -/
@[simp]
theorem invCayley_one : invCayley (1 : Matrix n n ℂ) = 0 := by
  simp [invCayley_def]

/-- Bridge between ring invertibility `IsUnit (1 + A)` and determinant nonvanishing
`(1 + A).det ≠ 0`. -/
theorem isUnit_one_add_iff_det_ne_zero (A : Matrix n n ℂ) :
    IsUnit (1 + A) ↔ (1 + A).det ≠ 0 :=
  (isUnit_iff_isUnit_det (1 + A)).trans isUnit_iff_ne_zero

/-- The factors of `invCayley A` commute unconditionally:
`(1 - A) * (1 + A)⁻¹ = (1 + A)⁻¹ * (1 - A)`. -/
theorem invCayley_eq_inv_mul (A : Matrix n n ℂ) :
    invCayley A = (1 + A)⁻¹ * (1 - A) := by
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  by_cases hd : IsUnit (1 + A).det
  · calc invCayley A
        = (1 + A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul, invCayley_def]
      _ = (1 + A)⁻¹ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [hcomm]
      _ = (1 + A)⁻¹ * (1 - A) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
  · rw [invCayley_def, nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero, Matrix.zero_mul]

/-- Right-multiplying `invCayley A` by `1 + A` yields `1 - A` when `IsUnit (1 + A)`. -/
theorem invCayley_mul_one_add {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    invCayley A * (1 + A) = 1 - A := by
  have hd : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  rw [invCayley_def, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]

/-- Left-multiplying `invCayley A` by `1 + A` yields `1 - A` when `IsUnit (1 + A)`. -/
theorem one_add_mul_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    (1 + A) * invCayley A = 1 - A := by
  have hd : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  rw [invCayley_eq_inv_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]

/-- **Fallat–Tsatsomeros property (i)**: `(1 + invCayley A) * (1 + A) = (2 : ℂ) • 1` when
`IsUnit (1 + A)`. -/
theorem one_add_invCayley_mul_one_add {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    (1 + invCayley A) * (1 + A) = (2 : ℂ) • 1 := by
  rw [add_mul, Matrix.one_mul, invCayley_mul_one_add hA, two_smul]
  abel

/-- Commuted form `(1 + A) * (1 + invCayley A) = (2 : ℂ) • 1` when `IsUnit (1 + A)`. -/
theorem one_add_mul_one_add_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    (1 + A) * (1 + invCayley A) = (2 : ℂ) • 1 := by
  rw [mul_add, Matrix.mul_one, one_add_mul_invCayley hA, two_smul]
  abel

/-- Resolvent identity `1 + invCayley A = (2 : ℂ) • (1 + A)⁻¹` when `IsUnit (1 + A)`. -/
theorem one_add_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    1 + invCayley A = (2 : ℂ) • (1 + A)⁻¹ := by
  have hd : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  calc 1 + invCayley A
      = ((1 + invCayley A) * (1 + A)) * (1 + A)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    _ = (2 : ℂ) • (1 + A)⁻¹ := by
        rw [one_add_invCayley_mul_one_add hA, smul_mul_assoc, Matrix.one_mul]

/-- When `IsUnit (1 + A)`, `1 + invCayley A` is also invertible (`IsUnit (1 + invCayley A)`). -/
theorem isUnit_one_add_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    IsUnit (1 + invCayley A) := by
  refine isUnit_iff_exists.mpr ⟨(2 : ℂ)⁻¹ • (1 + A), ?_, ?_⟩
  · rw [mul_smul_comm, one_add_invCayley_mul_one_add hA, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [smul_mul_assoc, one_add_mul_one_add_invCayley hA, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Explicit inverse `(1 + invCayley A)⁻¹ = (2 : ℂ)⁻¹ • (1 + A)` when `IsUnit (1 + A)`. -/
theorem inv_one_add_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    (1 + invCayley A)⁻¹ = (2 : ℂ)⁻¹ • (1 + A) := by
  refine inv_eq_right_inv ?_
  rw [mul_smul_comm, one_add_invCayley_mul_one_add hA, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Difference identity `1 - invCayley A = ((2 : ℂ) • A) * (1 + A)⁻¹` when `IsUnit (1 + A)`. -/
theorem one_sub_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    1 - invCayley A = ((2 : ℂ) • A) * (1 + A)⁻¹ := by
  have hd : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have hsub : (1 + A) - (1 - A) = (2 : ℂ) • A := by rw [two_smul]; abel
  calc 1 - invCayley A
      = (1 + A) * (1 + A)⁻¹ - (1 - A) * (1 + A)⁻¹ := by rw [mul_nonsing_inv _ hd, invCayley_def]
    _ = ((2 : ℂ) • A) * (1 + A)⁻¹ := by rw [← sub_mul, hsub]

/-- **Fallat–Tsatsomeros property (iii) (Involution)**: `invCayley (invCayley A) = A` whenever
`IsUnit (1 + A)`. -/
theorem invCayley_invCayley {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    invCayley (invCayley A) = A := by
  have hd : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  rw [invCayley_def, one_sub_invCayley hA, inv_one_add_invCayley hA, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
    Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]

/-- **Fallat–Tsatsomeros property (iv) (Symmetric involutive graph equivalence)**:
`B = invCayley A ∧ IsUnit (1 + A)` holds if and only if `A = invCayley B ∧ IsUnit (1 + B)`. -/
theorem eq_invCayley_and_isUnit_iff {A B : Matrix n n ℂ} :
    B = invCayley A ∧ IsUnit (1 + A) ↔ A = invCayley B ∧ IsUnit (1 + B) := by
  refine ⟨fun ⟨hB, hA⟩ ↦ ?_, fun ⟨hA, hB⟩ ↦ ?_⟩
  · subst hB
    exact ⟨(invCayley_invCayley hA).symm, isUnit_one_add_invCayley hA⟩
  · subst hA
    exact ⟨(invCayley_invCayley hB).symm, isUnit_one_add_invCayley hB⟩

/-- Any matrix commuting with `A` commutes with `invCayley A` (unconditionally). -/
theorem Commute.invCayley_right {B A : Matrix n n ℂ} (h : Commute B A) :
    Commute B (invCayley A) := by
  by_cases hd : IsUnit (1 + A).det
  · have h1sub : Commute B (1 - A) := (Commute.one_right B).sub_right h
    have h1add : B * (1 + A) = (1 + A) * B := ((Commute.one_right B).add_right h).eq
    have hinv : Commute B (1 + A)⁻¹ := by
      rw [commute_iff_eq]
      calc B * (1 + A)⁻¹
          = (1 + A)⁻¹ * ((1 + A) * B) * (1 + A)⁻¹ := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.one_mul]
        _ = (1 + A)⁻¹ * (B * (1 + A)) * (1 + A)⁻¹ := by rw [← h1add]
        _ = (1 + A)⁻¹ * B := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    rw [invCayley_def]
    exact h1sub.mul_right hinv
  · rw [invCayley_def, nonsing_inv_apply_not_isUnit _ hd, Matrix.mul_zero]
    exact Commute.zero_right B

/-- Left-argument form of `PaperLib.Matrix.Commute.invCayley_right`. -/
theorem Commute.invCayley_left {A B : Matrix n n ℂ} (h : Commute A B) :
    Commute (invCayley A) B :=
  (Commute.invCayley_right h.symm).symm

/-- **Fallat–Tsatsomeros property (v)**: every matrix `A` commutes unconditionally with
`invCayley A`. -/
theorem commute_invCayley (A : Matrix n n ℂ) : Commute A (invCayley A) :=
  Commute.invCayley_right (Commute.refl A)

/-- **Fallat–Tsatsomeros property (vi)**: `invCayley` commutes unconditionally with conjugate
transposition: `(invCayley A)ᴴ = invCayley Aᴴ`. -/
theorem conjTranspose_invCayley (A : Matrix n n ℂ) :
    (invCayley A)ᴴ = invCayley Aᴴ := by
  rw [invCayley_def, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_add,
    conjTranspose_sub, conjTranspose_one, invCayley_eq_inv_mul]

private lemma nonsing_inv_conj_rect {P : Matrix n m ℂ} {Q : Matrix m n ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (B : Matrix m m ℂ) :
    (P * B * Q)⁻¹ = P * B⁻¹ * Q := by
  by_cases hB : IsUnit B
  · have hdB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
    refine inv_eq_right_inv ?_
    calc (P * B * Q) * (P * B⁻¹ * Q)
        = P * B * (Q * P) * B⁻¹ * Q := by simp only [Matrix.mul_assoc]
      _ = P * (B * B⁻¹) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hdB, Matrix.mul_one, hPQ]
  · have hPBQ : ¬ IsUnit (P * B * Q) := by
      intro hu
      obtain ⟨D, hD_right, hD_left⟩ := isUnit_iff_exists.mp hu
      refine hB (isUnit_iff_exists.mpr ⟨Q * D * P, ?_, ?_⟩)
      · calc B * (Q * D * P)
            = (Q * P) * B * Q * D * P := by rw [hQP, Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Q * ((P * B * Q) * D) * P := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hD_right, Matrix.mul_one, hQP]
      · calc (Q * D * P) * B
            = Q * D * P * B * (Q * P) := by rw [hQP, Matrix.mul_one]
          _ = Q * (D * (P * B * Q)) * P := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hD_left, Matrix.mul_one, hQP]
    have hdB : ¬ IsUnit B.det := mt (isUnit_iff_isUnit_det B).mpr hB
    have hdPBQ : ¬ IsUnit (P * B * Q).det := mt (isUnit_iff_isUnit_det _).mpr hPBQ
    rw [nonsing_inv_apply_not_isUnit _ hdPBQ, nonsing_inv_apply_not_isUnit _ hdB, Matrix.mul_zero,
      Matrix.zero_mul]

/-- **Rectangular conjugation naturality of `invCayley`**: for `P : Matrix n m ℂ` and
`Q : Matrix m n ℂ` with `P * Q = 1` and `Q * P = 1`,
`invCayley (P * A * Q) = P * invCayley A * Q`. -/
theorem invCayley_conj {P : Matrix n m ℂ} {Q : Matrix m n ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (A : Matrix m m ℂ) :
    invCayley (P * A * Q) = P * invCayley A * Q := by
  have h1sub : 1 - P * A * Q = P * (1 - A) * Q := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]
  have h1add : 1 + P * A * Q = P * (1 + A) * Q := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hPQ]
  rw [invCayley_def, h1sub, h1add, nonsing_inv_conj_rect hPQ hQP]
  calc (P * (1 - A) * Q) * (P * (1 + A)⁻¹ * Q)
      = P * (1 - A) * (Q * P) * (1 + A)⁻¹ * Q := by simp only [Matrix.mul_assoc]
    _ = P * invCayley A * Q := by
        rw [hQP, Matrix.mul_one, invCayley_def]; simp only [Matrix.mul_assoc]

/-- Unitary transition naturality `invCayley (U * B * Uᴴ) = U * invCayley B * Uᴴ` for rectangular
unitary `U : Matrix n m ℂ` (`Uᴴ * U = 1`, `U * Uᴴ = 1`). -/
theorem invCayley_conj_unitary {U : Matrix n m ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (B : Matrix m m ℂ) :
    invCayley (U * B * Uᴴ) = U * invCayley B * Uᴴ :=
  invCayley_conj hU₂ hU₁ B

/-- Dual unitary transition naturality `invCayley (Uᴴ * A * U) = Uᴴ * invCayley A * U`. -/
theorem invCayley_conjTranspose_mul_mul {U : Matrix n m ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) (A : Matrix n n ℂ) :
    invCayley (Uᴴ * A * U) = Uᴴ * invCayley A * U :=
  invCayley_conj hU₁ hU₂ A

/-- `1 + diagonal d` is invertible if and only if `1 + d j ≠ 0` for every index `j`. -/
theorem isUnit_one_add_diagonal_iff (d : m → ℂ) :
    IsUnit (1 + diagonal d) ↔ ∀ j, 1 + d j ≠ 0 := by
  have h1 : (1 : Matrix m m ℂ) + diagonal d = diagonal (fun j ↦ 1 + d j) := by
    rw [← diagonal_one, diagonal_add]
  rw [h1, isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp

/-- **Diagonal formula for `invCayley`**: when `∀ j, 1 + d j ≠ 0`,
`invCayley (diagonal d) = diagonal (fun j ↦ (1 - d j) / (1 + d j))`. -/
theorem invCayley_diagonal {d : m → ℂ} (hd : ∀ j, 1 + d j ≠ 0) :
    invCayley (diagonal d) = diagonal (fun j ↦ (1 - d j) / (1 + d j)) := by
  have h1sub : (1 : Matrix m m ℂ) - diagonal d = diagonal (fun j ↦ 1 - d j) := by
    rw [← diagonal_one, diagonal_sub]
  have h1add : (1 : Matrix m m ℂ) + diagonal d = diagonal (fun j ↦ 1 + d j) := by
    rw [← diagonal_one, diagonal_add]
  have hinv : (diagonal (fun j ↦ 1 + d j))⁻¹ = diagonal (fun j ↦ (1 + d j)⁻¹) := by
    refine inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext j
    exact mul_inv_cancel₀ (hd j)
  rw [invCayley_def, h1sub, h1add, hinv, diagonal_mul_diagonal]
  simp_rw [div_eq_mul_inv]

end InvCayley

/-! ### Part 2: Normal $J$-Symplectic / Normal $J$-Hamiltonian Cayley Duality -/

section CayleyDuality

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- `invCayley` preserves `IsStarNormal` unconditionally. -/
theorem IsStarNormal.invCayley {A : Matrix n n ℂ} (hA : IsStarNormal A) :
    IsStarNormal (PaperLib.Matrix.invCayley A) := by
  have hc1 : Commute Aᴴ A := by
    simpa [star_eq_conjTranspose] using hA.star_comm_self
  have hc2 : Commute (PaperLib.Matrix.invCayley Aᴴ) (PaperLib.Matrix.invCayley A) :=
    Commute.invCayley_left (Commute.invCayley_right hc1)
  rw [isStarNormal_iff, star_eq_conjTranspose, conjTranspose_invCayley]
  exact hc2

/-- **Normality invariance under `invCayley`**: when `IsUnit (1 + A)`, `A` is normal if and only if
`invCayley A` is normal. -/
theorem isStarNormal_invCayley_iff {A : Matrix n n ℂ} (hA : IsUnit (1 + A)) :
    IsStarNormal A ↔ IsStarNormal (invCayley A) :=
  ⟨IsStarNormal.invCayley, fun h ↦ invCayley_invCayley hA ▸ IsStarNormal.invCayley h⟩

/-- **`J`-symplectic / `J`-Hamiltonian Cayley duality**: when `J * J = -1`, `Jᴴ = -J`, and
`IsUnit (1 + A)`, `A` is `J`-symplectic if and only if `invCayley A` is `J`-Hamiltonian. -/
theorem isJSymplectic_iff_isJHamiltonian_invCayley {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsUnit (1 + A)) :
    IsJSymplectic J A ↔ IsJHamiltonian J (invCayley A) := by
  have hdA : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have hdAh : IsUnit (1 + Aᴴ).det := by
    rw [← conjTranspose_one, ← conjTranspose_add, det_conjTranspose]
    exact hdA.star
  have hB_left : (1 + A) * invCayley A = 1 - A := one_add_mul_invCayley hA
  have hB_right : (invCayley A)ᴴ * (1 + Aᴴ) = 1 - Aᴴ := by
    have hc := congrArg conjTranspose hB_left
    simpa [conjTranspose_mul, conjTranspose_add, conjTranspose_sub] using hc
  have hsand : (1 + A) * (invCayley A * J + J * (invCayley A)ᴴ) * (1 + Aᴴ) =
      (2 : ℂ) • (J - A * J * Aᴴ) := by
    have t1 : (1 + A) * (invCayley A * J) * (1 + Aᴴ) = (1 - A) * J * (1 + Aᴴ) := by
      rw [← Matrix.mul_assoc (1 + A), hB_left]
    have t2 : (1 + A) * (J * (invCayley A)ᴴ) * (1 + Aᴴ) = (1 + A) * J * (1 - Aᴴ) := by
      calc (1 + A) * (J * (invCayley A)ᴴ) * (1 + Aᴴ)
          = (1 + A) * J * ((invCayley A)ᴴ * (1 + Aᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (1 + A) * J * (1 - Aᴴ) := by rw [hB_right]
    rw [Matrix.mul_add (1 + A), Matrix.add_mul _ _ (1 + Aᴴ), t1, t2]
    simp only [sub_mul, add_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
    abel
  have hham_iff : IsJHamiltonian J (invCayley A) ↔ invCayley A * J + J * (invCayley A)ᴴ = 0 := by
    rw [isJHamiltonian_iff, conjTranspose_mul, hJ_skew, neg_mul, neg_eq_iff_add_eq_zero, add_comm]
  rw [← isJSymplectic_conjTranspose_iff hJ_sq, isJSymplectic_iff, conjTranspose_conjTranspose,
    hham_iff]
  refine ⟨fun hsymp ↦ ?_, fun hzero ↦ ?_⟩
  · have hs0 : (1 + A) * (invCayley A * J + J * (invCayley A)ᴴ) * (1 + Aᴴ) = 0 := by
      rw [hsand, hsymp, sub_self, smul_zero]
    calc invCayley A * J + J * (invCayley A)ᴴ
        = (1 + A)⁻¹ * ((1 + A) * (invCayley A * J + J * (invCayley A)ᴴ) * (1 + Aᴴ)) *
            (1 + Aᴴ)⁻¹ := by
          rw [← Matrix.mul_assoc (1 + A)⁻¹, ← Matrix.mul_assoc (1 + A)⁻¹, nonsing_inv_mul _ hdA,
            Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdAh, Matrix.mul_one]
      _ = 0 := by rw [hs0, Matrix.mul_zero, Matrix.zero_mul]
  · rw [hzero, Matrix.mul_zero, Matrix.zero_mul] at hsand
    have hsub := smul_eq_zero.mp hsand.symm |>.resolve_left two_ne_zero
    exact (sub_eq_zero.mp hsub).symm

/-- **Combined normal `J`-symplectic / normal `J`-Hamiltonian Cayley duality**: when
`J * J = -1`, `Jᴴ = -J`, and `IsUnit (1 + A)`, `IsStarNormal A ∧ IsJSymplectic J A` is equivalent
to `IsStarNormal (invCayley A) ∧ IsJHamiltonian J (invCayley A)`. -/
theorem isStarNormal_and_isJSymplectic_iff_invCayley {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsUnit (1 + A)) :
    IsStarNormal A ∧ IsJSymplectic J A ↔
      IsStarNormal (invCayley A) ∧ IsJHamiltonian J (invCayley A) :=
  and_congr (isStarNormal_invCayley_iff hA)
    (isJSymplectic_iff_isJHamiltonian_invCayley hJ_sq hJ_skew hA)

private lemma invCayley_intertwine_forward {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    {X : Matrix n m ℂ} (hA : IsUnit (1 + A)) (hD : IsUnit (1 + D)) (hAX : A * X = X * D) :
    invCayley A * X = X * invCayley D := by
  have hdA : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have hdD : IsUnit (1 + D).det := (isUnit_iff_isUnit_det _).mp hD
  have h1add : (1 + A) * X = X * (1 + D) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hAX]
  have h1sub : (1 - A) * X = X * (1 - D) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hAX]
  have hinv : (1 + A)⁻¹ * X = X * (1 + D)⁻¹ := by
    calc (1 + A)⁻¹ * X
        = (1 + A)⁻¹ * (X * (1 + D)) * (1 + D)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdD, Matrix.mul_one]
      _ = (1 + A)⁻¹ * ((1 + A) * X) * (1 + D)⁻¹ := by rw [← h1add]
      _ = X * (1 + D)⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdA, Matrix.one_mul]
  calc invCayley A * X
      = (1 - A) * ((1 + A)⁻¹ * X) := by rw [invCayley_def, Matrix.mul_assoc]
    _ = ((1 - A) * X) * (1 + D)⁻¹ := by rw [hinv, Matrix.mul_assoc]
    _ = X * invCayley D := by rw [h1sub, Matrix.mul_assoc, invCayley_def]

/-- **Bidirectional Cayley intertwining equivalence**: under `IsUnit (1 + A)` and `IsUnit (1 + D)`,
`A * X = X * D ↔ invCayley A * X = X * invCayley D`. -/
theorem mul_eq_mul_iff_invCayley_mul_eq_mul_invCayley {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    {X : Matrix n m ℂ} (hA : IsUnit (1 + A)) (hD : IsUnit (1 + D)) :
    A * X = X * D ↔ invCayley A * X = X * invCayley D := by
  refine ⟨invCayley_intertwine_forward hA hD, fun h ↦ ?_⟩
  have hback := invCayley_intertwine_forward (isUnit_one_add_invCayley hA)
    (isUnit_one_add_invCayley hD) h
  rwa [invCayley_invCayley hA, invCayley_invCayley hD] at hback

/-- **Automatic invertibility of `1 + D` under full-column-rank intertwining**: if `X` has linearly
independent columns (`Function.Injective X.mulVec`), `IsUnit (1 + A)`, and `A * X = X * D`, then
`IsUnit (1 + D)`. -/
theorem isUnit_one_add_of_mul_eq_mul_of_injective {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    {X : Matrix n m ℂ} (hX : Function.Injective X.mulVec) (hA : IsUnit (1 + A))
    (hAX : A * X = X * D) : IsUnit (1 + D) := by
  rw [isUnit_one_add_iff_det_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hdA : IsUnit (1 + A).det := (isUnit_iff_isUnit_det _).mp hA
  have h1add : (1 + A) * X = X * (1 + D) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hAX]
  have hAXv : (1 + A) *ᵥ (X *ᵥ v) = 0 := by
    rw [mulVec_mulVec, h1add, ← mulVec_mulVec, hv0, mulVec_zero]
  have hXv : X *ᵥ v = 0 := by
    calc X *ᵥ v = ((1 + A)⁻¹ * (1 + A)) *ᵥ (X *ᵥ v) := by
          rw [nonsing_inv_mul _ hdA, one_mulVec]
      _ = (1 + A)⁻¹ *ᵥ ((1 + A) *ᵥ (X *ᵥ v)) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAXv, mulVec_zero]
  exact hv_ne (hX (hXv.trans (mulVec_zero X).symm))

/-- **Full-column-rank Cayley eigenmatrix transfer**: if `Function.Injective X.mulVec`,
`IsUnit (1 + A)`, and `A * X = X * D`, then `IsUnit (1 + D)` and
`invCayley A * X = X * invCayley D`. -/
theorem invCayley_mul_eq_mul_invCayley_of_injective {A : Matrix n n ℂ} {D : Matrix m m ℂ}
    {X : Matrix n m ℂ} (hX : Function.Injective X.mulVec) (hA : IsUnit (1 + A))
    (hAX : A * X = X * D) :
    IsUnit (1 + D) ∧ invCayley A * X = X * invCayley D := by
  have hD := isUnit_one_add_of_mul_eq_mul_of_injective hX hA hAX
  exact ⟨hD, (mul_eq_mul_iff_invCayley_mul_eq_mul_invCayley hA hD).mp hAX⟩

end CayleyDuality

/-! ### Part 3: Concrete $2 \times 2$ Spectral and Sharpness Witnesses -/

section FinTwoWitnesses

/-- Standard $2 \times 2$ real orthogonal complex structure
$J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
@[expose] def stdSympJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0

/-- Definitional expansion of `PaperLib.Matrix.stdSympJ2`. -/
theorem stdSympJ2_def :
    stdSympJ2 = Matrix.of fun | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := rfl

/-- `stdSympJ2` squares to `-1`. -/
@[simp]
theorem stdSympJ2_mul_self : stdSympJ2 * stdSympJ2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [stdSympJ2_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- `stdSympJ2` is skew-symmetric (`stdSympJ2ᵀ = -stdSympJ2`). -/
@[simp]
theorem stdSympJ2_transpose : stdSympJ2ᵀ = -stdSympJ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [stdSympJ2_def]

/-- `stdSympJ2` is normal (`IsStarNormal stdSympJ2`). -/
theorem isStarNormal_stdSympJ2 : IsStarNormal stdSympJ2 := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, stdSympJ2_transpose, neg_mul, mul_neg]

/-- Complexified $2 \times 2$ standard symplectic structure
$J_{2,\mathbb{C}} = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in M_2(\mathbb{C})$. -/
@[expose] noncomputable def stdSympJ2Complex : Matrix (Fin 2) (Fin 2) ℂ :=
  stdSympJ2.map Complex.ofReal

/-- Definitional expansion of `PaperLib.Matrix.stdSympJ2Complex`. -/
theorem stdSympJ2Complex_def : stdSympJ2Complex = stdSympJ2.map Complex.ofReal := rfl

/-- `stdSympJ2Complex` squares to `-1`. -/
@[simp]
theorem stdSympJ2Complex_mul_self : stdSympJ2Complex * stdSympJ2Complex = -1 :=
  map_ofReal_mul_self_eq_neg_one stdSympJ2_mul_self

/-- `stdSympJ2Complex` is skew-Hermitian (`stdSympJ2Complexᴴ = -stdSympJ2Complex`). -/
@[simp]
theorem stdSympJ2Complex_conjTranspose : stdSympJ2Complexᴴ = -stdSympJ2Complex :=
  conjTranspose_map_ofReal_of_isStarNormal_of_mul_self_eq_neg_one
    isStarNormal_stdSympJ2 stdSympJ2_mul_self

/-- `stdSympJ2Complex` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem stdSympJ2Complex_mem_unitaryGroup :
    stdSympJ2Complex ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  map_ofReal_mem_unitaryGroup_of_isStarNormal_of_mul_self_eq_neg_one
    isStarNormal_stdSympJ2 stdSympJ2_mul_self

/-- Concrete non-Hermitian normal `J`-Hamiltonian $2 \times 2$ complex witness
$\mathrm{diag}(1 + 2i, -1 + 2i)$, with eigenvalues $\lambda_1 = 1 + 2i$ and
$\lambda_2 = -1 + 2i = -\overline{\lambda_1}$. -/
@[expose] noncomputable def normalJHamWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 1 + 2 * Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 + 2 * Complex.I

/-- Definitional expansion of `PaperLib.Matrix.normalJHamWitness`. -/
theorem normalJHamWitness_def :
    normalJHamWitness = Matrix.of fun
      | 0, 0 => 1 + 2 * Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1 + 2 * Complex.I := rfl

/-- `normalJHamWitness` is normal. -/
theorem isStarNormal_normalJHamWitness : IsStarNormal normalJHamWitness := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [normalJHamWitness_def, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `normalJHamWitness` is `stdSympJ2Complex`-Hamiltonian. -/
theorem isJHamiltonian_normalJHamWitness :
    IsJHamiltonian stdSympJ2Complex normalJHamWitness := by
  rw [isJHamiltonian_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [normalJHamWitness_def, stdSympJ2Complex_def, stdSympJ2_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- `normalJHamWitness` is not Hermitian. -/
theorem not_isHermitian_normalJHamWitness : ¬ normalJHamWitness.IsHermitian := by
  intro h
  have h00 := congrArg Complex.im (congrFun (congrFun h.eq 0) 0)
  simp [normalJHamWitness_def] at h00
  norm_num at h00

/-- First standard basis vector $e_0$ is an eigenvector of `normalJHamWitness` for $1 + 2i$. -/
theorem normalJHamWitness_mulVec_fst :
    normalJHamWitness *ᵥ Pi.single 0 (1 : ℂ) = (1 + 2 * Complex.I) • Pi.single 0 (1 : ℂ) := by
  ext i; fin_cases i <;>
    simp [normalJHamWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second standard basis vector $e_1$ is an eigenvector of `normalJHamWitness` for
$-1 + 2i = -\overline{1 + 2i}$. -/
theorem normalJHamWitness_mulVec_snd :
    normalJHamWitness *ᵥ Pi.single 1 (1 : ℂ) =
      (-star (1 + 2 * Complex.I : ℂ)) • Pi.single 1 (1 : ℂ) := by
  ext i; fin_cases i <;>
    simp [normalJHamWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `1 + normalJHamWitness` is invertible in $M_2(\mathbb{C})$. -/
theorem isUnit_one_add_normalJHamWitness : IsUnit (1 + normalJHamWitness) := by
  rw [isUnit_one_add_iff_det_ne_zero, det_fin_two]
  intro h
  have him := congrArg Complex.im h
  simp [normalJHamWitness_def] at him

/-- By Cayley duality, `invCayley normalJHamWitness` is normal and `stdSympJ2Complex`-symplectic. -/
theorem isJSymplectic_invCayley_normalJHamWitness :
    IsStarNormal (invCayley normalJHamWitness) ∧
      IsJSymplectic stdSympJ2Complex (invCayley normalJHamWitness) := by
  have h1 := isUnit_one_add_invCayley isUnit_one_add_normalJHamWitness
  have hduality := (isStarNormal_and_isJSymplectic_iff_invCayley
    stdSympJ2Complex_mul_self stdSympJ2Complex_conjTranspose h1).mpr
  rw [invCayley_invCayley isUnit_one_add_normalJHamWitness] at hduality
  exact hduality ⟨isStarNormal_normalJHamWitness, isJHamiltonian_normalJHamWitness⟩

/-- `invCayley normalJHamWitness` does not belong to `Matrix.unitaryGroup (Fin 2) ℂ`, witnessing
that normal `J`-symplectic matrices need not be unitary. -/
theorem not_mem_unitaryGroup_invCayley_normalJHamWitness :
    invCayley normalJHamWitness ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro hU
  have hdiag_eq : normalJHamWitness =
      diagonal (fun i : Fin 2 ↦ if i = 0 then 1 + 2 * Complex.I else -1 + 2 * Complex.I) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [normalJHamWitness_def]
  have hd : ∀ j : Fin 2,
      1 + (if j = 0 then (1 + 2 * Complex.I : ℂ) else -1 + 2 * Complex.I) ≠ 0 := by
    intro j; fin_cases j
    · intro h; have hr := congrArg Complex.re h; simp at hr
    · intro h; have hi := congrArg Complex.im h; simp at hi
  have hF := invCayley_diagonal hd
  rw [← hdiag_eq] at hF
  have hunit := mem_unitaryGroup_iff'.mp hU
  rw [star_eq_conjTranspose, hF, diagonal_conjTranspose, diagonal_mul_diagonal] at hunit
  have h00 := congrFun (congrFun hunit 0) 0
  simp only [diagonal_apply_eq, Pi.star_apply, ↓reduceIte, one_apply_eq] at h00
  have hval : (1 - (1 + 2 * Complex.I)) / (1 + (1 + 2 * Complex.I)) =
      (-1 - Complex.I) / 2 := by
    have hne : (1 + (1 + 2 * Complex.I) : ℂ) ≠ 0 := hd 0
    rw [div_eq_div_iff hne two_ne_zero]
    apply Complex.ext <;> simp <;> ring
  rw [hval] at h00
  have hre := congrArg Complex.re h00
  simp at hre
  norm_num at hre

/-- Concrete non-Hermitian normal skew-`J`-Hamiltonian $2 \times 2$ complex witness
$\mathrm{diag}(2 + i, 2 - i)$, with conjugate eigenvalues $2 + i$ and $2 - i$. -/
@[expose] noncomputable def normalSkewJHamWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun | 0, 0 => 2 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2 - Complex.I

/-- Definitional expansion of `PaperLib.Matrix.normalSkewJHamWitness`. -/
theorem normalSkewJHamWitness_def :
    normalSkewJHamWitness = Matrix.of fun
      | 0, 0 => 2 + Complex.I | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 2 - Complex.I := rfl

/-- `normalSkewJHamWitness` is normal. -/
theorem isStarNormal_normalSkewJHamWitness : IsStarNormal normalSkewJHamWitness := by
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [normalSkewJHamWitness_def, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- `normalSkewJHamWitness` is skew-`stdSympJ2Complex`-Hamiltonian. -/
theorem isSkewJHamiltonian_normalSkewJHamWitness :
    IsSkewJHamiltonian stdSympJ2Complex normalSkewJHamWitness := by
  rw [isSkewJHamiltonian_iff]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [normalSkewJHamWitness_def, stdSympJ2Complex_def, stdSympJ2_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- `normalSkewJHamWitness` is not Hermitian. -/
theorem not_isHermitian_normalSkewJHamWitness : ¬ normalSkewJHamWitness.IsHermitian := by
  intro h
  have h00 := congrArg Complex.im (congrFun (congrFun h.eq 0) 0)
  simp [normalSkewJHamWitness_def] at h00
  norm_num at h00

/-- First standard basis vector $e_0$ is an eigenvector of `normalSkewJHamWitness` for $2 + i$. -/
theorem normalSkewJHamWitness_mulVec_fst :
    normalSkewJHamWitness *ᵥ Pi.single 0 (1 : ℂ) = (2 + Complex.I) • Pi.single 0 (1 : ℂ) := by
  ext i; fin_cases i <;>
    simp [normalSkewJHamWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second standard basis vector $e_1$ is an eigenvector of `normalSkewJHamWitness` for
$2 - i = \overline{2 + i}$. -/
theorem normalSkewJHamWitness_mulVec_snd :
    normalSkewJHamWitness *ᵥ Pi.single 1 (1 : ℂ) =
      star (2 + Complex.I : ℂ) • Pi.single 1 (1 : ℂ) := by
  ext i; fin_cases i <;>
    simp [normalSkewJHamWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `-1` in $M_2(\mathbb{C})$ is both normal and `stdSympJ2Complex`-symplectic. -/
theorem isJSymplectic_neg_one_stdSympJ2Complex :
    IsStarNormal (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsJSymplectic stdSympJ2Complex (-1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨⟨by simp⟩, isJSymplectic_neg_one stdSympJ2Complex⟩

/-- `1 + (-1)` is not invertible in $M_2(\mathbb{C})$, witnessing that `-1` in the spectrum of a
normal `J`-symplectic matrix violates `IsUnit (1 + A)`. -/
theorem not_isUnit_one_add_neg_one_fin_two :
    ¬ IsUnit (1 + (-1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [add_neg_cancel, isUnit_iff_isUnit_det]
  simp

/-- Involution `invCayley (invCayley A) = A` fails at the normal `J`-symplectic matrix `A = -1`,
proving sharpness of `IsUnit (1 + A)` in `PaperLib.Matrix.invCayley_invCayley` and Cayley
duality. -/
theorem invCayley_invCayley_neg_one_ne_self :
    invCayley (invCayley (-1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h1 : invCayley (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [invCayley_def, add_neg_cancel, Matrix.inv_zero, Matrix.mul_zero]
  rw [h1, invCayley_zero]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num at h00

end FinTwoWitnesses

end PaperLib.Matrix
