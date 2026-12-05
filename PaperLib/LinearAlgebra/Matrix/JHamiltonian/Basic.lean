module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.PosDef

/-!
# $J$-Hamiltonian, Skew-$J$-Hamiltonian, and $J$-Symplectic Matrices

Algebraic, spectral, block-structural, and Frobenius-projection theory for $J$-Hamiltonian,
skew-$J$-Hamiltonian, and $J$-symplectic matrices over $\star$-rings, $\mathbb{R}$, and
$\mathbb{C}$, following Ikramov (2001) and Faßbender (2002).

## Main definitions

* `PaperLib.Matrix.IsJHamiltonian`, `PaperLib.Matrix.IsSkewJHamiltonian`,
  `PaperLib.Matrix.IsJSymplectic`
* `PaperLib.Matrix.jHamiltonianPart`, `PaperLib.Matrix.skewJHamiltonianPart`

## Main results

* `PaperLib.Matrix.isJHamiltonian_I_smul_iff`, `PaperLib.Matrix.isSkewJHamiltonian_I_smul_iff`,
  `PaperLib.Matrix.isStarNormal_I_smul_iff`, `PaperLib.Matrix.I_smul_mul_eq_mul_I_smul_iff`.
* `PaperLib.Matrix.even_card_of_mul_self_eq_neg_one`,
  `PaperLib.Matrix.transpose_mul_self_of_isStarNormal_of_mul_self_eq_neg_one`,
  `PaperLib.Matrix.transpose_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one`,
  `PaperLib.Matrix.exists_unitary_fromBlocks_of_isStarNormal_of_mul_self_eq_neg_one`,
  `PaperLib.Matrix.exists_mem_unitaryGroup_fromBlocks_of_isStarNormal_of_mul_self_eq_neg_one`.
* `PaperLib.Matrix.isJHamiltonian_iff_fromBlocks`,
  `PaperLib.Matrix.isStarNormal_and_isJHamiltonian_iff_fromBlocks`,
  `PaperLib.Matrix.isSkewJHamiltonian_iff_fromBlocks`,
  `PaperLib.Matrix.isStarNormal_and_isSkewJHamiltonian_iff_fromBlocks`,
  `PaperLib.Matrix.conjTranspose_mul_eq_mul_conjTranspose_of_isStarNormal`,
  `PaperLib.Matrix.conjTranspose_mul_eq_mul_conjTranspose_diagonal_of_isStarNormal`,
  `PaperLib.Matrix.mul_eq_mul_diagonal_iff_of_normal_jHamiltonian`,
  `PaperLib.Matrix.mul_eq_mul_diagonal_iff_of_normal_skewJHamiltonian`.
* `PaperLib.Matrix.frobenius_norm_sq_sub_of_isJHamiltonian`,
  `PaperLib.Matrix.frobenius_norm_sq_sub_of_isSkewJHamiltonian`,
  `PaperLib.Matrix.frobenius_norm_sq_sub_eq_of_fromBlocks`,
  `PaperLib.Matrix.IsJSymplectic.isUnit`, `PaperLib.Matrix.IsJSymplectic.inv_eq`,
  `PaperLib.Matrix.IsJSymplectic.norm_det_eq_one`,
  `PaperLib.Matrix.IsJHamiltonian.neg_star_mem_spectrum_iff`,
  `PaperLib.Matrix.IsSkewJHamiltonian.star_mem_spectrum_iff`,
  `PaperLib.Matrix.IsJSymplectic.one_div_star_mem_spectrum_iff`.

## References

* H. Faßbender, *Symplectic Methods for the Symplectic Eigenproblem*, Springer, 2002,
  doi:10.1007/b115227.
* H. Faßbender, D. S. Mackey, N. Mackey, and H. Xu, *Hamiltonian square roots of skew-Hamiltonian
  matrices*, Linear Algebra and its Applications 287 (1999), 125–159,
  doi:10.1016/s0024-3795(98)10137-4.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* Kh. D. Ikramov, *Hamiltonian square roots of skew-Hamiltonian matrices revisited*, Linear Algebra
  and its Applications 325 (2001), 101–107, doi:10.1016/s0024-3795(00)00304-9.
* W.-W. Lin, V. Mehrmann, and H. Xu, *Canonical Forms for Hamiltonian and Symplectic Matrices and
  Pencils*, Linear Algebra and its Applications 302–303 (1999), 469–533,
  doi:10.1016/s0024-3795(99)00191-3.
* D. S. Mackey, N. Mackey, and F. Tisseur, *Structured Factorizations in Scalar Product Spaces*,
  SIAM Journal on Matrix Analysis and Applications 27 (2005), 821–850, doi:10.1137/040619363.
-/

public section

open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Part 1: Predicates over Star-Rings and Complex Rotation Duality -/

section Semiring
variable {n R : Type*} [Fintype n] [Semiring R] [StarRing R]

/-- A matrix `A ∈ M_n(R)` is **`J`-Hamiltonian** if `A * J` is Hermitian (`(A * J)ᴴ = A * J`). -/
@[expose] def IsJHamiltonian (J A : Matrix n n R) : Prop := (A * J).IsHermitian

/-- Definitional expansion of `PaperLib.Matrix.IsJHamiltonian`. -/
theorem isJHamiltonian_def (J A : Matrix n n R) : IsJHamiltonian J A = (A * J).IsHermitian := rfl

/-- Characterization `(A * J)ᴴ = A * J` of `PaperLib.Matrix.IsJHamiltonian`. -/
@[simp, grind =] theorem isJHamiltonian_iff {J A : Matrix n n R} :
    IsJHamiltonian J A ↔ (A * J)ᴴ = A * J := Iff.rfl

/-- Projection to `(A * J)ᴴ = A * J` from `IsJHamiltonian J A`. -/
theorem IsJHamiltonian.eq {J A : Matrix n n R} (h : IsJHamiltonian J A) : (A * J)ᴴ = A * J := h

/-- Projection to `(A * J).IsHermitian` from `IsJHamiltonian J A`. -/
theorem IsJHamiltonian.isHermitian_mul {J A : Matrix n n R} (h : IsJHamiltonian J A) :
    (A * J).IsHermitian := h

/-- The zero matrix is `J`-Hamiltonian for every `J`. -/
theorem isJHamiltonian_zero (J : Matrix n n R) : IsJHamiltonian J 0 := by simp

/-- Closure of `J`-Hamiltonian matrices under addition. -/
theorem IsJHamiltonian.add {J A B : Matrix n n R}
    (hA : IsJHamiltonian J A) (hB : IsJHamiltonian J B) : IsJHamiltonian J (A + B) := by
  rw [isJHamiltonian_iff, add_mul, conjTranspose_add, hA.eq, hB.eq]

/-- Closure of `J`-Hamiltonian matrices under scalar multiplication by a star-trivial scalar. -/
theorem IsJHamiltonian.smul {𝕜 : Type*} [Semiring 𝕜] [Star 𝕜] [TrivialStar 𝕜] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [StarModule 𝕜 R] {J A : Matrix n n R}
    (c : 𝕜) (hA : IsJHamiltonian J A) : IsJHamiltonian J (c • A) := by
  rw [isJHamiltonian_iff, Matrix.smul_mul, conjTranspose_smul, star_trivial, hA.eq]

/-- A matrix `A ∈ M_n(R)` is **`J`-symplectic** if `Aᴴ * J * A = J`. -/
@[expose] def IsJSymplectic (J A : Matrix n n R) : Prop := Aᴴ * J * A = J

/-- Definitional expansion of `PaperLib.Matrix.IsJSymplectic`. -/
theorem isJSymplectic_def (J A : Matrix n n R) : IsJSymplectic J A = (Aᴴ * J * A = J) := rfl

/-- Characterization `Aᴴ * J * A = J` of `PaperLib.Matrix.IsJSymplectic`. -/
@[simp, grind =] theorem isJSymplectic_iff {J A : Matrix n n R} :
    IsJSymplectic J A ↔ Aᴴ * J * A = J := Iff.rfl

/-- Projection to `Aᴴ * J * A = J` from `IsJSymplectic J A`. -/
theorem IsJSymplectic.eq {J A : Matrix n n R} (h : IsJSymplectic J A) : Aᴴ * J * A = J := h

/-- The identity matrix is `J`-symplectic for every `J`. -/
theorem isJSymplectic_one [DecidableEq n] (J : Matrix n n R) : IsJSymplectic J 1 := by simp

/-- Multiplicative closure of `J`-symplectic matrices. -/
theorem IsJSymplectic.mul {J A B : Matrix n n R}
    (hA : IsJSymplectic J A) (hB : IsJSymplectic J B) : IsJSymplectic J (A * B) := by
  calc (A * B)ᴴ * J * (A * B) = Bᴴ * (Aᴴ * J * A) * B := by simp only [conjTranspose_mul, mul_assoc]
    _ = J := by rw [hA.eq, hB.eq]
end Semiring

section Ring
variable {n R : Type*} [Fintype n] [Ring R] [StarRing R]

/-- Closure of `J`-Hamiltonian matrices under negation. -/
theorem IsJHamiltonian.neg {J A : Matrix n n R} (hA : IsJHamiltonian J A) :
    IsJHamiltonian J (-A) := by rw [isJHamiltonian_iff, neg_mul, conjTranspose_neg, hA.eq]

/-- `-A` is `J`-Hamiltonian if and only if `A` is `J`-Hamiltonian. -/
theorem isJHamiltonian_neg_iff {J A : Matrix n n R} :
    IsJHamiltonian J (-A) ↔ IsJHamiltonian J A := ⟨fun h ↦ neg_neg A ▸ h.neg, IsJHamiltonian.neg⟩

/-- Closure of `J`-Hamiltonian matrices under subtraction. -/
theorem IsJHamiltonian.sub {J A B : Matrix n n R}
    (hA : IsJHamiltonian J A) (hB : IsJHamiltonian J B) : IsJHamiltonian J (A - B) :=
  sub_eq_add_neg A B ▸ hA.add hB.neg

/-- A matrix `A ∈ M_n(R)` is **skew-`J`-Hamiltonian** if `(A * J)ᴴ = -(A * J)`. -/
@[expose] def IsSkewJHamiltonian (J A : Matrix n n R) : Prop := (A * J)ᴴ = -(A * J)

/-- Definitional expansion of `PaperLib.Matrix.IsSkewJHamiltonian`. -/
theorem isSkewJHamiltonian_def (J A : Matrix n n R) :
    IsSkewJHamiltonian J A = ((A * J)ᴴ = -(A * J)) := rfl

/-- Characterization `(A * J)ᴴ = -(A * J)` of `PaperLib.Matrix.IsSkewJHamiltonian`. -/
@[simp, grind =] theorem isSkewJHamiltonian_iff {J A : Matrix n n R} :
    IsSkewJHamiltonian J A ↔ (A * J)ᴴ = -(A * J) := Iff.rfl

/-- Projection to `(A * J)ᴴ = -(A * J)` from `IsSkewJHamiltonian J A`. -/
theorem IsSkewJHamiltonian.eq {J A : Matrix n n R} (h : IsSkewJHamiltonian J A) :
    (A * J)ᴴ = -(A * J) := h

/-- The zero matrix is skew-`J`-Hamiltonian for every `J`. -/
theorem isSkewJHamiltonian_zero (J : Matrix n n R) : IsSkewJHamiltonian J 0 := by simp

/-- Closure of skew-`J`-Hamiltonian matrices under addition. -/
theorem IsSkewJHamiltonian.add {J A B : Matrix n n R}
    (hA : IsSkewJHamiltonian J A) (hB : IsSkewJHamiltonian J B) : IsSkewJHamiltonian J (A + B) := by
  rw [isSkewJHamiltonian_iff, add_mul, conjTranspose_add, hA.eq, hB.eq, neg_add]

/-- Closure of skew-`J`-Hamiltonian matrices under negation. -/
theorem IsSkewJHamiltonian.neg {J A : Matrix n n R} (hA : IsSkewJHamiltonian J A) :
    IsSkewJHamiltonian J (-A) := by
  rw [isSkewJHamiltonian_iff, neg_mul, conjTranspose_neg, hA.eq, neg_neg]

/-- `-A` is skew-`J`-Hamiltonian if and only if `A` is skew-`J`-Hamiltonian. -/
theorem isSkewJHamiltonian_neg_iff {J A : Matrix n n R} :
    IsSkewJHamiltonian J (-A) ↔ IsSkewJHamiltonian J A :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, IsSkewJHamiltonian.neg⟩

/-- Closure of skew-`J`-Hamiltonian matrices under subtraction. -/
theorem IsSkewJHamiltonian.sub {J A B : Matrix n n R}
    (hA : IsSkewJHamiltonian J A) (hB : IsSkewJHamiltonian J B) : IsSkewJHamiltonian J (A - B) :=
  sub_eq_add_neg A B ▸ hA.add hB.neg

/-- Closure of skew-`J`-Hamiltonian matrices under star-trivial scalar multiplication. -/
theorem IsSkewJHamiltonian.smul {𝕜 : Type*} [Semiring 𝕜] [Star 𝕜] [TrivialStar 𝕜] [Module 𝕜 R]
    [IsScalarTower 𝕜 R R] [StarModule 𝕜 R] {J A : Matrix n n R}
    (c : 𝕜) (hA : IsSkewJHamiltonian J A) : IsSkewJHamiltonian J (c • A) := by
  rw [isSkewJHamiltonian_iff, Matrix.smul_mul, conjTranspose_smul, star_trivial, hA.eq, smul_neg]

/-- `-1` is `J`-symplectic for every `J` over a star-ring. -/
theorem isJSymplectic_neg_one [DecidableEq n] (J : Matrix n n R) : IsJSymplectic J (-1) :=
  by simp

/-- `-A` is `J`-symplectic if and only if `A` is `J`-symplectic. -/
theorem isJSymplectic_neg_iff {J A : Matrix n n R} : IsJSymplectic J (-A) ↔ IsJSymplectic J A := by
  simp
end Ring

section ComplexDuality
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Complex rotation duality**: `i • A` is `J`-Hamiltonian iff `A` is skew-`J`-Hamiltonian. -/
theorem isJHamiltonian_I_smul_iff {J A : Matrix n n ℂ} :
    IsJHamiltonian J (Complex.I • A) ↔ IsSkewJHamiltonian J A := by
  rw [isJHamiltonian_iff, isSkewJHamiltonian_iff, Matrix.smul_mul, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, neg_smul, neg_eq_iff_eq_neg, ← smul_neg]
  exact (smul_right_injective _ Complex.I_ne_zero).eq_iff

/-- **Complex rotation duality**: `i • A` is skew-`J`-Hamiltonian iff `A` is `J`-Hamiltonian. -/
theorem isSkewJHamiltonian_I_smul_iff {J A : Matrix n n ℂ} :
    IsSkewJHamiltonian J (Complex.I • A) ↔ IsJHamiltonian J A := by
  rw [isSkewJHamiltonian_iff, isJHamiltonian_iff, Matrix.smul_mul, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, neg_smul, neg_inj]
  exact (smul_right_injective _ Complex.I_ne_zero).eq_iff

/-- Scaling a complex matrix by `Complex.I` preserves `IsStarNormal`. -/
theorem isStarNormal_I_smul_iff {A : Matrix n n ℂ} :
    IsStarNormal (Complex.I • A) ↔ IsStarNormal A := by
  simp only [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, conjTranspose_smul,
    Complex.star_def, Complex.conj_I, smul_mul_smul_comm, neg_mul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul]

/-- Scaling both `A` and `D` by `Complex.I` preserves `A * X = X * D`. -/
theorem I_smul_mul_eq_mul_I_smul_iff {A : Matrix n n ℂ} {X : Matrix n m ℂ} {D : Matrix m m ℂ} :
    (Complex.I • A) * X = X * (Complex.I • D) ↔ A * X = X * D := by
  rw [Matrix.smul_mul, Matrix.mul_smul]; exact (smul_right_injective _ Complex.I_ne_zero).eq_iff
end ComplexDuality

/-! ### Part 2: Real Orthogonal Complex Structures and Unitary Block Diagonalization -/

section RealComplexStructure
variable {n k : Type*} [Fintype n] [DecidableEq n]

private lemma eigenvalues_sq_eq_one {𝕜 : Type*} [RCLike 𝕜] {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (hsq : M * M = 1) (i : n) : hM.eigenvalues i * hM.eigenvalues i = 1 := by
  let V : Matrix n n 𝕜 := hM.eigenvectorUnitary
  have hV_star : star V * V = 1 := mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  have hV_mul : V * star V = 1 := mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  have hdiag : star V * M * V = diagonal (fun r ↦ (hM.eigenvalues r : 𝕜)) := by
    simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.mul_assoc] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  have hsq_mat : diagonal (fun r ↦ (hM.eigenvalues r : 𝕜)) *
      diagonal (fun r ↦ (hM.eigenvalues r : 𝕜)) = 1 := by
    calc diagonal (fun r ↦ (hM.eigenvalues r : 𝕜)) * diagonal (fun r ↦ (hM.eigenvalues r : 𝕜))
        = (star V * M * V) * (star V * M * V) := by rw [hdiag]
      _ = star V * (M * (V * star V) * M) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV_mul, Matrix.mul_one, hsq, Matrix.mul_one, hV_star]
  have hi_k : (hM.eigenvalues i : 𝕜) * (hM.eigenvalues i : 𝕜) = 1 := by
    simpa [diagonal_mul_diagonal] using congrFun (congrFun hsq_mat i) i
  exact RCLike.ofReal_injective (K := 𝕜) (by push_cast; exact hi_k)

/-- Any real matrix `J : Matrix n n ℝ` satisfying `J * J = -1` lives in even dimension. -/
theorem even_card_of_mul_self_eq_neg_one {J : Matrix n n ℝ} (hJ : J * J = -1) :
    Even (Fintype.card n) := by
  rcases Nat.even_or_odd (Fintype.card n) with heven | hodd
  · exact heven
  · exfalso
    have hdet : J.det * J.det = (-1 : ℝ) ^ Fintype.card n := by
      rw [← det_mul, hJ, det_neg, det_one, mul_one]
    rw [hodd.neg_one_pow] at hdet; linarith [mul_self_nonneg J.det]

/-- If `J : Matrix n n ℝ` is normal and satisfies `J * J = -1`, then `Jᵀ * J = 1`. -/
theorem transpose_mul_self_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) : Jᵀ * J = 1 := by
  have hcomm : Jᵀ * J = J * Jᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hJ_norm.star_comm_self.eq
  have hJt_sq : Jᵀ * Jᵀ = -1 := by rw [← transpose_mul, hJ_sq, transpose_neg, transpose_one]
  let H : Matrix n n ℝ := Jᴴ * J
  have hH_eq : H = Jᵀ * J := by simp [H]
  have hH_herm : H.IsHermitian := isHermitian_conjTranspose_mul_self J
  have hH_sq : H * H = 1 := by
    rw [hH_eq]
    calc (Jᵀ * J) * (Jᵀ * J) = Jᵀ * (J * Jᵀ) * J := by simp only [Matrix.mul_assoc]
      _ = (Jᵀ * Jᵀ) * (J * J) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJt_sq, hJ_sq]; simp
  have heig_one : hH_herm.eigenvalues = fun _ ↦ 1 := funext fun i ↦ by
    nlinarith [eigenvalues_sq_eq_one hH_herm hH_sq i, eigenvalues_conjTranspose_mul_self_nonneg J i]
  rw [← hH_eq, hH_herm.spectral_theorem, heig_one]
  simp [Unitary.conjStarAlgAut_apply, diagonal_one]

/-- If `J : Matrix n n ℝ` is normal and satisfies `J * J = -1`, then `J * Jᵀ = 1`. -/
theorem mul_transpose_self_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) : J * Jᵀ = 1 := by
  have hcomm : Jᵀ * J = J * Jᵀ := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hJ_norm.star_comm_self.eq
  rw [← hcomm, transpose_mul_self_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq]

/-- If `J : Matrix n n ℝ` is normal and satisfies `J * J = -1`, then `Jᵀ = -J`. -/
theorem transpose_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) : Jᵀ = -J := by
  have h1 := transpose_mul_self_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq
  calc Jᵀ = Jᵀ * -(J * J) := by rw [hJ_sq, neg_neg, Matrix.mul_one]
    _ = -((Jᵀ * J) * J) := by rw [mul_neg, Matrix.mul_assoc]
    _ = -J := by rw [h1, Matrix.one_mul]

/-- Every real normal matrix `J` with `J * J = -1` has trace zero. -/
theorem trace_eq_zero_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) : J.trace = 0 := by
  have hskew := transpose_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq
  linarith [(trace_transpose J).symm.trans (by rw [hskew, trace_neg])]

/-- Complexifying `J : Matrix n n ℝ` with `J * J = -1` preserves `J_ℂ * J_ℂ = -1`. -/
theorem map_ofReal_mul_self_eq_neg_one {J : Matrix n n ℝ} (hJ_sq : J * J = -1) :
    J.map Complex.ofReal * J.map Complex.ofReal = -1 := by
  change Complex.ofRealHom.mapMatrix J * Complex.ofRealHom.mapMatrix J = -1
  rw [← map_mul, hJ_sq, map_neg, map_one]

/-- Complexifying a real normal matrix `J` with `J * J = -1` yields `J_ℂᴴ = -J_ℂ`. -/
theorem conjTranspose_map_ofReal_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    (J.map Complex.ofReal)ᴴ = -J.map Complex.ofReal := by
  have hskew := transpose_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq
  ext i j; simpa [conjTranspose_apply, Complex.conj_ofReal] using
    congrArg Complex.ofReal (congrFun (congrFun hskew i) j)

/-- Complexifying a real normal matrix `J` with `J * J = -1` gives a unitary matrix. -/
theorem map_ofReal_mem_unitaryGroup_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    J.map Complex.ofReal ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose,
    conjTranspose_map_ofReal_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq,
    mul_neg, map_ofReal_mul_self_eq_neg_one hJ_sq, neg_neg]

/-- For a real normal matrix `J` with `J * J = -1`, `(-Complex.I) • J_ℂ` is Hermitian. -/
theorem isHermitian_neg_I_smul_map_ofReal {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    ((-Complex.I) • J.map Complex.ofReal).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul,
    conjTranspose_map_ofReal_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq]; simp

/-- For `J : Matrix n n ℝ` with `J * J = -1`, `(-Complex.I) • J_ℂ` squares to `1`. -/
theorem neg_I_smul_map_ofReal_mul_self {J : Matrix n n ℝ} (hJ_sq : J * J = -1) :
    ((-Complex.I) • J.map Complex.ofReal) * ((-Complex.I) • J.map Complex.ofReal) = 1 := by
  rw [smul_mul_smul_comm, map_ofReal_mul_self_eq_neg_one hJ_sq]; simp

/-- For a real normal matrix `J` with `J * J = -1`, `(-Complex.I) • J_ℂ` has trace zero. -/
theorem trace_neg_I_smul_map_ofReal {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    ((-Complex.I) • J.map Complex.ofReal).trace = 0 := by
  have htr : (J.map Complex.ofReal).trace = (J.trace : ℂ) := by simp [Matrix.trace]
  rw [trace_smul, htr, trace_eq_zero_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq]; simp

private lemma eigenvalues_neg_I_smul_eq_one_or_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) (i : n) :
    (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).eigenvalues i = 1 ∨
      (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).eigenvalues i = -1 :=
  sq_eq_one_iff.mp (by
    rw [sq]; exact eigenvalues_sq_eq_one (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq)
      (neg_I_smul_map_ofReal_mul_self hJ_sq) i)

/-- For a real normal matrix `J` with `J * J = -1`, the `+1` and `-1` eigenspaces of
`(-Complex.I) • J.map Complex.ofReal` have equal multiplicity. -/
theorem card_eigenvalues_pos_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    Fintype.card {i : n // (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).eigenvalues i = 1} =
      Fintype.card
        {i : n // (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).eigenvalues i = -1} := by
  classical
  set ev : n → ℝ := (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).eigenvalues
  let S_pos : Finset n := Finset.univ.filter fun i ↦ ev i = 1
  let S_neg : Finset n := Finset.univ.filter fun i ↦ ev i = -1
  have hdisj : Disjoint S_pos S_neg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hunion : S_pos ∪ S_neg = Finset.univ := by
    ext i; simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact eigenvalues_neg_I_smul_eq_one_or_neg_one hJ_norm hJ_sq i
  have hsum_c : (∑ i : n, (ev i : ℂ)) = 0 :=
    (isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq).trace_eq_sum_eigenvalues.symm.trans
      (trace_neg_I_smul_map_ofReal hJ_norm hJ_sq)
  have hsum_r : (∑ i : n, ev i) = 0 := Complex.ofReal_injective (by push_cast; exact hsum_c)
  have hp : (∑ i ∈ S_pos, ev i) = S_pos.card := by
    rw [Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_one]
  have hn : (∑ i ∈ S_neg, ev i) = -(S_neg.card : ℝ) := by
    rw [Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul,
      mul_neg_one]
  have hsplit : (∑ i : n, ev i) = (S_pos.card : ℝ) - S_neg.card := by
    rw [← hunion, Finset.sum_union hdisj, hp, hn, sub_eq_add_neg]
  simpa only [S_pos, S_neg, Fintype.card_subtype] using
    Nat.cast_inj.mp (by linarith : (S_pos.card : ℝ) = S_neg.card)

/-- **Unitary block diagonalization of a complexified real orthogonal complex structure**:
if `J : Matrix n n ℝ` is normal with `J * J = -1` and `Fintype.card n = 2 * Fintype.card k`, there
exists `U : Matrix n (k ⊕ k) ℂ` with `Uᴴ * U = 1`, `U * Uᴴ = 1`, and
`Uᴴ * J.map Complex.ofReal * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`. -/
theorem exists_unitary_fromBlocks_of_isStarNormal_of_mul_self_eq_neg_one
    [Fintype k] [DecidableEq k] {J : Matrix n n ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1)
    (hcard : Fintype.card n = 2 * Fintype.card k) :
    ∃ U : Matrix n (k ⊕ k) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Uᴴ * J.map Complex.ofReal * U =
        fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)) ∧
      J.map Complex.ofReal = U * fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0
        ((-Complex.I) • (1 : Matrix k k ℂ)) * Uᴴ := by
  classical
  let hK := isHermitian_neg_I_smul_map_ofReal hJ_norm hJ_sq
  set ev : n → ℝ := hK.eigenvalues
  let K : Matrix n n ℂ := (-Complex.I) • J.map Complex.ofReal
  let P_pos := {i : n // ev i = 1}; let P_neg := {i : n // ev i = -1}
  have hpos_eq_neg : Fintype.card P_pos = Fintype.card P_neg :=
    card_eigenvalues_pos_eq_neg_of_isStarNormal_of_mul_self_eq_neg_one hJ_norm hJ_sq
  have hsum_card : Fintype.card P_pos + Fintype.card P_neg = Fintype.card n := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith)]
    have hunion : (Finset.univ.filter fun i : n ↦ ev i = 1) ∪
        (Finset.univ.filter fun i : n ↦ ev i = -1) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact eigenvalues_neg_I_smul_eq_one_or_neg_one hJ_norm hJ_sq i
    rw [hunion, Finset.card_univ]
  let e_pos : k ≃ P_pos := Fintype.equivOfCardEq (by omega)
  let e_neg : k ≃ P_neg := Fintype.equivOfCardEq (by omega)
  let f : k ⊕ k → n := Sum.elim (fun a ↦ (e_pos a).1) (fun b ↦ (e_neg b).1)
  have hf_inj : Function.Injective f := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (e_pos.injective (Subtype.ext h))
    · exfalso; change (e_pos a₁).1 = (e_neg b₂).1 at h; linarith [h ▸ (e_pos a₁).2, (e_neg b₂).2]
    · exfalso; change (e_neg b₁).1 = (e_pos a₂).1 at h; linarith [h ▸ (e_neg b₁).2, (e_pos a₂).2]
    · exact congrArg Sum.inr (e_neg.injective (Subtype.ext h))
  let σ : k ⊕ k ≃ n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hcard, two_mul]⟩)
  let V : Matrix n n ℂ := hK.eigenvectorUnitary
  have hV₁ : Vᴴ * V = 1 := by
    simpa [V, star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hK.eigenvectorUnitary.2
  have hV₂ : V * Vᴴ = 1 := by
    simpa [V, star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hK.eigenvectorUnitary.2
  let U : Matrix n (k ⊕ k) ℂ := V.submatrix id σ
  have hU₁ : Uᴴ * U = 1 := Matrix.ext fun s₁ s₂ ↦ by
    simpa [U, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using
      congrFun (congrFun hV₁ (σ s₁)) (σ s₂)
  have hU₂ : U * Uᴴ = 1 := Matrix.ext fun i₁ i₂ ↦ by
    calc (U * Uᴴ) i₁ i₂
        = ∑ s : k ⊕ k, V i₁ (σ s) * star (V i₂ (σ s)) := by simp [U, Matrix.mul_apply]
      _ = ∑ j : n, V i₁ j * star (V i₂ j) := σ.sum_comp fun j ↦ V i₁ j * star (V i₂ j)
      _ = (1 : Matrix n n ℂ) i₁ i₂ := by simp [← hV₂, Matrix.mul_apply]
  have hV_diag : Vᴴ * K * V = diagonal (fun r ↦ (ev r : ℂ)) := by
    simpa [V, K, ev, star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.mul_assoc] using hK.conjStarAlgAut_star_eigenvectorUnitary
  have hU_K : Uᴴ * K * U = diagonal (fun s ↦ (ev (σ s) : ℂ)) := Matrix.ext fun s₁ s₂ ↦ by
    simpa [U, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, diagonal_apply, σ.injective.eq_iff]
      using congrFun (congrFun hV_diag (σ s₁)) (σ s₂)
  have hJC : J.map Complex.ofReal = Complex.I • K := by simp [K, smul_smul]
  have hU_J : Uᴴ * J.map Complex.ofReal * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)) := by
    rw [hJC, Matrix.mul_smul, Matrix.smul_mul, hU_K]
    refine Matrix.ext fun s₁ s₂ ↦ ?_
    rcases s₁ with a₁ | b₁ <;> rcases s₂ with a₂ | b₂
    · by_cases h : a₁ = a₂
      · subst h; have ha : ev (σ (Sum.inl a₁)) = 1 := (e_pos a₁).2; simp [ha]
      · simp [h]
    · simp
    · simp
    · by_cases h : b₁ = b₂
      · subst h; have hb : ev (σ (Sum.inr b₁)) = -1 := (e_neg b₁).2; simp [hb]
      · simp [h]
  refine ⟨U, hU₁, hU₂, hU_J, ?_⟩
  rw [← hU_J]
  calc J.map Complex.ofReal
      = (U * Uᴴ) * J.map Complex.ofReal * (U * Uᴴ) := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * J.map Complex.ofReal * U) * Uᴴ := by simp only [Matrix.mul_assoc]

/-- **Square unitary block diagonalization on `k ⊕ k`**: if `J : Matrix (k ⊕ k) (k ⊕ k) ℝ` is
normal with `J * J = -1`, then `J.map Complex.ofReal` is unitarily similar in
`Matrix.unitaryGroup (k ⊕ k) ℂ` to `fromBlocks (i • 1) 0 0 ((-i) • 1)`. -/
theorem exists_mem_unitaryGroup_fromBlocks_of_isStarNormal_of_mul_self_eq_neg_one
    [Fintype k] [DecidableEq k] {J : Matrix (k ⊕ k) (k ⊕ k) ℝ}
    (hJ_norm : IsStarNormal J) (hJ_sq : J * J = -1) :
    ∃ U ∈ Matrix.unitaryGroup (k ⊕ k) ℂ, J.map Complex.ofReal =
      U * fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)) *
        Uᴴ := by
  obtain ⟨U, _, hU₂, _, hJ_eq⟩ :=
    exists_unitary_fromBlocks_of_isStarNormal_of_mul_self_eq_neg_one (k := k) hJ_norm hJ_sq
      (by rw [Fintype.card_sum, two_mul])
  exact ⟨U, mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using hU₂), hJ_eq⟩
end RealComplexStructure

/-! ### Part 3: Block Characterizations and Normal Spectral Splitting -/

section BlockStructureHelpers
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

private lemma conjTranspose_mul_mul_inj {U : Matrix n (k ⊕ k) ℂ} (hU₂ : U * Uᴴ = 1)
    {M N : Matrix n n ℂ} : M = N ↔ Uᴴ * M * U = Uᴴ * N * U := by
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * N * U) * Uᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = N := by simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᴴ, hU₂, mul_one, one_mul]

private lemma isStarNormal_iff_conj_unitary_blocks {A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {B : Matrix (k ⊕ k) (k ⊕ k) ℂ} (hU₂ : U * Uᴴ = 1)
    (hA : Uᴴ * A * U = B) : IsStarNormal A ↔ Bᴴ * B = B * Bᴴ := by
  have hmul (X Y : Matrix n n ℂ) : Uᴴ * (X * Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
    calc Uᴴ * (X * Y) * U = Uᴴ * X * (U * Uᴴ) * Y * U := by
          rw [hU₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * X * U) * (Uᴴ * Y * U) := by simp only [Matrix.mul_assoc]
  have hBh : Uᴴ * Aᴴ * U = Bᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] using
      congrArg conjTranspose hA
  rw [isStarNormal_iff, commute_iff_eq, star_eq_conjTranspose, conjTranspose_mul_mul_inj hU₂,
    hmul, hmul, hBh, hA]

private lemma normal_fromBlocks_jHam {A₁₁ A₁₂ A₂₂ : Matrix k k ℂ}
    (h11 : A₁₁ᴴ = -A₁₁) (h22 : A₂₂ᴴ = -A₂₂) (hcomm : A₁₁ * A₁₂ = A₁₂ * A₂₂) :
    (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂)ᴴ * fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ =
      fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ * (fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂)ᴴ := by
  have hcomm' : A₁₂ᴴ * A₁₁ = A₂₂ * A₁₂ᴴ := by
    have hc := congrArg conjTranspose hcomm
    rwa [conjTranspose_mul, conjTranspose_mul, h11, h22, mul_neg, neg_mul, neg_inj] at hc
  rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, h11, h22, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [neg_mul, mul_neg, hcomm, hcomm']
end BlockStructureHelpers

section BlockStructure
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Under a rectangular unitary transition matrix `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`),
`Uᴴ * A * U = B` is equivalent to `A = U * B * Uᴴ`. -/
theorem conjTranspose_mul_mul_eq_iff {U : Matrix n (k ⊕ k) ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1) {A : Matrix n n ℂ} {B : Matrix (k ⊕ k) (k ⊕ k) ℂ} :
    Uᴴ * A * U = B ↔ A = U * B * Uᴴ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU₂, Matrix.one_mul, Matrix.mul_one]
      _ = U * B * Uᴴ := by rw [← h]; simp only [Matrix.mul_assoc]
  · rw [h]
    calc Uᴴ * (U * B * Uᴴ) * U = (Uᴴ * U) * B * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hU₁, Matrix.one_mul, Matrix.mul_one]

/-- **Block characterization of `J`-Hamiltonian matrices**: in a unitary basis where
`Uᴴ * J * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`, `A` with `Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`
is `J`-Hamiltonian if and only if `A₁₁ᴴ = -A₁₁`, `A₂₂ᴴ = -A₂₂`, and `A₂₁ = A₁₂ᴴ`. -/
theorem isJHamiltonian_iff_fromBlocks {J A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    IsJHamiltonian J A ↔ A₁₁ᴴ = -A₁₁ ∧ A₂₂ᴴ = -A₂₂ ∧ A₂₁ = A₁₂ᴴ := by
  have hprod : Uᴴ * (A * J) * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * (Uᴴ * J * U) := by
    rw [(conjTranspose_mul_mul_eq_iff hU₁ hU₂).mp hA]
    calc Uᴴ * ((U * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * Uᴴ) * J) * U
        = (Uᴴ * U) * fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * (Uᴴ * J * U) := by simp only [Matrix.mul_assoc]
      _ = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ * (Uᴴ * J * U) := by rw [hU₁, Matrix.one_mul]
  have hprod_h : Uᴴ * (A * J)ᴴ * U = (Uᴴ * (A * J) * U)ᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [isJHamiltonian_iff, conjTranspose_mul_mul_inj hU₂, hprod_h, hprod, hJ, fromBlocks_multiply,
    fromBlocks_conjTranspose]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.mul_one,
    conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg, fromBlocks_inj]
  have hI := smul_right_injective (Matrix k k ℂ) Complex.I_ne_zero
  have hnI := smul_right_injective (Matrix k k ℂ) (neg_ne_zero.mpr Complex.I_ne_zero)
  have h12 : A₂₁ᴴ = A₁₂ ↔ A₂₁ = A₁₂ᴴ :=
    ⟨fun h ↦ by rw [← h, conjTranspose_conjTranspose], fun h ↦ by rw [h]; simp⟩
  rw [neg_smul, neg_eq_iff_eq_neg, ← smul_neg, hI.eq_iff, hnI.eq_iff, h12, hI.eq_iff, eq_comm,
    neg_smul, ← smul_neg, hI.eq_iff]
  tauto

/-- **Block characterization of normal `J`-Hamiltonian matrices**: under `Uᴴ * U = 1`,
`U * Uᴴ = 1`, `Uᴴ * J * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`, and
`Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`, `A` is both normal and `J`-Hamiltonian iff
`A₁₁ᴴ = -A₁₁`, `A₂₂ᴴ = -A₂₂`, `A₂₁ = A₁₂ᴴ`, and `A₁₁ * A₁₂ = A₁₂ * A₂₂`. -/
theorem isStarNormal_and_isJHamiltonian_iff_fromBlocks {J A : Matrix n n ℂ}
    {U : Matrix n (k ⊕ k) ℂ} {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    IsStarNormal A ∧ IsJHamiltonian J A ↔
      A₁₁ᴴ = -A₁₁ ∧ A₂₂ᴴ = -A₂₂ ∧ A₂₁ = A₁₂ᴴ ∧ A₁₁ * A₁₂ = A₁₂ * A₂₂ := by
  rw [isJHamiltonian_iff_fromBlocks hU₁ hU₂ hJ hA, isStarNormal_iff_conj_unitary_blocks hU₂ hA]
  refine ⟨fun ⟨hnorm, h11, h22, h21⟩ ↦ ⟨h11, h22, h21, ?_⟩, fun ⟨h11, h22, h21, hcomm⟩ ↦ ?_⟩
  · subst h21
    rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, h11, h22, fromBlocks_multiply,
      fromBlocks_multiply, fromBlocks_inj] at hnorm
    have h12 := hnorm.2.1; simp only [neg_mul, mul_neg] at h12
    have htwo : (2 : ℂ) • (A₁₁ * A₁₂ - A₁₂ * A₂₂) = 0 := Matrix.ext fun i j ↦ by
      have hij := congrFun (congrFun h12 i) j; simp only [Matrix.add_apply, Matrix.neg_apply] at hij
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul]
      linear_combination -hij
    exact sub_eq_zero.mp (smul_eq_zero.mp htwo |>.resolve_left two_ne_zero)
  · refine ⟨?_, h11, h22, h21⟩; subst h21; exact normal_fromBlocks_jHam h11 h22 hcomm

/-- **Block characterization of skew-`J`-Hamiltonian matrices**: in a unitary basis where
`Uᴴ * J * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`, `A` with `Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`
is skew-`J`-Hamiltonian if and only if `A₁₁.IsHermitian`, `A₂₂.IsHermitian`, and `A₂₁ = -A₁₂ᴴ`. -/
theorem isSkewJHamiltonian_iff_fromBlocks {J A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    IsSkewJHamiltonian J A ↔ A₁₁.IsHermitian ∧ A₂₂.IsHermitian ∧ A₂₁ = -A₁₂ᴴ := by
  have hIA : Uᴴ * (Complex.I • A) * U =
      fromBlocks (Complex.I • A₁₁) (Complex.I • A₁₂) (Complex.I • A₂₁) (Complex.I • A₂₂) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hA, fromBlocks_smul]
  rw [← isJHamiltonian_I_smul_iff, isJHamiltonian_iff_fromBlocks hU₁ hU₂ hJ hIA]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_inj,
    (smul_right_injective _ Complex.I_ne_zero).eq_iff, IsHermitian]
  rw [← smul_neg, (smul_right_injective _ Complex.I_ne_zero).eq_iff]

/-- **Block characterization of normal skew-`J`-Hamiltonian matrices**: under the hypotheses of
`PaperLib.Matrix.isSkewJHamiltonian_iff_fromBlocks`, `A` is both normal and skew-`J`-Hamiltonian iff
`A₁₁.IsHermitian`, `A₂₂.IsHermitian`, `A₂₁ = -A₁₂ᴴ`, and `A₁₁ * A₁₂ = A₁₂ * A₂₂`. -/
theorem isStarNormal_and_isSkewJHamiltonian_iff_fromBlocks {J A : Matrix n n ℂ}
    {U : Matrix n (k ⊕ k) ℂ} {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    IsStarNormal A ∧ IsSkewJHamiltonian J A ↔
      A₁₁.IsHermitian ∧ A₂₂.IsHermitian ∧ A₂₁ = -A₁₂ᴴ ∧ A₁₁ * A₁₂ = A₁₂ * A₂₂ := by
  have hIA : Uᴴ * (Complex.I • A) * U =
      fromBlocks (Complex.I • A₁₁) (Complex.I • A₁₂) (Complex.I • A₂₁) (Complex.I • A₂₂) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hA, fromBlocks_smul]
  rw [← isStarNormal_I_smul_iff, ← isJHamiltonian_I_smul_iff,
    isStarNormal_and_isJHamiltonian_iff_fromBlocks hU₁ hU₂ hJ hIA]
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, neg_inj,
    (smul_right_injective _ Complex.I_ne_zero).eq_iff, IsHermitian, smul_mul_smul_comm,
    Complex.I_mul_I, one_smul]
  rw [← smul_neg, (smul_right_injective _ Complex.I_ne_zero).eq_iff]
end BlockStructure

section NormalSpectralSplitting

private lemma sumElim_mul_diagonal {k m : Type*} [Fintype m] [DecidableEq m]
    (X₁ X₂ : Matrix k m ℂ) (f : m → ℂ) :
    (Matrix.of fun s j ↦ Sum.elim X₁ X₂ s j) * diagonal f =
      Matrix.of fun s j ↦ Sum.elim (X₁ * diagonal f) (X₂ * diagonal f) s j :=
  Matrix.ext fun s _ ↦ by cases s <;> rfl

private lemma fromBlocks_mul_sumElim {k m : Type*} [Fintype k]
    (P Q R S : Matrix k k ℂ) (X₁ X₂ : Matrix k m ℂ) :
    fromBlocks P Q R S * (Matrix.of fun s j ↦ Sum.elim X₁ X₂ s j) =
      Matrix.of fun s j ↦ Sum.elim (P * X₁ + Q * X₂) (R * X₁ + S * X₂) s j :=
  Matrix.ext fun s _ ↦ by cases s <;> exact Fintype.sum_sum_type _

private lemma half_sub_pair {k m : Type*} (P Q : Matrix k m ℂ) :
    (2 : ℂ)⁻¹ • (P + Q - (-P + Q)) = P := Matrix.ext fun _ _ ↦ by simp; ring

private lemma half_add_pair {k m : Type*} (P Q : Matrix k m ℂ) :
    (2 : ℂ)⁻¹ • (P + Q + (-P + Q)) = Q := Matrix.ext fun _ _ ↦ by simp; ring

variable {n k m : Type*} [Fintype n] [Fintype k] [Fintype m]

/-- **Finite-dimensional Fuglede–Putnam intertwining lemma**: if `A : Matrix n n ℂ` and
`D : Matrix m m ℂ` are normal matrices and `A * X = X * D`, then `Aᴴ * X = X * Dᴴ`. -/
theorem conjTranspose_mul_eq_mul_conjTranspose_of_isStarNormal
    {A : Matrix n n ℂ} {D : Matrix m m ℂ} {X : Matrix n m ℂ}
    (hA : IsStarNormal A) (hD : IsStarNormal D) (hAX : A * X = X * D) :
    Aᴴ * X = X * Dᴴ := by
  have hA_comm : A * Aᴴ = Aᴴ * A := by simpa [star_eq_conjTranspose] using hA.star_comm_self.eq.symm
  have hD_comm : Dᴴ * D = D * Dᴴ := by simpa [star_eq_conjTranspose] using hD.star_comm_self.eq
  have hAX_conj : Xᴴ * Aᴴ = Dᴴ * Xᴴ := by simpa [conjTranspose_mul] using congrArg conjTranspose hAX
  let W : Matrix n m ℂ := Aᴴ * X - X * Dᴴ
  have hWW : Wᴴ * W = Dᴴ * (Xᴴ * X) * D - (Xᴴ * X) * (D * Dᴴ) -
      (D * Dᴴ) * (Xᴴ * X) + D * (Xᴴ * X) * Dᴴ := by
    have h1 : (Xᴴ * A) * (Aᴴ * X) = Dᴴ * (Xᴴ * X) * D := by
      calc (Xᴴ * A) * (Aᴴ * X) = Xᴴ * (A * Aᴴ) * X := by simp only [Matrix.mul_assoc]
        _ = (Xᴴ * Aᴴ) * (A * X) := by rw [hA_comm]; simp only [Matrix.mul_assoc]
        _ = Dᴴ * (Xᴴ * X) * D := by rw [hAX_conj, hAX]; simp only [Matrix.mul_assoc]
    have h2 : (Xᴴ * A) * (X * Dᴴ) = (Xᴴ * X) * (D * Dᴴ) := by
      rw [Matrix.mul_assoc Xᴴ A, ← Matrix.mul_assoc A X, hAX]; simp only [Matrix.mul_assoc]
    have h3 : (D * Xᴴ) * (Aᴴ * X) = (D * Dᴴ) * (Xᴴ * X) := by
      rw [Matrix.mul_assoc D Xᴴ, ← Matrix.mul_assoc Xᴴ Aᴴ, hAX_conj]; simp only [Matrix.mul_assoc]
    calc Wᴴ * W = (Xᴴ * A - D * Xᴴ) * (Aᴴ * X - X * Dᴴ) := by
          simp [W, conjTranspose_sub, conjTranspose_mul]
      _ = (Xᴴ * A) * (Aᴴ * X) - (Xᴴ * A) * (X * Dᴴ) - (D * Xᴴ) * (Aᴴ * X) + (D * Xᴴ) * (X * Dᴴ) :=
          by simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      _ = _ := by rw [h1, h2, h3]; simp only [Matrix.mul_assoc]
  have htr : (Wᴴ * W).trace = 0 := by
    rw [hWW, trace_add, trace_sub, trace_sub, trace_mul_cycle Dᴴ (Xᴴ * X) D,
      trace_mul_comm (Xᴴ * X) (D * Dᴴ), trace_mul_cycle D (Xᴴ * X) Dᴴ, hD_comm]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rwa [frobenius_inner_eq_trace_conjTranspose_mul]))

/-- **Adjoint eigenmatrix equation for normal complex matrices**: if `A : Matrix n n ℂ` is normal
and `A * X = X * diagonal d`, then `Aᴴ * X = X * (diagonal d)ᴴ`. -/
theorem conjTranspose_mul_eq_mul_conjTranspose_diagonal_of_isStarNormal [DecidableEq m]
    {A : Matrix n n ℂ} {X : Matrix n m ℂ} {d : m → ℂ}
    (hA : IsStarNormal A) (hAX : A * X = X * diagonal d) : Aᴴ * X = X * (diagonal d)ᴴ := by
  refine conjTranspose_mul_eq_mul_conjTranspose_of_isStarNormal hA ⟨?_⟩ hAX
  rw [commute_iff_eq, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 1; funext j; exact mul_comm _ _

/-- **Decoupled spectral splitting for normal `J`-Hamiltonian matrices**: for
`A = U * fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ * Uᴴ` with `A₁₁ᴴ = -A₁₁`, `A₂₂ᴴ = -A₂₂`, and
`A₁₁ * A₁₂ = A₁₂ * A₂₂`, and `Uᴴ * X = Sum.elim X₁ X₂`, the eigenmatrix equation
`A * X = X * diagonal d` decouples into imaginary-part and real-part block equations. -/
theorem mul_eq_mul_diagonal_iff_of_normal_jHamiltonian
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {U : Matrix n (k ⊕ k) ℂ} {A : Matrix n n ℂ} {A₁₁ A₁₂ A₂₂ : Matrix k k ℂ}
    {X : Matrix n m ℂ} {X₁ X₂ : Matrix k m ℂ} {d : m → ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hA : A = U * fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂ * Uᴴ)
    (h11 : A₁₁ᴴ = -A₁₁) (h22 : A₂₂ᴴ = -A₂₂) (hcomm : A₁₁ * A₁₂ = A₁₂ * A₂₂)
    (hX : Uᴴ * X = fun s j ↦ Sum.elim X₁ X₂ s j) :
    A * X = X * diagonal d ↔
      A₁₁ * X₁ = X₁ * diagonal (fun j ↦ Complex.I * (d j).im) ∧
      A₂₂ * X₂ = X₂ * diagonal (fun j ↦ Complex.I * (d j).im) ∧
      A₁₂ * X₂ = X₁ * diagonal (fun j ↦ ((d j).re : ℂ)) ∧
      A₁₂ᴴ * X₁ = X₂ * diagonal (fun j ↦ ((d j).re : ℂ)) := by
  let B : Matrix (k ⊕ k) (k ⊕ k) ℂ := fromBlocks A₁₁ A₁₂ A₁₂ᴴ A₂₂
  let Y : Matrix (k ⊕ k) m ℂ := Matrix.of fun s j ↦ Sum.elim X₁ X₂ s j
  have hUAU : Uᴴ * A * U = B := (conjTranspose_mul_mul_eq_iff hU₁ hU₂).mpr hA
  have hXY : X = U * Y := by rw [← Matrix.one_mul X, ← hU₂, Matrix.mul_assoc, hX]; rfl
  have hA_norm : IsStarNormal A :=
    (isStarNormal_iff_conj_unitary_blocks hU₂ hUAU).mpr (normal_fromBlocks_jHam h11 h22 hcomm)
  refine ⟨fun hAX ↦ ?_, fun ⟨e1, e2, e3, e4⟩ ↦ ?_⟩
  · have hAdX := conjTranspose_mul_eq_mul_conjTranspose_diagonal_of_isStarNormal hA_norm hAX
    have hBY : B * Y = Y * diagonal d := by
      calc B * Y = Uᴴ * (A * X) := by rw [← hUAU, Matrix.mul_assoc, ← hXY, Matrix.mul_assoc]
        _ = Y * diagonal d := by rw [hAX, ← Matrix.mul_assoc, hX]; rfl
    have hBhY : Bᴴ * Y = Y * diagonal (star d) := by
      have hUBh : Uᴴ * Aᴴ * U = Bᴴ := by
        simpa only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] using
          congrArg conjTranspose hUAU
      calc Bᴴ * Y = Uᴴ * (Aᴴ * X) := by rw [← hUBh, Matrix.mul_assoc, ← hXY, Matrix.mul_assoc]
        _ = Y * diagonal (star d) := by
            rw [hAdX, ← Matrix.mul_assoc, hX, diagonal_conjTranspose]; rfl
    have hBY' := (fromBlocks_mul_sumElim A₁₁ A₁₂ A₁₂ᴴ A₂₂ X₁ X₂).symm.trans
      (hBY.trans (sumElim_mul_diagonal X₁ X₂ d))
    have hBh_eq : Bᴴ = fromBlocks (-A₁₁) A₁₂ A₁₂ᴴ (-A₂₂) := by
      dsimp only [B]; rw [fromBlocks_conjTranspose, conjTranspose_conjTranspose, h11, h22]
    have hBhY' := (fromBlocks_mul_sumElim (-A₁₁) A₁₂ A₁₂ᴴ (-A₂₂) X₁ X₂).symm.trans
      ((hBh_eq ▸ hBhY).trans (sumElim_mul_diagonal X₁ X₂ (star d)))
    have eq1 : A₁₁ * X₁ + A₁₂ * X₂ = X₁ * diagonal d :=
      Matrix.ext fun a j ↦ congrFun (congrFun hBY' (Sum.inl a)) j
    have eq2 : A₁₂ᴴ * X₁ + A₂₂ * X₂ = X₂ * diagonal d :=
      Matrix.ext fun b j ↦ congrFun (congrFun hBY' (Sum.inr b)) j
    have eq3 : -A₁₁ * X₁ + A₁₂ * X₂ = X₁ * diagonal (star d) :=
      Matrix.ext fun a j ↦ congrFun (congrFun hBhY' (Sum.inl a)) j
    have eq4 : A₁₂ᴴ * X₁ + -A₂₂ * X₂ = X₂ * diagonal (star d) :=
      Matrix.ext fun b j ↦ congrFun (congrFun hBhY' (Sum.inr b)) j
    have hsub_diag : (2 : ℂ)⁻¹ • (diagonal d - diagonal (star d)) =
        diagonal (fun j ↦ Complex.I * (d j).im) := Matrix.ext fun j₁ j₂ ↦ by
      by_cases h : j₁ = j₂
      · subst h; simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_eq]
        apply Complex.ext <;> simp; ring
      · simp [h]
    have hadd_diag : (2 : ℂ)⁻¹ • (diagonal d + diagonal (star d)) =
        diagonal (fun j ↦ ((d j).re : ℂ)) := Matrix.ext fun j₁ j₂ ↦ by
      by_cases h : j₁ = j₂
      · subst h; simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq]
        apply Complex.ext <;> simp; ring
      · simp [h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd := congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· - ·) eq1 eq3)
      rwa [Matrix.neg_mul, half_sub_pair, ← Matrix.mul_sub, ← Matrix.mul_smul, hsub_diag] at hd
    · have hd := congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· - ·) eq2 eq4)
      rwa [add_comm (A₁₂ᴴ * X₁), add_comm (A₁₂ᴴ * X₁), Matrix.neg_mul, half_sub_pair,
        ← Matrix.mul_sub, ← Matrix.mul_smul, hsub_diag] at hd
    · have hs := congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· + ·) eq1 eq3)
      rwa [Matrix.neg_mul, half_add_pair, ← Matrix.mul_add, ← Matrix.mul_smul, hadd_diag] at hs
    · have hs := congrArg ((2 : ℂ)⁻¹ • ·) (congrArg₂ (· + ·) eq2 eq4)
      rwa [add_comm (A₁₂ᴴ * X₁), add_comm (A₁₂ᴴ * X₁), Matrix.neg_mul, half_add_pair,
        ← Matrix.mul_add, ← Matrix.mul_smul, hadd_diag] at hs
  · have hre_im : diagonal (fun j ↦ Complex.I * (d j).im) + diagonal (fun j ↦ ((d j).re : ℂ)) =
        diagonal d := Matrix.ext fun i j ↦ by
      by_cases h : i = j
      · subst h; simp [add_comm, mul_comm Complex.I]
      · simp [h]
    have hBY : B * Y = Y * diagonal d := by
      refine (fromBlocks_mul_sumElim A₁₁ A₁₂ A₁₂ᴴ A₂₂ X₁ X₂).trans ?_
      rw [e1, e2, e3, e4, ← Matrix.mul_add, ← Matrix.mul_add, hre_im, add_comm (diagonal _), hre_im]
      exact (sumElim_mul_diagonal X₁ X₂ d).symm
    have hA' : A = U * B * Uᴴ := hA
    calc A * X = U * B * (Uᴴ * U) * Y := by rw [hA', hXY]; simp only [Matrix.mul_assoc]
      _ = X * diagonal d := by
          rw [hU₁, Matrix.mul_one, Matrix.mul_assoc, hBY, ← Matrix.mul_assoc, hXY]

/-- **Decoupled spectral splitting for normal skew-`J`-Hamiltonian matrices**: for
`A = U * fromBlocks A₁₁ A₁₂ (-A₁₂ᴴ) A₂₂ * Uᴴ` with `A₁₁.IsHermitian`, `A₂₂.IsHermitian`, and
`A₁₁ * A₁₂ = A₁₂ * A₂₂`, and `Uᴴ * X = Sum.elim X₁ X₂`, the eigenmatrix equation
`A * X = X * diagonal d` decouples into real-part and imaginary-part block equations. -/
theorem mul_eq_mul_diagonal_iff_of_normal_skewJHamiltonian
    [DecidableEq n] [DecidableEq k] [DecidableEq m]
    {U : Matrix n (k ⊕ k) ℂ} {A : Matrix n n ℂ} {A₁₁ A₁₂ A₂₂ : Matrix k k ℂ}
    {X : Matrix n m ℂ} {X₁ X₂ : Matrix k m ℂ} {d : m → ℂ}
    (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    (hA : A = U * fromBlocks A₁₁ A₁₂ (-A₁₂ᴴ) A₂₂ * Uᴴ)
    (h11 : A₁₁.IsHermitian) (h22 : A₂₂.IsHermitian) (hcomm : A₁₁ * A₁₂ = A₁₂ * A₂₂)
    (hX : Uᴴ * X = fun s j ↦ Sum.elim X₁ X₂ s j) :
    A * X = X * diagonal d ↔
      A₁₁ * X₁ = X₁ * diagonal (fun j ↦ ((d j).re : ℂ)) ∧
      A₂₂ * X₂ = X₂ * diagonal (fun j ↦ ((d j).re : ℂ)) ∧
      A₁₂ * X₂ = X₁ * diagonal (fun j ↦ Complex.I * (d j).im) ∧
      A₁₂ᴴ * X₁ = -(X₂ * diagonal (fun j ↦ Complex.I * (d j).im)) := by
  have hIA : Complex.I • A = U * fromBlocks (Complex.I • A₁₁) (Complex.I • A₁₂)
      (Complex.I • A₁₂)ᴴ (Complex.I • A₂₂) * Uᴴ := by
    have h21 : (Complex.I • A₁₂)ᴴ = Complex.I • (-A₁₂ᴴ) := by
      rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, neg_smul, smul_neg]
    rw [hA, ← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul, h21]
  have hI11 : (Complex.I • A₁₁)ᴴ = -(Complex.I • A₁₁) := by
    rw [conjTranspose_smul, h11.eq, Complex.star_def, Complex.conj_I, neg_smul]
  have hI22 : (Complex.I • A₂₂)ᴴ = -(Complex.I • A₂₂) := by
    rw [conjTranspose_smul, h22.eq, Complex.star_def, Complex.conj_I, neg_smul]
  have hIcomm : (Complex.I • A₁₁) * (Complex.I • A₁₂) = (Complex.I • A₁₂) * (Complex.I • A₂₂) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm]
  have hId : Complex.I • diagonal d = diagonal (fun j ↦ Complex.I * d j) :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  rw [← I_smul_mul_eq_mul_I_smul_iff, hId,
    mul_eq_mul_diagonal_iff_of_normal_jHamiltonian hU₁ hU₂ hIA hI11 hI22 hIcomm hX]
  have him : (fun j ↦ Complex.I * (Complex.I * d j).im) = fun j ↦ Complex.I * ((d j).re : ℂ) :=
    funext fun _ ↦ by simp
  have hre : (fun j ↦ ((Complex.I * d j).re : ℂ)) = fun j ↦ -((d j).im : ℂ) :=
    funext fun _ ↦ by simp
  have hd_re : diagonal (fun j ↦ Complex.I * ((d j).re : ℂ)) =
      Complex.I • diagonal (fun j ↦ ((d j).re : ℂ)) :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]
  have hd_im : diagonal (fun j ↦ -((d j).im : ℂ)) =
      Complex.I • diagonal (fun j ↦ Complex.I * (d j).im) :=
    Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h, ← mul_assoc]
  have hI_inj := smul_right_injective (Matrix k m ℂ) Complex.I_ne_zero
  rw [him, hre, hd_re, hd_im, I_smul_mul_eq_mul_I_smul_iff (A := A₁₁),
    I_smul_mul_eq_mul_I_smul_iff (A := A₂₂), conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hI_inj.eq_iff, neg_smul,
    neg_eq_iff_eq_neg, ← smul_neg, hI_inj.eq_iff]
end NormalSpectralSplitting

/-! ### Part 4: Orthogonal Frobenius Decomposition and Spectral Symmetries -/

section Projections
variable {n : Type*} [Fintype n]

/-- The **`J`-Hamiltonian part** `(2 : ℂ)⁻¹ • (A + J * Aᴴ * J)` of a complex matrix `A`. -/
@[expose] noncomputable def jHamiltonianPart (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • (A + J * Aᴴ * J)

/-- Definitional expansion of `PaperLib.Matrix.jHamiltonianPart`. -/
theorem jHamiltonianPart_def (J A : Matrix n n ℂ) :
    jHamiltonianPart J A = (2 : ℂ)⁻¹ • (A + J * Aᴴ * J) := rfl

/-- The **skew-`J`-Hamiltonian part** `(2 : ℂ)⁻¹ • (A - J * Aᴴ * J)` of a complex matrix `A`. -/
@[expose] noncomputable def skewJHamiltonianPart (J A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • (A - J * Aᴴ * J)

/-- Definitional expansion of `PaperLib.Matrix.skewJHamiltonianPart`. -/
theorem skewJHamiltonianPart_def (J A : Matrix n n ℂ) :
    skewJHamiltonianPart J A = (2 : ℂ)⁻¹ • (A - J * Aᴴ * J) := rfl

/-- Every matrix decomposes as the sum of its `J`-Hamiltonian and skew-`J`-Hamiltonian parts. -/
@[simp] theorem jHamiltonianPart_add_skewJHamiltonianPart (J A : Matrix n n ℂ) :
    jHamiltonianPart J A + skewJHamiltonianPart J A = A := by
  rw [jHamiltonianPart_def, skewJHamiltonianPart_def, ← smul_add]
  exact Matrix.ext fun _ _ ↦ by
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
end Projections

section FrobeniusAndSpectrum
variable {n k : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma conjTranspose_mul_J_mul {J : Matrix n n ℂ} (hJ_skew : Jᴴ = -J) (A : Matrix n n ℂ) :
    (J * Aᴴ * J)ᴴ = J * A * J := by simp [conjTranspose_mul, hJ_skew, Matrix.mul_assoc]

private lemma mul_J_mul_J_mul {J : Matrix n n ℂ} (hJ_sq : J * J = -1) (X : Matrix n n ℂ) :
    J * (J * X * J) * J = X := by
  calc J * (J * X * J) * J = (J * J) * X * (J * J) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hJ_sq]; simp

/-- When `J * J = -1` and `Jᴴ = -J`, `IsJHamiltonian J B ↔ J * Bᴴ * J = B`. -/
theorem isJHamiltonian_iff_mul_conjTranspose_mul {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) : IsJHamiltonian J B ↔ J * Bᴴ * J = B := by
  rw [isJHamiltonian_iff, conjTranspose_mul, hJ_skew, neg_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (· * J) h
    rwa [neg_mul, Matrix.mul_assoc B J J, hJ_sq, mul_neg, Matrix.mul_one, neg_inj] at h1
  · calc -(J * Bᴴ) = -(J * Bᴴ) * -(J * J) := by rw [hJ_sq, neg_neg, Matrix.mul_one]
      _ = (J * Bᴴ * J) * J := by simp only [mul_neg, neg_mul, neg_neg, Matrix.mul_assoc]
      _ = B * J := by rw [h]

/-- When `J * J = -1` and `Jᴴ = -J`, `IsSkewJHamiltonian J B ↔ J * Bᴴ * J = -B`. -/
theorem isSkewJHamiltonian_iff_mul_conjTranspose_mul {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) : IsSkewJHamiltonian J B ↔ J * Bᴴ * J = -B := by
  rw [isSkewJHamiltonian_iff, conjTranspose_mul, hJ_skew, neg_mul, neg_inj]
  refine ⟨fun h ↦ by rw [h, Matrix.mul_assoc, hJ_sq, mul_neg, Matrix.mul_one], fun h ↦ ?_⟩
  calc J * Bᴴ = (J * Bᴴ * J) * (-J) := by
        rw [mul_neg, Matrix.mul_assoc _ J J, hJ_sq, mul_neg, Matrix.mul_one, neg_neg]
    _ = B * J := by rw [h, neg_mul, mul_neg, neg_neg]

/-- When `J * J = -1` and `Jᴴ = -J`, `jHamiltonianPart J A` is `J`-Hamiltonian. -/
theorem isJHamiltonian_jHamiltonianPart {J : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (A : Matrix n n ℂ) :
    IsJHamiltonian J (jHamiltonianPart J A) := by
  rw [isJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew, jHamiltonianPart_def,
    conjTranspose_smul, Complex.star_def, map_inv₀, map_ofNat, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_add, conjTranspose_mul_J_mul hJ_skew, Matrix.mul_add, Matrix.add_mul,
    mul_J_mul_J_mul hJ_sq, add_comm]

/-- When `J * J = -1` and `Jᴴ = -J`, `skewJHamiltonianPart J A` is skew-`J`-Hamiltonian. -/
theorem isSkewJHamiltonian_skewJHamiltonianPart {J : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (A : Matrix n n ℂ) :
    IsSkewJHamiltonian J (skewJHamiltonianPart J A) := by
  rw [isSkewJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew, skewJHamiltonianPart_def,
    conjTranspose_smul, Complex.star_def, map_inv₀, map_ofNat, Matrix.mul_smul, Matrix.smul_mul,
    conjTranspose_sub, conjTranspose_mul_J_mul hJ_skew, Matrix.mul_sub, Matrix.sub_mul,
    mul_J_mul_J_mul hJ_sq, ← smul_neg, neg_sub]

/-- `jHamiltonianPart J` fixes every `J`-Hamiltonian matrix when `J * J = -1` and `Jᴴ = -J`. -/
theorem IsJHamiltonian.jHamiltonianPart_eq {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsJHamiltonian J B) :
    jHamiltonianPart J B = B := by
  rw [jHamiltonianPart_def, (isJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hB,
    ← two_smul ℂ B, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `skewJHamiltonianPart J` annihilates every `J`-Hamiltonian matrix (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsJHamiltonian.skewJHamiltonianPart_eq_zero {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsJHamiltonian J B) :
    skewJHamiltonianPart J B = 0 := by
  rw [skewJHamiltonianPart_def, (isJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hB,
    sub_self, smul_zero]

/-- `skewJHamiltonianPart J` fixes every skew-`J`-Hamiltonian matrix (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsSkewJHamiltonian.skewJHamiltonianPart_eq {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsSkewJHamiltonian J B) :
    skewJHamiltonianPart J B = B := by
  rw [skewJHamiltonianPart_def, (isSkewJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hB,
    sub_neg_eq_add, ← two_smul ℂ B, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- `jHamiltonianPart J` annihilates every skew-`J`-Hamiltonian matrix (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsSkewJHamiltonian.jHamiltonianPart_eq_zero {J B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsSkewJHamiltonian J B) :
    jHamiltonianPart J B = 0 := by
  rw [jHamiltonianPart_def, (isSkewJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hB,
    add_neg_cancel, smul_zero]

private lemma fromBlocks_sub_eq {a₁ a₂ b₁ b₂ : Type*}
    (M₁₁ N₁₁ : Matrix a₁ b₁ ℂ) (M₁₂ N₁₂ : Matrix a₁ b₂ ℂ)
    (M₂₁ N₂₁ : Matrix a₂ b₁ ℂ) (M₂₂ N₂₂ : Matrix a₂ b₂ ℂ) :
    fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ - fromBlocks N₁₁ N₁₂ N₂₁ N₂₂ =
      fromBlocks (M₁₁ - N₁₁) (M₁₂ - N₁₂) (M₂₁ - N₂₁) (M₂₂ - N₂₂) := by
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]; simp only [sub_eq_add_neg]

private lemma conjTranspose_mul_J_conjTranspose_J_mul_eq_fromBlocks
    [Fintype k] [DecidableEq k] {J A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ} (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    Uᴴ * (J * Aᴴ * J) * U = fromBlocks (-A₁₁ᴴ) A₂₁ᴴ A₁₂ᴴ (-A₂₂ᴴ) := by
  have hUAhU : Uᴴ * Aᴴ * U = (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc] using
      congrArg conjTranspose hA
  have htriple : Uᴴ * (J * Aᴴ * J) * U = (Uᴴ * J * U) * (Uᴴ * Aᴴ * U) * (Uᴴ * J * U) := by
    calc Uᴴ * (J * Aᴴ * J) * U = Uᴴ * J * (U * Uᴴ) * Aᴴ * (U * Uᴴ) * J * U := by
          rw [hU₂, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * J * U) * (Uᴴ * Aᴴ * U) * (Uᴴ * J * U) := by simp only [Matrix.mul_assoc]
  rw [htriple, hJ, hUAhU, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  simp [smul_smul]

/-- Block formula for `jHamiltonianPart J A` in a unitary basis where
`Uᴴ * J * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`. -/
theorem conjTranspose_mul_jHamiltonianPart_mul_eq_fromBlocks
    [Fintype k] [DecidableEq k] {J A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ} (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    Uᴴ * jHamiltonianPart J A * U =
      fromBlocks ((2 : ℂ)⁻¹ • (A₁₁ - A₁₁ᴴ)) ((2 : ℂ)⁻¹ • (A₁₂ + A₂₁ᴴ))
        ((2 : ℂ)⁻¹ • (A₂₁ + A₁₂ᴴ)) ((2 : ℂ)⁻¹ • (A₂₂ - A₂₂ᴴ)) := by
  rw [jHamiltonianPart_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hA,
    conjTranspose_mul_J_conjTranspose_J_mul_eq_fromBlocks hU₂ hJ hA, fromBlocks_add,
    fromBlocks_smul, sub_eq_add_neg, sub_eq_add_neg]

/-- Block formula for `skewJHamiltonianPart J A` in a unitary basis where
`Uᴴ * J * U = fromBlocks (i • 1) 0 0 ((-i) • 1)`. -/
theorem conjTranspose_mul_skewJHamiltonianPart_mul_eq_fromBlocks
    [Fintype k] [DecidableEq k] {J A : Matrix n n ℂ} {U : Matrix n (k ⊕ k) ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ : Matrix k k ℂ} (hU₂ : U * Uᴴ = 1)
    (hJ : Uᴴ * J * U =
      fromBlocks (Complex.I • (1 : Matrix k k ℂ)) 0 0 ((-Complex.I) • (1 : Matrix k k ℂ)))
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) :
    Uᴴ * skewJHamiltonianPart J A * U =
      fromBlocks ((2 : ℂ)⁻¹ • (A₁₁ + A₁₁ᴴ)) ((2 : ℂ)⁻¹ • (A₁₂ - A₂₁ᴴ))
        ((2 : ℂ)⁻¹ • (A₂₁ - A₁₂ᴴ)) ((2 : ℂ)⁻¹ • (A₂₂ + A₂₂ᴴ)) := by
  rw [skewJHamiltonianPart_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    hA, conjTranspose_mul_J_conjTranspose_J_mul_eq_fromBlocks hU₂ hJ hA, fromBlocks_sub_eq,
    fromBlocks_smul, sub_neg_eq_add, sub_neg_eq_add]

/-- **Real Frobenius orthogonality**: when `J * J = -1` and `Jᴴ = -J`, any `J`-Hamiltonian matrix
`M` and skew-`J`-Hamiltonian matrix `N` satisfy `(⟪M, N⟫_ℂ).re = 0`. -/
theorem re_frobenius_inner_eq_zero_of_isJHamiltonian_of_isSkewJHamiltonian
    {J M N : Matrix n n ℂ} (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J)
    (hM : IsJHamiltonian J M) (hN : IsSkewJHamiltonian J N) : (⟪M, N⟫_ℂ).re = 0 := by
  have hM_eq := (isJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hM
  have hN_eq := (isSkewJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hN
  have hNh_eq : Nᴴ = -(J * N * J) := by
    have h := congrArg conjTranspose hN_eq
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_neg, hJ_skew,
      mul_neg, neg_mul, neg_neg, ← Matrix.mul_assoc] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hprod : -(J * N * J) * (J * Mᴴ * J) = J * (N * Mᴴ) * J := by
    calc -(J * N * J) * (J * Mᴴ * J)
        = -((J * N) * (J * J) * (Mᴴ * J)) := by simp only [neg_mul, Matrix.mul_assoc]
      _ = J * (N * Mᴴ) * J := by
          rw [hJ_sq]; simp only [mul_neg, Matrix.mul_one, neg_mul, neg_neg, Matrix.mul_assoc]
  have hconj_tr : star ((Mᴴ * N).trace) = -(Mᴴ * N).trace := by
    calc star ((Mᴴ * N).trace) = (Nᴴ * M).trace := by
          rw [← trace_conjTranspose]; simp [conjTranspose_mul]
      _ = (-(J * N * J) * (J * Mᴴ * J)).trace := by nth_rw 1 [hNh_eq, ← hM_eq]
      _ = -(Mᴴ * N).trace := by
          rw [hprod, trace_mul_cycle, hJ_sq, neg_mul, one_mul, trace_neg, trace_mul_comm]
  rw [frobenius_inner_eq_trace_conjTranspose_mul]
  have hre := congrArg Complex.re hconj_tr
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith

/-- **Pythagorean Frobenius identity for `J`-Hamiltonian approximation** (`J * J = -1`, `Jᴴ = -J`):
`‖A - B‖ ^ 2 = ‖skewJHamiltonianPart J A‖ ^ 2 + ‖jHamiltonianPart J A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_of_isJHamiltonian {J A B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsJHamiltonian J B) :
    ‖A - B‖ ^ 2 = ‖skewJHamiltonianPart J A‖ ^ 2 + ‖jHamiltonianPart J A - B‖ ^ 2 := by
  have hdecomp : A - B = (jHamiltonianPart J A - B) + skewJHamiltonianPart J A := by
    conv_lhs => rw [← jHamiltonianPart_add_skewJHamiltonianPart J A]
    abel
  have horth := re_frobenius_inner_eq_zero_of_isJHamiltonian_of_isSkewJHamiltonian hJ_sq hJ_skew
    ((isJHamiltonian_jHamiltonianPart hJ_sq hJ_skew A).sub hB)
    (isSkewJHamiltonian_skewJHamiltonianPart hJ_sq hJ_skew A)
  rw [hdecomp, norm_add_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex, horth, mul_zero, add_zero]
  rw [add_comm]

/-- **Pythagorean Frobenius identity for skew-`J`-Hamiltonian approximation**
(`J * J = -1`, `Jᴴ = -J`):
`‖A - B‖ ^ 2 = ‖jHamiltonianPart J A‖ ^ 2 + ‖skewJHamiltonianPart J A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_of_isSkewJHamiltonian {J A B : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hB : IsSkewJHamiltonian J B) :
    ‖A - B‖ ^ 2 = ‖jHamiltonianPart J A‖ ^ 2 + ‖skewJHamiltonianPart J A - B‖ ^ 2 := by
  have hdecomp : A - B = jHamiltonianPart J A + (skewJHamiltonianPart J A - B) := by
    conv_lhs => rw [← jHamiltonianPart_add_skewJHamiltonianPart J A]
    abel
  have horth := re_frobenius_inner_eq_zero_of_isJHamiltonian_of_isSkewJHamiltonian hJ_sq hJ_skew
    (isJHamiltonian_jHamiltonianPart hJ_sq hJ_skew A)
    ((isSkewJHamiltonian_skewJHamiltonianPart hJ_sq hJ_skew A).sub hB)
  rw [hdecomp, norm_add_sq (𝕜 := ℂ)]
  simp only [RCLike.re_to_complex, horth, mul_zero, add_zero]

/-- Squared Frobenius norm of a `2 × 2` block matrix over `ℂ` equals the sum of the squared
Frobenius norms of its four blocks. -/
theorem frobenius_norm_sq_fromBlocks_eq {a₁ a₂ b₁ b₂ : Type*}
    [Fintype a₁] [Fintype a₂] [Fintype b₁] [Fintype b₂]
    (M₁₁ : Matrix a₁ b₁ ℂ) (M₁₂ : Matrix a₁ b₂ ℂ)
    (M₂₁ : Matrix a₂ b₁ ℂ) (M₂₂ : Matrix a₂ b₂ ℂ) :
    ‖fromBlocks M₁₁ M₁₂ M₂₁ M₂₂‖ ^ 2 = ‖M₁₁‖ ^ 2 + ‖M₁₂‖ ^ 2 + ‖M₂₁‖ ^ 2 + ‖M₂₂‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_normSq, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Finset.sum_add_distrib]; ring

private lemma coe_frobenius_norm_sq_eq_trace {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    ((‖X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Conjugating `M : Matrix n n ℂ` by `U : Matrix n m ℂ` with `U * Uᴴ = 1` preserves the squared
Frobenius norm: `‖Uᴴ * M * U‖ ^ 2 = ‖M‖ ^ 2`. -/
theorem frobenius_norm_sq_conjTranspose_mul_mul {m : Type*} [Fintype m]
    {U : Matrix n m ℂ} (hU₂ : U * Uᴴ = 1) (M : Matrix n n ℂ) : ‖Uᴴ * M * U‖ ^ 2 = ‖M‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [coe_frobenius_norm_sq_eq_trace, coe_frobenius_norm_sq_eq_trace]
  have hmul : (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * (Mᴴ * M) * U := by
    calc (Uᴴ * M * U)ᴴ * (Uᴴ * M * U) = Uᴴ * Mᴴ * (U * Uᴴ) * M * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (Mᴴ * M) * U := by rw [hU₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, trace_mul_cycle, hU₂, Matrix.one_mul]

/-- **Unitary block Frobenius splitting**: when `U * Uᴴ = 1`,
`Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂`, and `Uᴴ * B * U = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂`,
`‖A - B‖ ^ 2 = ‖A₁₁ - B₁₁‖ ^ 2 + ‖A₁₂ - B₁₂‖ ^ 2 + ‖A₂₁ - B₂₁‖ ^ 2 + ‖A₂₂ - B₂₂‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_eq_of_fromBlocks [Fintype k]
    {U : Matrix n (k ⊕ k) ℂ} {A B : Matrix n n ℂ}
    {A₁₁ A₁₂ A₂₁ A₂₂ B₁₁ B₁₂ B₂₁ B₂₂ : Matrix k k ℂ} (hU₂ : U * Uᴴ = 1)
    (hA : Uᴴ * A * U = fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) (hB : Uᴴ * B * U = fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) :
    ‖A - B‖ ^ 2 = ‖A₁₁ - B₁₁‖ ^ 2 + ‖A₁₂ - B₁₂‖ ^ 2 + ‖A₂₁ - B₂₁‖ ^ 2 + ‖A₂₂ - B₂₂‖ ^ 2 := by
  rw [← frobenius_norm_sq_conjTranspose_mul_mul hU₂ (A - B), Matrix.mul_sub, Matrix.sub_mul,
    hA, hB, fromBlocks_sub_eq, frobenius_norm_sq_fromBlocks_eq]

private lemma det_ne_zero_of_mul_self_eq_neg_one {J : Matrix n n ℂ} (hJ_sq : J * J = -1) :
    J.det ≠ 0 := fun h0 ↦ by
  have h : J.det * J.det = (-1 : ℂ) ^ Fintype.card n := by
    rw [← det_mul, hJ_sq, det_neg, det_one, mul_one]
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) (by rwa [h0, zero_mul, eq_comm] at h)

private lemma neg_mul_conjTranspose_mul_self_of_isJSymplectic {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) : -(J * Aᴴ * J) * A = 1 := by
  calc -(J * Aᴴ * J) * A = -(J * (Aᴴ * J * A)) := by simp only [neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hA.eq, hJ_sq, neg_neg]

/-- When `J * J = -1`, every `J`-symplectic matrix `A` is invertible (`IsUnit A`). -/
theorem IsJSymplectic.isUnit {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) : IsUnit A :=
  have h := neg_mul_conjTranspose_mul_self_of_isJSymplectic hJ_sq hA
  isUnit_iff_exists.mpr ⟨-(J * Aᴴ * J), mul_eq_one_comm.mp h, h⟩

/-- Symplectic inverse formula `A⁻¹ = -(J * Aᴴ * J)` when `J * J = -1` and `IsJSymplectic J A`. -/
theorem IsJSymplectic.inv_eq {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) : A⁻¹ = -(J * Aᴴ * J) :=
  inv_eq_left_inv (neg_mul_conjTranspose_mul_self_of_isJSymplectic hJ_sq hA)

/-- When `J * J = -1`, the conjugate transpose of a `J`-symplectic matrix is `J`-symplectic. -/
theorem IsJSymplectic.conjTranspose {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) : IsJSymplectic J Aᴴ := by
  have h := neg_mul_conjTranspose_mul_self_of_isJSymplectic hJ_sq hA
  rw [isJSymplectic_iff, conjTranspose_conjTranspose]
  calc A * J * Aᴴ = A * J * Aᴴ * -(J * J) := by rw [hJ_sq, neg_neg, Matrix.mul_one]
    _ = (A * -(J * Aᴴ * J)) * J := by simp only [mul_neg, neg_mul, Matrix.mul_assoc]
    _ = J := by rw [mul_eq_one_comm.mp h, Matrix.one_mul]

/-- When `J * J = -1`, `Aᴴ` is `J`-symplectic if and only if `A` is `J`-symplectic. -/
theorem isJSymplectic_conjTranspose_iff {J A : Matrix n n ℂ} (hJ_sq : J * J = -1) :
    IsJSymplectic J Aᴴ ↔ IsJSymplectic J A :=
  ⟨fun h ↦ conjTranspose_conjTranspose A ▸ h.conjTranspose hJ_sq, fun h ↦ h.conjTranspose hJ_sq⟩

/-- When `J * J = -1` and `Jᴴ = -J`, the inverse of a `J`-symplectic matrix is `J`-symplectic. -/
theorem IsJSymplectic.inv {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsJSymplectic J A) : IsJSymplectic J A⁻¹ := by
  have hA' : A * J * Aᴴ = J := by
    simpa [conjTranspose_conjTranspose] using (hA.conjTranspose hJ_sq).eq
  rw [hA.inv_eq hJ_sq, isJSymplectic_neg_iff, isJSymplectic_iff, conjTranspose_mul_J_mul hJ_skew]
  calc (J * A * J) * J * (J * Aᴴ * J)
      = J * (A * (J * J) * J * Aᴴ) * J := by simp only [Matrix.mul_assoc]
    _ = -(J * (A * J * Aᴴ) * J) := by rw [hJ_sq]; simp only [mul_neg, neg_mul, mul_one, mul_assoc]
    _ = J := by rw [hA', hJ_sq, neg_mul, Matrix.one_mul, neg_neg]

/-- Every complex `J`-symplectic matrix with `J * J = -1` satisfies `‖A.det‖ = 1`. -/
theorem IsJSymplectic.norm_det_eq_one {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) : ‖A.det‖ = 1 := by
  have hdet : (star A.det * A.det) * J.det = 1 * J.det := by
    calc (star A.det * A.det) * J.det = Aᴴ.det * J.det * A.det := by rw [det_conjTranspose]; ring
      _ = 1 * J.det := by rw [← det_mul, ← det_mul, hA.eq, one_mul]
  have hnorm := congrArg (‖·‖) (mul_right_cancel₀ (det_ne_zero_of_mul_self_eq_neg_one hJ_sq) hdet)
  simp only [norm_mul, norm_star, norm_one] at hnorm; nlinarith [norm_nonneg A.det]

private lemma mem_spectrum_iff_det_sub_eq_zero {A : Matrix n n ℂ} {μ : ℂ} :
    μ ∈ spectrum ℂ A ↔ (A - μ • 1).det = 0 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hneg : μ • (1 : Matrix n n ℂ) - A = -(A - μ • 1) := by abel
  rw [hneg, IsUnit.neg_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

private lemma exists_eigenvector_iff_spectrum {A : Matrix n n ℂ} {μ : ℂ} :
    (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) ↔ μ ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_det_sub_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

/-- **Spectral `-star` symmetry of `J`-Hamiltonian matrices** (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsJHamiltonian.neg_star_mem_spectrum_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsJHamiltonian J A) {μ : ℂ} :
    -star μ ∈ spectrum ℂ A ↔ μ ∈ spectrum ℂ A := by
  have hid : J * (A - μ • 1)ᴴ * J = A - (-star μ) • 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
      (isJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hA, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hJ_sq, smul_neg, neg_smul]
  rw [mem_spectrum_iff_det_sub_eq_zero, mem_spectrum_iff_det_sub_eq_zero, ← hid, det_mul, det_mul,
    det_conjTranspose, mul_eq_zero, mul_eq_zero, star_eq_zero]
  simp [det_ne_zero_of_mul_self_eq_neg_one hJ_sq]

/-- **Eigenvector `-star` pairing of `J`-Hamiltonian matrices** (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsJHamiltonian.exists_eigenvector_neg_star_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsJHamiltonian J A) {μ : ℂ} :
    (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = (-star μ) • v) ↔ (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) := by
  simpa only [exists_eigenvector_iff_spectrum] using hA.neg_star_mem_spectrum_iff hJ_sq hJ_skew

/-- **Spectral conjugate symmetry of skew-`J`-Hamiltonian matrices** (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsSkewJHamiltonian.star_mem_spectrum_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsSkewJHamiltonian J A) {μ : ℂ} :
    star μ ∈ spectrum ℂ A ↔ μ ∈ spectrum ℂ A := by
  have hid : J * (A - μ • 1)ᴴ * J = -(A - star μ • 1) := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
      (isSkewJHamiltonian_iff_mul_conjTranspose_mul hJ_sq hJ_skew).mp hA, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hJ_sq, smul_neg]; abel
  have hneg_det : (A - star μ • 1).det = 0 ↔ (-(A - star μ • 1)).det = 0 := by
    rw [det_neg, mul_eq_zero]; simp [pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero' ℂ))]
  rw [mem_spectrum_iff_det_sub_eq_zero, mem_spectrum_iff_det_sub_eq_zero, hneg_det, ← hid,
    det_mul, det_mul, det_conjTranspose, mul_eq_zero, mul_eq_zero, star_eq_zero]
  simp [det_ne_zero_of_mul_self_eq_neg_one hJ_sq]

/-- **Eigenvector conjugate pairing of skew-`J`-Hamiltonian matrices** (`J * J = -1`, `Jᴴ = -J`). -/
theorem IsSkewJHamiltonian.exists_eigenvector_star_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hJ_skew : Jᴴ = -J) (hA : IsSkewJHamiltonian J A) {μ : ℂ} :
    (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = star μ • v) ↔ (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) := by
  simpa only [exists_eigenvector_iff_spectrum] using hA.star_mem_spectrum_iff hJ_sq hJ_skew

/-- Every spectral value of a `J`-symplectic matrix (`J * J = -1`) is nonzero. -/
theorem IsJSymplectic.ne_zero_of_mem_spectrum {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) : μ ≠ 0 := by
  rintro rfl; rw [mem_spectrum_iff_det_sub_eq_zero, zero_smul, sub_zero] at hμ
  exact ((isUnit_iff_isUnit_det A).mp (hA.isUnit hJ_sq)).ne_zero hμ

/-- **Spectral `1 / star μ` symmetry of `J`-symplectic matrices** (`J * J = -1`, `μ ≠ 0`). -/
theorem IsJSymplectic.one_div_star_mem_spectrum_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) {μ : ℂ} (hμ : μ ≠ 0) :
    1 / star μ ∈ spectrum ℂ A ↔ μ ∈ spectrum ℂ A := by
  have hstar_ne : star μ ≠ 0 := star_ne_zero.mpr hμ
  have hpow_ne : (-(1 / star μ)) ^ Fintype.card n ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr (one_div_ne_zero hstar_ne))
  have hid : Aᴴ * J * (A - (1 / star μ) • 1) = (-(1 / star μ)) • ((A - μ • 1)ᴴ * J) := by
    rw [Matrix.mul_sub, hA.eq, Matrix.mul_smul, Matrix.mul_one, conjTranspose_sub,
      conjTranspose_smul, conjTranspose_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_sub, neg_smul, neg_smul, smul_smul, one_div_mul_cancel hstar_ne, one_smul]; abel
  have hdJ : J.det ≠ 0 := det_ne_zero_of_mul_self_eq_neg_one hJ_sq
  have hdAh : star A.det ≠ 0 :=
    star_ne_zero.mpr ((isUnit_iff_isUnit_det A).mp (hA.isUnit hJ_sq)).ne_zero
  have hdet := congrArg Matrix.det hid; simp only [det_mul, det_smul, det_conjTranspose] at hdet
  rw [mem_spectrum_iff_det_sub_eq_zero, mem_spectrum_iff_det_sub_eq_zero]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [h0, mul_zero] at hdet
    exact star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hdet.symm).resolve_left hpow_ne)
      ).resolve_right hdJ)
  · rw [h0, star_zero, zero_mul, mul_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hdAh hdJ)

/-- Unconditional forward `1 / star μ` spectral symmetry of `J`-symplectic matrices. -/
theorem IsJSymplectic.one_div_star_mem_spectrum {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) {μ : ℂ} (hμ : μ ∈ spectrum ℂ A) :
    1 / star μ ∈ spectrum ℂ A :=
  (hA.one_div_star_mem_spectrum_iff hJ_sq (hA.ne_zero_of_mem_spectrum hJ_sq hμ)).mpr hμ

/-- **Eigenvector `1 / star μ` pairing of `J`-symplectic matrices** (`J * J = -1`, `μ ≠ 0`). -/
theorem IsJSymplectic.exists_eigenvector_one_div_star_iff {J A : Matrix n n ℂ}
    (hJ_sq : J * J = -1) (hA : IsJSymplectic J A) {μ : ℂ} (hμ : μ ≠ 0) :
    (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = (1 / star μ) • v) ↔
      (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) := by
  simpa only [exists_eigenvector_iff_spectrum] using hA.one_div_star_mem_spectrum_iff hJ_sq hμ
end FrobeniusAndSpectrum

end PaperLib.Matrix
