module

public import PaperLib.LinearAlgebra.Determinant.ProjectiveExact

/-!
# Matrix and Projective Berezinians, Inverse-Block Parity Duality, and Multiplicativity

Passing from a single finitely generated projective $R$-module to a $\mathbb{Z}/2\mathbb{Z}$-graded
pair $P_0 \times P_1$ replaces multiplication of diagonal determinants by their alternating
Schur-complement ratio. Building on `PaperLib.LinearAlgebra.Determinant.ProjectiveExact`, this
module constructs the proof-guarded matrix Berezinian `Matrix.berezinian` and projective
endomorphism Berezinian `LinearMap.projectiveBerezinian` for $2 \times 2$-block operators with
invertible bottom-right block, establishes Aitken block diagonalization, unit characterizations,
Deligne–Morgan inverse-block parity duality $\mathrm{Ber}^{\mathrm{proj}}(M^{-1}) =
\mathrm{Ber}^{\mathrm{proj}}(D, C, B, A)$, coordinate-module bridges, left-upper and right-lower
block-triangular multiplicativity, and full group multiplicativity when off-diagonal blocks have
entries in a square-zero ideal $J^2 = 0$, contrasted with rational $1 \times 1$-block shear
counterexamples when off-diagonal entries commute without nilpotence.

## Main declarations

* `Matrix.berezinian`, `Matrix.berezinian_def`, `Matrix.coe_unit_inv_eq_nonsing_inv`,
  `Matrix.berezinian_eq_det_nonsing_inv`, `Matrix.berezinian_mul_det_eq_det_schur`,
  `Matrix.berezinian_mul_det_sq`: proof-guarded matrix Berezinian and Schur determinant identities.
* `Matrix.berezinian_eq_of_ideal_sq_eq_zero`, `Matrix.berezinian_mul_of_ideal_sq_eq_zero`,
  `Matrix.berezinian_fromBlocks_mul_of_ideal_sq_eq_zero`,
  `Matrix.berezinian_swap_mul_of_ideal_sq_eq_zero`,
  `Matrix.zmod_four_squareZero_berezinian_witness`: square-zero ideal multiplicativity, parity
  inversion, and concrete `ZMod 4` witness with nonzero off-diagonal blocks.
* `Matrix.ratShearUpper`, `Matrix.ratShearLower`, `Matrix.berezinian_ratShear_mul_ne_mul`,
  `Matrix.berezinian_swap_ratShear_mul_ne_inv`: rational shear counterexamples over $\mathbb{Q}$.
* `LinearMap.projectiveBerezinian`, `LinearMap.projectiveBerezinian_def`,
  `LinearMap.aitken_prodBlockEnd`, `LinearMap.aitken_prodBlockEnd₁₁`,
  `LinearMap.projectiveDet_prodBlockEnd_of_isUnit₂₂`,
  `LinearMap.projectiveDet_prodBlockEnd_of_isUnit₁₁`,
  `LinearMap.isUnit_prodBlockEnd_iff_schur₂₂`,
  `LinearMap.isUnit_prodBlockEnd_iff_projectiveBerezinian`,
  `LinearMap.val_inv_prodBlockEnd_of_isUnit₁₁`,
  `LinearMap.projectiveBerezinian_inv_blocks_eq_swap`: projective Berezinian, Aitken–Schur laws,
  block inverse formula, and inverse-block parity duality.
* `LinearMap.projectiveBerezinian_mul_upper`, `LinearMap.projectiveBerezinian_comp_upper`,
  `LinearMap.projectiveBerezinian_mul_lower`, `LinearMap.projectiveBerezinian_comp_lower`,
  `LinearMap.projectiveBerezinian_toLin'`, `LinearMap.berezinian_toMatrix'`,
  `LinearMap.projectiveBerezinian_ratProd_nonFree_witness`: block-triangular multiplicativity,
  coordinate-module bridges, and non-free projective Berezinian witness on $\mathbb{Q} \times
  \mathbb{Q}$.
-/

@[expose] public section

open Polynomial Module

/-! ### 1. Matrix Berezinian, square-zero ideals, and rational shear counterexamples -/

namespace Matrix

section BerezinianDefs

variable {I₀ I₁ R : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [CommRing R]

/-- The **matrix Berezinian** (superdeterminant) $\mathrm{Ber}(A, B, C, D) =
\det(A - B D^{-1} C) \cdot (\det D)^{-1} \in R$ for invertible `hD : IsUnit D`. -/
noncomputable def berezinian (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R) (C : Matrix I₁ I₀ R)
    (D : Matrix I₁ I₁ R) (hD : IsUnit D) : R :=
  (A - B * (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) * C).det *
    (↑(((isUnit_iff_isUnit_det D).mp hD).unit⁻¹) : R)

/-- Unfolding formula for `Matrix.berezinian`. -/
theorem berezinian_def (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R) (C : Matrix I₁ I₀ R)
    (D : Matrix I₁ I₁ R) (hD : IsUnit D) :
    berezinian A B C D hD =
      (A - B * (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) * C).det *
        (↑(((isUnit_iff_isUnit_det D).mp hD).unit⁻¹) : R) := rfl

/-- For `hD : IsUnit D`, `↑(hD.unit⁻¹)` agrees with the nonsingular matrix inverse `D⁻¹`. -/
theorem coe_unit_inv_eq_nonsing_inv {D : Matrix I₁ I₁ R} (hD : IsUnit D) :
    (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) = D⁻¹ :=
  Units.inv_eq_of_mul_eq_one_right
    (by rw [IsUnit.unit_spec]; exact D.mul_nonsing_inv ((isUnit_iff_isUnit_det D).mp hD))

/-- Presentation of `Matrix.berezinian` via `D⁻¹` when `hD : IsUnit D`. -/
theorem berezinian_eq_det_nonsing_inv (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R)
    (C : Matrix I₁ I₀ R) (D : Matrix I₁ I₁ R) (hD : IsUnit D) :
    berezinian A B C D hD =
      (A - B * D⁻¹ * C).det * (↑(((isUnit_iff_isUnit_det D).mp hD).unit⁻¹) : R) := by
  rw [berezinian_def, coe_unit_inv_eq_nonsing_inv]

/-- Multiplying `Matrix.berezinian` by `D.det` yields `(A - B * ↑(hD.unit⁻¹) * C).det`. -/
theorem berezinian_mul_det_eq_det_schur (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R)
    (C : Matrix I₁ I₀ R) (D : Matrix I₁ I₁ R) (hD : IsUnit D) :
    berezinian A B C D hD * D.det = (A - B * (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) * C).det := by
  rw [berezinian_def, mul_assoc, IsUnit.val_inv_mul ((isUnit_iff_isUnit_det D).mp hD), mul_one]

/-- Multiplying `Matrix.berezinian` by `D.det ^ 2` yields `(fromBlocks A B C D).det`. -/
theorem berezinian_mul_det_sq (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R) (C : Matrix I₁ I₀ R)
    (D : Matrix I₁ I₁ R) (hD : IsUnit D) :
    berezinian A B C D hD * D.det ^ 2 = (fromBlocks A B C D).det := by
  cases hD.nonempty_invertible
  have hinv : (⅟D : Matrix I₁ I₁ R) = (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) :=
    (Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact mul_invOf_self D)).symm
  rw [sq, ← mul_assoc, berezinian_mul_det_eq_det_schur, det_fromBlocks₂₂, hinv, mul_comm]

end BerezinianDefs

section SquareZeroIdeal

variable {R : Type*} [CommRing R]

private lemma matrix_mul_eq_zero_of_sq_eq_zero {m n p : Type*} [Fintype n]
    {J : Ideal R} (hJ : J ^ 2 = ⊥) {X : Matrix m n R} {Y : Matrix n p R}
    (hX : ∀ i j, X i j ∈ J) (hY : ∀ j k, Y j k ∈ J) : X * Y = 0 := by
  ext i k; rw [Matrix.mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    (Submodule.mem_bot R).mp (hJ ▸ sq J ▸ Ideal.mul_mem_mul (hX i j) (hY j k))

private lemma matrix_mul_mem_left {m n p : Type*} [Fintype n]
    {J : Ideal R} (X : Matrix m n R) {Y : Matrix n p R}
    (hY : ∀ j k, Y j k ∈ J) (i : m) (k : p) : (X * Y) i k ∈ J := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem J fun j _ ↦ Ideal.mul_mem_left J (X i j) (hY j k)

private lemma matrix_mul_mem_right {m n p : Type*} [Fintype n]
    {J : Ideal R} {X : Matrix m n R} (Y : Matrix n p R)
    (hX : ∀ i j, X i j ∈ J) (i : m) (k : p) : (X * Y) i k ∈ J := by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem J fun j _ ↦ Ideal.mul_mem_right (Y j k) J (hX i j)

/-- When $J^2 = 0$ and all entries of $B, C$ lie in $J$, $\mathrm{Ber}(A, B, C, D) =
\det(A) \cdot (\det D)^{-1}$. -/
theorem berezinian_eq_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀]
    [Fintype I₁] [DecidableEq I₁] {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (A : Matrix I₀ I₀ R) {B : Matrix I₀ I₁ R} {C : Matrix I₁ I₀ R} {D : Matrix I₁ I₁ R}
    (hD : IsUnit D) (hB : ∀ i j, B i j ∈ J) (hC : ∀ i j, C i j ∈ J) :
    berezinian A B C D hD = A.det * (↑(((isUnit_iff_isUnit_det D).mp hD).unit⁻¹) : R) := by
  rw [berezinian_def, matrix_mul_eq_zero_of_sq_eq_zero hJ
    (matrix_mul_mem_right (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) hB) hC, sub_zero]

/-- When $J^2 = 0$ and entries of $C_1, B_2$ lie in $J$, $C_1 B_2 + D_1 D_2 = D_1 D_2$. -/
theorem add_mul_eq_mul_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀] [Fintype I₁]
    {J : Ideal R} (hJ : J ^ 2 = ⊥)
    {C₁ : Matrix I₁ I₀ R} {B₂ : Matrix I₀ I₁ R} (D₁ D₂ : Matrix I₁ I₁ R)
    (hC₁ : ∀ i j, C₁ i j ∈ J) (hB₂ : ∀ i j, B₂ i j ∈ J) :
    C₁ * B₂ + D₁ * D₂ = D₁ * D₂ := by
  rw [matrix_mul_eq_zero_of_sq_eq_zero hJ hC₁ hB₂, zero_add]

/-- When $J^2 = 0$, entries of $C_1, B_2$ lie in $J$, and $D_1, D_2$ are invertible,
$C_1 B_2 + D_1 D_2$ is invertible. -/
theorem isUnit_bottomRight_mul_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀] [Fintype I₁]
    [DecidableEq I₁] {J : Ideal R} (hJ : J ^ 2 = ⊥)
    {C₁ : Matrix I₁ I₀ R} {B₂ : Matrix I₀ I₁ R} {D₁ D₂ : Matrix I₁ I₁ R}
    (hC₁ : ∀ i j, C₁ i j ∈ J) (hB₂ : ∀ i j, B₂ i j ∈ J)
    (hD₁ : IsUnit D₁) (hD₂ : IsUnit D₂) : IsUnit (C₁ * B₂ + D₁ * D₂) := by
  rw [add_mul_eq_mul_of_ideal_sq_eq_zero hJ D₁ D₂ hC₁ hB₂]; exact hD₁.mul hD₂

/-- **Square-zero off-diagonal ideal multiplicativity of the matrix Berezinian.** -/
theorem berezinian_mul_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀]
    [Fintype I₁] [DecidableEq I₁] {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (A₁ A₂ : Matrix I₀ I₀ R) {B₁ B₂ : Matrix I₀ I₁ R} {C₁ C₂ : Matrix I₁ I₀ R}
    {D₁ D₂ : Matrix I₁ I₁ R} (hD₁ : IsUnit D₁) (hD₂ : IsUnit D₂)
    (hB₁ : ∀ i j, B₁ i j ∈ J) (hC₁ : ∀ i j, C₁ i j ∈ J)
    (hB₂ : ∀ i j, B₂ i j ∈ J) (hC₂ : ∀ i j, C₂ i j ∈ J) :
    berezinian (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂) (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂)
        (isUnit_bottomRight_mul_of_ideal_sq_eq_zero hJ hC₁ hB₂ hD₁ hD₂) =
      berezinian A₁ B₁ C₁ D₁ hD₁ * berezinian A₂ B₂ C₂ D₂ hD₂ := by
  have hB₁D₁C₁ := matrix_mul_eq_zero_of_sq_eq_zero hJ
    (matrix_mul_mem_right (↑(hD₁.unit⁻¹) : Matrix I₁ I₁ R) hB₁) hC₁
  have hB₂D₂C₂ := matrix_mul_eq_zero_of_sq_eq_zero hJ
    (matrix_mul_mem_right (↑(hD₂.unit⁻¹) : Matrix I₁ I₁ R) hB₂) hC₂
  have hB₁C₂ := matrix_mul_eq_zero_of_sq_eq_zero hJ hB₁ hC₂
  have hC₁B₂ := matrix_mul_eq_zero_of_sq_eq_zero hJ hC₁ hB₂
  let hU := isUnit_bottomRight_mul_of_ideal_sq_eq_zero hJ hC₁ hB₂ hD₁ hD₂
  have hprod_schur :
      (A₁ * B₂ + B₁ * D₂) * (↑(hU.unit⁻¹) : Matrix I₁ I₁ R) * (C₁ * A₂ + D₁ * C₂) = 0 :=
    matrix_mul_eq_zero_of_sq_eq_zero hJ
      (matrix_mul_mem_right (↑(hU.unit⁻¹) : Matrix I₁ I₁ R)
        fun i j ↦ J.add_mem (matrix_mul_mem_left A₁ hB₂ i j) (matrix_mul_mem_right D₂ hB₁ i j))
      (fun i j ↦ J.add_mem (matrix_mul_mem_right A₂ hC₁ i j) (matrix_mul_mem_left D₁ hC₂ i j))
  have hdet_bot : (C₁ * B₂ + D₁ * D₂).det = (D₁ * D₂).det := by rw [hC₁B₂, zero_add]
  refine ((isUnit_iff_isUnit_det (D₁ * D₂)).mp (hD₁.mul hD₂)).mul_right_cancel ?_
  rw [← hdet_bot, berezinian_mul_det_eq_det_schur, hprod_schur, sub_zero, hB₁C₂, add_zero,
    det_mul, hdet_bot, det_mul, mul_mul_mul_comm, berezinian_mul_det_eq_det_schur,
    berezinian_mul_det_eq_det_schur, hB₁D₁C₁, hB₂D₂C₂, sub_zero, sub_zero]

/-- `fromBlocks`-product form of `Matrix.berezinian_mul_of_ideal_sq_eq_zero`. -/
theorem berezinian_fromBlocks_mul_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀]
    [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] {J : Ideal R} (hJ : J ^ 2 = ⊥)
    (A₁ A₂ : Matrix I₀ I₀ R) {B₁ B₂ : Matrix I₀ I₁ R} {C₁ C₂ : Matrix I₁ I₀ R}
    {D₁ D₂ : Matrix I₁ I₁ R} (hD₁ : IsUnit D₁) (hD₂ : IsUnit D₂)
    (hB₁ : ∀ i j, B₁ i j ∈ J) (hC₁ : ∀ i j, C₁ i j ∈ J)
    (hB₂ : ∀ i j, B₂ i j ∈ J) (hC₂ : ∀ i j, C₂ i j ∈ J) :
    let P := fromBlocks A₁ B₁ C₁ D₁ * fromBlocks A₂ B₂ C₂ D₂
    have hP₂₂ : IsUnit P.toBlocks₂₂ := by
      simpa [P, fromBlocks_multiply] using
        isUnit_bottomRight_mul_of_ideal_sq_eq_zero hJ hC₁ hB₂ hD₁ hD₂
    berezinian P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂ hP₂₂ =
      berezinian A₁ B₁ C₁ D₁ hD₁ * berezinian A₂ B₂ C₂ D₂ hD₂ := by
  intro P hP₂₂
  simpa [P, fromBlocks_multiply] using
    berezinian_mul_of_ideal_sq_eq_zero hJ A₁ A₂ hD₁ hD₂ hB₁ hC₁ hB₂ hC₂

/-- Under $J^2 = 0$ with entries of $B_1, C_1$ in $J$ and $A_1, D_1$ invertible,
$\mathrm{Ber}(D_1, C_1, B_1, A_1) \cdot \mathrm{Ber}(A_1, B_1, C_1, D_1) = 1$. -/
theorem berezinian_swap_mul_of_ideal_sq_eq_zero {I₀ I₁ : Type*} [Fintype I₀] [DecidableEq I₀]
    [Fintype I₁] [DecidableEq I₁] {J : Ideal R} (hJ : J ^ 2 = ⊥)
    {A₁ : Matrix I₀ I₀ R} {B₁ : Matrix I₀ I₁ R} {C₁ : Matrix I₁ I₀ R} {D₁ : Matrix I₁ I₁ R}
    (hA₁ : IsUnit A₁) (hD₁ : IsUnit D₁)
    (hB₁ : ∀ i j, B₁ i j ∈ J) (hC₁ : ∀ i j, C₁ i j ∈ J) :
    berezinian D₁ C₁ B₁ A₁ hA₁ * berezinian A₁ B₁ C₁ D₁ hD₁ = 1 := by
  rw [berezinian_eq_of_ideal_sq_eq_zero hJ D₁ hA₁ hC₁ hB₁,
    berezinian_eq_of_ideal_sq_eq_zero hJ A₁ hD₁ hB₁ hC₁]
  calc
    D₁.det * (↑(((isUnit_iff_isUnit_det A₁).mp hA₁).unit⁻¹) : R) *
        (A₁.det * (↑(((isUnit_iff_isUnit_det D₁).mp hD₁).unit⁻¹) : R))
        = D₁.det * ((↑(((isUnit_iff_isUnit_det A₁).mp hA₁).unit⁻¹) : R) * A₁.det) *
            (↑(((isUnit_iff_isUnit_det D₁).mp hD₁).unit⁻¹) : R) := by ring
    _ = 1 := by
      rw [IsUnit.val_inv_mul ((isUnit_iff_isUnit_det A₁).mp hA₁), mul_one,
        IsUnit.mul_val_inv ((isUnit_iff_isUnit_det D₁).mp hD₁)]

/-- Positive square-zero ideal witness over $\mathbb{Z}/4\mathbb{Z}$: with $J = (2)$ satisfying
$J^2 = \bot$, $1 \times 1$ blocks $A = 1$, $B = 2 \ne 0$, $C = 2 \ne 0$, and $D = -1$ satisfy
$\mathrm{Ber}(A, B, C, D) = -1 \ne 1$, $\mathrm{Ber}(M^2) = 1$ for
$M = \mathrm{fromBlocks}\,A\,B\,C\,D$, and
$\mathrm{Ber}(D, C, B, A) \cdot \mathrm{Ber}(A, B, C, D) = 1$. -/
theorem zmod_four_squareZero_berezinian_witness :
    let J : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    let A : Matrix (Fin 1) (Fin 1) (ZMod 4) := 1
    let B : Matrix (Fin 1) (Fin 1) (ZMod 4) := (2 : ZMod 4) • 1
    let C : Matrix (Fin 1) (Fin 1) (ZMod 4) := (2 : ZMod 4) • 1
    let D : Matrix (Fin 1) (Fin 1) (ZMod 4) := -1
    let M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (ZMod 4) := fromBlocks A B C D
    have hD : IsUnit D := IsUnit.neg isUnit_one
    have hA : IsUnit A := isUnit_one
    have hM₂₂ : IsUnit (M * M).toBlocks₂₂ := by
      refine ⟨1, ?_⟩
      ext i j; fin_cases i; fin_cases j
      change (1 : ZMod 4) = (M * M).toBlocks₂₂ 0 0
      have h : (M * M).toBlocks₂₂ 0 0 = (2 : ZMod 4) * 2 + (-1) * (-1) := by
        simp [M, A, B, C, D, fromBlocks_multiply]
      rw [h]
      decide
    J ^ 2 = ⊥ ∧ B ≠ 0 ∧ C ≠ 0 ∧
      berezinian A B C D hD = -1 ∧ berezinian A B C D hD ≠ 1 ∧
      berezinian (M * M).toBlocks₁₁ (M * M).toBlocks₁₂
        (M * M).toBlocks₂₁ (M * M).toBlocks₂₂ hM₂₂ = 1 ∧
      berezinian D C B A hA * berezinian A B C D hD = 1 := by
  intro J A B C D M hD hA hM₂₂
  have hJ : J ^ 2 = ⊥ := by
    rw [sq, Ideal.span_singleton_mul_span_singleton,
      show (2 : ZMod 4) * 2 = 0 from rfl, Ideal.span_singleton_zero]
  have hB : ∀ i j, B i j ∈ J := fun i j ↦ by
    fin_cases i; fin_cases j
    change (2 : ZMod 4) ∈ Ideal.span {(2 : ZMod 4)}
    exact Ideal.subset_span rfl
  have hBne : B ≠ 0 := fun h ↦ by
    have h00 : B 0 0 = (0 : ZMod 4) := congrFun (congrFun h 0) 0
    have h2 : B 0 0 = (2 : ZMod 4) := by simp [B]
    rw [h2] at h00
    revert h00
    decide
  have hdetD : (↑(((isUnit_iff_isUnit_det D).mp hD).unit⁻¹) : ZMod 4) = -1 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; decide)
  have hber : berezinian A B C D hD = -1 := by
    rw [berezinian_eq_of_ideal_sq_eq_zero hJ A hD hB hB, hdetD]
    simp [A]
  have hne : berezinian A B C D hD ≠ 1 := by
    rw [hber]
    decide
  have hmul :
      berezinian (M * M).toBlocks₁₁ (M * M).toBlocks₁₂
        (M * M).toBlocks₂₁ (M * M).toBlocks₂₂ hM₂₂ = 1 := by
    have hmul' := berezinian_fromBlocks_mul_of_ideal_sq_eq_zero hJ A A hD hD hB hB hB hB
    dsimp only at hmul'
    change berezinian (M * M).toBlocks₁₁ (M * M).toBlocks₁₂
        (M * M).toBlocks₂₁ (M * M).toBlocks₂₂ _ =
      berezinian A B C D hD * berezinian A B C D hD at hmul'
    rw [hmul', hber]
    decide
  exact ⟨hJ, hBne, hBne, hber, hne, hmul,
    berezinian_swap_mul_of_ideal_sq_eq_zero hJ hA hD hB hB⟩

end SquareZeroIdeal

section RationalShearCounterexamples

/-- Upper-triangular $1 \times 1$-block rational shear $M_1 = \begin{psmallmatrix} 1 & 1 \\
0 & 1 \end{psmallmatrix}$ on $\mathrm{Fin}\,1 \oplus \mathrm{Fin}\,1$. -/
def ratShearUpper : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := fromBlocks 1 1 0 1

/-- Lower-triangular $1 \times 1$-block rational shear $M_2 = \begin{psmallmatrix} 1 & 0 \\
1 & 1 \end{psmallmatrix}$ on $\mathrm{Fin}\,1 \oplus \mathrm{Fin}\,1$. -/
def ratShearLower : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℚ := fromBlocks 1 0 1 1

/-- Product formula $M_2 M_1 = \begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix}$ over
$\mathbb{Q}$. -/
theorem ratShearLower_mul_ratShearUpper :
    ratShearLower * ratShearUpper =
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℚ) 1 1 ((2 : ℚ) • 1) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [ratShearLower, ratShearUpper, fromBlocks_multiply]
  norm_num

/-- $\mathrm{Ber}(M_2) = 1$ over $\mathbb{Q}$. -/
theorem berezinian_ratShearLower :
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one = 1 := by
  have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℚ).det := by simp
  refine h1.mul_right_cancel ?_; rw [berezinian_mul_det_eq_det_schur]; simp

/-- $\mathrm{Ber}(M_1) = 1$ over $\mathbb{Q}$. -/
theorem berezinian_ratShearUpper :
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one = 1 := by
  have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℚ).det := by simp
  refine h1.mul_right_cancel ?_; rw [berezinian_mul_det_eq_det_schur]; simp

/-- On $M_2 M_1 = \begin{psmallmatrix} 1 & 1 \\ 1 & 2 \end{psmallmatrix}$ over $\mathbb{Q}$,
$\mathrm{Ber}(1, 1, 1, 2) = 1 / 4$. -/
theorem berezinian_ratShear_mul :
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
      (by rw [isUnit_iff_isUnit_det]; simp) = 1 / 4 := by
  have hdet2 : ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)).det = 2 := by simp
  have h2unit : IsUnit (((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)).det) := by rw [hdet2]; norm_num
  let h2 : IsUnit ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) := by
    rw [isUnit_iff_isUnit_det]; simp
  have hinv : (↑(h2.unit⁻¹) : Matrix (Fin 1) (Fin 1) ℚ) =
      (1 / 2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ) :=
    Units.inv_eq_of_mul_eq_one_right
      (by rw [IsUnit.unit_spec]; ext i j; fin_cases i; fin_cases j; simp)
  refine h2unit.mul_right_cancel ?_
  rw [berezinian_mul_det_eq_det_schur, hdet2, hinv]
  have hschur : (1 : Matrix (Fin 1) (Fin 1) ℚ) -
      (1 : Matrix (Fin 1) (Fin 1) ℚ) * ((1 / 2 : ℚ) • 1) * 1 = (1 / 2 : ℚ) • 1 := by
    ext i j; fin_cases i; fin_cases j; norm_num
  rw [hschur]; simp; norm_num

/-- Non-multiplicativity of the commutative Berezinian: $\mathrm{Ber}(M_2 M_1) = 1 / 4 \ne 1 =
\mathrm{Ber}(M_2) \cdot \mathrm{Ber}(M_1)$ over $\mathbb{Q}$. -/
theorem berezinian_ratShear_mul_ne_mul :
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
      (by rw [isUnit_iff_isUnit_det]; simp) ≠
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one *
    berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one := by
  rw [berezinian_ratShear_mul, berezinian_ratShearLower, berezinian_ratShearUpper]; norm_num

/-- Swapped-block Berezinian $\mathrm{Ber}(2, 1, 1, 1) = 1$ on $M_2 M_1$ over $\mathbb{Q}$. -/
theorem berezinian_swap_ratShear_mul :
    berezinian ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one = 1 := by
  have h1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℚ).det := by simp
  have hinv1 : (↑((isUnit_one : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℚ)).unit⁻¹) :
      Matrix (Fin 1) (Fin 1) ℚ) = 1 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, mul_one])
  refine h1.mul_right_cancel ?_
  rw [berezinian_mul_det_eq_det_schur, hinv1]
  have hschur : ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) -
      (1 : Matrix (Fin 1) (Fin 1) ℚ) * 1 * 1 = 1 := by
    ext i j; fin_cases i; fin_cases j; norm_num
  rw [hschur]; simp

/-- Failure of naive parity inversion without nilpotent off-diagonal entries:
$\mathrm{Ber}(2, 1, 1, 1) = 1 \ne 4 = (\mathrm{Ber}(1, 1, 1, 2))^{-1}$ over $\mathbb{Q}$. -/
theorem berezinian_swap_ratShear_mul_ne_inv :
    berezinian ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ)) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ) isUnit_one ≠
    (berezinian (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) ((2 : ℚ) • (1 : Matrix (Fin 1) (Fin 1) ℚ))
      (by rw [isUnit_iff_isUnit_det]; simp))⁻¹ := by
  rw [berezinian_swap_ratShear_mul, berezinian_ratShear_mul]; norm_num

end RationalShearCounterexamples

end Matrix

/-! ### 2. Projective endomorphism Berezinian, Aitken–Schur laws, and inverse-block duality -/

namespace LinearMap

section AitkenCommRing

variable {R P₀ P₁ : Type*} [CommRing R]
  [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]

/-- **Aitken block diagonalization around an invertible $(2, 2)$ block $D$.** -/
theorem aitken_prodBlockEnd (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hD : IsUnit D) :
    prodBlockEnd .id (-B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁)) 0 .id ∘ₗ
      prodBlockEnd A B C D ∘ₗ
      prodBlockEnd .id 0 (-(↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) .id =
      (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C).prodMap D := by
  have hmul₁ : D ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) = .id := hD.mul_val_inv
  have hmul₂ : (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ D = .id := hD.val_inv_mul
  refine LinearMap.ext fun ⟨x₀, x₁⟩ ↦ ?_
  have hx₀ : D ((↑(hD.unit⁻¹) : Module.End R P₁) (C x₀)) = C x₀ := congr($hmul₁ (C x₀))
  have hx₁ : (↑(hD.unit⁻¹) : Module.End R P₁) (D x₁) = x₁ := congr($hmul₂ x₁)
  refine Prod.ext ?_ ?_
  · simp only [comp_apply, prodBlockEnd_apply, id_apply, LinearMap.zero_apply,
      LinearMap.neg_apply, LinearMap.sub_apply, prodMap_apply, map_add, map_neg, map_zero,
      hx₀, hx₁]; abel
  · simp only [comp_apply, prodBlockEnd_apply, id_apply, LinearMap.zero_apply,
      LinearMap.neg_apply, prodMap_apply, map_add, map_neg, map_zero, hx₀]; abel

/-- **Symmetric Aitken block diagonalization around an invertible $(1, 1)$ block $A$.** -/
theorem aitken_prodBlockEnd₁₁ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hA : IsUnit A) :
    prodBlockEnd .id 0 (-C ∘ₗ (↑(hA.unit⁻¹) : Module.End R P₀)) .id ∘ₗ
      prodBlockEnd A B C D ∘ₗ
      prodBlockEnd .id (-(↑(hA.unit⁻¹) : Module.End R P₀) ∘ₗ B) 0 .id =
      A.prodMap (D - C ∘ₗ (↑(hA.unit⁻¹) : Module.End R P₀) ∘ₗ B) := by
  have hmul₁ : A ∘ₗ (↑(hA.unit⁻¹) : Module.End R P₀) = .id := hA.mul_val_inv
  have hmul₂ : (↑(hA.unit⁻¹) : Module.End R P₀) ∘ₗ A = .id := hA.val_inv_mul
  refine LinearMap.ext fun ⟨x₀, x₁⟩ ↦ ?_
  have hx₀ : (↑(hA.unit⁻¹) : Module.End R P₀) (A x₀) = x₀ := congr($hmul₂ x₀)
  have hx₁ : A ((↑(hA.unit⁻¹) : Module.End R P₀) (B x₁)) = B x₁ := congr($hmul₁ (B x₁))
  refine Prod.ext ?_ ?_
  · simp only [comp_apply, prodBlockEnd_apply, id_apply, LinearMap.zero_apply,
      LinearMap.neg_apply, prodMap_apply, map_add, map_neg, map_zero, hx₁]; abel
  · simp only [comp_apply, prodBlockEnd_apply, id_apply, LinearMap.zero_apply,
      LinearMap.neg_apply, LinearMap.sub_apply, prodMap_apply, map_add, map_neg, map_zero,
      hx₀, hx₁]; abel

private lemma coe_unit_inv_comp_end {G D : Module.End R P₁} (hG : IsUnit G) (hD : IsUnit D) :
    (↑((hG.mul hD).unit⁻¹) : Module.End R P₁) =
      (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ (↑(hG.unit⁻¹) : Module.End R P₁) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_; rw [IsUnit.unit_spec]
  have hd : D ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) = .id := hD.mul_val_inv
  have hg : G ∘ₗ (↑(hG.unit⁻¹) : Module.End R P₁) = .id := hG.mul_val_inv
  refine LinearMap.ext fun y ↦ ?_
  have hy₁ : D ((↑(hD.unit⁻¹) : Module.End R P₁) ((↑(hG.unit⁻¹) : Module.End R P₁) y)) =
      (↑(hG.unit⁻¹) : Module.End R P₁) y := congr($hd _)
  have hy₂ : G ((↑(hG.unit⁻¹) : Module.End R P₁) y) = y := congr($hg y)
  change G (D ((↑(hD.unit⁻¹) : Module.End R P₁) ((↑(hG.unit⁻¹) : Module.End R P₁) y))) = y
  rw [hy₁, hy₂]

end AitkenCommRing

section ProjectiveBerezinian

variable {R P₀ P₁ : Type*} [CommRing R]
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]

/-- The **projective endomorphism Berezinian** $\mathrm{Ber}^{\mathrm{proj}}(A, B, C, D) =
\det^{\mathrm{proj}}(A - B \circ D^{-1} \circ C) \cdot (\det^{\mathrm{proj}} D)^{-1} \in R$ on
finitely generated projective $R$-modules $P_0, P_1$ with invertible `hD : IsUnit D`. -/
noncomputable def projectiveBerezinian (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hD : IsUnit D) : R :=
  projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) *
    (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R)

/-- Unfolding formula for `LinearMap.projectiveBerezinian`. -/
theorem projectiveBerezinian_def (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveBerezinian A B C D hD =
      projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) *
        (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R) := rfl

/-- **Projective Schur determinant formula around an invertible $(2, 2)$ block $D$.** -/
theorem projectiveDet_prodBlockEnd_of_isUnit₂₂ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveDet (prodBlockEnd A B C D) =
      projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) * projectiveDet D := by
  have hdet := congrArg projectiveDet (aitken_prodBlockEnd A B C D hD)
  rw [projectiveDet_comp, projectiveDet_comp, projectiveDet_prodBlockEnd_zero_left,
    projectiveDet_prodBlockEnd_zero_right, projectiveDet_id, projectiveDet_id,
    mul_one, one_mul, mul_one, projectiveDet_prodMap] at hdet
  exact hdet

/-- **Projective Schur determinant formula around an invertible $(1, 1)$ block $A$.** -/
theorem projectiveDet_prodBlockEnd_of_isUnit₁₁ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A) :
    projectiveDet (prodBlockEnd A B C D) =
      projectiveDet A * projectiveDet (D - C ∘ₗ (↑(hA.unit⁻¹) : Module.End R P₀) ∘ₗ B) := by
  rw [← projectiveDet_conj (prodBlockEnd A B C D) (LinearEquiv.prodComm R P₀ P₁),
    prodComm_comp_prodBlockEnd_comp_prodComm,
    projectiveDet_prodBlockEnd_of_isUnit₂₂ D C B A hA, mul_comm]

/-- Multiplying `projectiveBerezinian` by `projectiveDet D` yields the Schur determinant. -/
theorem projectiveBerezinian_mul_projectiveDet_eq_schur (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveBerezinian A B C D hD * projectiveDet D =
      projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) := by
  rw [projectiveBerezinian_def, mul_assoc,
    IsUnit.val_inv_mul ((isUnit_iff_isUnit_projectiveDet D).mp hD), mul_one]

/-- Multiplying `projectiveBerezinian` by `(projectiveDet D) ^ 2` yields `projectiveDet` of the
full block operator. -/
theorem projectiveBerezinian_mul_projectiveDet_sq (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveBerezinian A B C D hD * projectiveDet D ^ 2 =
      projectiveDet (prodBlockEnd A B C D) := by
  rw [sq, ← mul_assoc, projectiveBerezinian_mul_projectiveDet_eq_schur,
    projectiveDet_prodBlockEnd_of_isUnit₂₂ A B C D hD]

/-- When $D$ is invertible, `prodBlockEnd A B C D` is invertible iff $A - B \circ D^{-1} \circ C$
is invertible. -/
theorem isUnit_prodBlockEnd_iff_schur₂₂ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hD : IsUnit D) :
    IsUnit (prodBlockEnd A B C D) ↔
      IsUnit (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) := by
  rw [isUnit_iff_isUnit_projectiveDet, isUnit_iff_isUnit_projectiveDet,
    projectiveDet_prodBlockEnd_of_isUnit₂₂ A B C D hD, IsUnit.mul_iff,
    and_iff_left ((isUnit_iff_isUnit_projectiveDet D).mp hD)]

/-- When $D$ is invertible, `prodBlockEnd A B C D` is invertible iff `projectiveBerezinian` is a
unit in $R$. -/
theorem isUnit_prodBlockEnd_iff_projectiveBerezinian (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hD : IsUnit D) :
    IsUnit (prodBlockEnd A B C D) ↔ IsUnit (projectiveBerezinian A B C D hD) := by
  rw [isUnit_prodBlockEnd_iff_schur₂₂ A B C D hD, isUnit_iff_isUnit_projectiveDet,
    ← projectiveBerezinian_mul_projectiveDet_eq_schur A B C D hD, IsUnit.mul_iff,
    and_iff_left ((isUnit_iff_isUnit_projectiveDet D).mp hD)]

/-- When $A$ is invertible, `prodBlockEnd A B C D` is invertible iff $D - C \circ A^{-1} \circ B$
is invertible. -/
theorem isUnit_prodBlockEnd_iff_schur₁₁ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A) :
    IsUnit (prodBlockEnd A B C D) ↔
      IsUnit (D - C ∘ₗ (↑(hA.unit⁻¹) : Module.End R P₀) ∘ₗ B) := by
  rw [isUnit_iff_isUnit_projectiveDet, isUnit_iff_isUnit_projectiveDet,
    projectiveDet_prodBlockEnd_of_isUnit₁₁ A B C D hA, IsUnit.mul_iff,
    and_iff_right ((isUnit_iff_isUnit_projectiveDet A).mp hA)]

/-- **Explicit block-inverse formula** for `prodBlockEnd A B C D` when $A$ and
$M = \mathrm{prodBlockEnd}(A, B, C, D)$ are invertible. -/
theorem val_inv_prodBlockEnd_of_isUnit₁₁ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A)
    (hM : IsUnit (prodBlockEnd A B C D)) :
    let hSA := (isUnit_prodBlockEnd_iff_schur₁₁ A B C D hA).mp hM
    let iA : Module.End R P₀ := ↑(hA.unit⁻¹); let iSA : Module.End R P₁ := ↑(hSA.unit⁻¹)
    (↑(hM.unit⁻¹) : Module.End R (P₀ × P₁)) =
      prodBlockEnd (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) (-(iA ∘ₗ B ∘ₗ iSA))
        (-(iSA ∘ₗ C ∘ₗ iA)) iSA := by
  intro hSA iA iSA
  refine Units.inv_eq_of_mul_eq_one_right ?_; rw [IsUnit.unit_spec]
  have hAiA : A ∘ₗ iA = .id := hA.mul_val_inv
  have hSAs : (D - C ∘ₗ iA ∘ₗ B) ∘ₗ iSA = .id := hSA.mul_val_inv
  change prodBlockEnd A B C D ∘ₗ
    prodBlockEnd (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) (-(iA ∘ₗ B ∘ₗ iSA))
      (-(iSA ∘ₗ C ∘ₗ iA)) iSA = .id
  rw [prodBlockEnd_comp]
  refine LinearMap.ext fun ⟨x₀, x₁⟩ ↦ ?_
  have hxA : ∀ z, A (iA z) = z := fun z ↦ congr($hAiA z)
  have hD_eq : ∀ w, D (iSA w) = w + C (iA (B (iSA w))) := fun w ↦
    sub_eq_iff_eq_add.mp congr($hSAs w)
  refine Prod.ext ?_ ?_
  · simp only [prodBlockEnd_apply, LinearMap.add_apply, LinearMap.neg_apply, comp_apply, id_apply,
      map_add, map_neg, hxA]; abel
  · simp only [prodBlockEnd_apply, LinearMap.add_apply, LinearMap.neg_apply, comp_apply, id_apply,
      map_add, map_neg, hD_eq]; abel

/-- Woodbury / Schur identity $A^{-1} + A^{-1} B S_A^{-1} C A^{-1} = S_D^{-1}$ for the top-left
block of $M^{-1}$ when $A$, $D$, and $M$ are invertible. -/
theorem topLeft_inv_prodBlockEnd_eq_inv_schur₂₂ (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A) (hD : IsUnit D)
    (hM : IsUnit (prodBlockEnd A B C D)) :
    let hSA := (isUnit_prodBlockEnd_iff_schur₁₁ A B C D hA).mp hM
    let hSD := (isUnit_prodBlockEnd_iff_schur₂₂ A B C D hD).mp hM
    let iA : Module.End R P₀ := ↑(hA.unit⁻¹); let iSA : Module.End R P₁ := ↑(hSA.unit⁻¹)
    iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA = (↑(hSD.unit⁻¹) : Module.End R P₀) := by
  intro hSA hSD iA iSA; symm
  refine Units.inv_eq_of_mul_eq_one_right ?_; rw [IsUnit.unit_spec]
  have hAiA : A ∘ₗ iA = .id := hA.mul_val_inv
  have hiDD : (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ D = .id := hD.val_inv_mul
  have hSAs : (D - C ∘ₗ iA ∘ₗ B) ∘ₗ iSA = .id := hSA.mul_val_inv
  refine LinearMap.ext fun x₀ ↦ ?_
  have hxA : ∀ z, A (iA z) = z := fun z ↦ congr($hAiA z)
  have hxD : ∀ z, (↑(hD.unit⁻¹) : Module.End R P₁) (D z) = z := fun z ↦ congr($hiDD z)
  have hC_eq : C (iA x₀ + iA (B (iSA (C (iA x₀))))) = D (iSA (C (iA x₀))) := by
    have h1 := congr($hSAs (C (iA x₀)))
    simp only [LinearMap.sub_apply, comp_apply, id_apply] at h1
    rw [map_add]; exact (sub_eq_iff_eq_add.mp h1).symm
  change (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C)
    ((iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) x₀) = x₀
  rw [LinearMap.sub_apply, comp_apply, comp_apply, LinearMap.add_apply, comp_apply, comp_apply,
    comp_apply, comp_apply, hC_eq, hxD, map_add, hxA, hxA, add_sub_cancel_right]

/-- The Schur complement $A' - B' \circ (D')^{-1} \circ C'$ of $M^{-1} = M(A', B', C', D')$ equals
$A^{-1}$. -/
theorem schur_inv_prodBlockEnd_eq_inv_topLeft (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A)
    (hM : IsUnit (prodBlockEnd A B C D)) :
    let hSA := (isUnit_prodBlockEnd_iff_schur₁₁ A B C D hA).mp hM
    let iA : Module.End R P₀ := ↑(hA.unit⁻¹); let iSA : Module.End R P₁ := ↑(hSA.unit⁻¹)
    let hD' : IsUnit iSA := Units.isUnit hSA.unit⁻¹
    (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) -
        (-(iA ∘ₗ B ∘ₗ iSA)) ∘ₗ (↑(hD'.unit⁻¹) : Module.End R P₁) ∘ₗ (-(iSA ∘ₗ C ∘ₗ iA)) = iA := by
  intro hSA iA iSA hD'
  have hiSA_inv : (↑(hD'.unit⁻¹) : Module.End R P₁) = D - C ∘ₗ iA ∘ₗ B :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact hSA.val_inv_mul)
  have hSAs : (D - C ∘ₗ iA ∘ₗ B) ∘ₗ iSA = .id := hSA.mul_val_inv
  rw [hiSA_inv]
  refine LinearMap.ext fun x₀ ↦ ?_
  have hcancel : (D - C ∘ₗ iA ∘ₗ B) (iSA (C (iA x₀))) = C (iA x₀) := congr($hSAs (C (iA x₀)))
  have hrhs : ((-(iA ∘ₗ B ∘ₗ iSA)) ∘ₗ (D - C ∘ₗ iA ∘ₗ B) ∘ₗ (-(iSA ∘ₗ C ∘ₗ iA))) x₀ =
      (iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) x₀ := by
    simp only [comp_apply, LinearMap.neg_apply, map_neg, neg_neg, hcancel]
  rw [LinearMap.sub_apply, LinearMap.add_apply, hrhs, add_sub_cancel_right]

/-- **Deligne–Morgan inverse-block parity duality of the projective Berezinian.** -/
theorem projectiveBerezinian_inv_blocks_eq_swap (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) (hA : IsUnit A)
    (hM : IsUnit (prodBlockEnd A B C D)) :
    let hSA := (isUnit_prodBlockEnd_iff_schur₁₁ A B C D hA).mp hM
    let iA : Module.End R P₀ := ↑(hA.unit⁻¹); let iSA : Module.End R P₁ := ↑(hSA.unit⁻¹)
    let hD' : IsUnit iSA := Units.isUnit hSA.unit⁻¹
    projectiveBerezinian (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) (-(iA ∘ₗ B ∘ₗ iSA))
        (-(iSA ∘ₗ C ∘ₗ iA)) iSA hD' =
      (↑(((isUnit_iff_isUnit_projectiveDet A).mp hA).unit⁻¹) : R) *
        projectiveDet (D - C ∘ₗ iA ∘ₗ B) ∧
    projectiveBerezinian (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) (-(iA ∘ₗ B ∘ₗ iSA))
        (-(iSA ∘ₗ C ∘ₗ iA)) iSA hD' =
      projectiveBerezinian D C B A hA := by
  intro hSA iA iSA hD'
  have hschur := schur_inv_prodBlockEnd_eq_inv_topLeft A B C D hA hM
  have hdet_iA : projectiveDet iA =
      (↑(((isUnit_iff_isUnit_projectiveDet A).mp hA).unit⁻¹) : R) := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
    have hmul : A ∘ₗ iA = .id := hA.mul_val_inv
    rw [IsUnit.unit_spec, ← projectiveDet_comp, hmul, projectiveDet_id]
  have hdet_iSA_inv : (↑(((isUnit_iff_isUnit_projectiveDet iSA).mp hD').unit⁻¹) : R) =
      projectiveDet (D - C ∘ₗ iA ∘ₗ B) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have hmul : iSA ∘ₗ (D - C ∘ₗ iA ∘ₗ B) = .id := hSA.val_inv_mul
    rw [IsUnit.unit_spec, ← projectiveDet_comp, hmul, projectiveDet_id]
  have hfirst : projectiveBerezinian (iA + iA ∘ₗ B ∘ₗ iSA ∘ₗ C ∘ₗ iA) (-(iA ∘ₗ B ∘ₗ iSA))
        (-(iSA ∘ₗ C ∘ₗ iA)) iSA hD' =
      (↑(((isUnit_iff_isUnit_projectiveDet A).mp hA).unit⁻¹) : R) *
        projectiveDet (D - C ∘ₗ iA ∘ₗ B) := by
    rw [projectiveBerezinian_def, hschur, hdet_iA, hdet_iSA_inv]
  exact ⟨hfirst, by rw [hfirst, projectiveBerezinian_def, mul_comm]⟩

/-- When $B = 0$, $\mathrm{Ber}^{\mathrm{proj}}(A, 0, C, D) = \det^{\mathrm{proj}}(A) \cdot
(\det^{\mathrm{proj}} D)^{-1}$. -/
@[simp]
theorem projectiveBerezinian_zero_left (A : Module.End R P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveBerezinian A 0 C D hD =
      projectiveDet A * (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R) := by
  rw [projectiveBerezinian_def, zero_comp, sub_zero]

/-- When $C = 0$, $\mathrm{Ber}^{\mathrm{proj}}(A, B, 0, D) = \det^{\mathrm{proj}}(A) \cdot
(\det^{\mathrm{proj}} D)^{-1}$. -/
@[simp]
theorem projectiveBerezinian_zero_right (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (D : Module.End R P₁) (hD : IsUnit D) :
    projectiveBerezinian A B 0 D hD =
      projectiveDet A * (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R) := by
  rw [projectiveBerezinian_def, comp_zero, comp_zero, sub_zero]

/-- **Triangular parity inversion ($B = 0$).** -/
theorem projectiveBerezinian_swap_mul_zero_left (A : Module.End R P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (hA : IsUnit A) (hD : IsUnit D) :
    projectiveBerezinian D C 0 A hA * projectiveBerezinian A 0 C D hD = 1 := by
  rw [projectiveBerezinian_zero_right, projectiveBerezinian_zero_left]
  calc
    projectiveDet D * (↑(((isUnit_iff_isUnit_projectiveDet A).mp hA).unit⁻¹) : R) *
        (projectiveDet A * (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R))
        = projectiveDet D *
            ((↑(((isUnit_iff_isUnit_projectiveDet A).mp hA).unit⁻¹) : R) * projectiveDet A) *
            (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : R) := by ring
    _ = 1 := by
      rw [IsUnit.val_inv_mul ((isUnit_iff_isUnit_projectiveDet A).mp hA), mul_one,
        IsUnit.mul_val_inv ((isUnit_iff_isUnit_projectiveDet D).mp hD)]

/-- **Triangular parity inversion ($C = 0$).** -/
theorem projectiveBerezinian_swap_mul_zero_right (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (D : Module.End R P₁) (hA : IsUnit A) (hD : IsUnit D) :
    projectiveBerezinian D 0 B A hA * projectiveBerezinian A B 0 D hD = 1 := by
  rw [mul_comm]; exact projectiveBerezinian_swap_mul_zero_left D B A hD hA

/-- **Left block upper-triangular multiplicativity of the projective Berezinian.** -/
theorem projectiveBerezinian_mul_upper (G₀ A : Module.End R P₀) (X B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (G₁ D : Module.End R P₁) (hG₁ : IsUnit G₁) (hD : IsUnit D) :
    projectiveBerezinian (G₀ ∘ₗ A + X ∘ₗ C) (G₀ ∘ₗ B + X ∘ₗ D) (G₁ ∘ₗ C) (G₁ ∘ₗ D)
        (hG₁.mul hD) =
      projectiveBerezinian G₀ X 0 G₁ hG₁ * projectiveBerezinian A B C D hD := by
  have hschur : (G₀ ∘ₗ A + X ∘ₗ C) -
      (G₀ ∘ₗ B + X ∘ₗ D) ∘ₗ (↑((hG₁.mul hD).unit⁻¹) : Module.End R P₁) ∘ₗ (G₁ ∘ₗ C) =
      G₀ ∘ₗ (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) := by
    have hd : D ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) = .id := hD.mul_val_inv
    have hg : (↑(hG₁.unit⁻¹) : Module.End R P₁) ∘ₗ G₁ = .id := hG₁.val_inv_mul
    rw [coe_unit_inv_comp_end hG₁ hD]
    refine LinearMap.ext fun x₀ ↦ ?_
    have hx₁ : (↑(hG₁.unit⁻¹) : Module.End R P₁) (G₁ (C x₀)) = C x₀ := congr($hg (C x₀))
    have hx₂ : D ((↑(hD.unit⁻¹) : Module.End R P₁) (C x₀)) = C x₀ := congr($hd (C x₀))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, comp_apply, hx₁, hx₂, map_sub]; abel
  have hG₁_det := (isUnit_iff_isUnit_projectiveDet G₁).mp hG₁
  have hD_det := (isUnit_iff_isUnit_projectiveDet D).mp hD
  refine (hG₁_det.mul hD_det).mul_right_cancel ?_
  rw [← projectiveDet_comp, projectiveBerezinian_mul_projectiveDet_eq_schur, hschur,
    projectiveDet_comp, projectiveDet_comp, projectiveBerezinian_zero_right,
    projectiveBerezinian_def]
  calc
    projectiveDet G₀ * projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C)
        = (projectiveDet G₀ * (↑(hG₁_det.unit⁻¹) : R) * projectiveDet G₁) *
            (projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) *
              (↑(hD_det.unit⁻¹) : R) * projectiveDet D) := by
          rw [mul_assoc (projectiveDet G₀), IsUnit.val_inv_mul hG₁_det, mul_one,
            mul_assoc (projectiveDet _), IsUnit.val_inv_mul hD_det, mul_one]
    _ = _ := by ring

/-- Composite-operator form of `LinearMap.projectiveBerezinian_mul_upper`. -/
theorem projectiveBerezinian_comp_upper (G₀ A : Module.End R P₀) (X B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (G₁ D : Module.End R P₁) (hG₁ : IsUnit G₁) (hD : IsUnit D)
    (hK₂₂ : IsUnit (snd R P₀ P₁ ∘ₗ (prodBlockEnd G₀ X 0 G₁ ∘ₗ prodBlockEnd A B C D) ∘ₗ
      inr R P₀ P₁) := by
        rw [show snd R P₀ P₁ ∘ₗ (prodBlockEnd G₀ X 0 G₁ ∘ₗ prodBlockEnd A B C D) ∘ₗ
          inr R P₀ P₁ = G₁ ∘ₗ D from LinearMap.ext fun _ ↦ by simp]; exact hG₁.mul hD) :
    let K := prodBlockEnd G₀ X 0 G₁ ∘ₗ prodBlockEnd A B C D
    projectiveBerezinian (fst R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁) (fst R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁)
        (snd R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁) (snd R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁) hK₂₂ =
      projectiveBerezinian G₀ X 0 G₁ hG₁ * projectiveBerezinian A B C D hD := by
  intro K
  have h₁₁ : fst R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁ = G₀ ∘ₗ A + X ∘ₗ C := LinearMap.ext fun _ ↦ by simp [K]
  have h₁₂ : fst R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁ = G₀ ∘ₗ B + X ∘ₗ D := LinearMap.ext fun _ ↦ by simp [K]
  have h₂₁ : snd R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁ = G₁ ∘ₗ C := LinearMap.ext fun _ ↦ by simp [K]
  have h₂₂ : snd R P₀ P₁ ∘ₗ (prodBlockEnd G₀ X 0 G₁ ∘ₗ prodBlockEnd A B C D) ∘ₗ inr R P₀ P₁ =
      G₁ ∘ₗ D := LinearMap.ext fun _ ↦ by simp
  rw [h₁₁, h₁₂, h₂₁]
  change projectiveBerezinian (G₀ ∘ₗ A + X ∘ₗ C) (G₀ ∘ₗ B + X ∘ₗ D) (G₁ ∘ₗ C)
    (snd R P₀ P₁ ∘ₗ (prodBlockEnd G₀ X 0 G₁ ∘ₗ prodBlockEnd A B C D) ∘ₗ inr R P₀ P₁) hK₂₂ = _
  revert hK₂₂; rw [h₂₂]; intro hK₂₂
  exact projectiveBerezinian_mul_upper G₀ A X B C G₁ D hG₁ hD

/-- **Right block lower-triangular multiplicativity of the projective Berezinian.** -/
theorem projectiveBerezinian_mul_lower (A H₀ : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C Y : P₀ →ₗ[R] P₁) (D H₁ : Module.End R P₁) (hD : IsUnit D) (hH₁ : IsUnit H₁) :
    projectiveBerezinian (A ∘ₗ H₀ + B ∘ₗ Y) (B ∘ₗ H₁) (C ∘ₗ H₀ + D ∘ₗ Y) (D ∘ₗ H₁)
        (hD.mul hH₁) =
      projectiveBerezinian A B C D hD * projectiveBerezinian H₀ 0 Y H₁ hH₁ := by
  have hschur : (A ∘ₗ H₀ + B ∘ₗ Y) -
      (B ∘ₗ H₁) ∘ₗ (↑((hD.mul hH₁).unit⁻¹) : Module.End R P₁) ∘ₗ (C ∘ₗ H₀ + D ∘ₗ Y) =
      (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) ∘ₗ H₀ := by
    have hh : H₁ ∘ₗ (↑(hH₁.unit⁻¹) : Module.End R P₁) = .id := hH₁.mul_val_inv
    have hd : (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ D = .id := hD.val_inv_mul
    rw [coe_unit_inv_comp_end hD hH₁]
    refine LinearMap.ext fun x₀ ↦ ?_
    have hx₁ : ∀ z, H₁ ((↑(hH₁.unit⁻¹) : Module.End R P₁) z) = z := fun z ↦ congr($hh z)
    have hx₂ : (↑(hD.unit⁻¹) : Module.End R P₁) (D (Y x₀)) = Y x₀ := congr($hd (Y x₀))
    simp only [LinearMap.sub_apply, LinearMap.add_apply, comp_apply, map_add, hx₁, hx₂]; abel
  have hD_det := (isUnit_iff_isUnit_projectiveDet D).mp hD
  have hH₁_det := (isUnit_iff_isUnit_projectiveDet H₁).mp hH₁
  refine (hD_det.mul hH₁_det).mul_right_cancel ?_
  rw [← projectiveDet_comp, projectiveBerezinian_mul_projectiveDet_eq_schur, hschur,
    projectiveDet_comp, projectiveDet_comp, projectiveBerezinian_zero_left,
    projectiveBerezinian_def]
  calc
    projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) * projectiveDet H₀
        = (projectiveDet (A - B ∘ₗ (↑(hD.unit⁻¹) : Module.End R P₁) ∘ₗ C) *
            (↑(hD_det.unit⁻¹) : R) * projectiveDet D) *
          (projectiveDet H₀ * (↑(hH₁_det.unit⁻¹) : R) * projectiveDet H₁) := by
          rw [mul_assoc (projectiveDet _), IsUnit.val_inv_mul hD_det, mul_one,
            mul_assoc (projectiveDet H₀), IsUnit.val_inv_mul hH₁_det, mul_one]
    _ = _ := by ring

/-- Composite-operator form of `LinearMap.projectiveBerezinian_mul_lower`. -/
theorem projectiveBerezinian_comp_lower (A H₀ : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C Y : P₀ →ₗ[R] P₁) (D H₁ : Module.End R P₁) (hD : IsUnit D) (hH₁ : IsUnit H₁)
    (hK₂₂ : IsUnit (snd R P₀ P₁ ∘ₗ (prodBlockEnd A B C D ∘ₗ prodBlockEnd H₀ 0 Y H₁) ∘ₗ
      inr R P₀ P₁) := by
        rw [show snd R P₀ P₁ ∘ₗ (prodBlockEnd A B C D ∘ₗ prodBlockEnd H₀ 0 Y H₁) ∘ₗ
          inr R P₀ P₁ = D ∘ₗ H₁ from LinearMap.ext fun _ ↦ by simp]; exact hD.mul hH₁) :
    let K := prodBlockEnd A B C D ∘ₗ prodBlockEnd H₀ 0 Y H₁
    projectiveBerezinian (fst R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁) (fst R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁)
        (snd R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁) (snd R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁) hK₂₂ =
      projectiveBerezinian A B C D hD * projectiveBerezinian H₀ 0 Y H₁ hH₁ := by
  intro K
  have h₁₁ : fst R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁ = A ∘ₗ H₀ + B ∘ₗ Y := LinearMap.ext fun _ ↦ by simp [K]
  have h₁₂ : fst R P₀ P₁ ∘ₗ K ∘ₗ inr R P₀ P₁ = B ∘ₗ H₁ := LinearMap.ext fun _ ↦ by simp [K]
  have h₂₁ : snd R P₀ P₁ ∘ₗ K ∘ₗ inl R P₀ P₁ = C ∘ₗ H₀ + D ∘ₗ Y := LinearMap.ext fun _ ↦ by simp [K]
  have h₂₂ : snd R P₀ P₁ ∘ₗ (prodBlockEnd A B C D ∘ₗ prodBlockEnd H₀ 0 Y H₁) ∘ₗ inr R P₀ P₁ =
      D ∘ₗ H₁ := LinearMap.ext fun _ ↦ by simp
  rw [h₁₁, h₁₂, h₂₁]
  change projectiveBerezinian (A ∘ₗ H₀ + B ∘ₗ Y) (B ∘ₗ H₁) (C ∘ₗ H₀ + D ∘ₗ Y)
    (snd R P₀ P₁ ∘ₗ (prodBlockEnd A B C D ∘ₗ prodBlockEnd H₀ 0 Y H₁) ∘ₗ inr R P₀ P₁) hK₂₂ = _
  revert hK₂₂; rw [h₂₂]; intro hK₂₂
  exact projectiveBerezinian_mul_lower A H₀ B C Y D H₁ hD hH₁

end ProjectiveBerezinian

section CoordinateBridge

variable {I₀ I₁ R : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [CommRing R]

/-- On coordinate modules $P_0 = (I_0 \to R)$ and $P_1 = (I_1 \to R)$,
`LinearMap.projectiveBerezinian` on `Matrix.toLin'` agrees with `Matrix.berezinian`. -/
theorem projectiveBerezinian_toLin' (A : Matrix I₀ I₀ R) (B : Matrix I₀ I₁ R)
    (C : Matrix I₁ I₀ R) (D : Matrix I₁ I₁ R) (hD : IsUnit D)
    (hD_lin : IsUnit (Matrix.toLin' D) :=
      hD.map (Matrix.toLinAlgEquiv' (R := R) (n := I₁)).toMonoidHom) :
    projectiveBerezinian (Matrix.toLin' A) (Matrix.toLin' B) (Matrix.toLin' C)
        (Matrix.toLin' D) hD_lin =
      Matrix.berezinian A B C D hD := by
  have hinv_lin : (↑(hD_lin.unit⁻¹) : Module.End R (I₁ → R)) =
      Matrix.toLin' (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_; rw [IsUnit.unit_spec]
    change Matrix.toLin' D ∘ₗ Matrix.toLin' (↑(hD.unit⁻¹) : Matrix I₁ I₁ R) = 1
    rw [← Matrix.toLin'_mul, IsUnit.mul_val_inv hD, Matrix.toLin'_one]; rfl
  refine ((Matrix.isUnit_iff_isUnit_det D).mp hD).mul_right_cancel ?_
  rw [Matrix.berezinian_mul_det_eq_det_schur, projectiveBerezinian_def, mul_assoc]
  have hdetD : projectiveDet (Matrix.toLin' D) = D.det := by rw [projectiveDet_eq_det, det_toLin']
  rw [← hdetD, IsUnit.val_inv_mul ((isUnit_iff_isUnit_projectiveDet _).mp hD_lin), mul_one,
    hinv_lin, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_sub,
    projectiveDet_eq_det, det_toLin', Matrix.mul_assoc]

/-- Dual coordinate-module bridge: `Matrix.berezinian` of `LinearMap.toMatrix'` equals
`LinearMap.projectiveBerezinian` on $(I_0 \to R) \times (I_1 \to R)$. -/
theorem berezinian_toMatrix' (A : Module.End R (I₀ → R)) (B : (I₁ → R) →ₗ[R] (I₀ → R))
    (C : (I₀ → R) →ₗ[R] (I₁ → R)) (D : Module.End R (I₁ → R)) (hD : IsUnit D)
    (hD_mat : IsUnit (toMatrix' D) :=
      hD.map (toMatrixAlgEquiv' (R := R) (n := I₁)).toMonoidHom) :
    Matrix.berezinian (toMatrix' A) (toMatrix' B) (toMatrix' C) (toMatrix' D) hD_mat =
      projectiveBerezinian A B C D hD := by
  have h := projectiveBerezinian_toLin' (toMatrix' A) (toMatrix' B) (toMatrix' C) (toMatrix' D)
    hD_mat (by simpa using hD)
  simpa using h.symm

end CoordinateBridge

section NonFreeProjectiveWitness

private lemma projectiveDet_span_one_zero_ratProd_smul (c : ℚ × ℚ) :
    projectiveDet (c • (id : Module.End (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))}))) =
      (c.1, 1) := by
  let P₀ := Ideal.span {((1 : ℚ), (0 : ℚ))}
  let gen : P₀ := ⟨((1 : ℚ), (0 : ℚ)), Ideal.subset_span rfl⟩
  let π := toSpanSingleton (ℚ × ℚ) P₀ gen
  let σ := P₀.subtype
  have hcomp : π ∘ₗ σ = id := by
    refine LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext ?_
    obtain ⟨⟨r, s⟩, hrs⟩ := Ideal.mem_span_singleton'.mp hxy
    have hxy0 : y = 0 := by
      have := congrArg Prod.snd hrs
      simpa using this.symm
    ext <;> simp [π, σ, gen, hxy0]
  have hsplit : σ ∘ₗ (c • (id : Module.End (ℚ × ℚ) P₀)) ∘ₗ π + (1 - σ ∘ₗ π) =
      (c.1, (1 : ℚ)) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ)) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    ext <;> simp [π, σ, gen, mul_comm]
  rw [projectiveDet_eq_det_of_comp_eq_id π σ hcomp, hsplit,
    det_smul, det_id, Module.finrank_self, pow_one, mul_one]

private lemma projectiveDet_span_zero_one_ratProd_smul (c : ℚ × ℚ) :
    projectiveDet (c • (id : Module.End (ℚ × ℚ) (Ideal.span {((0 : ℚ), (1 : ℚ))}))) =
      (1, c.2) := by
  let P₁ := Ideal.span {((0 : ℚ), (1 : ℚ))}
  let gen : P₁ := ⟨((0 : ℚ), (1 : ℚ)), Ideal.subset_span rfl⟩
  let π := toSpanSingleton (ℚ × ℚ) P₁ gen
  let σ := P₁.subtype
  have hcomp : π ∘ₗ σ = id := by
    refine LinearMap.ext fun ⟨⟨x, y⟩, hxy⟩ ↦ Subtype.ext ?_
    obtain ⟨⟨r, s⟩, hrs⟩ := Ideal.mem_span_singleton'.mp hxy
    have hxy0 : x = 0 := by
      have := congrArg Prod.fst hrs
      simpa using this.symm
    ext <;> simp [π, σ, gen, hxy0]
  have hsplit : σ ∘ₗ (c • (id : Module.End (ℚ × ℚ) P₁)) ∘ₗ π + (1 - σ ∘ₗ π) =
      ((1 : ℚ), c.2) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ)) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    ext <;> simp [π, σ, gen, mul_comm]
  rw [projectiveDet_eq_det_of_comp_eq_id π σ hcomp, hsplit,
    det_smul, det_id, Module.finrank_self, pow_one, mul_one]

/-- Non-free projective Berezinian witness on $\mathbb{Q} \times \mathbb{Q}$: taking
$P_0 = \mathrm{Ideal.span}\{(1, 0)\}$ and $P_1 = \mathrm{Ideal.span}\{(0, 1)\}$ (both finitely
generated projective yet non-free over $\mathbb{Q} \times \mathbb{Q}$), scaling $P_0$ by
$(2, 1)$ and $P_1$ by $(1, 3)$ yields an invertible block operator whose projective Berezinian
equals $(2, 1/3) \ne 1$ and satisfies inverse-block parity duality. -/
theorem projectiveBerezinian_ratProd_nonFree_witness :
    let P₀ := Ideal.span {((1 : ℚ), (0 : ℚ))}
    let P₁ := Ideal.span {((0 : ℚ), (1 : ℚ))}
    let A : Module.End (ℚ × ℚ) P₀ := ((2 : ℚ), (1 : ℚ)) • id
    let D : Module.End (ℚ × ℚ) P₁ := ((1 : ℚ), (3 : ℚ)) • id
    have hA : IsUnit A :=
      ⟨⟨A, ((1 / 2 : ℚ), (1 : ℚ)) • id,
        LinearMap.ext fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp [A]) (by simp [A])),
        LinearMap.ext fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp [A]) (by simp [A]))⟩, rfl⟩
    have hD : IsUnit D :=
      ⟨⟨D, ((1 : ℚ), (1 / 3 : ℚ)) • id,
        LinearMap.ext fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp [D]) (by simp [D])),
        LinearMap.ext fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by simp [D]) (by simp [D]))⟩, rfl⟩
    ¬ Module.Free (ℚ × ℚ) P₀ ∧ ¬ Module.Free (ℚ × ℚ) P₁ ∧
      projectiveBerezinian A 0 0 D hD = ((2 : ℚ), (1 / 3 : ℚ)) ∧
      IsUnit (prodBlockEnd A (0 : P₁ →ₗ[ℚ × ℚ] P₀) (0 : P₀ →ₗ[ℚ × ℚ] P₁) D) ∧
      projectiveBerezinian D 0 0 A hA * projectiveBerezinian A 0 0 D hD = 1 := by
  intro P₀ P₁ A D hA hD
  have hdetA : projectiveDet A = ((2 : ℚ), (1 : ℚ)) :=
    projectiveDet_span_one_zero_ratProd_smul ((2 : ℚ), (1 : ℚ))
  have hdetD : projectiveDet D = ((1 : ℚ), (3 : ℚ)) :=
    projectiveDet_span_zero_one_ratProd_smul ((1 : ℚ), (3 : ℚ))
  have hinvD : (↑(((isUnit_iff_isUnit_projectiveDet D).mp hD).unit⁻¹) : ℚ × ℚ) =
      ((1 : ℚ), (1 / 3 : ℚ)) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [IsUnit.unit_spec, hdetD]
    ext <;> norm_num
  have hber : projectiveBerezinian A 0 0 D hD = ((2 : ℚ), (1 / 3 : ℚ)) := by
    rw [projectiveBerezinian_zero_left, hdetA, hinvD]
    ext <;> norm_num
  have hunit : IsUnit (prodBlockEnd A (0 : P₁ →ₗ[ℚ × ℚ] P₀) (0 : P₀ →ₗ[ℚ × ℚ] P₁) D) := by
    rw [isUnit_prodBlockEnd_iff_projectiveBerezinian A 0 0 D hD, hber]
    refine ⟨⟨((2 : ℚ), (1 / 3 : ℚ)), ((1 / 2 : ℚ), (3 : ℚ)), ?_, ?_⟩, rfl⟩ <;>
      ext <;> norm_num
  exact ⟨not_free_span_one_zero_ratProd, not_free_span_zero_one_ratProd, hber, hunit,
    projectiveBerezinian_swap_mul_zero_left A 0 D hA hD⟩

end NonFreeProjectiveWitness

end LinearMap
