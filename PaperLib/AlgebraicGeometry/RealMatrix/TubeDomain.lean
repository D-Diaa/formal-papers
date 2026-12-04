module

public import PaperLib.AlgebraicGeometry.RealMatrix.Orthogonal

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signature-`(2, ρ)` Identity Component and Hermitian Tube Domain

This module develops the real and complexified standard indefinite bilinear pairings of signature
`(p, q)`, the algebraic characterization of the identity component `SO^∘(2, ρ) ≤ SO(2, ρ)(ℝ)`, the
convex open Hermitian symmetric tube domain `T_ρ` (`ρ ≥ 1`), its quadratic period embedding into
the signature-`(2, ρ)` quadric, and the continuous action of `SO^∘(2, ρ)` on `T_ρ` together with
its nonvanishing `ℂˣ`-valued automorphy cocycle `j_z(g)`.

## Main declarations

* `RealMatrix.indefiniteBilin`, `RealMatrix.indefiniteBilinC`: standard signature-`(p, q)` real
  and complexified bilinear pairings specializing on the diagonal to `RealMatrix.indefiniteQuadForm`
  and preserved by `RealMatrix.specialOrthogonalPQ p q`.
* `RealMatrix.posBlock`, `RealMatrix.so2RhoPos`: the upper-left `2 × 2` positive-definite block
  and the identity component `SO^∘(2, ρ) ≤ SO(2, ρ)(ℝ)` defined by `0 < (posBlock ρ g).det`.
* `RealMatrix.posDet`, `RealMatrix.isotropicW0`, `RealMatrix.lorentzWeight`,
  `RealMatrix.lorentzQuad`, `RealMatrix.lorentzBilinC`, `RealMatrix.tubeDomainSet`,
  `RealMatrix.TubeDomain2Rho`, `RealMatrix.baseTubeDomain`, `RealMatrix.tubeToPeriod`: the convex
  open tube domain `T_ρ` and its quadratic period embedding.
* `RealMatrix.periodAction`, `RealMatrix.automorphyCocycle`, `RealMatrix.tubeAction`,
  `RealMatrix.automorphyCocycle_mul`: the `SO^∘(2, ρ)` action on `T_ρ` and its automorphy cocycle.
-/

@[expose] public section

namespace RealMatrix

open Matrix Complex

/-! ## Signature-`(p, q)` Real and Complex Bilinear Pairings -/

section BilinearForms

/-- Standard signature-`(p, q)` real symmetric bilinear pairing
`⟨x, y⟩ = ∑ i : Fin p, x i * y i - ∑ j : Fin q, x (p + j) * y (p + j)`. -/
def indefiniteBilin (p q : ℕ) (x y : Fin (p + q) → ℝ) : ℝ :=
  ∑ i : Fin (p + q), signatureDiagWeights p q i * (x i * y i)

lemma indefiniteBilin_def (p q : ℕ) (x y : Fin (p + q) → ℝ) :
    indefiniteBilin p q x y = ∑ i : Fin (p + q), signatureDiagWeights p q i * (x i * y i) := rfl

theorem indefiniteBilin_self (p q : ℕ) (x : Fin (p + q) → ℝ) :
    indefiniteBilin p q x x =
      indefiniteQuadForm (fun _ : Fin p ↦ 1) (fun _ : Fin q ↦ 1) x := by
  simp only [indefiniteBilin_def, indefiniteQuadForm_def, signatureDiagWeights_def, sq]

theorem indefiniteBilin_symm (p q : ℕ) (x y : Fin (p + q) → ℝ) :
    indefiniteBilin p q x y = indefiniteBilin p q y x :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem indefiniteBilin_eq_dotProduct (p q : ℕ) (x y : Fin (p + q) → ℝ) :
    indefiniteBilin p q x y =
      dotProduct x ((Matrix.diagonal (signatureDiagWeights p q)).mulVec y) := by
  simp only [indefiniteBilin_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Elements of `SO(p, q)(ℝ)` preserve `indefiniteBilin p q`. -/
theorem indefiniteBilin_mulVec_of_mem {p q : ℕ} {g : GL (Fin (p + q)) ℝ}
    (hg : g ∈ specialOrthogonalPQ p q) (x y : Fin (p + q) → ℝ) :
    indefiniteBilin p q ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ x)
      ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) *ᵥ y) = indefiniteBilin p q x y := by
  rw [indefiniteBilin_eq_dotProduct, indefiniteBilin_eq_dotProduct, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    (mem_specialOrthogonalPQ_iff.1 hg).1]

/-- Complex-bilinear extension of `indefiniteBilin p q` to `Fin (p + q) → ℂ`. -/
def indefiniteBilinC (p q : ℕ) (v w : Fin (p + q) → ℂ) : ℂ :=
  ∑ i : Fin (p + q), (signatureDiagWeights p q i : ℂ) * (v i * w i)

lemma indefiniteBilinC_def (p q : ℕ) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q v w =
      ∑ i : Fin (p + q), (signatureDiagWeights p q i : ℂ) * (v i * w i) := rfl

theorem indefiniteBilinC_symm (p q : ℕ) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q v w = indefiniteBilinC p q w v :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem indefiniteBilinC_smul_left (p q : ℕ) (c : ℂ) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q (c • v) w = c * indefiniteBilinC p q v w := by
  simp only [indefiniteBilinC_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] theorem indefiniteBilinC_smul_right (p q : ℕ) (c : ℂ) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q v (c • w) = c * indefiniteBilinC p q v w := by
  rw [indefiniteBilinC_symm, indefiniteBilinC_smul_left, indefiniteBilinC_symm]

theorem indefiniteBilinC_eq_dotProduct (p q : ℕ) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q v w =
      dotProduct v ((Matrix.diagonal fun i ↦ (signatureDiagWeights p q i : ℂ)).mulVec w) := by
  simp only [indefiniteBilinC_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Real matrices in `SO(p, q)(ℝ)` preserve the complexified pairing `indefiniteBilinC p q`. -/
theorem indefiniteBilinC_mulVec_of_mem {p q : ℕ} {g : GL (Fin (p + q)) ℝ}
    (hg : g ∈ specialOrthogonalPQ p q) (v w : Fin (p + q) → ℂ) :
    indefiniteBilinC p q (((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal) *ᵥ v)
      (((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal) *ᵥ w) =
      indefiniteBilinC p q v w := by
  have hmat : ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal)ᵀ *
      Matrix.diagonal (fun i ↦ (signatureDiagWeights p q i : ℂ)) *
      ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal) =
      Matrix.diagonal (fun i ↦ (signatureDiagWeights p q i : ℂ)) := by
    have hmap := congrArg (Matrix.map · (Complex.ofRealHom : ℝ →+* ℂ))
      (mem_specialOrthogonalPQ_iff.1 hg).1
    have hdiag : (Matrix.diagonal (signatureDiagWeights p q)).map (Complex.ofRealHom : ℝ →+* ℂ) =
        Matrix.diagonal fun i ↦ (signatureDiagWeights p q i : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hcoe : ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map (Complex.ofRealHom : ℝ →+* ℂ)) =
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal := rfl
    simpa [Matrix.map_mul, Matrix.transpose_map, hdiag, hcoe] using hmap
  rw [indefiniteBilinC_eq_dotProduct, indefiniteBilinC_eq_dotProduct, Matrix.dotProduct_mulVec,
    Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hmat]

/-- Real matrix multiplication commutes with entrywise complex conjugation. -/
theorem star_realMap_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ) :
    star (A.map Complex.ofReal *ᵥ v) = A.map Complex.ofReal *ᵥ star v := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Real matrices in `SO(p, q)(ℝ)` preserve the indefinite Hermitian pairing `⟨v, v̄⟩`. -/
theorem indefiniteBilinC_conj_mulVec_of_mem {p q : ℕ} {g : GL (Fin (p + q)) ℝ}
    (hg : g ∈ specialOrthogonalPQ p q) (v : Fin (p + q) → ℂ) :
    indefiniteBilinC p q (((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal) *ᵥ v)
      (star (((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ).map Complex.ofReal) *ᵥ v)) =
      indefiniteBilinC p q v (star v) := by
  rw [star_realMap_mulVec, indefiniteBilinC_mulVec_of_mem hg]

end BilinearForms

/-! ## Positive `2 × 2` Block and Identity Component `SO^∘(2, ρ)` -/

section IdentityComponent

/-- Upper-left `2 × 2` positive-definite coordinate block of a `(2 + ρ) × (2 + ρ)` real matrix. -/
def posBlock (ρ : ℕ) (A : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ A (Fin.castAdd ρ i) (Fin.castAdd ρ j)

lemma posBlock_def (ρ : ℕ) (A : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) :
    posBlock ρ A = Matrix.of fun i j ↦ A (Fin.castAdd ρ i) (Fin.castAdd ρ j) := rfl

@[simp, grind =] theorem posBlock_apply (ρ : ℕ) (A : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)
    (i j : Fin 2) : posBlock ρ A i j = A (Fin.castAdd ρ i) (Fin.castAdd ρ j) := rfl

@[simp] theorem posBlock_one (ρ : ℕ) :
    posBlock ρ (1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private def posNegBlock (ρ : ℕ) (A : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) :
    Matrix (Fin 2) (Fin ρ) ℝ :=
  Matrix.of fun i j ↦ A (Fin.castAdd ρ i) (Fin.natAdd 2 j)

private def negPosBlock (ρ : ℕ) (A : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) :
    Matrix (Fin ρ) (Fin 2) ℝ :=
  Matrix.of fun j i ↦ A (Fin.natAdd 2 j) (Fin.castAdd ρ i)

private lemma posBlock_mul (ρ : ℕ) (A B : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) :
    posBlock ρ (A * B) = posBlock ρ A * posBlock ρ B + posNegBlock ρ A * negPosBlock ρ B := by
  ext i j
  simp only [posBlock, posNegBlock, negPosBlock, Matrix.of_apply, Matrix.add_apply,
    Matrix.mul_apply, Fin.sum_univ_add]

private lemma diag_signatureDiagWeights_sq (p q : ℕ) :
    Matrix.diagonal (signatureDiagWeights p q) *
      Matrix.diagonal (signatureDiagWeights p q) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  · simp [hij]

private lemma specialOrthogonalPQ_inv_eq {p q : ℕ} {g : GL (Fin (p + q)) ℝ}
    (hg : g ∈ specialOrthogonalPQ p q) :
    ((g⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) =
      Matrix.diagonal (signatureDiagWeights p q) *
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ *
        Matrix.diagonal (signatureDiagWeights p q) := by
  let J := Matrix.diagonal (signatureDiagWeights p q)
  have hJ2 : J * J = 1 := diag_signatureDiagWeights_sq p q
  have hprod : (J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J) *
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) = 1 := by
    calc (J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J) *
          (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
        = J * ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J *
            (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) := by simp only [Matrix.mul_assoc]
      _ = J * J := by rw [(mem_specialOrthogonalPQ_iff.1 hg).1]
      _ = 1 := hJ2
  calc ((g⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
      = 1 * ((g⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) :=
        (Matrix.one_mul _).symm
    _ = ((J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J) *
          (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)) *
          ((g⁻¹ : GL (Fin (p + q)) ℝ) : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) := by rw [hprod]
    _ = J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J := by
        rw [Matrix.mul_assoc, g.mul_inv, Matrix.mul_one]

private lemma specialOrthogonalPQ_mul_diag_transpose {p q : ℕ} {g : GL (Fin (p + q)) ℝ}
    (hg : g ∈ specialOrthogonalPQ p q) :
    (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * Matrix.diagonal (signatureDiagWeights p q) *
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ = Matrix.diagonal (signatureDiagWeights p q) := by
  let J := Matrix.diagonal (signatureDiagWeights p q)
  have hJ2 : J * J = 1 := diag_signatureDiagWeights_sq p q
  have hJT : Jᵀ = J := Matrix.diagonal_transpose _
  have hinv := (mem_specialOrthogonalPQ_iff.1 (inv_mem hg)).1
  rw [specialOrthogonalPQ_inv_eq hg] at hinv
  have hmid : J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * J *
      (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J = J := by
    simpa [J, hJT, Matrix.transpose_mul, Matrix.mul_assoc, hJ2] using hinv
  calc (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * J *
        (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ
      = (J * J) * ((g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * J *
          (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ) * (J * J) := by
        rw [hJ2, Matrix.one_mul, Matrix.mul_one]
    _ = J * (J * (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ) * J *
          (g : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ᵀ * J) * J := by
        simp only [Matrix.mul_assoc]
    _ = J * J * J := by rw [hmid]
    _ = J := by rw [hJ2, Matrix.one_mul]

private lemma posBlock_inv_eq_transpose {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ}
    (hg : g ∈ specialOrthogonalPQ 2 ρ) :
    posBlock ρ ((g⁻¹ : GL (Fin (2 + ρ)) ℝ) : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) =
      (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ))ᵀ := by
  ext i j
  rw [posBlock_apply, specialOrthogonalPQ_inv_eq hg]
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma posBlock_mul_transpose_eq {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ}
    (hg : g ∈ specialOrthogonalPQ 2 ρ) :
    posBlock ρ g * (posBlock ρ g)ᵀ = 1 + posNegBlock ρ g * (posNegBlock ρ g)ᵀ := by
  have h := specialOrthogonalPQ_mul_diag_transpose hg
  ext i j
  have hij := congrFun (congrFun h (Fin.castAdd ρ i)) (Fin.castAdd ρ j)
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_add] at hij
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, signatureDiagWeights_castAdd,
    signatureDiagWeights_natAdd, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib,
    Matrix.diagonal_apply, Fin.castAdd_inj] at hij
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, posBlock_apply,
    posNegBlock, Matrix.of_apply, Matrix.one_apply]
  linarith

private lemma transpose_posBlock_mul_eq {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ}
    (hg : g ∈ specialOrthogonalPQ 2 ρ) :
    (posBlock ρ g)ᵀ * posBlock ρ g = 1 + (negPosBlock ρ g)ᵀ * negPosBlock ρ g := by
  have h := (mem_specialOrthogonalPQ_iff.1 hg).1
  ext i j
  have hij := congrFun (congrFun h (Fin.castAdd ρ i)) (Fin.castAdd ρ j)
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_add] at hij
  simp only [Matrix.diagonal_mul, Matrix.transpose_apply, signatureDiagWeights_castAdd,
    signatureDiagWeights_natAdd, one_mul, neg_mul, mul_neg, Finset.sum_neg_distrib,
    Matrix.diagonal_apply, Fin.castAdd_inj] at hij
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, posBlock_apply,
    negPosBlock, Matrix.of_apply, Matrix.one_apply]
  linarith

/-- For any `g ∈ SO(2, ρ)(ℝ)`, the `2 × 2` positive block satisfies
`1 ≤ (det (posBlock ρ g)) ^ 2`. -/
theorem one_le_sq_det_posBlock_of_mem {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ}
    (hg : g ∈ specialOrthogonalPQ 2 ρ) :
    1 ≤ (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (negPosBlock ρ g)ᵀ * negPosBlock ρ g
  have hdet : (posBlock ρ g).det ^ 2 = M.det := by
    rw [show M = (posBlock ρ g)ᵀ * posBlock ρ g from (transpose_posBlock_mul_eq hg).symm,
      Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet, Matrix.det_fin_two]
  set c0 : Fin ρ → ℝ := fun k ↦ negPosBlock ρ g k 0
  set c1 : Fin ρ → ℝ := fun k ↦ negPosBlock ρ g k 1
  have hcs : (∑ k : Fin ρ, c0 k * c1 k) ^ 2 ≤
      (∑ k : Fin ρ, c0 k ^ 2) * (∑ k : Fin ρ, c1 k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c0 c1
  have h00 : M 0 0 = 1 + ∑ k : Fin ρ, c0 k ^ 2 := by simp [M, Matrix.mul_apply, c0, sq]
  have h11 : M 1 1 = 1 + ∑ k : Fin ρ, c1 k ^ 2 := by simp [M, Matrix.mul_apply, c1, sq]
  have h01 : M 0 1 = ∑ k : Fin ρ, c0 k * c1 k := by simp [M, Matrix.mul_apply, c0, c1]
  have h10 : M 1 0 = ∑ k : Fin ρ, c0 k * c1 k := by
    simp only [M, Matrix.add_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add,
      Matrix.mul_apply, Matrix.transpose_apply, c0, c1]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h00, h11, h01, h10]
  have hsum0 : 0 ≤ ∑ k : Fin ρ, c0 k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum1 : 0 ≤ ∑ k : Fin ρ, c1 k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Sign-preservation lemma for `2 × 2` block products `A * P + B * C` when `A * Aᵀ = I + B * Bᵀ`
and `P` strictly dominates `C` in Euclidean norm on nonzero vectors. -/
private lemma det_add_mul_same_sign {ρ : ℕ}
    {A P : Matrix (Fin 2) (Fin 2) ℝ} {B : Matrix (Fin 2) (Fin ρ) ℝ} {C : Matrix (Fin ρ) (Fin 2) ℝ}
    (hA : A * Aᵀ = 1 + B * Bᵀ)
    (hP : ∀ u : Fin 2 → ℝ, u ≠ 0 → ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 < ∑ i : Fin 2, (P *ᵥ u) i ^ 2) :
    0 < (A * P + B * C).det * (A.det * P.det) := by
  have hsum_pos : ∀ {n : ℕ} (v : Fin n → ℝ), v ≠ 0 → 0 < ∑ i : Fin n, v i ^ 2 := fun v hv ↦ by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hAT_norm : ∀ z : Fin 2 → ℝ,
      ∑ i : Fin 2, (Aᵀ *ᵥ z) i ^ 2 = (∑ i : Fin 2, z i ^ 2) + ∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2 := by
    intro z
    have hdot : dotProduct z ((A * Aᵀ) *ᵥ z) = dotProduct z ((1 + B * Bᵀ) *ᵥ z) := by rw [hA]
    have hL : dotProduct z ((A * Aᵀ) *ᵥ z) = ∑ i : Fin 2, (Aᵀ *ᵥ z) i ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, sq]
    have hR : dotProduct z ((1 + B * Bᵀ) *ᵥ z) =
        (∑ i : Fin 2, z i ^ 2) + ∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, sq]
    linarith
  have hAdet : A.det ≠ 0 := by
    intro h0
    have hAT0 : Aᵀ.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨z, hz0, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hAT0
    have hnorm := hAT_norm z; rw [hAz] at hnorm
    have h0sum : ∑ i : Fin 2, ((0 : Fin 2 → ℝ) i) ^ 2 = 0 := by simp
    rw [h0sum] at hnorm
    have hpos := hsum_pos z hz0
    have hBnn : 0 ≤ ∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hPdet : P.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hPu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hlt := hP u hu0; rw [hPu] at hlt
    have hCnn : 0 ≤ ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp at hlt; linarith
  let f : ℝ → ℝ := fun t ↦ (A * P + t • (B * C)).det
  have hf_cont : Continuous f := by
    have heq : f = fun t ↦
        ((A * P) 0 0 + t * (B * C) 0 0) * ((A * P) 1 1 + t * (B * C) 1 1) -
          ((A * P) 0 1 + t * (B * C) 0 1) * ((A * P) 1 0 + t * (B * C) 1 0) := by
      ext t; simp [f, Matrix.det_fin_two]
    rw [heq]; fun_prop
  have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
    intro t ht hft
    obtain ⟨u, hu0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hft
    set w : Fin 2 → ℝ := P *ᵥ u
    have hC_lt_w : ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 < ∑ i : Fin 2, w i ^ 2 := hP u hu0
    have hw_pos : 0 < ∑ i : Fin 2, w i ^ 2 :=
      lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC_lt_w
    have hAT_unit : IsUnit Aᵀ.det := isUnit_iff_ne_zero.2 (by rwa [Matrix.det_transpose])
    let z : Fin 2 → ℝ := Aᵀ⁻¹ *ᵥ w
    have hAz : Aᵀ *ᵥ z = w := by
      simp [z, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT_unit]
    have hz_ne : z ≠ 0 := fun hz0 ↦ by
      rw [hz0, Matrix.mulVec_zero] at hAz; rw [← hAz] at hw_pos; simp at hw_pos
    have hBz_lt_w : ∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2 < ∑ i : Fin 2, w i ^ 2 := by
      have hn := hAT_norm z; rw [hAz] at hn; linarith [hsum_pos z hz_ne]
    have hdotA : dotProduct z (A *ᵥ w) = ∑ i : Fin 2, w i ^ 2 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAz]; simp [dotProduct, sq]
    have hdotB : dotProduct z (B *ᵥ (C *ᵥ u)) = dotProduct (Bᵀ *ᵥ z) (C *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hdot0 : dotProduct z ((A * P + t • (B * C)) *ᵥ u) = 0 := by rw [hker, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdotA, hdotB] at hdot0
    have hcs : (dotProduct (Bᵀ *ᵥ z) (C *ᵥ u)) ^ 2 ≤
        (∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2) * (∑ j : Fin ρ, (C *ᵥ u) j ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Bᵀ *ᵥ z) (C *ᵥ u)
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    have hsq_eq : (∑ i : Fin 2, w i ^ 2) ^ 2 =
        t ^ 2 * (dotProduct (Bᵀ *ᵥ z) (C *ᵥ u)) ^ 2 := by
      have heq : ∑ i : Fin 2, w i ^ 2 = -(t * dotProduct (Bᵀ *ᵥ z) (C *ᵥ u)) := by linarith
      rw [heq]; ring
    have hBnn : 0 ≤ ∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hCnn : 0 ≤ ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hprod_lt : (∑ j : Fin ρ, (Bᵀ *ᵥ z) j ^ 2) * (∑ j : Fin ρ, (C *ᵥ u) j ^ 2) <
        (∑ i : Fin 2, w i ^ 2) ^ 2 := by nlinarith
    have hcs_nn : 0 ≤ (dotProduct (Bᵀ *ᵥ z) (C *ᵥ u)) ^ 2 := sq_nonneg _
    nlinarith
  have hf0 : f 0 = A.det * P.det := by simp [f, Matrix.det_mul]
  have hf1 : f 1 = (A * P + B * C).det := by simp [f]
  have hf0_ne : f 0 ≠ 0 := hf0 ▸ mul_ne_zero hAdet hPdet
  have hf1_ne : f 1 ≠ 0 := hf_ne 1 ⟨zero_le_one, le_rfl⟩
  rw [← hf0, ← hf1]
  by_contra hle; push Not at hle
  have hzero_mem : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne hf0_ne with h0 | h0
    · exact Or.inl ⟨h0.le, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, h0.le⟩
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hf_cont.continuousOn hzero_mem
  exact hf_ne t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht) hft

/-- The identity component `SO^∘(2, ρ) ≤ SO(2, ρ)(ℝ)`, characterized algebraically by positivity of
the upper-left `2 × 2` determinant `(posBlock ρ g).det`. -/
def so2RhoPos (ρ : ℕ) : Subgroup (GL (Fin (2 + ρ)) ℝ) where
  carrier := {g : GL (Fin (2 + ρ)) ℝ |
    g ∈ specialOrthogonalPQ 2 ρ ∧ 0 < (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, ?_⟩
    have hmul : posBlock ρ ((a * b : GL (Fin (2 + ρ)) ℝ) : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) =
        posBlock ρ a * posBlock ρ b + posNegBlock ρ a * negPosBlock ρ b := by
      simpa [Matrix.GeneralLinearGroup.coe_mul] using posBlock_mul ρ a b
    rw [hmul]
    have hPb : ∀ u : Fin 2 → ℝ, u ≠ 0 →
        ∑ j : Fin ρ, (negPosBlock ρ b *ᵥ u) j ^ 2 < ∑ i : Fin 2, (posBlock ρ b *ᵥ u) i ^ 2 := by
      intro u hu0
      have hdot : dotProduct u (((posBlock ρ b)ᵀ * posBlock ρ b) *ᵥ u) =
          dotProduct u ((1 + (negPosBlock ρ b)ᵀ * negPosBlock ρ b) *ᵥ u) := by
        rw [transpose_posBlock_mul_eq hb.1]
      have hL : dotProduct u (((posBlock ρ b)ᵀ * posBlock ρ b) *ᵥ u) =
          ∑ i : Fin 2, (posBlock ρ b *ᵥ u) i ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose]
        simp only [dotProduct, sq]
      have hR : dotProduct u ((1 + (negPosBlock ρ b)ᵀ * negPosBlock ρ b) *ᵥ u) =
          (∑ i : Fin 2, u i ^ 2) + ∑ j : Fin ρ, (negPosBlock ρ b *ᵥ u) j ^ 2 := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        simp only [dotProduct, sq]
      have hupos : 0 < ∑ i : Fin 2, u i ^ 2 := by
        obtain ⟨i, hi⟩ : ∃ i : Fin 2, u i ≠ 0 := by
          by_contra hall; push Not at hall; exact hu0 (funext hall)
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      linarith
    have hsign := det_add_mul_same_sign (posBlock_mul_transpose_eq ha.1) hPb
    have hprod_pos : 0 < (posBlock ρ a).det * (posBlock ρ b).det := mul_pos ha.2 hb.2
    nlinarith
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    rw [posBlock_inv_eq_transpose ha.1, Matrix.det_transpose]; exact ha.2⟩

lemma so2RhoPos_def (ρ : ℕ) :
    (so2RhoPos ρ : Set (GL (Fin (2 + ρ)) ℝ)) =
      {g : GL (Fin (2 + ρ)) ℝ |
        g ∈ specialOrthogonalPQ 2 ρ ∧
          0 < (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det} := rfl

@[simp, grind =] theorem mem_so2RhoPos_iff {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ} :
    g ∈ so2RhoPos ρ ↔
      g ∈ specialOrthogonalPQ 2 ρ ∧
        0 < (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det := Iff.rfl

theorem so2RhoPos_le_specialOrthogonalPQ (ρ : ℕ) : so2RhoPos ρ ≤ specialOrthogonalPQ 2 ρ :=
  fun _ hg ↦ hg.1

/-- For `g ∈ SO^∘(2, ρ)`, the upper-left `2 × 2` determinant is at least `1`. -/
theorem one_le_det_posBlock_of_mem_so2RhoPos {ρ : ℕ} {g : GL (Fin (2 + ρ)) ℝ}
    (hg : g ∈ so2RhoPos ρ) :
    1 ≤ (posBlock ρ (g : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).det := by
  have hsq := one_le_sq_det_posBlock_of_mem hg.1
  have hpos := hg.2
  nlinarith

end IdentityComponent

/-! ## Period Quadric, Tube Domain `T_ρ`, and `SO^∘(2, ρ)` Action -/

section TubeDomain

/-- Orientation determinant `Re(v₀) Im(v₁) - Re(v₁) Im(v₀)` of the positive-block projection of
`v ∈ ℂ^{2 + ρ}`. -/
def posDet (ρ : ℕ) (v : Fin (2 + ρ) → ℂ) : ℝ :=
  (v (Fin.castAdd ρ 0)).re * (v (Fin.castAdd ρ 1)).im -
    (v (Fin.castAdd ρ 1)).re * (v (Fin.castAdd ρ 0)).im

lemma posDet_def (ρ : ℕ) (v : Fin (2 + ρ) → ℂ) :
    posDet ρ v = (v (Fin.castAdd ρ 0)).re * (v (Fin.castAdd ρ 1)).im -
      (v (Fin.castAdd ρ 1)).re * (v (Fin.castAdd ρ 0)).im := rfl

/-- Complex scalar scaling multiplies `posDet` by `‖c‖ ^ 2`. -/
theorem posDet_smul (ρ : ℕ) (c : ℂ) (v : Fin (2 + ρ) → ℂ) :
    posDet ρ (c • v) = ‖c‖ ^ 2 * posDet ρ v := by
  simp only [posDet_def, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Standard real isotropic vector `w₀ = e₀ + e₂` in `ℂ^{2 + ρ}` satisfying `⟨w₀, w₀⟩ = 0`. -/
def isotropicW0 (ρ : ℕ) [NeZero ρ] : Fin (2 + ρ) → ℂ :=
  Fin.addCases (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    (fun j : Fin ρ ↦ if j = 0 then 1 else 0)

lemma isotropicW0_def (ρ : ℕ) [NeZero ρ] :
    isotropicW0 ρ = Fin.addCases (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
      (fun j : Fin ρ ↦ if j = 0 then 1 else 0) := rfl

@[simp] theorem indefiniteBilinC_isotropicW0 (ρ : ℕ) [NeZero ρ] (v : Fin (2 + ρ) → ℂ) :
    indefiniteBilinC 2 ρ v (isotropicW0 ρ) = v (Fin.castAdd ρ 0) - v (Fin.natAdd 2 0) := by
  rw [indefiniteBilinC_def, Fin.sum_univ_add]
  have hL : ∑ i : Fin 2, (signatureDiagWeights 2 ρ (Fin.castAdd ρ i) : ℂ) *
      (v (Fin.castAdd ρ i) * isotropicW0 ρ (Fin.castAdd ρ i)) = v (Fin.castAdd ρ 0) := by
    rw [Fin.sum_univ_two]; simp [isotropicW0]
  have hR : ∑ j : Fin ρ, (signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
      (v (Fin.natAdd 2 j) * isotropicW0 ρ (Fin.natAdd 2 j)) = -v (Fin.natAdd 2 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
    have h0 : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        (signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
          (v (Fin.natAdd 2 j) * isotropicW0 ρ (Fin.natAdd 2 j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [isotropicW0, (Finset.mem_erase.1 hj).1]
    rw [h0, add_zero]; simp [isotropicW0]
  rw [hL, hR, sub_eq_add_neg]

theorem indefiniteBilinC_isotropicW0_self (ρ : ℕ) [NeZero ρ] :
    indefiniteBilinC 2 ρ (isotropicW0 ρ) (isotropicW0 ρ) = 0 := by
  rw [indefiniteBilinC_isotropicW0]; simp [isotropicW0]

/-- Lorentzian signature-`(1, ρ - 1)` weights on `Fin ρ`: `+1` at `0` and `-1` elsewhere. -/
def lorentzWeight (ρ : ℕ) [NeZero ρ] (i : Fin ρ) : ℝ := if i = 0 then 1 else -1

lemma lorentzWeight_def (ρ : ℕ) [NeZero ρ] (i : Fin ρ) :
    lorentzWeight ρ i = if i = 0 then 1 else -1 := rfl

@[simp] theorem lorentzWeight_zero (ρ : ℕ) [NeZero ρ] : lorentzWeight ρ 0 = 1 := by
  simp [lorentzWeight]

theorem lorentzWeight_of_ne_zero {ρ : ℕ} [NeZero ρ] {i : Fin ρ} (hi : i ≠ 0) :
    lorentzWeight ρ i = -1 := by simp [lorentzWeight, hi]

/-- Lorentzian quadratic form `y₀² - ∑_{j ≠ 0} y_j²` on `Fin ρ → ℝ`. -/
def lorentzQuad (ρ : ℕ) [NeZero ρ] (y : Fin ρ → ℝ) : ℝ :=
  ∑ i : Fin ρ, lorentzWeight ρ i * (y i) ^ 2

lemma lorentzQuad_def (ρ : ℕ) [NeZero ρ] (y : Fin ρ → ℝ) :
    lorentzQuad ρ y = ∑ i : Fin ρ, lorentzWeight ρ i * (y i) ^ 2 := rfl

theorem lorentzQuad_split (ρ : ℕ) [NeZero ρ] (y : Fin ρ → ℝ) :
    lorentzQuad ρ y = (y 0) ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), (y j) ^ 2 := by
  rw [lorentzQuad_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
    lorentzWeight_zero, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [lorentzWeight_of_ne_zero (Finset.mem_erase.1 hj).1]; ring

/-- Complex Lorentzian bilinear pairing `z₀ w₀ - ∑_{j ≠ 0} z_j w_j` on `Fin ρ → ℂ`. -/
def lorentzBilinC (ρ : ℕ) [NeZero ρ] (z w : Fin ρ → ℂ) : ℂ :=
  ∑ i : Fin ρ, (lorentzWeight ρ i : ℂ) * (z i * w i)

lemma lorentzBilinC_def (ρ : ℕ) [NeZero ρ] (z w : Fin ρ → ℂ) :
    lorentzBilinC ρ z w = ∑ i : Fin ρ, (lorentzWeight ρ i : ℂ) * (z i * w i) := rfl

/-- The tube domain `T_ρ = {z ∈ ℂ^ρ | Im(z₀) > 0 ∧ Im(z₀)² - ∑_{j ≠ 0} Im(z_j)² > 0}`. -/
def tubeDomainSet (ρ : ℕ) [NeZero ρ] : Set (Fin ρ → ℂ) :=
  {z : Fin ρ → ℂ | 0 < (z 0).im ∧ 0 < lorentzQuad ρ fun i ↦ (z i).im}

lemma tubeDomainSet_def (ρ : ℕ) [NeZero ρ] :
    tubeDomainSet ρ = {z : Fin ρ → ℂ | 0 < (z 0).im ∧ 0 < lorentzQuad ρ fun i ↦ (z i).im} := rfl

@[simp, grind =] theorem mem_tubeDomainSet_iff {ρ : ℕ} [NeZero ρ] {z : Fin ρ → ℂ} :
    z ∈ tubeDomainSet ρ ↔ 0 < (z 0).im ∧ 0 < lorentzQuad ρ fun i ↦ (z i).im := Iff.rfl

/-- `tubeDomainSet ρ` is open in `Fin ρ → ℂ`. -/
theorem isOpen_tubeDomainSet (ρ : ℕ) [NeZero ρ] : IsOpen (tubeDomainSet ρ) := by
  have h1 : IsOpen {z : Fin ρ → ℂ | 0 < (z 0).im} :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))
  have h2 : IsOpen {z : Fin ρ → ℂ | 0 < lorentzQuad ρ fun i ↦ (z i).im} := by
    refine isOpen_lt continuous_const ?_
    simp only [lorentzQuad_def]
    fun_prop
  exact h1.inter h2

/-- `tubeDomainSet ρ` is convex over `ℝ`. -/
theorem convex_tubeDomainSet (ρ : ℕ) [NeZero ρ] : Convex ℝ (tubeDomainSet ρ) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_tubeDomainSet_iff] at hz₁ hz₂ ⊢
  set y₁ : Fin ρ → ℝ := fun i ↦ (z₁ i).im
  set y₂ : Fin ρ → ℝ := fun i ↦ (z₂ i).im
  have hy_eq : (fun i ↦ ((a • z₁ + b • z₂) i).im) = fun i ↦ a * y₁ i + b * y₂ i := by
    ext i; simp [y₁, y₂, Complex.real_smul]
  have hpos0 : 0 < ((a • z₁ + b • z₂) 0).im := by
    rw [show ((a • z₁ + b • z₂) 0).im = a * y₁ 0 + b * y₂ 0 from congrFun hy_eq 0]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa [y₂] using hz₂.1
    · nlinarith [hz₁.1, hz₂.1]
  refine ⟨hpos0, ?_⟩
  rw [hy_eq, lorentzQuad_split]
  have hq1 := hz₁.2; rw [lorentzQuad_split] at hq1
  have hq2 := hz₂.2; rw [lorentzQuad_split] at hq2
  have hcs : (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j * y₂ j) ^ 2 ≤
      (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j ^ 2) *
        (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₂ j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ y₁ y₂
  have hnn1 : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₂ j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j * y₂ j < y₁ 0 * y₂ 0 := by
    nlinarith [mul_pos hz₁.1 hz₂.1]
  have hexpand : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), (a * y₁ j + b * y₂ j) ^ 2 =
      a ^ 2 * (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j ^ 2) +
        b ^ 2 * (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₂ j ^ 2) +
        2 * a * b * (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j * y₂ j) := by
    calc ∑ j ∈ Finset.univ.erase (0 : Fin ρ), (a * y₁ j + b * y₂ j) ^ 2
        = ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
            (a ^ 2 * y₁ j ^ 2 + b ^ 2 * y₂ j ^ 2 + 2 * a * b * (y₁ j * y₂ j)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  have hab_sq : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h12 : 0 < a ^ 2 * (y₁ 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j ^ 2) +
      b ^ 2 * (y₂ 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₂ j ^ 2) := by
    rcases eq_or_lt_of_le (sq_nonneg a) with ha0 | ha_pos
    · have : 0 < b ^ 2 * (y₂ 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₂ j ^ 2) :=
        mul_pos (by linarith) (by linarith)
      nlinarith
    · have : 0 < a ^ 2 * (y₁ 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j ^ 2) :=
        mul_pos ha_pos (by linarith)
      nlinarith
  nlinarith [mul_nonneg (show 0 ≤ 2 * a * b by positivity) (show 0 ≤ y₁ 0 * y₂ 0 -
    ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y₁ j * y₂ j by linarith)]

/-- The Hermitian symmetric tube domain `T_ρ` of signature `(2, ρ)` (`ρ ≥ 1`). -/
abbrev TubeDomain2Rho (ρ : ℕ) [NeZero ρ] : Type := {z : Fin ρ → ℂ // z ∈ tubeDomainSet ρ}

/-- Canonical basepoint `z₀ = (i, 0, …, 0) ∈ T_ρ`. -/
def baseTubeDomain (ρ : ℕ) [NeZero ρ] : TubeDomain2Rho ρ :=
  ⟨fun i ↦ if i = 0 then Complex.I else 0, by
    rw [mem_tubeDomainSet_iff, lorentzQuad_split]
    have h0 : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        ((if j = (0 : Fin ρ) then Complex.I else 0).im) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.1 hj).1]
    simp [h0]⟩

/-- Quadratic embedding `z ↦ v(z) ∈ ℂ^{2 + ρ}` mapping `T_ρ` into the signature-`(2, ρ)` period
quadric with normalization `⟨v(z), w₀⟩ = 1`. -/
noncomputable def tubeToPeriod (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) : Fin (2 + ρ) → ℂ :=
  let α : ℂ := -lorentzBilinC ρ z z / 2
  Fin.addCases
    (fun i : Fin 2 ↦ if i = 0 then α + 1 / 2 else z 0)
    (fun j : Fin ρ ↦ if j = 0 then α - 1 / 2 else z j)

lemma tubeToPeriod_def (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    tubeToPeriod ρ z =
      Fin.addCases
        (fun i : Fin 2 ↦ if i = 0 then -lorentzBilinC ρ z z / 2 + 1 / 2 else z 0)
        (fun j : Fin ρ ↦ if j = 0 then -lorentzBilinC ρ z z / 2 - 1 / 2 else z j) := rfl

@[simp] theorem tubeToPeriod_castAdd_zero (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    tubeToPeriod ρ z (Fin.castAdd ρ 0) = -lorentzBilinC ρ z z / 2 + 1 / 2 := by
  simp [tubeToPeriod]

@[simp] theorem tubeToPeriod_castAdd_one (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    tubeToPeriod ρ z (Fin.castAdd ρ 1) = z 0 := by
  simp [tubeToPeriod]

@[simp] theorem tubeToPeriod_natAdd_zero (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    tubeToPeriod ρ z (Fin.natAdd 2 0) = -lorentzBilinC ρ z z / 2 - 1 / 2 := by
  simp [tubeToPeriod]

theorem tubeToPeriod_natAdd_of_ne_zero {ρ : ℕ} [NeZero ρ] (z : Fin ρ → ℂ) {j : Fin ρ}
    (hj : j ≠ 0) : tubeToPeriod ρ z (Fin.natAdd 2 j) = z j := by
  simp [tubeToPeriod, hj]

theorem tubeToPeriod_injective (ρ : ℕ) [NeZero ρ] : Function.Injective (tubeToPeriod ρ) := by
  intro z₁ z₂ h; ext j
  by_cases hj : j = 0
  · subst hj; simpa using congrFun h (Fin.castAdd ρ 1)
  · simpa [tubeToPeriod_natAdd_of_ne_zero _ hj] using congrFun h (Fin.natAdd 2 j)

/-- `tubeToPeriod ρ z` satisfies the normalization `⟨v(z), w₀⟩ = 1`. -/
theorem indefiniteBilinC_tubeToPeriod_isotropicW0 (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    indefiniteBilinC 2 ρ (tubeToPeriod ρ z) (isotropicW0 ρ) = 1 := by
  rw [indefiniteBilinC_isotropicW0, tubeToPeriod_castAdd_zero, tubeToPeriod_natAdd_zero]; ring

/-- `tubeToPeriod ρ z` lies on the null quadric `⟨v(z), v(z)⟩ = 0`. -/
@[simp] theorem indefiniteBilinC_tubeToPeriod_self (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    indefiniteBilinC 2 ρ (tubeToPeriod ρ z) (tubeToPeriod ρ z) = 0 := by
  rw [indefiniteBilinC_def, Fin.sum_univ_add]
  have hL : ∑ i : Fin 2, (signatureDiagWeights 2 ρ (Fin.castAdd ρ i) : ℂ) *
      (tubeToPeriod ρ z (Fin.castAdd ρ i) * tubeToPeriod ρ z (Fin.castAdd ρ i)) =
      (-lorentzBilinC ρ z z / 2 + 1 / 2) ^ 2 + z 0 ^ 2 := by
    rw [Fin.sum_univ_two]; simp [sq]
  have hR : ∑ j : Fin ρ, (signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
      (tubeToPeriod ρ z (Fin.natAdd 2 j) * tubeToPeriod ρ z (Fin.natAdd 2 j)) =
      -(-lorentzBilinC ρ z z / 2 - 1 / 2) ^ 2 -
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), z j ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        (signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
          (tubeToPeriod ρ z (Fin.natAdd 2 j) * tubeToPeriod ρ z (Fin.natAdd 2 j)) =
        -∑ j ∈ Finset.univ.erase (0 : Fin ρ), z j ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [signatureDiagWeights_natAdd, tubeToPeriod_natAdd_of_ne_zero z (Finset.mem_erase.1 hj).1]
        push_cast; ring
    rw [hrest, signatureDiagWeights_natAdd, tubeToPeriod_natAdd_zero]; push_cast; ring
  have hLB : lorentzBilinC ρ z z = z 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), z j ^ 2 := by
    rw [lorentzBilinC_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
      lorentzWeight_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    push_cast; rw [one_mul, sq]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [lorentzWeight_of_ne_zero (Finset.mem_erase.1 hj).1]; push_cast; ring
  rw [hL, hR, hLB]; ring

/-- Hermitian pairing formula: `Re ⟨v(z), v̄(z)⟩ = 2 * lorentzQuad ρ (Im z)`. -/
theorem indefiniteBilinC_tubeToPeriod_conj_re (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    (indefiniteBilinC 2 ρ (tubeToPeriod ρ z) (star (tubeToPeriod ρ z))).re =
      2 * lorentzQuad ρ fun i ↦ (z i).im := by
  have hmul_star : ∀ c : ℂ, (c * star c).re = c.re ^ 2 + c.im ^ 2 := fun c ↦ by
    change (c * (starRingEnd ℂ) c).re = _; simp [Complex.mul_re, sq]
  have hneg_star : ∀ c : ℂ, ((-1 : ℂ) * (c * star c)).re = -(c.re ^ 2 + c.im ^ 2) := fun c ↦ by
    rw [neg_one_mul, Complex.neg_re, hmul_star]
  rw [indefiniteBilinC_def, Complex.re_sum, Fin.sum_univ_add]
  simp only [Pi.star_apply]
  have hL : ∑ i : Fin 2, ((signatureDiagWeights 2 ρ (Fin.castAdd ρ i) : ℂ) *
      (tubeToPeriod ρ z (Fin.castAdd ρ i) * star (tubeToPeriod ρ z (Fin.castAdd ρ i)))).re =
      ((-lorentzBilinC ρ z z / 2 + 1 / 2).re ^ 2 + (-lorentzBilinC ρ z z / 2 + 1 / 2).im ^ 2) +
        ((z 0).re ^ 2 + (z 0).im ^ 2) := by
    rw [Fin.sum_univ_two]
    simp only [signatureDiagWeights_castAdd, Complex.ofReal_one, one_mul,
      tubeToPeriod_castAdd_zero, tubeToPeriod_castAdd_one, hmul_star]
  have hR : ∑ j : Fin ρ, ((signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
      (tubeToPeriod ρ z (Fin.natAdd 2 j) * star (tubeToPeriod ρ z (Fin.natAdd 2 j)))).re =
      -((-lorentzBilinC ρ z z / 2 - 1 / 2).re ^ 2 + (-lorentzBilinC ρ z z / 2 - 1 / 2).im ^ 2) -
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), ((z j).re ^ 2 + (z j).im ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        ((signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
          (tubeToPeriod ρ z (Fin.natAdd 2 j) * star (tubeToPeriod ρ z (Fin.natAdd 2 j)))).re =
        -∑ j ∈ Finset.univ.erase (0 : Fin ρ), ((z j).re ^ 2 + (z j).im ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [signatureDiagWeights_natAdd, tubeToPeriod_natAdd_of_ne_zero z (Finset.mem_erase.1 hj).1]
        simpa using hneg_star (z j)
    rw [hrest, signatureDiagWeights_natAdd, tubeToPeriod_natAdd_zero, sub_eq_add_neg]
    congr 1
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    exact hneg_star (-lorentzBilinC ρ z z / 2 - 1 / 2)
  have hre_LB : (lorentzBilinC ρ z z).re =
      ((z 0).re ^ 2 - (z 0).im ^ 2) -
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), ((z j).re ^ 2 - (z j).im ^ 2) := by
    rw [lorentzBilinC_def, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
      lorentzWeight_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Complex.ofReal_one, one_mul, Complex.mul_re, sq]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [lorentzWeight_of_ne_zero (Finset.mem_erase.1 hj).1]; simp
  rw [hL, hR, lorentzQuad_split, Finset.sum_add_distrib]
  rw [Finset.sum_sub_distrib] at hre_LB
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re,
    Complex.one_re, Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.div_ofNat_im,
    Complex.one_im]
  linarith

/-- Every point `z ∈ T_ρ` has strictly positive orientation determinant
`posDet ρ (tubeToPeriod ρ z)`. -/
theorem posDet_tubeToPeriod_pos {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    0 < posDet ρ (tubeToPeriod ρ z.1) := by
  set x : Fin ρ → ℝ := fun i ↦ (z.1 i).re
  set y : Fin ρ → ℝ := fun i ↦ (z.1 i).im
  have hy0 : 0 < y 0 := z.2.1
  have hqy : 0 < lorentzQuad ρ y := z.2.2
  rw [lorentzQuad_split] at hqy
  have hre_LB : (lorentzBilinC ρ z.1 z.1).re =
      (x 0 ^ 2 - y 0 ^ 2) - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), (x j ^ 2 - y j ^ 2) := by
    rw [lorentzBilinC_def, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
      lorentzWeight_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Complex.ofReal_one, one_mul, Complex.mul_re, sq, x, y]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [lorentzWeight_of_ne_zero (Finset.mem_erase.1 hj).1]; simp
  have him_LB : (lorentzBilinC ρ z.1 z.1).im =
      2 * (x 0 * y 0 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) := by
    rw [lorentzBilinC_def, Complex.im_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
      lorentzWeight_zero]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        ((lorentzWeight ρ j : ℂ) * (z.1 j * z.1 j)).im =
        -2 * ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [lorentzWeight_of_ne_zero (Finset.mem_erase.1 hj).1]
        simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.neg_im,
          Complex.mul_im, x, y]; ring
    rw [hrest]; simp only [Complex.ofReal_one, one_mul, Complex.mul_im, x, y]; ring
  have hpd : 2 * posDet ρ (tubeToPeriod ρ z.1) =
      y 0 * (1 + (y 0 ^ 2 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y j ^ 2)) +
        (y 0 * (x 0 ^ 2 + ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2) -
          2 * x 0 * ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) := by
    rw [posDet_def, tubeToPeriod_castAdd_zero, tubeToPeriod_castAdd_one]
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im]
    change 2 * ((-(lorentzBilinC ρ z.1 z.1).re / 2 + 1 / 2) * y 0 -
      x 0 * (-(lorentzBilinC ρ z.1 z.1).im / 2 + 0 / 2)) = _
    rw [hre_LB, him_LB, Finset.sum_sub_distrib]; ring
  have hcs : (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) ^ 2 ≤
      (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2) *
        (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ x y
  have hsum_x_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hquad_nn : 0 ≤ y 0 * (y 0 * (x 0 ^ 2 + ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2) -
      2 * x 0 * ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) := by
    have hid : y 0 * (y 0 * (x 0 ^ 2 + ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2) -
        2 * x 0 * ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) =
        (x 0 * y 0 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) ^ 2 +
          (y 0 ^ 2 * ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j ^ 2 -
            (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j) ^ 2) := by ring
    rw [hid]
    nlinarith [sq_nonneg (x 0 * y 0 - ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x j * y j)]
  nlinarith

theorem posDet_tubeToPeriod_neg (ρ : ℕ) [NeZero ρ] (z : Fin ρ → ℂ) :
    posDet ρ (tubeToPeriod ρ (-z)) = -posDet ρ (tubeToPeriod ρ z) := by
  have hLB : lorentzBilinC ρ (-z) (-z) = lorentzBilinC ρ z z := by
    simp only [lorentzBilinC_def, Pi.neg_apply, neg_mul_neg]
  rw [posDet_def, posDet_def, tubeToPeriod_castAdd_zero, tubeToPeriod_castAdd_one,
    tubeToPeriod_castAdd_zero, tubeToPeriod_castAdd_one, hLB]
  simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im]; ring

/-- Value of `tubeToPeriod` at the basepoint `z₀ = (i, 0, …, 0)`: `v(z₀) = e₀ + i e₁`. -/
theorem tubeToPeriod_baseTubeDomain (ρ : ℕ) [NeZero ρ] :
    tubeToPeriod ρ (baseTubeDomain ρ).1 =
      Fin.addCases (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else Complex.I)
        (fun _ : Fin ρ ↦ (0 : ℂ)) := by
  have hLB : lorentzBilinC ρ (baseTubeDomain ρ).1 (baseTubeDomain ρ).1 = -1 := by
    rw [lorentzBilinC_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
    have h0 : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        (lorentzWeight ρ j : ℂ) * ((baseTubeDomain ρ).1 j * (baseTubeDomain ρ).1 j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [baseTubeDomain, (Finset.mem_erase.1 hj).1]
    rw [h0, add_zero]; simp [baseTubeDomain]
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · fin_cases i
    · change tubeToPeriod ρ (baseTubeDomain ρ).1 (Fin.castAdd ρ 0) = 1
      rw [tubeToPeriod_castAdd_zero, hLB]; ring
    · change tubeToPeriod ρ (baseTubeDomain ρ).1 (Fin.castAdd ρ 1) = Complex.I
      simp [baseTubeDomain]
  · by_cases hj : j = 0
    · subst hj
      change tubeToPeriod ρ (baseTubeDomain ρ).1 (Fin.natAdd 2 0) = 0
      rw [tubeToPeriod_natAdd_zero, hLB]; ring
    · simp [tubeToPeriod_natAdd_of_ne_zero _ hj, baseTubeDomain, hj]

/-- Linear action of `SO^∘(2, ρ)` on `ℂ^{2 + ρ}` by complexified matrix multiplication. -/
def periodAction (ρ : ℕ) (g : so2RhoPos ρ) (v : Fin (2 + ρ) → ℂ) : Fin (2 + ρ) → ℂ :=
  ((g.1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ).map Complex.ofReal) *ᵥ v

lemma periodAction_def (ρ : ℕ) (g : so2RhoPos ρ) (v : Fin (2 + ρ) → ℂ) :
    periodAction ρ g v =
      ((g.1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ).map Complex.ofReal) *ᵥ v := rfl

@[simp] theorem periodAction_one (ρ : ℕ) (v : Fin (2 + ρ) → ℂ) :
    periodAction ρ 1 v = v := by
  have h1 : (1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ).map Complex.ofReal = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  change (1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ).map Complex.ofReal *ᵥ v = v
  rw [h1, Matrix.one_mulVec]

theorem periodAction_mul (ρ : ℕ) (g₁ g₂ : so2RhoPos ρ) (v : Fin (2 + ρ) → ℂ) :
    periodAction ρ (g₁ * g₂) v = periodAction ρ g₁ (periodAction ρ g₂ v) := by
  change (((g₁.1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ) *
    (g₂.1 : Matrix (Fin (2 + ρ)) (Fin (2 + ρ)) ℝ)).map (Complex.ofRealHom : ℝ →+* ℂ)) *ᵥ v = _
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec]; rfl

@[simp] theorem periodAction_smul (ρ : ℕ) (g : so2RhoPos ρ) (c : ℂ) (v : Fin (2 + ρ) → ℂ) :
    periodAction ρ g (c • v) = c • periodAction ρ g v := by
  simp [periodAction, Matrix.mulVec_smul]

private lemma real_imag_of_period_quadric {ρ : ℕ} {v : Fin (2 + ρ) → ℂ}
    (hq : indefiniteBilinC 2 ρ v v = 0)
    (hh : 0 < (indefiniteBilinC 2 ρ v (star v)).re) :
    let x : Fin (2 + ρ) → ℝ := fun k ↦ (v k).re
    let y : Fin (2 + ρ) → ℝ := fun k ↦ (v k).im
    0 < indefiniteBilin 2 ρ x x ∧ indefiniteBilin 2 ρ x x = indefiniteBilin 2 ρ y y ∧
      indefiniteBilin 2 ρ x y = 0 := by
  intro x y
  have hre : (indefiniteBilinC 2 ρ v v).re =
      indefiniteBilin 2 ρ x x - indefiniteBilin 2 ρ y y := by
    rw [indefiniteBilinC_def, Complex.re_sum, indefiniteBilin_def, indefiniteBilin_def,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, x, y]
      ring
  have him : (indefiniteBilinC 2 ρ v v).im = 2 * indefiniteBilin 2 ρ x y := by
    rw [indefiniteBilinC_def, Complex.im_sum, indefiniteBilin_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, x, y]; ring
  have hconj : (indefiniteBilinC 2 ρ v (star v)).re =
      indefiniteBilin 2 ρ x x + indefiniteBilin 2 ρ y y := by
    rw [indefiniteBilinC_def, Complex.re_sum, indefiniteBilin_def, indefiniteBilin_def,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change ((signatureDiagWeights 2 ρ k : ℂ) * (v k * (starRingEnd ℂ) (v k))).re = _
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, zero_mul, sub_zero, x, y]; ring
  rw [hq, Complex.zero_re] at hre
  rw [hq, Complex.zero_im] at him
  rw [hconj] at hh
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma indefiniteBilinC_isotropicW0_ne_zero {ρ : ℕ} [NeZero ρ] {v : Fin (2 + ρ) → ℂ}
    (hq : indefiniteBilinC 2 ρ v v = 0)
    (hh : 0 < (indefiniteBilinC 2 ρ v (star v)).re) :
    indefiniteBilinC 2 ρ v (isotropicW0 ρ) ≠ 0 := by
  intro h0
  rw [indefiniteBilinC_isotropicW0, sub_eq_zero] at h0
  obtain ⟨hxx, hxy_eq, hxy0⟩ := real_imag_of_period_quadric hq hh
  set x : Fin (2 + ρ) → ℝ := fun k ↦ (v k).re
  set y : Fin (2 + ρ) → ℝ := fun k ↦ (v k).im
  have hx02 : x (Fin.castAdd ρ 0) = x (Fin.natAdd 2 0) := congrArg Complex.re h0
  have hy02 : y (Fin.castAdd ρ 0) = y (Fin.natAdd 2 0) := congrArg Complex.im h0
  have hsplit : ∀ a b : Fin (2 + ρ) → ℝ,
      a (Fin.castAdd ρ 0) = a (Fin.natAdd 2 0) → b (Fin.castAdd ρ 0) = b (Fin.natAdd 2 0) →
      indefiniteBilin 2 ρ a b = a (Fin.castAdd ρ 1) * b (Fin.castAdd ρ 1) -
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), a (Fin.natAdd 2 j) * b (Fin.natAdd 2 j) := by
    intro a b ha hb
    rw [indefiniteBilin_def, Fin.sum_univ_add, Fin.sum_univ_two,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))]
    simp only [signatureDiagWeights_castAdd, signatureDiagWeights_natAdd, one_mul, neg_mul,
      Finset.sum_neg_distrib, ha, hb]
    ring
  have hx_eq := hsplit x x hx02 hx02
  have hy_eq := hsplit y y hy02 hy02
  have hxy_s := hsplit x y hx02 hy02
  have hcs : (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) * y (Fin.natAdd 2 j)) ^ 2 ≤
      (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) ^ 2) *
        (∑ j ∈ Finset.univ.erase (0 : Fin ρ), y (Fin.natAdd 2 j) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ (fun j ↦ x (Fin.natAdd 2 j)) (fun j ↦ y (Fin.natAdd 2 j))
  have hnn_x : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn_y : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y (Fin.natAdd 2 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx1_gt : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) ^ 2 <
      x (Fin.castAdd ρ 1) ^ 2 := by
    have : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) * x (Fin.natAdd 2 j) =
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    nlinarith
  have hy1_gt : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y (Fin.natAdd 2 j) ^ 2 <
      y (Fin.castAdd ρ 1) ^ 2 := by
    have : ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y (Fin.natAdd 2 j) * y (Fin.natAdd 2 j) =
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), y (Fin.natAdd 2 j) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    nlinarith
  have hxy_val : x (Fin.castAdd ρ 1) * y (Fin.castAdd ρ 1) =
      ∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) * y (Fin.natAdd 2 j) := by linarith
  have hsq : (∑ j ∈ Finset.univ.erase (0 : Fin ρ), x (Fin.natAdd 2 j) * y (Fin.natAdd 2 j)) ^ 2 =
      x (Fin.castAdd ρ 1) ^ 2 * y (Fin.castAdd ρ 1) ^ 2 := by rw [← hxy_val]; ring
  nlinarith

/-- `SO^∘(2, ρ)` preserves positivity of `posDet` on the signature-`(2, ρ)` period quadric. -/
theorem posDet_periodAction_pos {ρ : ℕ} (g : so2RhoPos ρ) {v : Fin (2 + ρ) → ℂ}
    (hq : indefiniteBilinC 2 ρ v v = 0)
    (hh : 0 < (indefiniteBilinC 2 ρ v (star v)).re) (hpd : 0 < posDet ρ v) :
    0 < posDet ρ (periodAction ρ g v) := by
  obtain ⟨hxx, hxy_eq, hxy0⟩ := real_imag_of_period_quadric hq hh
  let x : Fin (2 + ρ) → ℝ := fun k ↦ (v k).re
  let y : Fin (2 + ρ) → ℝ := fun k ↦ (v k).im
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then x (Fin.castAdd ρ i) else y (Fin.castAdd ρ i)
  let C : Matrix (Fin ρ) (Fin 2) ℝ :=
    Matrix.of fun k j ↦ if j = 0 then x (Fin.natAdd 2 k) else y (Fin.natAdd 2 k)
  have hPdet : P.det = posDet ρ v := by
    rw [Matrix.det_fin_two, posDet_def]; simp [P, x, y]; ring
  have hAP_det : (posBlock ρ g.1 * P + posNegBlock ρ g.1 * C).det =
      posDet ρ (periodAction ρ g v) := by
    have hre_act : ∀ i : Fin 2, (periodAction ρ g v (Fin.castAdd ρ i)).re =
        (posBlock ρ g.1 * P + posNegBlock ρ g.1 * C) i 0 := fun i ↦ by
      simp only [periodAction, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Fin.sum_univ_add, Matrix.add_apply, Matrix.mul_apply, posBlock_apply, posNegBlock,
        Matrix.of_apply, P, C, ite_true, x]
      simp [Complex.re_sum]
    have him_act : ∀ i : Fin 2, (periodAction ρ g v (Fin.castAdd ρ i)).im =
        (posBlock ρ g.1 * P + posNegBlock ρ g.1 * C) i 1 := fun i ↦ by
      simp only [periodAction, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Fin.sum_univ_add, Matrix.add_apply, Matrix.mul_apply, posBlock_apply, posNegBlock,
        Matrix.of_apply, P, C, (by decide : (1 : Fin 2) ≠ 0), ite_false, y]
      simp [Complex.im_sum]
    rw [Matrix.det_fin_two, posDet_def, hre_act 0, hre_act 1, him_act 0, him_act 1]; ring
  have hPnorm : ∀ u : Fin 2 → ℝ, u ≠ 0 →
      ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 < ∑ i : Fin 2, (P *ᵥ u) i ^ 2 := by
    intro u hu0
    set w : Fin (2 + ρ) → ℝ := u 0 • x + u 1 • y
    have hw_pos : 0 < indefiniteBilin 2 ρ w w := by
      have hexp : indefiniteBilin 2 ρ w w =
          u 0 ^ 2 * indefiniteBilin 2 ρ x x + u 1 ^ 2 * indefiniteBilin 2 ρ y y +
            2 * u 0 * u 1 * indefiniteBilin 2 ρ x y := by
        simp only [indefiniteBilin_def, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hxy0, ← hxy_eq]
      have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : u 0 = 0 := by nlinarith
        have h1 : u 1 = 0 := by nlinarith
        exact hu0 (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith
    have hw_split : indefiniteBilin 2 ρ w w =
        (∑ i : Fin 2, (P *ᵥ u) i ^ 2) - ∑ j : Fin ρ, (C *ᵥ u) j ^ 2 := by
      rw [indefiniteBilin_def, Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [signatureDiagWeights_castAdd, one_mul]
          simp only [P, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ite_true,
            (by decide : (1 : Fin 2) ≠ 0), ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
          ring
      · exact Finset.sum_congr rfl fun j _ ↦ by
          rw [signatureDiagWeights_natAdd]
          simp only [C, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, ite_true,
            (by decide : (1 : Fin 2) ≠ 0), ite_false, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
          ring
    linarith
  have hsign := det_add_mul_same_sign (posBlock_mul_transpose_eq g.2.1) hPnorm
  rw [hAP_det, hPdet] at hsign
  have hprod : 0 < (posBlock ρ g.1).det * posDet ρ v := mul_pos g.2.2 hpd
  nlinarith

/-- Nonvanishing of the automorphy factor `⟨g v(z), w₀⟩` for `g ∈ SO^∘(2, ρ)` and `z ∈ T_ρ`. -/
theorem automorphyFactor_ne_zero {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ z.1)) (isotropicW0 ρ) ≠ 0 := by
  refine indefiniteBilinC_isotropicW0_ne_zero ?_ ?_
  · rw [periodAction, indefiniteBilinC_mulVec_of_mem g.2.1, indefiniteBilinC_tubeToPeriod_self]
  · rw [periodAction, indefiniteBilinC_conj_mulVec_of_mem g.2.1,
      indefiniteBilinC_tubeToPeriod_conj_re]
    linarith [z.2.2]

/-- The `ℂˣ`-valued automorphy cocycle `j_z(g) = ⟨g v(z), w₀⟩` on `SO^∘(2, ρ) × T_ρ`. -/
noncomputable def automorphyCocycle {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    ℂˣ :=
  Units.mk0 (indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ z.1)) (isotropicW0 ρ))
    (automorphyFactor_ne_zero g z)

lemma automorphyCocycle_val {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    (automorphyCocycle g z : ℂ) =
      indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ z.1)) (isotropicW0 ρ) := rfl

@[simp] theorem automorphyCocycle_one {ρ : ℕ} [NeZero ρ] (z : TubeDomain2Rho ρ) :
    automorphyCocycle (1 : so2RhoPos ρ) z = 1 := by
  apply Units.ext
  rw [automorphyCocycle_val, periodAction_one, indefiniteBilinC_tubeToPeriod_isotropicW0,
    Units.val_one]

/-- Recovery of a normalized null vector `v'` (`⟨v', v'⟩ = 0`, `⟨v', w₀⟩ = 1`) as
`tubeToPeriod ρ z'`. -/
theorem eq_tubeToPeriod_of_normalized {ρ : ℕ} [NeZero ρ] {v' : Fin (2 + ρ) → ℂ}
    (hq : indefiniteBilinC 2 ρ v' v' = 0)
    (hw0 : v' (Fin.castAdd ρ 0) - v' (Fin.natAdd 2 0) = 1) :
    v' = tubeToPeriod ρ (fun j ↦ if j = 0 then v' (Fin.castAdd ρ 1) else v' (Fin.natAdd 2 j)) := by
  set z' : Fin ρ → ℂ := fun j ↦ if j = 0 then v' (Fin.castAdd ρ 1) else v' (Fin.natAdd 2 j)
  have hsum : v' (Fin.castAdd ρ 0) + v' (Fin.natAdd 2 0) = -lorentzBilinC ρ z' z' := by
    have h0 := hq
    rw [indefiniteBilinC_def, Fin.sum_univ_add, Fin.sum_univ_two,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ))] at h0
    have hLB : lorentzBilinC ρ z' z' = v' (Fin.castAdd ρ 1) * v' (Fin.castAdd ρ 1) -
        ∑ j ∈ Finset.univ.erase (0 : Fin ρ), v' (Fin.natAdd 2 j) * v' (Fin.natAdd 2 j) := by
      rw [lorentzBilinC_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin ρ)),
        lorentzWeight_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [Complex.ofReal_one, one_mul, z', ite_true]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.1 hj).1
      rw [lorentzWeight_of_ne_zero hj0]; simp [hj0]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin ρ),
        (signatureDiagWeights 2 ρ (Fin.natAdd 2 j) : ℂ) *
          (v' (Fin.natAdd 2 j) * v' (Fin.natAdd 2 j)) =
        -∑ j ∈ Finset.univ.erase (0 : Fin ρ), v' (Fin.natAdd 2 j) * v' (Fin.natAdd 2 j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hrest] at h0
    simp only [signatureDiagWeights_castAdd, signatureDiagWeights_natAdd, Complex.ofReal_one,
      Complex.ofReal_neg, one_mul, neg_mul] at h0
    have hprod : (v' (Fin.castAdd ρ 0) - v' (Fin.natAdd 2 0)) *
        (v' (Fin.castAdd ρ 0) + v' (Fin.natAdd 2 0)) =
        v' (Fin.castAdd ρ 0) * v' (Fin.castAdd ρ 0) -
          v' (Fin.natAdd 2 0) * v' (Fin.natAdd 2 0) := by ring
    rw [hw0, one_mul] at hprod
    rw [hLB]; linear_combination hprod + h0
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · fin_cases i
    · change v' (Fin.castAdd ρ 0) = tubeToPeriod ρ z' (Fin.castAdd ρ 0)
      rw [tubeToPeriod_castAdd_zero]; linear_combination (hsum + hw0) / 2
    · change v' (Fin.castAdd ρ 1) = tubeToPeriod ρ z' (Fin.castAdd ρ 1)
      rw [tubeToPeriod_castAdd_one]; simp [z']
  · by_cases hj : j = 0
    · subst hj; rw [tubeToPeriod_natAdd_zero]; linear_combination (hsum - hw0) / 2
    · rw [tubeToPeriod_natAdd_of_ne_zero z' hj]; simp [z', hj]

/-- Extract the tube-domain coordinate `g • z ∈ T_ρ` from the normalized vector
`j_z(g)⁻¹ • (g v(z))`. -/
noncomputable def tubeAction {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    TubeDomain2Rho ρ :=
  let v' : Fin (2 + ρ) → ℂ :=
    ((automorphyCocycle g z : ℂ)⁻¹) • periodAction ρ g (tubeToPeriod ρ z.1)
  let z' : Fin ρ → ℂ := fun j ↦ if j = 0 then v' (Fin.castAdd ρ 1) else v' (Fin.natAdd 2 j)
  have hgv_q : indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ z.1))
      (periodAction ρ g (tubeToPeriod ρ z.1)) = 0 := by
    rw [periodAction, indefiniteBilinC_mulVec_of_mem g.2.1, indefiniteBilinC_tubeToPeriod_self]
  have hgv_h : 0 < (indefiniteBilinC 2 ρ (periodAction ρ g (tubeToPeriod ρ z.1))
      (star (periodAction ρ g (tubeToPeriod ρ z.1)))).re := by
    rw [periodAction, indefiniteBilinC_conj_mulVec_of_mem g.2.1,
      indefiniteBilinC_tubeToPeriod_conj_re]
    linarith [z.2.2]
  have hgv_pd : 0 < posDet ρ (periodAction ρ g (tubeToPeriod ρ z.1)) :=
    posDet_periodAction_pos g (indefiniteBilinC_tubeToPeriod_self ρ z.1)
      (by rw [indefiniteBilinC_tubeToPeriod_conj_re]; linarith [z.2.2]) (posDet_tubeToPeriod_pos z)
  have hv'_w0 : v' (Fin.castAdd ρ 0) - v' (Fin.natAdd 2 0) = 1 := by
    rw [← indefiniteBilinC_isotropicW0]
    simp only [v', indefiniteBilinC_smul_left]
    exact inv_mul_cancel₀ (automorphyCocycle g z).ne_zero
  have hv'_eq : v' = tubeToPeriod ρ z' :=
    eq_tubeToPeriod_of_normalized (by simp [v', hgv_q]) hv'_w0
  have hnorm_pos : 0 < ‖(automorphyCocycle g z : ℂ)⁻¹‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.2 (inv_ne_zero (automorphyCocycle g z).ne_zero))
  have hv'_h : 0 < (indefiniteBilinC 2 ρ v' (star v')).re := by
    have hstar : star v' = star ((automorphyCocycle g z : ℂ)⁻¹) •
        star (periodAction ρ g (tubeToPeriod ρ z.1)) := by ext k; simp [v']
    rw [hstar, indefiniteBilinC_smul_left, indefiniteBilinC_smul_right]
    have hmul : ((automorphyCocycle g z : ℂ)⁻¹) * star ((automorphyCocycle g z : ℂ)⁻¹) =
        ((‖(automorphyCocycle g z : ℂ)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
      change ((automorphyCocycle g z : ℂ)⁻¹) * (starRingEnd ℂ) ((automorphyCocycle g z : ℂ)⁻¹) = _
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.sq_norm]
    rw [← mul_assoc, hmul, Complex.re_ofReal_mul]
    exact mul_pos hnorm_pos hgv_h
  have hv'_pd : 0 < posDet ρ v' := by
    rw [show v' = ((automorphyCocycle g z : ℂ)⁻¹) • periodAction ρ g (tubeToPeriod ρ z.1) from rfl,
      posDet_smul]
    exact mul_pos hnorm_pos hgv_pd
  have hqz' : 0 < lorentzQuad ρ fun i ↦ (z' i).im := by
    rw [hv'_eq, indefiniteBilinC_tubeToPeriod_conj_re] at hv'_h; linarith
  have hy0_pos : 0 < (z' 0).im := by
    have hsq : 0 < (z' 0).im ^ 2 := by
      rw [lorentzQuad_split] at hqz'
      have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin ρ), (z' j).im ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    rcases lt_or_gt_of_ne (sq_pos_iff.1 hsq) with hlt | hgt
    · exfalso
      have hmem_neg : -z' ∈ tubeDomainSet ρ := by
        rw [mem_tubeDomainSet_iff]
        refine ⟨by simpa using neg_pos.2 hlt, ?_⟩
        have heq : lorentzQuad ρ (fun i ↦ ((-z') i).im) = lorentzQuad ρ (fun i ↦ (z' i).im) := by
          simp [lorentzQuad_def]
        rwa [heq]
      have hpd_neg := posDet_tubeToPeriod_pos ⟨-z', hmem_neg⟩
      rw [posDet_tubeToPeriod_neg, ← hv'_eq] at hpd_neg
      linarith
    · exact hgt
  ⟨z', hy0_pos, hqz'⟩

/-- Key equivariance identity: `v(g • z) = j_z(g)⁻¹ • (g v(z))`. -/
theorem tubeToPeriod_tubeAction {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    tubeToPeriod ρ (tubeAction g z).1 =
      ((automorphyCocycle g z : ℂ)⁻¹) • periodAction ρ g (tubeToPeriod ρ z.1) := by
  set v' : Fin (2 + ρ) → ℂ :=
    ((automorphyCocycle g z : ℂ)⁻¹) • periodAction ρ g (tubeToPeriod ρ z.1)
  have hq : indefiniteBilinC 2 ρ v' v' = 0 := by
    simp only [v', indefiniteBilinC_smul_left, indefiniteBilinC_smul_right, periodAction,
      indefiniteBilinC_mulVec_of_mem g.2.1, indefiniteBilinC_tubeToPeriod_self, mul_zero]
  have hw0 : v' (Fin.castAdd ρ 0) - v' (Fin.natAdd 2 0) = 1 := by
    rw [← indefiniteBilinC_isotropicW0]
    simp only [v', indefiniteBilinC_smul_left]
    exact inv_mul_cancel₀ (automorphyCocycle g z).ne_zero
  exact (eq_tubeToPeriod_of_normalized hq hw0).symm

/-- Cocycle identity `j_z(g₁ g₂) = j_{g₂ • z}(g₁) * j_z(g₂)` for the automorphy cocycle. -/
theorem automorphyCocycle_mul {ρ : ℕ} [NeZero ρ] (g₁ g₂ : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    automorphyCocycle (g₁ * g₂) z =
      automorphyCocycle g₁ (tubeAction g₂ z) * automorphyCocycle g₂ z := by
  apply Units.ext
  rw [Units.val_mul, automorphyCocycle_val (g₁ * g₂), automorphyCocycle_val g₁,
    tubeToPeriod_tubeAction, periodAction_smul, indefiniteBilinC_smul_left, periodAction_mul,
    mul_comm ((automorphyCocycle g₂ z : ℂ)⁻¹), mul_assoc,
    inv_mul_cancel₀ (automorphyCocycle g₂ z).ne_zero, mul_one]

/-- Left action of `SO^∘(2, ρ)` on the tube domain `T_ρ`. -/
noncomputable instance instMulActionSO2RhoPosTubeDomain2Rho (ρ : ℕ) [NeZero ρ] :
    MulAction (so2RhoPos ρ) (TubeDomain2Rho ρ) where
  smul := tubeAction
  one_smul z := by
    apply Subtype.ext; apply tubeToPeriod_injective ρ
    change tubeToPeriod ρ (tubeAction 1 z).1 = tubeToPeriod ρ z.1
    rw [tubeToPeriod_tubeAction, automorphyCocycle_one, Units.val_one, inv_one, one_smul,
      periodAction_one]
  mul_smul g₁ g₂ z := by
    apply Subtype.ext; apply tubeToPeriod_injective ρ
    change tubeToPeriod ρ (tubeAction (g₁ * g₂) z).1 =
      tubeToPeriod ρ (tubeAction g₁ (tubeAction g₂ z)).1
    rw [tubeToPeriod_tubeAction, tubeToPeriod_tubeAction, tubeToPeriod_tubeAction,
      automorphyCocycle_mul, Units.val_mul, mul_inv, periodAction_smul, periodAction_mul,
      smul_smul]

theorem smul_tubeDomain_eq {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) (z : TubeDomain2Rho ρ) :
    g • z = tubeAction g z := rfl

/-- Continuity of `z ↦ tubeToPeriod ρ z`. -/
theorem continuous_tubeToPeriod (ρ : ℕ) [NeZero ρ] : Continuous (tubeToPeriod ρ) := by
  have hLB : Continuous fun z : Fin ρ → ℂ ↦ lorentzBilinC ρ z z := by
    simp only [lorentzBilinC_def]; fun_prop
  refine continuous_pi fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · fin_cases i
    · change Continuous fun z : Fin ρ → ℂ ↦ -lorentzBilinC ρ z z / 2 + 1 / 2; fun_prop
    · change Continuous fun z : Fin ρ → ℂ ↦ z 0; exact continuous_apply 0
  · by_cases hj : j = 0
    · subst hj; change Continuous fun z : Fin ρ → ℂ ↦ -lorentzBilinC ρ z z / 2 - 1 / 2; fun_prop
    · simp only [tubeToPeriod_natAdd_of_ne_zero _ hj]; exact continuous_apply j

/-- Continuity of `z ↦ (automorphyCocycle g z : ℂ)`. -/
theorem continuous_automorphyCocycle {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) :
    Continuous fun z : TubeDomain2Rho ρ ↦ (automorphyCocycle g z : ℂ) := by
  have ht : Continuous fun z : TubeDomain2Rho ρ ↦ tubeToPeriod ρ z.1 :=
    (continuous_tubeToPeriod ρ).comp continuous_subtype_val
  have hact : Continuous fun z : TubeDomain2Rho ρ ↦ periodAction ρ g (tubeToPeriod ρ z.1) := by
    refine continuous_pi fun i ↦ ?_
    simp only [periodAction, Matrix.mulVec, dotProduct]
    fun_prop
  simp only [automorphyCocycle_val, indefiniteBilinC_isotropicW0]
  exact ((continuous_apply (Fin.castAdd ρ 0)).comp hact).sub
    ((continuous_apply (Fin.natAdd 2 0)).comp hact)

/-- Continuity of the tube-domain action `z ↦ g • z` for every `g ∈ SO^∘(2, ρ)`. -/
theorem continuous_tubeAction {ρ : ℕ} [NeZero ρ] (g : so2RhoPos ρ) :
    Continuous fun z : TubeDomain2Rho ρ ↦ g • z := by
  refine Continuous.subtype_mk (continuous_pi fun j ↦ ?_) _
  have ht : Continuous fun z : TubeDomain2Rho ρ ↦ tubeToPeriod ρ z.1 :=
    (continuous_tubeToPeriod ρ).comp continuous_subtype_val
  have hact : Continuous fun z : TubeDomain2Rho ρ ↦ periodAction ρ g (tubeToPeriod ρ z.1) := by
    refine continuous_pi fun i ↦ ?_
    simp only [periodAction, Matrix.mulVec, dotProduct]
    fun_prop
  have hinv : Continuous fun z : TubeDomain2Rho ρ ↦ ((automorphyCocycle g z : ℂ)⁻¹) :=
    (continuous_automorphyCocycle g).inv₀ fun z ↦ (automorphyCocycle g z).ne_zero
  by_cases hj : j = 0
  · subst hj
    change Continuous fun z : TubeDomain2Rho ρ ↦
      ((automorphyCocycle g z : ℂ)⁻¹) * periodAction ρ g (tubeToPeriod ρ z.1) (Fin.castAdd ρ 1)
    exact hinv.mul ((continuous_apply (Fin.castAdd ρ 1)).comp hact)
  · change Continuous fun z : TubeDomain2Rho ρ ↦
      if j = 0 then ((automorphyCocycle g z : ℂ)⁻¹) *
        periodAction ρ g (tubeToPeriod ρ z.1) (Fin.castAdd ρ 1)
      else ((automorphyCocycle g z : ℂ)⁻¹) *
        periodAction ρ g (tubeToPeriod ρ z.1) (Fin.natAdd 2 j)
    simp only [hj, ite_false]
    exact hinv.mul ((continuous_apply (Fin.natAdd 2 j)).comp hact)

end TubeDomain

end RealMatrix
