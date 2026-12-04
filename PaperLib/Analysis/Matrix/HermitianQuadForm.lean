/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Two-Sided Quadratic-Form Bounds for Inverses of Hermitian Positive-Definite Matrices

For a finite positive-definite Hermitian matrix `A : Matrix ι ι 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`)
whose quadratic form satisfies the two-sided Euclidean sandwich
`lam * Re(vᴴ v) ≤ Re(vᴴ A v) ≤ Lam * Re(vᴴ v)` for all `v : ι → 𝕜` with `0 < lam`, the inverse
matrix `A⁻¹` is positive definite and satisfies the inverted quadratic-form bounds
`Lam⁻¹ * Re(vᴴ v) ≤ Re(vᴴ A⁻¹ v) ≤ lam⁻¹ * Re(vᴴ v)` for all `v : ι → 𝕜`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Matrix.posDef_inv_re_quadForm_bounds`: two-sided quadratic-form bounds for `A⁻¹`
  over any `[RCLike 𝕜]` field.
- `PaperLib.Matrix.posDef_inv_quadForm_bounds`: specialization to complex matrices (`𝕜 = ℂ`).

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  Chapter 7, doi:10.1017/cbo9781139020411.
- R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2007,
  doi:10.1515/9781400827787.
-/

noncomputable section

open scoped ComplexOrder Matrix

namespace PaperLib.Matrix

private lemma posDef_inv_eq_spectral {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    A⁻¹ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜) *
      Matrix.diagonal (fun i ↦ (((hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ := by
  set hH := hA.isHermitian
  set U : Matrix ι ι 𝕜 := (hH.eigenvectorUnitary : Matrix ι ι 𝕜)
  set d : ι → ℝ := hH.eigenvalues
  have hsu : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hus : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  refine Matrix.inv_eq_right_inv ?_
  calc A * (U * Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) * Uᴴ)
      = U * Matrix.diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ *
          (U * Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) * Uᴴ) := by rw [hspec]
    _ = U * (Matrix.diagonal (fun i ↦ (d i : 𝕜)) * ((Uᴴ * U) *
          Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
          Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜))) * Uᴴ := by
        rw [hsu, Matrix.one_mul]
    _ = U * Matrix.diagonal (fun i ↦ (d i : 𝕜) * (((d i)⁻¹ : ℝ) : 𝕜)) * Uᴴ := by
        rw [Matrix.diagonal_mul_diagonal]
    _ = U * (1 : Matrix ι ι 𝕜) * Uᴴ := by
        have hd : Matrix.diagonal (fun i ↦ (d i : 𝕜) * (((d i)⁻¹ : ℝ) : 𝕜)) = 1 := by
          rw [← Matrix.diagonal_one]
          congr 1
          ext i
          rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hA.eigenvalues_pos i).ne', RCLike.ofReal_one]
        rw [hd]
    _ = 1 := by rw [Matrix.mul_one, hus]

private lemma star_dotProduct_self_eq_sum_norm_sq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (v : ι → 𝕜) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : 𝕜) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

private lemma re_star_dotProduct_self_eq_sum_norm_sq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (v : ι → 𝕜) :
    RCLike.re (star v ⬝ᵥ v) = ∑ i, ‖v i‖ ^ 2 := by
  rw [star_dotProduct_self_eq_sum_norm_sq, RCLike.ofReal_re]

private lemma eigenvectorBasis_dotProduct_self {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} (hH : A.IsHermitian) (i : ι) :
    star (hH.eigenvectorBasis i : ι → 𝕜) ⬝ᵥ (hH.eigenvectorBasis i : ι → 𝕜) = 1 := by
  have hsq : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  rw [star_dotProduct_self_eq_sum_norm_sq, hsq, RCLike.ofReal_one]

/-- **Inverse quadratic-form bounds for positive-definite Hermitian matrices** over `[RCLike 𝕜]`:
if `A.PosDef` and `lam * Re (star v ⬝ᵥ v) ≤ Re (star v ⬝ᵥ (A *ᵥ v)) ≤ Lam * Re (star v ⬝ᵥ v)`
for all `v : ι → 𝕜` with `0 < lam`, then `A⁻¹.PosDef` and
`Lam⁻¹ * Re (star v ⬝ᵥ v) ≤ Re (star v ⬝ᵥ (A⁻¹ *ᵥ v)) ≤ lam⁻¹ * Re (star v ⬝ᵥ v)` for all
`v : ι → 𝕜`. -/
public theorem posDef_inv_re_quadForm_bounds {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι 𝕜} {lam Lam : ℝ} (hlam : 0 < lam) (hA : A.PosDef)
    (hbounds : ∀ v : ι → 𝕜,
      lam * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v)) ∧
      RCLike.re (star v ⬝ᵥ (A *ᵥ v)) ≤ Lam * RCLike.re (star v ⬝ᵥ v)) :
    A⁻¹.PosDef ∧
    ∀ v : ι → 𝕜,
      Lam⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A⁻¹ *ᵥ v)) ∧
      RCLike.re (star v ⬝ᵥ (A⁻¹ *ᵥ v)) ≤ lam⁻¹ * RCLike.re (star v ⬝ᵥ v) := by
  refine ⟨hA.inv, fun v ↦ ?_⟩
  set hH := hA.isHermitian
  set U : Matrix ι ι 𝕜 := (hH.eigenvectorUnitary : Matrix ι ι 𝕜)
  set d : ι → ℝ := hH.eigenvalues
  have heig_bounds : ∀ i : ι, lam ≤ d i ∧ d i ≤ Lam := by
    intro i
    let u : ι → 𝕜 := (hH.eigenvectorBasis i : ι → 𝕜)
    have hu1 : star u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hH i
    have hre1 : RCLike.re (star u ⬝ᵥ u) = 1 := by rw [hu1, RCLike.one_re]
    have hAu : A *ᵥ u = (d i : 𝕜) • u := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact hH.mulVec_eigenvectorBasis i
    have hquad : RCLike.re (star u ⬝ᵥ (A *ᵥ u)) = d i := by
      rw [hAu, dotProduct_smul, hu1, smul_eq_mul, mul_one, RCLike.ofReal_re]
    have hbu := hbounds u
    rw [hre1, mul_one, mul_one, hquad] at hbu
    exact hbu
  have hinv_eig_bounds : ∀ i : ι, Lam⁻¹ ≤ (d i)⁻¹ ∧ (d i)⁻¹ ≤ lam⁻¹ := fun i ↦
    ⟨inv_anti₀ (hA.eigenvalues_pos i) (heig_bounds i).2,
      inv_anti₀ hlam (heig_bounds i).1⟩
  let w : ι → 𝕜 := Uᴴ *ᵥ v
  have hus : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hstar_w : star w = star v ᵥ* U := by
    change star (Uᴴ *ᵥ v) = star v ᵥ* U
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hw_norm : RCLike.re (star v ⬝ᵥ v) = ∑ i, ‖w i‖ ^ 2 := by
    have hvv : star v ⬝ᵥ v = star w ⬝ᵥ w := by
      calc star v ⬝ᵥ v
          = star v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [hus, Matrix.one_mulVec]
        _ = star v ⬝ᵥ (U *ᵥ w) := by rw [Matrix.mulVec_mulVec]
        _ = (star v ᵥ* U) ⬝ᵥ w := Matrix.dotProduct_mulVec (star v) U w
        _ = star w ⬝ᵥ w := by rw [hstar_w]
    rw [hvv, re_star_dotProduct_self_eq_sum_norm_sq]
  have hquad_inv : RCLike.re (star v ⬝ᵥ (A⁻¹ *ᵥ v)) = ∑ i, (d i)⁻¹ * ‖w i‖ ^ 2 := by
    have hdiag : star v ⬝ᵥ (A⁻¹ *ᵥ v) =
        star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) *ᵥ w) := by
      calc star v ⬝ᵥ (A⁻¹ *ᵥ v)
          = star v ⬝ᵥ ((U * Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) * Uᴴ) *ᵥ v) := by
            rw [posDef_inv_eq_spectral hA]
        _ = star v ⬝ᵥ (U *ᵥ (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) *ᵥ w)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, w]
        _ = (star v ᵥ* U) ⬝ᵥ (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) *ᵥ w) :=
            Matrix.dotProduct_mulVec (star v) U _
        _ = star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) *ᵥ w) := by
            rw [hstar_w]
    have hsum : star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (((d i)⁻¹ : ℝ) : 𝕜)) *ᵥ w) =
        ((∑ i, (d i)⁻¹ * ‖w i‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
        RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← RCLike.conj_mul]
      ring
    rw [hdiag, hsum, RCLike.ofReal_re]
  rw [hw_norm, hquad_inv, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hinv_eig_bounds i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hinv_eig_bounds i).2 (sq_nonneg _)⟩

/-- **Inverse quadratic-form bounds for complex positive-definite matrices**:
if `A : Matrix ι ι ℂ` is positive definite and
`lam * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re`
for all `v : ι → ℂ` with `0 < lam`, then `A⁻¹.PosDef` and
`Lam⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re ≤ lam⁻¹ * (star v ⬝ᵥ v).re` for all
`v : ι → ℂ`. -/
public theorem posDef_inv_quadForm_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {lam Lam : ℝ} (hlam : 0 < lam) (hA : A.PosDef)
    (hbounds : ∀ v : ι → ℂ,
      lam * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧
      (star v ⬝ᵥ (A *ᵥ v)).re ≤ Lam * (star v ⬝ᵥ v).re) :
    A⁻¹.PosDef ∧
    ∀ v : ι → ℂ,
      Lam⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re ∧
      (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re ≤ lam⁻¹ * (star v ⬝ᵥ v).re := by
  simpa only [RCLike.re_to_complex] using
    posDef_inv_re_quadForm_bounds hlam hA hbounds

example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
    A⁻¹.PosDef ∧
    ∀ v : Fin 2 → ℂ,
      (3 : ℝ)⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re ∧
      (star v ⬝ᵥ (A⁻¹ *ᵥ v)).re ≤ (2 : ℝ)⁻¹ * (star v ⬝ᵥ v).re := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 3]
  have hA : A.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hbounds : ∀ v : Fin 2 → ℂ,
      (2 : ℝ) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧
      (star v ⬝ᵥ (A *ᵥ v)).re ≤ (3 : ℝ) * (star v ⬝ᵥ v).re := by
    intro v
    have hvv : (star v ⬝ᵥ v).re = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      simpa only [RCLike.re_to_complex, Fin.sum_univ_two] using
        re_star_dotProduct_self_eq_sum_norm_sq v
    have hvAv : (star v ⬝ᵥ (A *ᵥ v)).re = 2 * ‖v 0‖ ^ 2 + 3 * ‖v 1‖ ^ 2 := by
      simp only [A, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.add_re]
      have h0 : (starRingEnd ℂ (v 0) * ((2 : ℂ) * v 0)).re = 2 * ‖v 0‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      have h1 : (starRingEnd ℂ (v 1) * ((3 : ℂ) * v 1)).re = 3 * ‖v 1‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h0, h1]
    rw [hvv, hvAv]
    have hv0 : 0 ≤ ‖v 0‖ ^ 2 := sq_nonneg _
    have hv1 : 0 ≤ ‖v 1‖ ^ 2 := sq_nonneg _
    constructor <;> linarith
  exact posDef_inv_quadForm_bounds (by norm_num) hA hbounds

end PaperLib.Matrix
