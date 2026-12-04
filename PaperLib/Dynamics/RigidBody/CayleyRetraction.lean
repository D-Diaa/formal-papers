module

public import PaperLib.Dynamics.Hamiltonian.EulerPoincare.Basic
public import PaperLib.Dynamics.Hamiltonian.EulerPoincare.Discrete

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# $\mathrm{SO}(3)$ Cayley Retraction and Implicit-Midpoint Coadjoint Mechanics

Algebraic and differential theory of the Cayley retraction $\mathrm{cay} : \mathfrak{so}(3) \to
\mathrm{SO}(3)$ (identified with $\mathbb{R}^3$ via the cross-product hat map) and comparison of
its exact coadjoint-orbit norm conservation against explicit forward-Euler drift under standard
Lean axioms:

1. **Rational Cayley map on $\mathrm{SO}(3)$**:
   `Dynamics.cayleySigma`, `Dynamics.so3Cayley`, `Dynamics.one_sub_hat_mul_so3Cayley`,
   `Dynamics.so3Cayley_eq_inv_mul_add`, `Dynamics.transpose_so3Cayley`,
   `Dynamics.so3Cayley_neg_mul_self`, `Dynamics.so3Cayley_mul_neg_self`, `Dynamics.det_so3Cayley`,
   `Dynamics.so3Cayley_mem_so3`, `Dynamics.isSymmetricRetractionOn_so3Cayley`, and
   `Dynamics.isMatrixRetractionOn_so3Cayley`.
2. **Closed-form inverse Cayley map and right-trivialized differential $\mathrm{dcay}_x$**:
   `Dynamics.so3CayleyInv`, `Dynamics.so3CayleyInv_so3Cayley`, `Dynamics.so3DCay`,
   `Dynamics.hasMatrixRightTrivDiffOn_so3Cayley`, `Dynamics.so3DCayInv`,
   `Dynamics.so3DCayInv_so3DCay`, `Dynamics.so3DCay_so3DCayInv`, and `Dynamics.so3DCayLinearEquiv`.
3. **Cayley implicit-midpoint coadjoint conservation vs. forward-Euler drift**:
   `Dynamics.cayleyCoadjointStep`, `Dynamics.cayleyCoadjointStep_implicit_midpoint`,
   `Dynamics.cayleyCoadjointStep_dotProduct_self`, `Dynamics.cayleyCoadjointStep_witness`,
   `Dynamics.forwardEulerCoadjointStep`, `Dynamics.forwardEulerCoadjointStep_dotProduct_self`, and
   `Dynamics.forwardEulerCoadjointStep_drift_witness`.

## Main declarations

* `Dynamics.cayleySigma`, `Dynamics.cayleySigma_pos`, `Dynamics.cayleySigma_mul_one_add`
* `Dynamics.so3Cayley`, `Dynamics.one_sub_hat_mul_so3Cayley`, `Dynamics.so3Cayley_eq_inv_mul_add`,
  `Dynamics.transpose_so3Cayley`, `Dynamics.so3Cayley_neg_mul_self`,
  `Dynamics.so3Cayley_mul_neg_self`, `Dynamics.det_so3Cayley`, `Dynamics.so3Cayley_mem_so3`
* `Dynamics.isSymmetricRetractionOn_so3Cayley`, `Dynamics.isMatrixRetractionOn_so3Cayley`
* `Dynamics.so3CayleyInv`, `Dynamics.so3CayleyInv_so3Cayley`
* `Dynamics.so3DCay`, `Dynamics.hasMatrixRightTrivDiffOn_so3Cayley`,
  `Dynamics.so3DCayInv`, `Dynamics.so3DCayInv_so3DCay`, `Dynamics.so3DCay_so3DCayInv`,
  `Dynamics.so3DCayLinearEquiv`
* `Dynamics.cayleyCoadjointStep`, `Dynamics.cayleyCoadjointStep_implicit_midpoint`,
  `Dynamics.cayleyCoadjointStep_dotProduct_self`, `Dynamics.cayleyCoadjointStep_witness`
* `Dynamics.forwardEulerCoadjointStep`, `Dynamics.forwardEulerCoadjointStep_dotProduct_self`,
  `Dynamics.forwardEulerCoadjointStep_drift_witness`
-/

public section

open PaperLib.Dynamics

namespace Dynamics

open Filter Matrix Set Topology
open scoped ContDiff Matrix Matrix.Norms.Operator

/-! ### 1. Rational Cayley Retraction on `SO(3)` -/

section SO3Cayley

/-- Cayley denominator inverse $\sigma(x) := (1 + \|x\|^2)^{-1}$ on $\mathbb{R}^3$. -/
@[expose] noncomputable def cayleySigma (x : Fin 3 → ℝ) : ℝ := (1 + x ⬝ᵥ x)⁻¹

theorem cayleySigma_def (x : Fin 3 → ℝ) : cayleySigma x = (1 + x ⬝ᵥ x)⁻¹ := rfl

private lemma fin3_dotProduct_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  positivity

/-- Strict positivity `0 < cayleySigma x` for every `x : Fin 3 → ℝ`. -/
theorem cayleySigma_pos (x : Fin 3 → ℝ) : 0 < cayleySigma x := by
  rw [cayleySigma_def, inv_pos]
  linarith [fin3_dotProduct_self_nonneg x]

/-- Normalization identity `cayleySigma x * (1 + x ⬝ᵥ x) = 1`. -/
theorem cayleySigma_mul_one_add (x : Fin 3 → ℝ) : cayleySigma x * (1 + x ⬝ᵥ x) = 1 :=
  inv_mul_cancel₀ (by linarith [fin3_dotProduct_self_nonneg x])

/-- **$\mathrm{SO}(3)$ Cayley retraction** $\mathrm{cay}(\hat{x}) = I + 2\sigma(x)\hat{x} +
2\sigma(x)\hat{x}^2$ mapping $\mathbb{R}^3 \cong \mathfrak{so}(3)$ into $\mathrm{SO}(3)$. -/
@[expose] noncomputable def so3Cayley (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (2 * cayleySigma x) • TauCeti.crossProductMatrix ℝ x +
    (2 * cayleySigma x) • (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x)

theorem so3Cayley_def (x : Fin 3 → ℝ) :
    so3Cayley x = 1 + (2 * cayleySigma x) • TauCeti.crossProductMatrix ℝ x +
      (2 * cayleySigma x) •
        (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x) := rfl

@[simp, grind =]
theorem so3Cayley_zero : so3Cayley 0 = 1 := by
  simp [so3Cayley_def]

private theorem crossProductMatrix_cube (x : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ x *
        (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x) =
      -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) • TauCeti.crossProductMatrix ℝ x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [TauCeti.crossProductMatrix_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring)

/-- Rational matrix identity $(I - \hat{x})\,\mathrm{cay}(\hat{x}) = I + \hat{x}$. -/
theorem one_sub_hat_mul_so3Cayley (x : Fin 3 → ℝ) :
    (1 - TauCeti.crossProductMatrix ℝ x) * so3Cayley x =
      1 + TauCeti.crossProductMatrix ℝ x := by
  have hσ : (2 * cayleySigma x) * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 2 := by
    have h1 : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
    linarith
  set X : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ x
  set s : ℝ := 2 * cayleySigma x
  rw [so3Cayley_def]
  calc (1 - X) * (1 + s • X + s • (X * X))
      = 1 + s • X + s • (X * X) - X - s • (X * X) - s • (X * (X * X)) := by
        simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.mul_smul]
        abel
    _ = 1 + (s * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) - 1) • X := by
        rw [show X * (X * X) = -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) • X from crossProductMatrix_cube x]
        module
    _ = 1 + X := by rw [hσ]; norm_num

/-- Commuting rational matrix identity $\mathrm{cay}(\hat{x})\,(I - \hat{x}) = I + \hat{x}$. -/
theorem so3Cayley_mul_one_sub_hat (x : Fin 3 → ℝ) :
    so3Cayley x * (1 - TauCeti.crossProductMatrix ℝ x) =
      1 + TauCeti.crossProductMatrix ℝ x := by
  have hσ : (2 * cayleySigma x) * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 2 := by
    have h1 : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
    linarith
  set X : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ x
  set s : ℝ := 2 * cayleySigma x
  rw [so3Cayley_def]
  calc (1 + s • X + s • (X * X)) * (1 - X)
      = 1 + s • X + s • (X * X) - X - s • (X * X) - s • (X * (X * X)) := by
        simp only [mul_sub, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_assoc]
        abel
    _ = 1 + (s * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) - 1) • X := by
        rw [show X * (X * X) = -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) • X from crossProductMatrix_cube x]
        module
    _ = 1 + X := by rw [hσ]; norm_num

/-- Determinant $\det(I - \hat{x}) = 1 + \|x\|^2 > 0$. -/
theorem det_one_sub_hat (x : Fin 3 → ℝ) :
    (1 - TauCeti.crossProductMatrix ℝ x).det = 1 + x ⬝ᵥ x := by
  rw [Matrix.det_fin_three]
  simp only [TauCeti.crossProductMatrix_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, dotProduct, Fin.sum_univ_three, Fin.isValue]
  norm_num [ite_true, ite_false]; ring

/-- **Cayley rational fractional form**
$\mathrm{cay}(\hat{x}) = (I - \hat{x})^{-1}(I + \hat{x})$. -/
theorem so3Cayley_eq_inv_mul_add (x : Fin 3 → ℝ) :
    so3Cayley x = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
      (1 + TauCeti.crossProductMatrix ℝ x) := by
  have hdet : IsUnit (1 - TauCeti.crossProductMatrix ℝ x).det := by
    rw [det_one_sub_hat, isUnit_iff_ne_zero]
    linarith [fin3_dotProduct_self_nonneg x]
  calc so3Cayley x
      = ((1 - TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 - TauCeti.crossProductMatrix ℝ x)) *
          so3Cayley x := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
          ((1 - TauCeti.crossProductMatrix ℝ x) * so3Cayley x) := by rw [Matrix.mul_assoc]
    _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
          (1 + TauCeti.crossProductMatrix ℝ x) := by rw [one_sub_hat_mul_so3Cayley]

/-- Transpose identity $\mathrm{cay}(\hat{x})^T = \mathrm{cay}(-\hat{x})$. -/
theorem transpose_so3Cayley (x : Fin 3 → ℝ) : (so3Cayley x)ᵀ = so3Cayley (-x) := by
  have hσ : cayleySigma (-x) = cayleySigma x := by
    simp [cayleySigma_def, neg_dotProduct, dotProduct_neg]
  rw [so3Cayley_def, so3Cayley_def, hσ, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, map_neg, smul_neg,
    neg_mul_neg]

/-- Left-inverse symmetry $\mathrm{cay}(-\hat{x})\,\mathrm{cay}(\hat{x}) = I$. -/
theorem so3Cayley_neg_mul_self (x : Fin 3 → ℝ) : so3Cayley (-x) * so3Cayley x = 1 := by
  have h1 : (1 + TauCeti.crossProductMatrix ℝ x) * so3Cayley (-x) =
      1 - TauCeti.crossProductMatrix ℝ x := by
    have h := one_sub_hat_mul_so3Cayley (-x)
    simpa [map_neg, ← sub_eq_add_neg] using h
  have hdet : IsUnit (1 + TauCeti.crossProductMatrix ℝ x).det := by
    have hd := det_one_sub_hat (-x)
    rw [map_neg, sub_neg_eq_add] at hd
    rw [hd, isUnit_iff_ne_zero]
    linarith [fin3_dotProduct_self_nonneg (-x)]
  have hmul : (1 + TauCeti.crossProductMatrix ℝ x) * (so3Cayley (-x) * so3Cayley x) =
      (1 + TauCeti.crossProductMatrix ℝ x) * 1 := by
    calc (1 + TauCeti.crossProductMatrix ℝ x) * (so3Cayley (-x) * so3Cayley x)
        = ((1 + TauCeti.crossProductMatrix ℝ x) * so3Cayley (-x)) * so3Cayley x := by
          rw [Matrix.mul_assoc]
      _ = (1 - TauCeti.crossProductMatrix ℝ x) * so3Cayley x := by rw [h1]
      _ = 1 + TauCeti.crossProductMatrix ℝ x := one_sub_hat_mul_so3Cayley x
      _ = (1 + TauCeti.crossProductMatrix ℝ x) * 1 := (Matrix.mul_one _).symm
  calc so3Cayley (-x) * so3Cayley x
      = ((1 + TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 + TauCeti.crossProductMatrix ℝ x)) *
          (so3Cayley (-x) * so3Cayley x) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (1 + TauCeti.crossProductMatrix ℝ x)⁻¹ *
          ((1 + TauCeti.crossProductMatrix ℝ x) * (so3Cayley (-x) * so3Cayley x)) := by
        rw [Matrix.mul_assoc]
    _ = (1 + TauCeti.crossProductMatrix ℝ x)⁻¹ *
          ((1 + TauCeti.crossProductMatrix ℝ x) * 1) := by rw [hmul]
    _ = 1 := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Right-inverse symmetry $\mathrm{cay}(\hat{x})\,\mathrm{cay}(-\hat{x}) = I$. -/
theorem so3Cayley_mul_neg_self (x : Fin 3 → ℝ) : so3Cayley x * so3Cayley (-x) = 1 := by
  simpa using so3Cayley_neg_mul_self (-x)

/-- Special-orthogonal determinant $\det(\mathrm{cay}(\hat{x})) = 1$. -/
theorem det_so3Cayley (x : Fin 3 → ℝ) : (so3Cayley x).det = 1 := by
  have hdet_sub : (1 - TauCeti.crossProductMatrix ℝ x).det ≠ 0 := by
    rw [det_one_sub_hat]
    linarith [fin3_dotProduct_self_nonneg x]
  have hdet_add : (1 + TauCeti.crossProductMatrix ℝ x).det =
      (1 - TauCeti.crossProductMatrix ℝ x).det := by
    rw [← Matrix.det_transpose, Matrix.transpose_add, Matrix.transpose_one,
      TauCeti.transpose_crossProductMatrix, sub_eq_add_neg]
  have hmul := congrArg Matrix.det (one_sub_hat_mul_so3Cayley x)
  rw [Matrix.det_mul, hdet_add] at hmul
  exact mul_left_cancel₀ hdet_sub (hmul.trans (mul_one _).symm)

/-- **Every Cayley rotation $\mathrm{cay}(\hat{x})$ lies in $\mathrm{SO}(3)$**. -/
theorem so3Cayley_mem_so3 (x : Fin 3 → ℝ) :
    so3Cayley x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    transpose_so3Cayley]
  exact ⟨so3Cayley_mul_neg_self x, det_so3Cayley x⟩

/-- `so3Cayley` is a global symmetric matrix retraction on `Set.univ : Set (Fin 3 → ℝ)`. -/
theorem isSymmetricRetractionOn_so3Cayley :
    IsSymmetricRetractionOn so3Cayley Set.univ :=
  fun x _ ↦ ⟨Set.mem_univ (-x), so3Cayley_neg_mul_self x, so3Cayley_mul_neg_self x⟩

/-- `so3Cayley` is a global $C^1$ matrix Lie-group retraction on `Set.univ : Set (Fin 3 → ℝ)`
along `(2 : ℝ) • crossProductMatrixCLM`. -/
theorem isMatrixRetractionOn_so3Cayley :
    IsMatrixRetractionOn ((2 : ℝ) • crossProductMatrixCLM)
      so3Cayley Set.univ := by
  have hσ_pos : ∀ x : Fin 3 → ℝ, 1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := fun x ↦ by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) so3Cayley := by
    have hdenom : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Fin 3 → ℝ ↦ (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹) :=
      ContDiff.inv (by fun_prop) hσ_pos
    have hhat : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : Fin 3 → ℝ ↦ TauCeti.crossProductMatrix ℝ x) :=
      crossProductMatrixCLM.contDiff
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (2 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹) • TauCeti.crossProductMatrix ℝ x +
          (2 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹) •
            (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x)) :=
      (contDiff_const.add ((contDiff_const.mul hdenom).smul hhat)).add
        ((contDiff_const.mul hdenom).smul (hhat.mul hhat))
    have hfun : so3Cayley = fun x : Fin 3 → ℝ ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (2 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹) • TauCeti.crossProductMatrix ℝ x +
          (2 * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))⁻¹) •
            (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x) := by
      funext x
      simp [so3Cayley_def, cayleySigma_def, dotProduct, Fin.sum_univ_three, sq]
    rw [hfun]
    exact h1
  refine ⟨Set.mem_univ 0, isOpen_univ, so3Cayley_zero, ?_, ?_,
    (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn⟩
  · have hd_hat : HasFDerivAt (fun x : Fin 3 → ℝ ↦ TauCeti.crossProductMatrix ℝ x)
        (crossProductMatrixCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) 0 :=
      crossProductMatrixCLM.hasFDerivAt
    let p (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
    have hp (i : Fin 3) := (p i).hasFDerivAt (x := (0 : Fin 3 → ℝ)) |>.pow 2
    have hsq := (((hp 0).add (hp 1)).add (hp 2)).const_add (1 : ℝ)
    have hinv : HasDerivAt (fun t : ℝ ↦ 2 * t⁻¹) (-2)
        (1 + ((0 : Fin 3 → ℝ) 0 ^ 2 + (0 : Fin 3 → ℝ) 1 ^ 2 + (0 : Fin 3 → ℝ) 2 ^ 2)) := by
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (2 : ℝ)
    have hcomp := hinv.comp_hasFDerivAt (0 : Fin 3 → ℝ) hsq
    have hd_σ :=
      (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x : Fin 3 → ℝ ↦
        show 2 * cayleySigma x = _ by
          simp [cayleySigma_def, dotProduct, Fin.sum_univ_three, sq]; rfl)).congr_fderiv
        (ContinuousLinearMap.ext fun η ↦ show _ = (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) η by simp [p])
    have hterm1 : HasFDerivAt
        (fun x : Fin 3 → ℝ ↦ (2 * cayleySigma x) • TauCeti.crossProductMatrix ℝ x)
        ((2 : ℝ) • (crossProductMatrixCLM :
          (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ)) 0 := by
      have h := HasFDerivAt.smul (𝕜 := ℝ) hd_σ hd_hat
      refine h.congr_fderiv ?_
      ext η i j
      simp [cayleySigma_def]
      rfl
    have hterm2 : HasFDerivAt
        (fun x : Fin 3 → ℝ ↦
          (2 * cayleySigma x) • (TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x))
        (0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) 0 := by
      have hmul : HasFDerivAt
          (fun x : Fin 3 → ℝ ↦ TauCeti.crossProductMatrix ℝ x * TauCeti.crossProductMatrix ℝ x)
          (0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) 0 := by
        let mulB := ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)
        have hb := (mulB.isBoundedBilinearMap.hasFDerivAt
          (TauCeti.crossProductMatrix ℝ 0, TauCeti.crossProductMatrix ℝ 0)).comp
          (0 : Fin 3 → ℝ) (hd_hat.prodMk hd_hat)
        refine hb.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun η ↦ ?_
        change _ = (0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) η
        simp [mulB]
      have h := HasFDerivAt.smul (𝕜 := ℝ) hd_σ hmul
      refine h.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun η ↦ ?_
      change ((2 * cayleySigma 0) • (0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) +
        ContinuousLinearMap.smulRight (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
          (TauCeti.crossProductMatrix ℝ 0 * TauCeti.crossProductMatrix ℝ 0)) η =
        (0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) η
      simp
    have hall := ((hasFDerivAt_const (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Fin 3 → ℝ)).add
      hterm1).add hterm2
    refine hall.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun η ↦ ?_
    change ((0 : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ) +
      (2 : ℝ) • crossProductMatrixCLM + 0) η =
      ((2 : ℝ) • crossProductMatrixCLM) η
    simp
  · intro ξ _
    exact (Matrix.isUnit_iff_isUnit_det _).mpr ((det_so3Cayley ξ) ▸ isUnit_one)

/-! ### 2. Inverse Cayley Map and Right-Trivialized Differential `dcay` -/

/-- Rational inverse Cayley map $\mathrm{cay}^{-1}(R) = \frac{1}{1 + \mathrm{Tr}(R)}
(R - R^T)^\vee$ on $\mathrm{SO}(3) \setminus \{\mathrm{Tr}(R) = -1\}$. -/
@[expose] noncomputable def so3CayleyInv (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (1 / (1 + Matrix.trace R)) • skewAxialVec (R - Rᵀ)

theorem so3CayleyInv_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    so3CayleyInv R = (1 / (1 + Matrix.trace R)) • skewAxialVec (R - Rᵀ) := rfl

/-- Exact left-inverse identity `so3CayleyInv (so3Cayley x) = x` for all `x : Fin 3 → ℝ`. -/
@[simp, grind =]
theorem so3CayleyInv_so3Cayley (x : Fin 3 → ℝ) : so3CayleyInv (so3Cayley x) = x := by
  have hσ : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
  have htr : 1 + Matrix.trace (so3Cayley x) = 4 * cayleySigma x := by
    simp only [so3Cayley_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ite_true, smul_eq_mul]
    linear_combination -4 * hσ
  have hax : skewAxialVec (so3Cayley x - (so3Cayley x)ᵀ) = (4 * cayleySigma x) • x := by
    ext i
    fin_cases i <;>
      (simp only [so3Cayley_def, skewAxialVec_def, TauCeti.crossProductMatrix_apply,
        Matrix.sub_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.ext_iff,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.sum_univ_three, Fin.isValue,
        smul_eq_mul, ite_false, Nat.zero_ne_add_one, Nat.add_one_ne_zero,
        Nat.succ_inj, zero_ne_one]; ring)
  rw [so3CayleyInv_def, htr, hax, smul_smul]
  have hσ_ne : cayleySigma x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hσ
    norm_num at hσ
  have hcoef : (1 / (4 * cayleySigma x)) * (4 * cayleySigma x) = 1 := by
    field_simp
  rw [hcoef, one_smul]

/-- **Right-trivialized differential of the Cayley map** $\mathrm{dcay}_x(\eta) = 2\sigma(x) (I +
\hat{x}) \eta = 2\sigma(x) (\eta + x \times \eta)$. -/
@[expose] noncomputable def so3DCay (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (2 * cayleySigma x) •
    (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) + crossAdCLM x)

theorem so3DCay_def (x : Fin 3 → ℝ) :
    so3DCay x = (2 * cayleySigma x) •
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) + crossAdCLM x) := rfl

@[simp, grind =]
theorem so3DCay_apply (x η : Fin 3 → ℝ) :
    so3DCay x η = (2 * cayleySigma x) • (η + x ⨯₃ η) := by
  ext i
  fin_cases i <;>
    simp [so3DCay_def, crossAdCLM_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two] <;> ring

/-- `so3DCay` is the exact right-trivialized differential of `so3Cayley` on `Set.univ`
(`HasMatrixRightTrivDiffOn`). -/
theorem hasMatrixRightTrivDiffOn_so3Cayley :
    HasMatrixRightTrivDiffOn crossProductMatrixCLM so3Cayley so3DCay Set.univ := by
  have hRet := isMatrixRetractionOn_so3Cayley
  intro x hx
  rw [hasMatrixRightTrivDiffAt_iff_matrixRightTrivDiff (hRet.isUnit hx)]
  intro η
  have hdiff : DifferentiableAt ℝ so3Cayley x := hRet.differentiableAt hx
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • η) η 0 := by
    simpa using (HasDerivAt.smul_const (𝕜 := ℝ) (hasDerivAt_id (0 : ℝ)) η).const_add x
  have hf_so3 :=
    (by simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt :
      HasFDerivAt so3Cayley (fderiv ℝ so3Cayley x) ((fun s : ℝ ↦ x + s • η) 0)).comp_hasDerivAt 0
      hline
  have hhat_line : ∀ s : ℝ,
      TauCeti.crossProductMatrix ℝ (x + s • η) =
        TauCeti.crossProductMatrix ℝ x + s • TauCeti.crossProductMatrix ℝ η := fun s ↦ by
    rw [map_add, map_smul]
  let X₀ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ x
  let H₀ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ η
  have hs := HasDerivAt.smul_const (𝕜 := ℝ) (hasDerivAt_id (0 : ℝ)) H₀
  have hd_sub :=
    ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)).sub
      ((hasDerivAt_const (0 : ℝ) X₀).add hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hd_add :=
    ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)).add
      ((hasDerivAt_const (0 : ℝ) X₀).add hs)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  have hprod := hd_sub.fun_mul hf_so3
  have heq := (hprod.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, id_eq, X₀, H₀]
    rw [← hhat_line, one_sub_hat_mul_so3Cayley])).unique hd_add
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, id_eq, X₀, H₀,
    zero_smul, add_zero, zero_sub, zero_add, one_smul] at heq
  have hdet_sub : IsUnit (1 - TauCeti.crossProductMatrix ℝ x).det := by
    rw [det_one_sub_hat, isUnit_iff_ne_zero]
    linarith [fin3_dotProduct_self_nonneg x]
  have hdet_cay : IsUnit (so3Cayley x).det := by
    rw [det_so3Cayley]; exact isUnit_one
  have hsolve : (1 - TauCeti.crossProductMatrix ℝ x) *
      (matrixRightTrivDiff so3Cayley x η * so3Cayley x) =
      TauCeti.crossProductMatrix ℝ η * (1 + so3Cayley x) := by
    rw [matrixRightTrivDiff_mul_self (hRet.isUnit hx)]
    calc (1 - TauCeti.crossProductMatrix ℝ x) * fderiv ℝ so3Cayley x η
        = (-TauCeti.crossProductMatrix ℝ η * so3Cayley x +
            (1 - TauCeti.crossProductMatrix ℝ x) * fderiv ℝ so3Cayley x η) +
            TauCeti.crossProductMatrix ℝ η * so3Cayley x := by
          rw [neg_mul]; abel
      _ = TauCeti.crossProductMatrix ℝ η + TauCeti.crossProductMatrix ℝ η * so3Cayley x :=
          congrArg (· + TauCeti.crossProductMatrix ℝ η * so3Cayley x) heq
      _ = TauCeti.crossProductMatrix ℝ η * (1 + so3Cayley x) := by
          rw [mul_add, mul_one]
  have hpoly : (1 - TauCeti.crossProductMatrix ℝ x) *
      (crossProductMatrixCLM (so3DCay x η) * so3Cayley x) =
      TauCeti.crossProductMatrix ℝ η * (1 + so3Cayley x) := by
    have hσ : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
    have hcore : (1 - TauCeti.crossProductMatrix ℝ x) *
        crossProductMatrixCLM (so3DCay x η) *
        (1 + TauCeti.crossProductMatrix ℝ x) =
        (2 : ℝ) • TauCeti.crossProductMatrix ℝ η := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; ring
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (-2 * η 2) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (2 * η 1) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (2 * η 2) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; ring
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (-2 * η 0) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (-2 * η 1) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; linear_combination (2 * η 0) * hσ
      · simp only [so3DCay_apply, crossProductMatrixCLM_apply,
          TauCeti.crossProductMatrix_apply, crossProduct_apply_zero,
          crossProduct_apply_one, crossProduct_apply_two,
          Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Pi.smul_apply, Pi.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one,
          Fin.val_two, ite_true, Fin.sum_univ_three, Fin.isValue, smul_eq_mul]
        norm_num [ite_true, ite_false]; ring
    have hinv_sub : (1 - TauCeti.crossProductMatrix ℝ x) *
        (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ hdet_sub
    have hcomm_inv : (1 + TauCeti.crossProductMatrix ℝ x) *
        (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ =
        (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
          (1 + TauCeti.crossProductMatrix ℝ x) := by
      calc (1 + TauCeti.crossProductMatrix ℝ x) * (1 - TauCeti.crossProductMatrix ℝ x)⁻¹
          = ((1 - TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 - TauCeti.crossProductMatrix ℝ x)) *
              ((1 + TauCeti.crossProductMatrix ℝ x) * (1 - TauCeti.crossProductMatrix ℝ x)⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hdet_sub, Matrix.one_mul]
        _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
              ((1 - TauCeti.crossProductMatrix ℝ x) * (1 + TauCeti.crossProductMatrix ℝ x)) *
              (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
              ((1 + TauCeti.crossProductMatrix ℝ x) * (1 - TauCeti.crossProductMatrix ℝ x)) *
              (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by
            have hc : (1 - TauCeti.crossProductMatrix ℝ x) * (1 + TauCeti.crossProductMatrix ℝ x) =
                (1 + TauCeti.crossProductMatrix ℝ x) * (1 - TauCeti.crossProductMatrix ℝ x) := by
              simp only [sub_mul, mul_add, mul_sub, add_mul, one_mul, mul_one]; abel
            rw [hc]
        _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
              (1 + TauCeti.crossProductMatrix ℝ x) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_sub, Matrix.mul_one]
    have h1_add : 1 + so3Cayley x = (2 : ℝ) • (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by
      calc 1 + so3Cayley x
          = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 - TauCeti.crossProductMatrix ℝ x) +
              (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 + TauCeti.crossProductMatrix ℝ x) := by
            rw [Matrix.nonsing_inv_mul _ hdet_sub, so3Cayley_eq_inv_mul_add]
        _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
              ((1 - TauCeti.crossProductMatrix ℝ x) + (1 + TauCeti.crossProductMatrix ℝ x)) := by
            rw [← mul_add]
        _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
              ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
            congr 1; ext a b; simp; ring
        _ = (2 : ℝ) • (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by
            rw [Matrix.mul_smul, Matrix.mul_one]
    calc (1 - TauCeti.crossProductMatrix ℝ x) *
          (crossProductMatrixCLM (so3DCay x η) * so3Cayley x)
        = ((1 - TauCeti.crossProductMatrix ℝ x) *
            crossProductMatrixCLM (so3DCay x η) *
            (1 + TauCeti.crossProductMatrix ℝ x)) *
            (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by
          rw [so3Cayley_eq_inv_mul_add, ← hcomm_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = ((2 : ℝ) • TauCeti.crossProductMatrix ℝ η) *
            (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ := by rw [hcore]
      _ = TauCeti.crossProductMatrix ℝ η * (1 + so3Cayley x) := by
          rw [h1_add, Matrix.smul_mul, Matrix.mul_smul]
  have hcancel1 : matrixRightTrivDiff so3Cayley x η * so3Cayley x =
      crossProductMatrixCLM (so3DCay x η) * so3Cayley x := by
    calc matrixRightTrivDiff so3Cayley x η * so3Cayley x
        = ((1 - TauCeti.crossProductMatrix ℝ x)⁻¹ * (1 - TauCeti.crossProductMatrix ℝ x)) *
            (matrixRightTrivDiff so3Cayley x η * so3Cayley x) := by
          rw [Matrix.nonsing_inv_mul _ hdet_sub, Matrix.one_mul]
      _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
            ((1 - TauCeti.crossProductMatrix ℝ x) *
              (matrixRightTrivDiff so3Cayley x η * so3Cayley x)) := by
          rw [Matrix.mul_assoc]
      _ = (1 - TauCeti.crossProductMatrix ℝ x)⁻¹ *
            ((1 - TauCeti.crossProductMatrix ℝ x) *
              (crossProductMatrixCLM (so3DCay x η) * so3Cayley x)) := by
          rw [hsolve, hpoly]
      _ = crossProductMatrixCLM (so3DCay x η) * so3Cayley x := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_sub, Matrix.one_mul]
  calc matrixRightTrivDiff so3Cayley x η
      = (matrixRightTrivDiff so3Cayley x η * so3Cayley x) * (so3Cayley x)⁻¹ := by
        rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet_cay, mul_one]
    _ = (crossProductMatrixCLM (so3DCay x η) * so3Cayley x) * (so3Cayley x)⁻¹ := by
        rw [hcancel1]
    _ = crossProductMatrixCLM (so3DCay x η) := by
        rw [mul_assoc, Matrix.mul_nonsing_inv _ hdet_cay, mul_one]

/-- **Explicit inverse right-trivialized differential of the Cayley map**:
$\mathrm{dcay}_x^{-1}(z) = \frac{1}{2}(I - \hat{x} + x x^T) z = \frac{1}{2}(z - x \times z +
(x \cdot z) x)$. -/
@[expose] noncomputable def so3DCayInv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - crossAdCLM x +
      (dotDual x).smulRight x)

theorem so3DCayInv_def (x : Fin 3 → ℝ) :
    so3DCayInv x = (1 / 2 : ℝ) •
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ) - crossAdCLM x +
        (dotDual x).smulRight x) := rfl

@[simp, grind =]
theorem so3DCayInv_apply (x z : Fin 3 → ℝ) :
    so3DCayInv x z = (1 / 2 : ℝ) • (z - x ⨯₃ z + (x ⬝ᵥ z) • x) := by
  ext i
  fin_cases i <;>
    simp [so3DCayInv_def, crossAdCLM_apply, dotDual_apply,
      crossProduct_apply_zero, crossProduct_apply_one,
      crossProduct_apply_two, dotProduct] <;> ring

/-- Left-inverse identity `so3DCayInv x (so3DCay x η) = η`. -/
@[grind =]
theorem so3DCayInv_so3DCay (x η : Fin 3 → ℝ) : so3DCayInv x (so3DCay x η) = η := by
  have hσ : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
  ext i
  fin_cases i
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination η 0 * hσ
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination η 1 * hσ
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination η 2 * hσ

/-- Right-inverse identity `so3DCay x (so3DCayInv x z) = z`. -/
@[grind =]
theorem so3DCay_so3DCayInv (x z : Fin 3 → ℝ) : so3DCay x (so3DCayInv x z) = z := by
  have hσ : cayleySigma x * (1 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using cayleySigma_mul_one_add x
  ext i
  fin_cases i
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination z 0 * hσ
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination z 1 * hσ
  · simp [so3DCayInv_apply, so3DCay_apply, crossProduct_apply_zero,
      crossProduct_apply_one, crossProduct_apply_two,
      dotProduct, Fin.sum_univ_three]
    linear_combination z 2 * hσ

/-- Continuous linear equivalence $\mathrm{dcay}_x : \mathbb{R}^3 \simeqL[\mathbb{R}] \mathbb{R}^3$
for every $x \in \mathbb{R}^3$. -/
@[expose] noncomputable def so3DCayLinearEquiv (x : Fin 3 → ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toLinearMap := (so3DCay x).toLinearMap
  invFun := so3DCayInv x
  left_inv := so3DCayInv_so3DCay x
  right_inv := so3DCay_so3DCayInv x
  continuous_toFun := (so3DCay x).continuous
  continuous_invFun := (so3DCayInv x).continuous

@[simp, grind =]
theorem so3DCayLinearEquiv_apply (x η : Fin 3 → ℝ) :
    so3DCayLinearEquiv x η = so3DCay x η :=
  rfl

@[simp, grind =]
theorem so3DCayLinearEquiv_symm_apply (x z : Fin 3 → ℝ) :
    (so3DCayLinearEquiv x).symm z = so3DCayInv x z :=
  rfl

end SO3Cayley

/-! ### 3. Cayley Coadjoint Norm Conservation vs. Forward-Euler Drift -/

section CayleyCoadjointWitnesses

/-- Unforced Cayley coadjoint transport step $\Pi_1 = \mathrm{cay}(h\widehat{\omega})^T \Pi_0$
on $\mathfrak{so}(3)^* \cong \mathbb{R}^3$. -/
@[expose] noncomputable def cayleyCoadjointStep (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (so3Cayley (h • angVel))ᵀ *ᵥ mom₀

theorem cayleyCoadjointStep_def (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    cayleyCoadjointStep h angVel mom₀ = (so3Cayley (h • angVel))ᵀ *ᵥ mom₀ :=
  rfl

/-- **Implicit midpoint relation**: $\Pi_1 = \mathrm{cay}(h\widehat{\omega})^T \Pi_0$ satisfies
$\Pi_1 - \Pi_0 = h\,(\Pi_1 + \Pi_0) \times \omega$ identically for all $h, \omega, \Pi_0$. -/
theorem cayleyCoadjointStep_implicit_midpoint (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    cayleyCoadjointStep h angVel mom₀ - mom₀ =
      h • ((cayleyCoadjointStep h angVel mom₀ + mom₀) ⨯₃ angVel) := by
  have h1 : (1 + TauCeti.crossProductMatrix ℝ (h • angVel)) *ᵥ
      cayleyCoadjointStep h angVel mom₀ =
      (1 - TauCeti.crossProductMatrix ℝ (h • angVel)) *ᵥ mom₀ := by
    rw [cayleyCoadjointStep_def, transpose_so3Cayley, Matrix.mulVec_mulVec]
    have hmat : (1 + TauCeti.crossProductMatrix ℝ (h • angVel)) * so3Cayley (-(h • angVel)) =
        1 - TauCeti.crossProductMatrix ℝ (h • angVel) := by
      simpa [map_neg, sub_eq_add_neg] using one_sub_hat_mul_so3Cayley (-(h • angVel))
    rw [hmat]
  ext i
  have hi := congrFun h1 i
  fin_cases i <;>
    (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, TauCeti.crossProductMatrix_apply, Matrix.of_apply, Pi.sub_apply,
      Pi.smul_apply, Fin.isValue, smul_eq_mul] at hi ⊢;
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two,
        ite_true, ite_false, Nat.zero_ne_add_one, Nat.add_one_ne_zero, Nat.succ_inj,
        zero_ne_one] at hi ⊢;
      linarith)

/-- **Exact Casimir norm conservation**: $|\mathrm{cay}(h\widehat{\omega})^T \Pi_0|^2 =
|\Pi_0|^2$ for every $h \in \mathbb{R}$ and $\omega, \Pi_0 \in \mathbb{R}^3$. -/
theorem cayleyCoadjointStep_dotProduct_self (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    cayleyCoadjointStep h angVel mom₀ ⬝ᵥ cayleyCoadjointStep h angVel mom₀ = mom₀ ⬝ᵥ mom₀ := by
  rw [cayleyCoadjointStep_def, transpose_so3Cayley]
  have horth : (so3Cayley (-(h • angVel)))ᵀ * so3Cayley (-(h • angVel)) = 1 := by
    rw [transpose_so3Cayley, neg_neg]
    exact so3Cayley_mul_neg_self (h • angVel)
  calc (so3Cayley (-(h • angVel)) *ᵥ mom₀) ⬝ᵥ (so3Cayley (-(h • angVel)) *ᵥ mom₀)
      = ((so3Cayley (-(h • angVel)) *ᵥ mom₀) ᵥ* so3Cayley (-(h • angVel))) ⬝ᵥ mom₀ := by
        rw [Matrix.dotProduct_mulVec]
    _ = ((so3Cayley (-(h • angVel)))ᵀ *ᵥ (so3Cayley (-(h • angVel)) *ᵥ mom₀)) ⬝ᵥ mom₀ := by
        rw [← Matrix.mulVec_transpose]
    _ = (((so3Cayley (-(h • angVel)))ᵀ * so3Cayley (-(h • angVel))) *ᵥ mom₀) ⬝ᵥ mom₀ := by
        rw [Matrix.mulVec_mulVec]
    _ = mom₀ ⬝ᵥ mom₀ := by rw [horth, Matrix.one_mulVec]

/-- **Nontrivial Cayley rotation witness**: for $h = 1$, $\omega = (0, 0, 1)$, and
$\Pi_0 = (1, 0, 2)$, one obtains $\Pi_1 = (0, -1, 2) \neq \Pi_0$ with
$|\Pi_1|^2 = 5 = |\Pi_0|^2$. -/
theorem cayleyCoadjointStep_witness :
    cayleyCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] = ![0, -1, 2] ∧
      cayleyCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] ≠ ![1, 0, 2] ∧
      cayleyCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] ⬝ᵥ
        cayleyCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] = 5 := by
  have hstep : cayleyCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] = ![0, -1, 2] := by
    ext i
    fin_cases i <;>
      simp [cayleyCoadjointStep_def, so3Cayley_def, cayleySigma_def, Matrix.mulVec,
        Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
        TauCeti.crossProductMatrix_apply, dotProduct, Fin.sum_univ_three]
    all_goals norm_num
  refine ⟨hstep, ?_, ?_⟩
  · rw [hstep]
    intro h0
    have h00 := congrFun h0 0
    norm_num at h00
  · rw [hstep]
    simp [dotProduct, Fin.sum_univ_three]
    norm_num

/-- Explicit forward-Euler coadjoint step $\Pi_1^{\mathrm{FE}} = \Pi_0 + h(\Pi_0 \times \omega)$. -/
@[expose] noncomputable def forwardEulerCoadjointStep (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  mom₀ + h • (mom₀ ⨯₃ angVel)

theorem forwardEulerCoadjointStep_def (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    forwardEulerCoadjointStep h angVel mom₀ = mom₀ + h • (mom₀ ⨯₃ angVel) :=
  rfl

/-- **Exact forward-Euler Casimir drift formula**:
$|\Pi_1^{\mathrm{FE}}|^2 = |\Pi_0|^2 + h^2 |\Pi_0 \times \omega|^2$. -/
theorem forwardEulerCoadjointStep_dotProduct_self (h : ℝ) (angVel mom₀ : Fin 3 → ℝ) :
    forwardEulerCoadjointStep h angVel mom₀ ⬝ᵥ forwardEulerCoadjointStep h angVel mom₀ =
      mom₀ ⬝ᵥ mom₀ + h ^ 2 * ((mom₀ ⨯₃ angVel) ⬝ᵥ (mom₀ ⨯₃ angVel)) := by
  simp only [forwardEulerCoadjointStep_def, dotProduct, Pi.add_apply, Pi.smul_apply,
    crossProduct_apply_zero, crossProduct_apply_one, crossProduct_apply_two,
    Fin.sum_univ_three, smul_eq_mul]
  ring

/-- **Sharpness witness**: for $h = 1$, $\omega = (0, 0, 1)$, and $\Pi_0 = (1, 0, 2)$,
forward Euler inflates $|\Pi_1^{\mathrm{FE}}|^2 = 6 > 5 = |\Pi_0|^2$. -/
theorem forwardEulerCoadjointStep_drift_witness :
    forwardEulerCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] ⬝ᵥ
      forwardEulerCoadjointStep 1 ![0, 0, 1] ![1, 0, 2] = 6 := by
  simp [forwardEulerCoadjointStep_def, dotProduct, crossProduct_apply_zero,
    crossProduct_apply_one, crossProduct_apply_two, Fin.sum_univ_three]
  norm_num

end CayleyCoadjointWitnesses

end Dynamics
