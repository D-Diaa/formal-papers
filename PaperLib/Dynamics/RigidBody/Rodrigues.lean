module

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.Geometry.Euclidean.CayleyTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Rescaled Rodrigues Formula, Cayley Chart, and Exponential Coordinates on $\mathrm{SO}(3)$

Rescaled Rodrigues parameterization of the special orthogonal group $\mathrm{SO}(3)$ by
Gibbs/Rodrigues vectors $\alpha \in \mathbb{R}^3$ (half-tangent convention
$\|\alpha\| = 2 \tan(\theta / 2)$), connecting directly to the real orthogonal Cayley transform
`Matrix.orthCayley` and matrix exponentials `NormedSpace.exp`:

1. **Rescaled Rodrigues formula & Cayley bridge**: `Dynamics.rodriguesMatrix`, the Cayley
   identification `rodriguesMatrix α = Matrix.orthCayley (-(1 / 2 : ℝ) • α^)`, $\mathrm{SO}(3)$
   membership, axis preservation, skew-symmetric extraction, trace formulas, and injectivity.
2. **Inverse Rodrigues chart on $\{R \in \mathrm{SO}(3) \mid 1 + \mathrm{tr}(R) \neq 0\}$**:
   `Dynamics.rodriguesOfMatrix`, the determinant identity $\det(1 + R) = 2(1 + \mathrm{tr}(R))$ on
   $\mathrm{SO}(3)$, unit characterization of $1 + R$, and the explicit bijection
   `Dynamics.rodriguesEquiv`.
3. **Rodrigues composition**: `Dynamics.rodriguesCompose`, multiplicative homomorphism
   `rodriguesMatrix (rodriguesCompose α₁ α₂) = rodriguesMatrix α₂ * rodriguesMatrix α₁` away from
   the locus $4 - \alpha_1 \cdot \alpha_2 = 0$, and left/right inverse cancellation laws.
4. **Exponential coordinates**: `Dynamics.eulerToRodrigues` and `Dynamics.rodriguesToEuler`, the
   Euler–Rodrigues exponential formula via `Dynamics.eq_mul_exp_of_deriv_eq_mul_const`, exact
   matching with `Dynamics.rodriguesMatrix`, and the rotation-angle trace formula.
5. **Quadratic inverse / small-angle branch**: `Dynamics.rodriguesBranch` solving
   $\frac{4}{4 + \|\alpha\|^2}\alpha = u$ on the unit ball $\|u\|^2 \le 1$, uniqueness in
   $\|\alpha\|^2 \le 4$, cubic residual bound $\|\mathrm{branch}(u) - u\|^2 \le \|u\|^6$, and
   non-existence for $\|u\|^2 > 1$.
6. **Concrete witnesses**: positive composition and non-commutativity witnesses for
   $\alpha_1 = (2, 0, 0)$, $\alpha_2 = (0, 2, 0)$, and non-existence witness at $u = (2, 0, 0)$.

## Main declarations

- **Rodrigues matrix & Cayley bridge**: `Dynamics.rodriguesMatrix`, `Dynamics.rodriguesMatrix_def`,
  `Dynamics.rodriguesMatrix_apply`, `Dynamics.rodriguesMatrix_zero`,
  `Dynamics.rodriguesMatrix_transpose`, `Dynamics.rodriguesMatrix_neg`,
  `Dynamics.rodriguesMatrix_eq_orthCayley`, `Dynamics.rodriguesMatrix_mem_specialOrthogonalGroup`,
  `Dynamics.rodriguesMatrix_mul_transpose`, `Dynamics.transpose_mul_rodriguesMatrix`,
  `Dynamics.det_rodriguesMatrix`, `Dynamics.rodriguesMatrix_mulVec`,
  `Dynamics.rodriguesMatrix_mulVec_self`, `Dynamics.transpose_rodriguesMatrix_mulVec_self`,
  `Dynamics.rodriguesMatrix_sub_transpose`, `Dynamics.skewAxialVec_rodriguesMatrix_sub_transpose`,
  `Dynamics.trace_rodriguesMatrix`, `Dynamics.one_add_trace_rodriguesMatrix`,
  `Dynamics.isUnit_one_add_rodriguesMatrix`, `Dynamics.rodriguesMatrix_injective`.
- **Inverse chart**: `Dynamics.rodriguesOfMatrix`, `Dynamics.rodriguesOfMatrix_def`,
  `Dynamics.rodriguesOfMatrix_one`, `Dynamics.rodriguesOfMatrix_rodriguesMatrix`,
  `Dynamics.det_one_add_of_mem_specialOrthogonalGroup`,
  `Dynamics.isUnit_one_add_iff_one_add_trace_ne_zero`,
  `Dynamics.rodriguesMatrix_rodriguesOfMatrix`, `Dynamics.one_add_trace_rodriguesMatrix_ne_zero`,
  `Dynamics.rodriguesEquiv`, `Dynamics.rodriguesEquiv_def`, `Dynamics.rodriguesEquiv_apply`,
  `Dynamics.rodriguesEquiv_symm_apply`.
- **Composition**: `Dynamics.rodriguesCompose`, `Dynamics.rodriguesCompose_def`,
  `Dynamics.rodriguesCompose_zero_left`, `Dynamics.rodriguesCompose_zero_right`,
  `Dynamics.rodriguesCompose_self_neg`, `Dynamics.neg_rodriguesCompose`,
  `Dynamics.rodriguesMatrix_rodriguesCompose`,
  `Dynamics.four_sub_dotProduct_rodriguesCompose_neg`,
  `Dynamics.rodriguesCompose_cancel_right`, `Dynamics.rodriguesCompose_cancel_left`.
- **Exponential coordinates**: `Dynamics.eulerToRodrigues`, `Dynamics.rodriguesToEuler`,
  `Dynamics.eulerToRodrigues_def`, `Dynamics.rodriguesToEuler_def`,
  `Dynamics.eulerToRodrigues_zero`, `Dynamics.rodriguesToEuler_zero`,
  `Dynamics.sqrt_dotProduct_rodriguesToEuler`, `Dynamics.sqrt_dotProduct_rodriguesToEuler_lt_pi`,
  `Dynamics.eulerToRodrigues_rodriguesToEuler`, `Dynamics.rodriguesToEuler_eulerToRodrigues`,
  `Dynamics.exp_crossProductMatrix_eq_eulerRodrigues`,
  `Dynamics.exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues`,
  `Dynamics.exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues_of_lt_pi`,
  `Dynamics.rodriguesMatrix_eq_exp_rodriguesToEuler`,
  `Dynamics.arccos_trace_sub_one_div_two_rodriguesMatrix`.
- **Quadratic branch**: `Dynamics.rodriguesBranch`, `Dynamics.rodriguesBranch_def`,
  `Dynamics.rodriguesBranch_zero`, `Dynamics.rodriguesBranch_spec`,
  `Dynamics.dotProduct_rodriguesBranch_le_four`, `Dynamics.dotProduct_rodriguesBranch_lt_four`,
  `Dynamics.rodriguesBranch_unique`, `Dynamics.dotProduct_rodriguesBranch_sub_le`,
  `Dynamics.not_exists_rodrigues_inverse_of_one_lt`.
- **Witnesses**: `Dynamics.rodriguesCompose_witness_eq`,
  `Dynamics.rodriguesMatrix_rodriguesCompose_witness`,
  `Dynamics.rodriguesCompose_witness_noncomm`,
  `Dynamics.not_exists_rodrigues_inverse_witness`.
-/

@[expose] public section

open PaperLib.Dynamics

namespace Dynamics

open Matrix
open scoped Matrix

/-! ### 1. Rescaled Rodrigues formula and Cayley bridge -/

section RodriguesFormula

private lemma four_add_dotProduct_pos (α : Fin 3 → ℝ) : 0 < 4 + α ⬝ᵥ α := by
  have hnn : 0 ≤ α ⬝ᵥ α := Matrix.dotProduct_self_nonneg α
  linarith

private lemma four_add_dotProduct_ne_zero (α : Fin 3 → ℝ) : 4 + α ⬝ᵥ α ≠ 0 :=
  (four_add_dotProduct_pos α).ne'

private lemma crossProductMatrix_cube (α : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ α) ^ 3 = -(α ⬝ᵥ α) • TauCeti.crossProductMatrix ℝ α := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  simp only [Matrix.toLin'_apply, pow_succ, pow_zero, Matrix.one_mul, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, Matrix.smul_mulVec, neg_smul, Matrix.neg_mulVec]
  rw [cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul, zero_sub]

private lemma skewAxialVec_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skewAxialVec (c • A) = c • skewAxialVec A := by
  ext i
  fin_cases i <;> simp [skewAxialVec_zero, skewAxialVec_one, skewAxialVec_two]

private lemma trace_crossProductMatrix (α : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ α).trace = 0 := by
  rw [Matrix.trace_fin_three, TauCeti.crossProductMatrix_apply]
  simp

private lemma trace_crossProductMatrix_sq (α : Fin 3 → ℝ) :
    ((TauCeti.crossProductMatrix ℝ α) ^ 2).trace = -2 * (α ⬝ᵥ α) := by
  rw [pow_two, Matrix.trace_fin_three, TauCeti.crossProductMatrix_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dotProduct]
  ring

private lemma neg_half_smul_crossProductMatrix_mem_skewAdjoint (α : Fin 3 → ℝ) :
    (-(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ α) ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [Matrix.mem_skewAdjoint_matrix_iff, Matrix.transpose_smul,
    TauCeti.transpose_crossProductMatrix, smul_neg, neg_smul, neg_neg]

/-- The rescaled Rodrigues rotation matrix attached to `α : Fin 3 → ℝ` (half-tangent scaling
`‖α‖ = 2 tan(θ / 2)`):
`R(α) = 1 + (4 / (4 + α ⬝ᵥ α)) • (α^ + (1 / 2) • (α^) ^ 2)`. -/
noncomputable def rodriguesMatrix (α : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (4 / (4 + α ⬝ᵥ α)) •
    (TauCeti.crossProductMatrix ℝ α + (1 / 2 : ℝ) • (TauCeti.crossProductMatrix ℝ α) ^ 2)

/-- Definitional expansion of `Dynamics.rodriguesMatrix`. -/
theorem rodriguesMatrix_def (α : Fin 3 → ℝ) :
    rodriguesMatrix α = 1 + (4 / (4 + α ⬝ᵥ α)) •
      (TauCeti.crossProductMatrix ℝ α + (1 / 2 : ℝ) • (TauCeti.crossProductMatrix ℝ α) ^ 2) :=
  rfl

/-- Entry `(i, j)` of `Dynamics.rodriguesMatrix α`. -/
@[simp, grind =]
theorem rodriguesMatrix_apply (α : Fin 3 → ℝ) (i j : Fin 3) :
    rodriguesMatrix α i j = ((1 : Matrix (Fin 3) (Fin 3) ℝ) + (4 / (4 + α ⬝ᵥ α)) •
      (TauCeti.crossProductMatrix ℝ α +
        (1 / 2 : ℝ) • (TauCeti.crossProductMatrix ℝ α) ^ 2)) i j :=
  rfl

/-- The Rodrigues matrix at `α = 0` is the identity matrix. -/
@[simp]
theorem rodriguesMatrix_zero : rodriguesMatrix 0 = 1 := by
  simp [rodriguesMatrix_def]

/-- The transpose of `rodriguesMatrix α` equals `rodriguesMatrix (-α)`. -/
@[simp]
theorem rodriguesMatrix_transpose (α : Fin 3 → ℝ) :
    (rodriguesMatrix α)ᵀ = rodriguesMatrix (-α) := by
  simp only [rodriguesMatrix_def, dotProduct_neg, neg_dotProduct, neg_neg, map_neg,
    Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    TauCeti.transpose_crossProductMatrix, pow_two, Matrix.transpose_mul, neg_mul_neg]

/-- Negating the Rodrigues vector takes the transpose of `rodriguesMatrix`. -/
theorem rodriguesMatrix_neg (α : Fin 3 → ℝ) :
    rodriguesMatrix (-α) = (rodriguesMatrix α)ᵀ :=
  (rodriguesMatrix_transpose α).symm

/-- **Cayley bridge for the rescaled Rodrigues matrix**:
`rodriguesMatrix α = Matrix.orthCayley (-(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ α)`. -/
theorem rodriguesMatrix_eq_orthCayley (α : Fin 3 → ℝ) :
    rodriguesMatrix α = Matrix.orthCayley (-(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ α) := by
  set S : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ α
  set A : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 2 : ℝ) • S
  set c : ℝ := 4 / (4 + α ⬝ᵥ α)
  have hA_mem : A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) :=
    neg_half_smul_crossProductMatrix_mem_skewAdjoint α
  have hU : IsUnit (1 + A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_add_of_mem_skewAdjoint hA_mem)
  have hmul : rodriguesMatrix α * (1 + A) = 1 - A := by
    have h4 : 4 + α ⬝ᵥ α ≠ 0 := four_add_dotProduct_ne_zero α
    have hS2 : S ^ 2 * S = -(α ⬝ᵥ α) • S := by
      rw [← pow_succ, crossProductMatrix_cube]
    have hc : c * (1 + (α ⬝ᵥ α) / 4) = 1 := by
      dsimp only [c]
      field_simp
    calc rodriguesMatrix α * (1 + A)
        = (1 + c • (S + (1 / 2 : ℝ) • S ^ 2)) * (1 - (1 / 2 : ℝ) • S) := by
            rw [rodriguesMatrix_def]
            change (1 + c • (S + (1 / 2 : ℝ) • S ^ 2)) * (1 + -(1 / 2 : ℝ) • S) = _
            rw [neg_smul, ← sub_eq_add_neg]
      _ = 1 - (1 / 2 : ℝ) • S + c • S + (c * (1 / 2 : ℝ)) • S ^ 2 -
            (c * (1 / 2 : ℝ)) • (S * S) - (c * (1 / 4 : ℝ)) • (S ^ 2 * S) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
            module
      _ = 1 + (-(1 / 2 : ℝ) + c * (1 + (α ⬝ᵥ α) / 4)) • S := by
            rw [← pow_two S, hS2]
            module
      _ = 1 - A := by
            rw [hc]
            simp only [A, neg_smul, sub_neg_eq_add]
            module
  calc rodriguesMatrix α
      = rodriguesMatrix α * ((1 + A) * (1 + A)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]
    _ = (rodriguesMatrix α * (1 + A)) * (1 + A)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (1 - A) * (1 + A)⁻¹ := by rw [hmul]
    _ = Matrix.orthCayley A := (Matrix.orthCayley_def A).symm

/-- Every rescaled Rodrigues matrix `rodriguesMatrix α` lies in `SO(3)`. -/
theorem rodriguesMatrix_mem_specialOrthogonalGroup (α : Fin 3 → ℝ) :
    rodriguesMatrix α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rodriguesMatrix_eq_orthCayley]
  exact Matrix.orthCayley_mem_specialOrthogonalGroup
    (neg_half_smul_crossProductMatrix_mem_skewAdjoint α)

/-- Right orthogonality of `rodriguesMatrix α`: `R(α) * R(α)ᵀ = 1`. -/
theorem rodriguesMatrix_mul_transpose (α : Fin 3 → ℝ) :
    rodriguesMatrix α * (rodriguesMatrix α)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).mp (rodriguesMatrix_mem_specialOrthogonalGroup α).1

/-- Left orthogonality of `rodriguesMatrix α`: `R(α)ᵀ * R(α) = 1`. -/
theorem transpose_mul_rodriguesMatrix (α : Fin 3 → ℝ) :
    (rodriguesMatrix α)ᵀ * rodriguesMatrix α = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp (rodriguesMatrix_mem_specialOrthogonalGroup α).1

/-- Every rescaled Rodrigues matrix has determinant `1`. -/
theorem det_rodriguesMatrix (α : Fin 3 → ℝ) : (rodriguesMatrix α).det = 1 :=
  (rodriguesMatrix_mem_specialOrthogonalGroup α).2

/-- Action of `rodriguesMatrix α` on a vector `v : Fin 3 → ℝ`:
`R(α) *ᵥ v = v + (4 / (4 + α ⬝ᵥ α)) • (α ⨯₃ v + (1 / 2) • (α ⨯₃ (α ⨯₃ v)))`. -/
theorem rodriguesMatrix_mulVec (α v : Fin 3 → ℝ) :
    rodriguesMatrix α *ᵥ v =
      v + (4 / (4 + α ⬝ᵥ α)) • (α ⨯₃ v + (1 / 2 : ℝ) • (α ⨯₃ (α ⨯₃ v))) := by
  rw [rodriguesMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec,
    TauCeti.crossProductMatrix_mulVec, TauCeti.crossProductMatrix_mulVec]

/-- Every Rodrigues rotation fixes its own axis vector `α`. -/
theorem rodriguesMatrix_mulVec_self (α : Fin 3 → ℝ) : rodriguesMatrix α *ᵥ α = α := by
  rw [rodriguesMatrix_mulVec, cross_self, map_zero, smul_zero, add_zero, smul_zero, add_zero]

/-- The transpose Rodrigues matrix `(rodriguesMatrix α)ᵀ` also fixes `α`. -/
theorem transpose_rodriguesMatrix_mulVec_self (α : Fin 3 → ℝ) :
    (rodriguesMatrix α)ᵀ *ᵥ α = α := by
  rw [rodriguesMatrix_transpose]
  have h : rodriguesMatrix (-α) *ᵥ (-α) = -α := rodriguesMatrix_mulVec_self (-α)
  rw [Matrix.mulVec_neg, neg_inj] at h
  exact h

/-- Skew-symmetric part of `rodriguesMatrix α`:
`R(α) - R(α)ᵀ = (8 / (4 + α ⬝ᵥ α)) • TauCeti.crossProductMatrix ℝ α`. -/
theorem rodriguesMatrix_sub_transpose (α : Fin 3 → ℝ) :
    rodriguesMatrix α - (rodriguesMatrix α)ᵀ =
      (8 / (4 + α ⬝ᵥ α)) • TauCeti.crossProductMatrix ℝ α := by
  rw [rodriguesMatrix_transpose, rodriguesMatrix_def, rodriguesMatrix_def]
  simp only [dotProduct_neg, neg_dotProduct, neg_neg, map_neg, pow_two, neg_mul_neg,
    add_sub_add_left_eq_sub, ← smul_sub]
  have hsub : TauCeti.crossProductMatrix ℝ α +
      (1 / 2 : ℝ) • (TauCeti.crossProductMatrix ℝ α * TauCeti.crossProductMatrix ℝ α) -
      (-TauCeti.crossProductMatrix ℝ α +
        (1 / 2 : ℝ) • (TauCeti.crossProductMatrix ℝ α * TauCeti.crossProductMatrix ℝ α)) =
      (2 : ℝ) • TauCeti.crossProductMatrix ℝ α := by
    rw [two_smul]; abel
  rw [hsub, smul_smul]
  congr 1
  ring

/-- Axial vector of `rodriguesMatrix α - (rodriguesMatrix α)ᵀ`:
`skewAxialVec (R(α) - R(α)ᵀ) = (8 / (4 + α ⬝ᵥ α)) • α`. -/
theorem skewAxialVec_rodriguesMatrix_sub_transpose (α : Fin 3 → ℝ) :
    skewAxialVec (rodriguesMatrix α - (rodriguesMatrix α)ᵀ) = (8 / (4 + α ⬝ᵥ α)) • α := by
  rw [rodriguesMatrix_sub_transpose, skewAxialVec_smul, skewAxialVec_crossProductMatrix]

/-- Trace of the rescaled Rodrigues matrix:
`(rodriguesMatrix α).trace = 3 - 4 * (α ⬝ᵥ α) / (4 + α ⬝ᵥ α)`. -/
theorem trace_rodriguesMatrix (α : Fin 3 → ℝ) :
    (rodriguesMatrix α).trace = 3 - 4 * (α ⬝ᵥ α) / (4 + α ⬝ᵥ α) := by
  rw [rodriguesMatrix_def, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    trace_crossProductMatrix, trace_crossProductMatrix_sq, zero_add, smul_eq_mul, smul_eq_mul]
  ring

/-- Shifted trace `1 + (rodriguesMatrix α).trace = 16 / (4 + α ⬝ᵥ α)`. -/
theorem one_add_trace_rodriguesMatrix (α : Fin 3 → ℝ) :
    1 + (rodriguesMatrix α).trace = 16 / (4 + α ⬝ᵥ α) := by
  rw [trace_rodriguesMatrix]
  have h4 : 4 + α ⬝ᵥ α ≠ 0 := four_add_dotProduct_ne_zero α
  field_simp
  ring

/-- For every `α : Fin 3 → ℝ`, `1 + rodriguesMatrix α` is invertible. -/
theorem isUnit_one_add_rodriguesMatrix (α : Fin 3 → ℝ) : IsUnit (1 + rodriguesMatrix α) := by
  rw [rodriguesMatrix_eq_orthCayley]
  exact Matrix.isUnit_one_add_orthCayley
    (Matrix.isUnit_one_add_of_mem_skewAdjoint (neg_half_smul_crossProductMatrix_mem_skewAdjoint α))

/-- The rescaled Rodrigues map `rodriguesMatrix : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ` is
injective. -/
theorem rodriguesMatrix_injective : Function.Injective rodriguesMatrix := by
  intro α β h
  have htr : 1 + (rodriguesMatrix α).trace = 1 + (rodriguesMatrix β).trace := by
    rw [h]
  rw [one_add_trace_rodriguesMatrix, one_add_trace_rodriguesMatrix] at htr
  have hα : 4 + α ⬝ᵥ α ≠ 0 := four_add_dotProduct_ne_zero α
  have hβ : 4 + β ⬝ᵥ β ≠ 0 := four_add_dotProduct_ne_zero β
  have hnorm : 4 + α ⬝ᵥ α = 4 + β ⬝ᵥ β := by
    have hmul : (16 : ℝ) * (4 + β ⬝ᵥ β) = 16 * (4 + α ⬝ᵥ α) := by
      field_simp at htr
      linarith
    linarith
  have hskew : skewAxialVec (rodriguesMatrix α - (rodriguesMatrix α)ᵀ) =
      skewAxialVec (rodriguesMatrix β - (rodriguesMatrix β)ᵀ) := by
    rw [h]
  rw [skewAxialVec_rodriguesMatrix_sub_transpose, skewAxialVec_rodriguesMatrix_sub_transpose,
    hnorm] at hskew
  exact smul_right_injective (Fin 3 → ℝ) (div_ne_zero (by norm_num) hβ) hskew

end RodriguesFormula

/-! ### 2. Inverse Rodrigues chart on `{R ∈ SO(3) | 1 + R.trace ≠ 0}` -/

section InverseChart

/-- Inverse Rodrigues vector extracted from a $3 \times 3$ matrix `R` with `1 + R.trace ≠ 0`:
`rodriguesOfMatrix R = (2 / (1 + R.trace)) • skewAxialVec (R - Rᵀ)`. -/
noncomputable def rodriguesOfMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (2 / (1 + R.trace)) • skewAxialVec (R - Rᵀ)

/-- Definitional expansion of `Dynamics.rodriguesOfMatrix`. -/
theorem rodriguesOfMatrix_def (R : Matrix (Fin 3) (Fin 3) ℝ) :
    rodriguesOfMatrix R = (2 / (1 + R.trace)) • skewAxialVec (R - Rᵀ) := rfl

/-- The inverse Rodrigues map sends the identity matrix to `0`. -/
@[simp]
theorem rodriguesOfMatrix_one : rodriguesOfMatrix 1 = 0 := by
  rw [rodriguesOfMatrix_def, Matrix.transpose_one, sub_self, skewAxialVec_zero_matrix, smul_zero]

/-- `Dynamics.rodriguesOfMatrix` is a global left inverse to `Dynamics.rodriguesMatrix`. -/
theorem rodriguesOfMatrix_rodriguesMatrix (α : Fin 3 → ℝ) :
    rodriguesOfMatrix (rodriguesMatrix α) = α := by
  rw [rodriguesOfMatrix_def, one_add_trace_rodriguesMatrix,
    skewAxialVec_rodriguesMatrix_sub_transpose, smul_smul]
  have h4 : 4 + α ⬝ᵥ α ≠ 0 := four_add_dotProduct_ne_zero α
  have hcoef : 2 / (16 / (4 + α ⬝ᵥ α)) * (8 / (4 + α ⬝ᵥ α)) = 1 := by
    field_simp
    ring
  rw [hcoef, one_smul]

private lemma det_one_add_fin_three (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 + M).det = 1 + M.trace + M.adjugate.trace + M.det := by
  rw [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.trace_fin_three,
    Matrix.adjugate_fin_three, Matrix.det_fin_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  norm_num
  ring

/-- Determinant identity on `SO(3)`: for every `R ∈ SO(3)`, `(1 + R).det = 2 * (1 + R.trace)`. -/
theorem det_one_add_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : (1 + R).det = 2 * (1 + R.trace) := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  have hdet : R.det = 1 := hR.2
  have hadj : R.adjugate = Rᵀ := by
    calc R.adjugate = (Rᵀ * R) * R.adjugate := by rw [hRtR, Matrix.one_mul]
      _ = Rᵀ * (R * R.adjugate) := Matrix.mul_assoc _ _ _
      _ = Rᵀ * (R.det • 1) := by rw [Matrix.mul_adjugate]
      _ = Rᵀ := by rw [hdet, one_smul, Matrix.mul_one]
  rw [det_one_add_fin_three, hadj, Matrix.trace_transpose, hdet]
  ring

/-- For `R ∈ SO(3)`, `1 + R` is a unit if and only if `1 + R.trace ≠ 0`. -/
theorem isUnit_one_add_iff_one_add_trace_ne_zero {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : IsUnit (1 + R) ↔ 1 + R.trace ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_one_add_of_mem_specialOrthogonalGroup hR]
  constructor
  · intro h h0; apply h; rw [h0, mul_zero]
  · intro h; exact mul_ne_zero two_ne_zero h

/-- On `{R ∈ SO(3) | 1 + R.trace ≠ 0}`, `Dynamics.rodriguesMatrix` is right inverse to
`Dynamics.rodriguesOfMatrix`. -/
theorem rodriguesMatrix_rodriguesOfMatrix {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (htr : 1 + R.trace ≠ 0) :
    rodriguesMatrix (rodriguesOfMatrix R) = R := by
  have hU : IsUnit (1 + R) := (isUnit_one_add_iff_one_add_trace_ne_zero hR).mpr htr
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.orthCayleyInv R
  have hA : Aᵀ = -A :=
    Matrix.mem_skewAdjoint_matrix_iff.mp (Matrix.orthCayleyInv_mem_skewAdjoint hR.1 hU)
  let α : Fin 3 → ℝ := (-2 : ℝ) • skewAxialVec A
  have hS : -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ α = A := by
    dsimp only [α]
    rw [map_smul, smul_smul]
    have hcoef : -(1 / 2 : ℝ) * (-2 : ℝ) = 1 := by norm_num
    rw [hcoef, one_smul]
    exact (crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA).symm
  have hRα : rodriguesMatrix α = R := by
    rw [rodriguesMatrix_eq_orthCayley, hS]
    exact Matrix.orthCayley_orthCayleyInv hU
  have hα : rodriguesOfMatrix R = α := by
    rw [← hRα, rodriguesOfMatrix_rodriguesMatrix]
  rw [hα, hRα]

/-- For every `α : Fin 3 → ℝ`, `1 + (rodriguesMatrix α).trace ≠ 0`. -/
theorem one_add_trace_rodriguesMatrix_ne_zero (α : Fin 3 → ℝ) :
    1 + (rodriguesMatrix α).trace ≠ 0 := by
  rw [one_add_trace_rodriguesMatrix]
  exact div_ne_zero (by norm_num) (four_add_dotProduct_ne_zero α)

/-- Explicit bijection between `Fin 3 → ℝ` and `{R ∈ SO(3) | 1 + R.trace ≠ 0}` via the
rescaled Rodrigues chart. -/
noncomputable def rodriguesEquiv :
    (Fin 3 → ℝ) ≃
      {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ // 1 + (R : Matrix (Fin 3) (Fin 3) ℝ).trace ≠ 0}
    where
  toFun α :=
    ⟨⟨rodriguesMatrix α, rodriguesMatrix_mem_specialOrthogonalGroup α⟩,
      one_add_trace_rodriguesMatrix_ne_zero α⟩
  invFun R := rodriguesOfMatrix (R.1 : Matrix (Fin 3) (Fin 3) ℝ)
  left_inv α := rodriguesOfMatrix_rodriguesMatrix α
  right_inv R := Subtype.ext <| Subtype.ext <| rodriguesMatrix_rodriguesOfMatrix R.1.2 R.2

/-- Definitional expansion of `Dynamics.rodriguesEquiv`. -/
theorem rodriguesEquiv_def :
    rodriguesEquiv =
      { toFun := fun α ↦
          ⟨⟨rodriguesMatrix α, rodriguesMatrix_mem_specialOrthogonalGroup α⟩,
            one_add_trace_rodriguesMatrix_ne_zero α⟩
        invFun := fun R ↦ rodriguesOfMatrix (R.1 : Matrix (Fin 3) (Fin 3) ℝ)
        left_inv := rodriguesOfMatrix_rodriguesMatrix
        right_inv := fun R ↦
          Subtype.ext <| Subtype.ext <| rodriguesMatrix_rodriguesOfMatrix R.1.2 R.2 } := rfl

/-- Underlying `3 × 3` matrix of `rodriguesEquiv α`. -/
@[simp, grind =]
theorem rodriguesEquiv_apply (α : Fin 3 → ℝ) :
    (((rodriguesEquiv α).1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      rodriguesMatrix α := rfl

/-- Inverse evaluation of `rodriguesEquiv`. -/
@[simp, grind =]
theorem rodriguesEquiv_symm_apply
    (R : {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ //
      1 + (R : Matrix (Fin 3) (Fin 3) ℝ).trace ≠ 0}) :
    rodriguesEquiv.symm R = rodriguesOfMatrix (R.1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl

end InverseChart

/-! ### 3. Rodrigues composition -/

section Composition

/-- Rescaled Rodrigues composition law corresponding to left-action multiplication
`rodriguesMatrix α₂ * rodriguesMatrix α₁`:
`rodriguesCompose α₁ α₂ = (4 / (4 - α₁ ⬝ᵥ α₂)) • (α₁ + α₂ - (1 / 2) • (α₁ ⨯₃ α₂))`. -/
noncomputable def rodriguesCompose (α₁ α₂ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (4 / (4 - α₁ ⬝ᵥ α₂)) • (α₁ + α₂ - (1 / 2 : ℝ) • (α₁ ⨯₃ α₂))

/-- Definitional expansion of `Dynamics.rodriguesCompose`. -/
theorem rodriguesCompose_def (α₁ α₂ : Fin 3 → ℝ) :
    rodriguesCompose α₁ α₂ =
      (4 / (4 - α₁ ⬝ᵥ α₂)) • (α₁ + α₂ - (1 / 2 : ℝ) • (α₁ ⨯₃ α₂)) := rfl

/-- Zero is a left identity for `Dynamics.rodriguesCompose`. -/
@[simp]
theorem rodriguesCompose_zero_left (α : Fin 3 → ℝ) : rodriguesCompose 0 α = α := by
  simp [rodriguesCompose_def]

/-- Zero is a right identity for `Dynamics.rodriguesCompose`. -/
@[simp]
theorem rodriguesCompose_zero_right (α : Fin 3 → ℝ) : rodriguesCompose α 0 = α := by
  simp [rodriguesCompose_def]

/-- Composing a Rodrigues vector with its negative yields `0`. -/
theorem rodriguesCompose_self_neg (α : Fin 3 → ℝ) : rodriguesCompose α (-α) = 0 := by
  simp [rodriguesCompose_def]

/-- Negating `rodriguesCompose α₁ α₂` reverses the order and negates both factors:
`-rodriguesCompose α₁ α₂ = rodriguesCompose (-α₂) (-α₁)`. -/
theorem neg_rodriguesCompose (α₁ α₂ : Fin 3 → ℝ) :
    -rodriguesCompose α₁ α₂ = rodriguesCompose (-α₂) (-α₁) := by
  have hcross : (-α₂) ⨯₃ (-α₁) = -(α₁ ⨯₃ α₂) := by
    simp [cross_anticomm]
  rw [rodriguesCompose_def, rodriguesCompose_def, dotProduct_neg, neg_dotProduct, neg_neg,
    dotProduct_comm α₂ α₁, hcross, smul_neg, sub_neg_eq_add, ← smul_neg]
  congr 1
  abel

private lemma four_add_dotProduct_rodriguesCompose {α₁ α₂ : Fin 3 → ℝ} (h : 4 - α₁ ⬝ᵥ α₂ ≠ 0) :
    4 + rodriguesCompose α₁ α₂ ⬝ᵥ rodriguesCompose α₁ α₂ =
      4 * (4 + α₁ ⬝ᵥ α₁) * (4 + α₂ ⬝ᵥ α₂) / (4 - α₁ ⬝ᵥ α₂) ^ 2 := by
  let w : Fin 3 → ℝ := α₁ + α₂ - (1 / 2 : ℝ) • (α₁ ⨯₃ α₂)
  have hlag : (α₁ ⨯₃ α₂) ⬝ᵥ (α₁ ⨯₃ α₂) =
      (α₁ ⬝ᵥ α₁) * (α₂ ⬝ᵥ α₂) - (α₁ ⬝ᵥ α₂) ^ 2 := by
    rw [cross_dot_cross, dotProduct_comm α₂ α₁, sq]
  have hw : w ⬝ᵥ w = α₁ ⬝ᵥ α₁ + 2 * (α₁ ⬝ᵥ α₂) + α₂ ⬝ᵥ α₂ +
      (1 / 4 : ℝ) * ((α₁ ⬝ᵥ α₁) * (α₂ ⬝ᵥ α₂) - (α₁ ⬝ᵥ α₂) ^ 2) := by
    dsimp only [w]
    simp only [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_self_cross, dot_cross_self,
      dotProduct_comm (α₁ ⨯₃ α₂), dotProduct_comm α₂ α₁, hlag]
    ring
  rw [rodriguesCompose_def]
  change 4 + ((4 / (4 - α₁ ⬝ᵥ α₂)) • w) ⬝ᵥ ((4 / (4 - α₁ ⬝ᵥ α₂)) • w) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hw]
  field_simp
  ring

private lemma rodriguesMatrix_mulVec_expand (α v : Fin 3 → ℝ) :
    rodriguesMatrix α *ᵥ v =
      ((4 - α ⬝ᵥ α) / (4 + α ⬝ᵥ α)) • v +
        (4 / (4 + α ⬝ᵥ α)) • (α ⨯₃ v) +
        (2 * (α ⬝ᵥ v) / (4 + α ⬝ᵥ α)) • α := by
  rw [rodriguesMatrix_mulVec, cross_cross_eq_smul_sub_smul']
  have h4 : 4 + α ⬝ᵥ α ≠ 0 := four_add_dotProduct_ne_zero α
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma cross_dot_mul_cross (a b v : Fin 3 → ℝ) :
    ((a ⨯₃ b) ⬝ᵥ v) • (a ⨯₃ b) =
      ((a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2) • v -
        ((b ⬝ᵥ b) * (a ⬝ᵥ v) - (a ⬝ᵥ b) * (b ⬝ᵥ v)) • a -
        ((a ⬝ᵥ a) * (b ⬝ᵥ v) - (a ⬝ᵥ b) * (a ⬝ᵥ v)) • b := by
  ext i
  fin_cases i <;>
    · simp [cross_apply, dotProduct, Fin.sum_univ_three]
      ring

private lemma cramer_cross_smul (a b v d : Fin 3 → ℝ) :
    ((a ⨯₃ b) ⬝ᵥ v) • d =
      (d ⬝ᵥ a) • (b ⨯₃ v) - (d ⬝ᵥ b) • (a ⨯₃ v) + (d ⬝ᵥ v) • (a ⨯₃ b) := by
  ext i
  fin_cases i <;>
    · simp [cross_apply, dotProduct, Fin.sum_univ_three]
      ring

/-- **Rodrigues composition theorem**: whenever `4 - α₁ ⬝ᵥ α₂ ≠ 0`,
`rodriguesMatrix (rodriguesCompose α₁ α₂) = rodriguesMatrix α₂ * rodriguesMatrix α₁`. -/
theorem rodriguesMatrix_rodriguesCompose {α₁ α₂ : Fin 3 → ℝ} (h : 4 - α₁ ⬝ᵥ α₂ ≠ 0) :
    rodriguesMatrix (rodriguesCompose α₁ α₂) = rodriguesMatrix α₂ * rodriguesMatrix α₁ := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  set p₁ : ℝ := α₁ ⬝ᵥ α₁
  set p₂ : ℝ := α₂ ⬝ᵥ α₂
  set p₁₂ : ℝ := α₁ ⬝ᵥ α₂
  set q₁ : ℝ := α₁ ⬝ᵥ v
  set q₂ : ℝ := α₂ ⬝ᵥ v
  set qc : ℝ := (α₁ ⨯₃ α₂) ⬝ᵥ v
  set n₁ : ℝ := 4 + p₁
  set n₂ : ℝ := 4 + p₂
  set d : ℝ := 4 - p₁₂
  have hn₁ : n₁ ≠ 0 := four_add_dotProduct_ne_zero α₁
  have hn₂ : n₂ ≠ 0 := four_add_dotProduct_ne_zero α₂
  set β : Fin 3 → ℝ := rodriguesCompose α₁ α₂
  let w : Fin 3 → ℝ := α₁ + α₂ - (1 / 2 : ℝ) • (α₁ ⨯₃ α₂)
  have hβ_eq : β = (4 / d) • w := rfl
  have hnorm : 4 + β ⬝ᵥ β = 4 * n₁ * n₂ / d ^ 2 :=
    four_add_dotProduct_rodriguesCompose h
  have hβ_sub : (4 - β ⬝ᵥ β) / (4 + β ⬝ᵥ β) = (2 * d ^ 2 - n₁ * n₂) / (n₁ * n₂) := by
    have h4m : 4 - β ⬝ᵥ β = 8 - (4 + β ⬝ᵥ β) := by ring
    rw [h4m, hnorm]
    field_simp
    ring
  have hβ_four : 4 / (4 + β ⬝ᵥ β) = d ^ 2 / (n₁ * n₂) := by
    rw [hnorm]
    field_simp
  have hw_cross : w ⨯₃ v =
      α₁ ⨯₃ v + α₂ ⨯₃ v - (1 / 2 : ℝ) • (q₁ • α₂ - q₂ • α₁) := by
    dsimp only [w]
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul]
  have hw_dot : w ⬝ᵥ v = q₁ + q₂ - (1 / 2 : ℝ) * qc := by
    dsimp only [w]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  have hβ_cross : (4 / (4 + β ⬝ᵥ β)) • (β ⨯₃ v) =
      (4 * d / (n₁ * n₂)) • (α₁ ⨯₃ v + α₂ ⨯₃ v) +
        (2 * d * q₂ / (n₁ * n₂)) • α₁ - (2 * d * q₁ / (n₁ * n₂)) • α₂ := by
    rw [hβ_four, hβ_eq, LinearMap.map_smul, LinearMap.smul_apply, hw_cross, smul_smul]
    have hc1 : (d ^ 2 / (n₁ * n₂)) * (4 / d) = 4 * d / (n₁ * n₂) := by field_simp
    rw [hc1]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hβ_proj : (2 * (β ⬝ᵥ v) / (4 + β ⬝ᵥ β)) • β =
      (8 * (q₁ + q₂) / (n₁ * n₂)) • (α₁ + α₂) -
        (4 * (q₁ + q₂) / (n₁ * n₂)) • (α₁ ⨯₃ α₂) -
        (4 / (n₁ * n₂)) • (qc • α₁) - (4 / (n₁ * n₂)) • (qc • α₂) +
        (2 / (n₁ * n₂)) • (qc • (α₁ ⨯₃ α₂)) := by
    rw [hnorm, hβ_eq, smul_dotProduct, smul_eq_mul, hw_dot, smul_smul]
    have hcoef : (2 * ((4 / d) * (q₁ + q₂ - (1 / 2 : ℝ) * qc)) / (4 * n₁ * n₂ / d ^ 2)) *
        (4 / d) = 8 * (q₁ + q₂ - (1 / 2 : ℝ) * qc) / (n₁ * n₂) := by
      field_simp
      ring
    rw [hcoef]
    dsimp only [w]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc₁ : qc • α₁ = p₁ • (α₂ ⨯₃ v) - p₁₂ • (α₁ ⨯₃ v) + q₁ • (α₁ ⨯₃ α₂) := by
    simpa [p₁, p₁₂, q₁, dotProduct_comm α₁ α₂] using cramer_cross_smul α₁ α₂ v α₁
  have hc₂ : qc • α₂ = p₁₂ • (α₂ ⨯₃ v) - p₂ • (α₁ ⨯₃ v) + q₂ • (α₁ ⨯₃ α₂) := by
    simpa [p₁₂, p₂, q₂, dotProduct_comm α₂ α₁] using cramer_cross_smul α₁ α₂ v α₂
  have hcc : qc • (α₁ ⨯₃ α₂) =
      (p₁ * p₂ - p₁₂ ^ 2) • v - (p₂ * q₁ - p₁₂ * q₂) • α₁ - (p₁ * q₂ - p₁₂ * q₁) • α₂ :=
    cross_dot_mul_cross α₁ α₂ v
  have hLHS : rodriguesMatrix β *ᵥ v =
      ((2 * d ^ 2 - n₁ * n₂ + 2 * (p₁ * p₂ - p₁₂ ^ 2)) / (n₁ * n₂)) • v +
        ((2 * d * q₂ + 8 * (q₁ + q₂) - 2 * (p₂ * q₁ - p₁₂ * q₂)) / (n₁ * n₂)) • α₁ +
        ((-2 * d * q₁ + 8 * (q₁ + q₂) - 2 * (p₁ * q₂ - p₁₂ * q₁)) / (n₁ * n₂)) • α₂ +
        ((4 * d + 4 * p₁₂ + 4 * p₂) / (n₁ * n₂)) • (α₁ ⨯₃ v) +
        ((4 * d - 4 * p₁ - 4 * p₁₂) / (n₁ * n₂)) • (α₂ ⨯₃ v) +
        ((-4 * (q₁ + q₂) - 4 * q₁ - 4 * q₂) / (n₁ * n₂)) • (α₁ ⨯₃ α₂) := by
    rw [rodriguesMatrix_mulVec_expand, hβ_sub, hβ_cross, hβ_proj, hc₁, hc₂, hcc]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcross₂₁ : α₂ ⨯₃ (α₁ ⨯₃ v) = q₂ • α₁ - p₁₂ • v :=
    cross_cross_eq_smul_sub_smul' α₂ α₁ v
  have hα₂α₁ : α₂ ⨯₃ α₁ = -(α₁ ⨯₃ α₂) := (cross_anticomm α₁ α₂).symm
  have hdot₂c : α₂ ⬝ᵥ (α₁ ⨯₃ v) = -qc := by
    rw [triple_product_permutation, triple_product_permutation, ← cross_anticomm α₁ α₂,
      dotProduct_neg, dotProduct_comm v]
  have hRHS_expand : rodriguesMatrix α₂ *ᵥ (rodriguesMatrix α₁ *ᵥ v) =
      (((4 - p₂) * (4 - p₁) - 16 * p₁₂) / (n₁ * n₂)) • v +
        ((2 * (4 - p₂) * q₁ + 16 * q₂) / (n₁ * n₂)) • α₁ +
        ((2 * (4 - p₁) * q₂ + 4 * p₁₂ * q₁) / (n₁ * n₂)) • α₂ -
        (8 / (n₁ * n₂)) • (qc • α₂) +
        ((4 * (4 - p₂)) / (n₁ * n₂)) • (α₁ ⨯₃ v) +
        ((4 * (4 - p₁)) / (n₁ * n₂)) • (α₂ ⨯₃ v) -
        ((8 * q₁) / (n₁ * n₂)) • (α₁ ⨯₃ α₂) := by
    rw [rodriguesMatrix_mulVec_expand α₁ v, rodriguesMatrix_mulVec_expand α₂]
    simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hcross₂₁, hα₂α₁, hdot₂c, dotProduct_comm α₂ α₁]
    dsimp only [n₁, n₂, p₁, p₂, p₁₂, q₁, q₂]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hRHS : rodriguesMatrix α₂ *ᵥ (rodriguesMatrix α₁ *ᵥ v) =
      (((4 - p₂) * (4 - p₁) - 16 * p₁₂) / (n₁ * n₂)) • v +
        ((2 * (4 - p₂) * q₁ + 16 * q₂) / (n₁ * n₂)) • α₁ +
        ((2 * (4 - p₁) * q₂ + 4 * p₁₂ * q₁) / (n₁ * n₂)) • α₂ +
        ((4 * (4 - p₂) + 8 * p₂) / (n₁ * n₂)) • (α₁ ⨯₃ v) +
        ((4 * (4 - p₁) - 8 * p₁₂) / (n₁ * n₂)) • (α₂ ⨯₃ v) +
        ((-8 * q₁ - 8 * q₂) / (n₁ * n₂)) • (α₁ ⨯₃ α₂) := by
    rw [hRHS_expand, hc₂]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hLHS, hRHS]
  have hv_eq : (2 * d ^ 2 - n₁ * n₂ + 2 * (p₁ * p₂ - p₁₂ ^ 2)) / (n₁ * n₂) =
      ((4 - p₂) * (4 - p₁) - 16 * p₁₂) / (n₁ * n₂) := by
    dsimp only [n₁, n₂, d]; ring
  have ha₁_eq : (2 * d * q₂ + 8 * (q₁ + q₂) - 2 * (p₂ * q₁ - p₁₂ * q₂)) / (n₁ * n₂) =
      (2 * (4 - p₂) * q₁ + 16 * q₂) / (n₁ * n₂) := by
    dsimp only [d]; ring
  have ha₂_eq : (-2 * d * q₁ + 8 * (q₁ + q₂) - 2 * (p₁ * q₂ - p₁₂ * q₁)) / (n₁ * n₂) =
      (2 * (4 - p₁) * q₂ + 4 * p₁₂ * q₁) / (n₁ * n₂) := by
    dsimp only [d]; ring
  have hcv₁_eq : (4 * d + 4 * p₁₂ + 4 * p₂) / (n₁ * n₂) =
      (4 * (4 - p₂) + 8 * p₂) / (n₁ * n₂) := by
    dsimp only [d]; ring
  have hcv₂_eq : (4 * d - 4 * p₁ - 4 * p₁₂) / (n₁ * n₂) =
      (4 * (4 - p₁) - 8 * p₁₂) / (n₁ * n₂) := by
    dsimp only [d]; ring
  have hc₁₂_eq : (-4 * (q₁ + q₂) - 4 * q₁ - 4 * q₂) / (n₁ * n₂) =
      (-8 * q₁ - 8 * q₂) / (n₁ * n₂) := by ring
  rw [hv_eq, ha₁_eq, ha₂_eq, hcv₁_eq, hcv₂_eq, hc₁₂_eq]

/-- Denominator identity for right cancellation in `Dynamics.rodriguesCompose`. -/
theorem four_sub_dotProduct_rodriguesCompose_neg (α β : Fin 3 → ℝ) (h : 4 - α ⬝ᵥ β ≠ 0) :
    4 - rodriguesCompose α β ⬝ᵥ (-β) = 4 * (4 + β ⬝ᵥ β) / (4 - α ⬝ᵥ β) := by
  simp only [rodriguesCompose_def, smul_dotProduct, dotProduct_neg, sub_dotProduct,
    add_dotProduct, dotProduct_comm (α ⨯₃ β) β, dot_cross_self, smul_eq_mul]
  field_simp
  ring

private lemma four_sub_neg_dotProduct_rodriguesCompose (α β : Fin 3 → ℝ) (h : 4 - α ⬝ᵥ β ≠ 0) :
    4 - (-α) ⬝ᵥ rodriguesCompose α β = 4 * (4 + α ⬝ᵥ α) / (4 - α ⬝ᵥ β) := by
  simp only [rodriguesCompose_def, dotProduct_smul, neg_dotProduct, dotProduct_sub,
    dotProduct_add, dot_self_cross, smul_eq_mul]
  field_simp
  ring

/-- Right inverse cancellation for `Dynamics.rodriguesCompose` when `4 - α ⬝ᵥ β ≠ 0`. -/
theorem rodriguesCompose_cancel_right {α β : Fin 3 → ℝ} (h : 4 - α ⬝ᵥ β ≠ 0) :
    rodriguesCompose (rodriguesCompose α β) (-β) = α := by
  have hden : 4 - rodriguesCompose α β ⬝ᵥ (-β) ≠ 0 := by
    rw [four_sub_dotProduct_rodriguesCompose_neg α β h]
    exact div_ne_zero (mul_ne_zero (by norm_num) (four_add_dotProduct_ne_zero β)) h
  refine rodriguesMatrix_injective ?_
  rw [rodriguesMatrix_rodriguesCompose hden, rodriguesMatrix_rodriguesCompose h,
    rodriguesMatrix_neg, ← Matrix.mul_assoc, transpose_mul_rodriguesMatrix, Matrix.one_mul]

/-- Left inverse cancellation for `Dynamics.rodriguesCompose` when `4 - α ⬝ᵥ β ≠ 0`. -/
theorem rodriguesCompose_cancel_left {α β : Fin 3 → ℝ} (h : 4 - α ⬝ᵥ β ≠ 0) :
    rodriguesCompose (-α) (rodriguesCompose α β) = β := by
  have hden : 4 - (-α) ⬝ᵥ rodriguesCompose α β ≠ 0 := by
    rw [four_sub_neg_dotProduct_rodriguesCompose α β h]
    exact div_ne_zero (mul_ne_zero (by norm_num) (four_add_dotProduct_ne_zero α)) h
  refine rodriguesMatrix_injective ?_
  rw [rodriguesMatrix_rodriguesCompose hden, rodriguesMatrix_rodriguesCompose h,
    rodriguesMatrix_neg, Matrix.mul_assoc, rodriguesMatrix_mul_transpose, Matrix.mul_one]

end Composition

/-! ### 4. Exponential coordinates and rescaled Rodrigues relation -/

section ExponentialCoordinates

private lemma sqrt_dotProduct_pos_iff (v : Fin 3 → ℝ) :
    0 < Real.sqrt (v ⬝ᵥ v) ↔ v ≠ 0 := by
  rw [Real.sqrt_pos, lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ hv; apply hne; rw [hv, dotProduct_zero]
  · intro hv
    exact ⟨Matrix.dotProduct_self_nonneg v, fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0.symm)⟩

/-- Conversion from exponential / Euler-axis-angle coordinates `θ : Fin 3 → ℝ` to the rescaled
Rodrigues vector `α = (tan(‖θ‖ / 2) / (‖θ‖ / 2)) • θ` (with `0 ↦ 0`). -/
noncomputable def eulerToRodrigues (θ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let n := Real.sqrt (θ ⬝ᵥ θ)
  if n = 0 then 0 else (Real.tan (n / 2) / (n / 2)) • θ

/-- Definitional expansion of `Dynamics.eulerToRodrigues`. -/
theorem eulerToRodrigues_def (θ : Fin 3 → ℝ) :
    eulerToRodrigues θ =
      let n := Real.sqrt (θ ⬝ᵥ θ)
      if n = 0 then 0 else (Real.tan (n / 2) / (n / 2)) • θ := rfl

/-- Conversion from rescaled Rodrigues coordinates `α : Fin 3 → ℝ` to exponential /
axis-angle coordinates `θ = (2 * arctan(‖α‖ / 2) / ‖α‖) • α` (with `0 ↦ 0`). -/
noncomputable def rodriguesToEuler (α : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let n := Real.sqrt (α ⬝ᵥ α)
  if n = 0 then 0 else (2 * Real.arctan (n / 2) / n) • α

/-- Definitional expansion of `Dynamics.rodriguesToEuler`. -/
theorem rodriguesToEuler_def (α : Fin 3 → ℝ) :
    rodriguesToEuler α =
      let n := Real.sqrt (α ⬝ᵥ α)
      if n = 0 then 0 else (2 * Real.arctan (n / 2) / n) • α := rfl

/-- `Dynamics.eulerToRodrigues` fixes `0`. -/
@[simp]
theorem eulerToRodrigues_zero : eulerToRodrigues 0 = 0 := by
  simp [eulerToRodrigues_def]

/-- `Dynamics.rodriguesToEuler` fixes `0`. -/
@[simp]
theorem rodriguesToEuler_zero : rodriguesToEuler 0 = 0 := by
  simp [rodriguesToEuler_def]

/-- Euclidean norm of `rodriguesToEuler α`: `‖rodriguesToEuler α‖ = 2 * arctan(‖α‖ / 2)`. -/
theorem sqrt_dotProduct_rodriguesToEuler (α : Fin 3 → ℝ) :
    Real.sqrt (rodriguesToEuler α ⬝ᵥ rodriguesToEuler α) =
      2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) := by
  rw [rodriguesToEuler_def]
  dsimp only
  set n := Real.sqrt (α ⬝ᵥ α)
  by_cases hn : n = 0
  · simp [hn]
  · have hn_pos : 0 < n := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)
    have hnn : α ⬝ᵥ α = n ^ 2 := (Real.sq_sqrt (Matrix.dotProduct_self_nonneg α)).symm
    have hdot : ((2 * Real.arctan (n / 2) / n) • α) ⬝ᵥ ((2 * Real.arctan (n / 2) / n) • α) =
        (2 * Real.arctan (n / 2)) ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnn]
      field_simp
    have harctan : 0 ≤ 2 * Real.arctan (n / 2) := by
      have : 0 ≤ Real.arctan (n / 2) := Real.arctan_nonneg.mpr (by positivity)
      linarith
    rw [ite_eq_right hn, hdot, Real.sqrt_sq harctan]

/-- Every Rodrigues vector maps to an exponential vector of norm strictly less than `π`. -/
theorem sqrt_dotProduct_rodriguesToEuler_lt_pi (α : Fin 3 → ℝ) :
    Real.sqrt (rodriguesToEuler α ⬝ᵥ rodriguesToEuler α) < Real.pi := by
  rw [sqrt_dotProduct_rodriguesToEuler]
  linarith [Real.arctan_lt_pi_div_two (Real.sqrt (α ⬝ᵥ α) / 2)]

/-- `Dynamics.eulerToRodrigues` is a global left inverse to `Dynamics.rodriguesToEuler`. -/
theorem eulerToRodrigues_rodriguesToEuler (α : Fin 3 → ℝ) :
    eulerToRodrigues (rodriguesToEuler α) = α := by
  by_cases hα : α = 0
  · simp [hα]
  · have hn_pos : 0 < Real.sqrt (α ⬝ᵥ α) := (sqrt_dotProduct_pos_iff α).mpr hα
    have hm : Real.sqrt (rodriguesToEuler α ⬝ᵥ rodriguesToEuler α) =
        2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) :=
      sqrt_dotProduct_rodriguesToEuler α
    rw [eulerToRodrigues_def, rodriguesToEuler_def]
    dsimp only
    rw [ite_eq_right hn_pos.ne']
    change (let m := Real.sqrt (((2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) /
        Real.sqrt (α ⬝ᵥ α)) • α) ⬝ᵥ ((2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) /
        Real.sqrt (α ⬝ᵥ α)) • α))
      if m = 0 then 0 else (Real.tan (m / 2) / (m / 2)) •
        ((2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) / Real.sqrt (α ⬝ᵥ α)) • α)) = α
    have hm' : Real.sqrt (((2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) /
        Real.sqrt (α ⬝ᵥ α)) • α) ⬝ᵥ ((2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) /
        Real.sqrt (α ⬝ᵥ α)) • α)) = 2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) := by
      simpa only [rodriguesToEuler_def, hn_pos.ne', ↓reduceIte] using hm
    have harctan_ne : Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) ≠ 0 :=
      (Real.arctan_pos.mpr (by positivity)).ne'
    have hm'_ne : 2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) ≠ 0 := mul_ne_zero two_ne_zero harctan_ne
    rw [hm', ite_eq_right hm'_ne, smul_smul]
    have hdiv : (2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2)) / 2 =
        Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) := by ring
    rw [hdiv, Real.tan_arctan]
    have hcoef : (Real.sqrt (α ⬝ᵥ α) / 2 / Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2)) *
        (2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) / Real.sqrt (α ⬝ᵥ α)) = 1 := by
      field_simp
    rw [hcoef, one_smul]

/-- On the open ball `Real.sqrt (θ ⬝ᵥ θ) < Real.pi`, `Dynamics.rodriguesToEuler` inverts
`Dynamics.eulerToRodrigues`. -/
theorem rodriguesToEuler_eulerToRodrigues {θ : Fin 3 → ℝ} (hθ : Real.sqrt (θ ⬝ᵥ θ) < Real.pi) :
    rodriguesToEuler (eulerToRodrigues θ) = θ := by
  by_cases h0 : θ = 0
  · simp [h0]
  · set n := Real.sqrt (θ ⬝ᵥ θ)
    have hn_pos : 0 < n := (sqrt_dotProduct_pos_iff θ).mpr h0
    have hn2_pos : 0 < n / 2 := by positivity
    have hn2_lt : n / 2 < Real.pi / 2 := by linarith
    have htan_pos : 0 < Real.tan (n / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two hn2_pos hn2_lt
    set c : ℝ := Real.tan (n / 2) / (n / 2)
    have heul : eulerToRodrigues θ = c • θ := by
      rw [eulerToRodrigues_def]; dsimp only; rw [ite_eq_right hn_pos.ne']
    have hdot : (c • θ) ⬝ᵥ (c • θ) = (2 * Real.tan (n / 2)) ^ 2 := by
      have hsq : θ ⬝ᵥ θ = n ^ 2 := (Real.sq_sqrt (Matrix.dotProduct_self_nonneg θ)).symm
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsq]
      dsimp only [c]
      field_simp
    have hnorm : Real.sqrt ((c • θ) ⬝ᵥ (c • θ)) = 2 * Real.tan (n / 2) := by
      rw [hdot, Real.sqrt_sq (by linarith)]
    have hm_ne : 2 * Real.tan (n / 2) ≠ 0 := (by linarith : 0 < 2 * Real.tan (n / 2)).ne'
    rw [heul, rodriguesToEuler_def]
    dsimp only
    rw [hnorm, ite_eq_right hm_ne, smul_smul]
    have hdiv : (2 * Real.tan (n / 2)) / 2 = Real.tan (n / 2) := by ring
    rw [hdiv, Real.arctan_tan (by linarith [Real.pi_pos]) hn2_lt]
    have hcoef : (2 * (n / 2) / (2 * Real.tan (n / 2))) * c = 1 := by
      dsimp only [c]
      field_simp
    rw [hcoef, one_smul]

/-- **Euler–Rodrigues exponential formula**: for `θ ≠ 0` with `n = Real.sqrt (θ ⬝ᵥ θ)`,
`exp (θ^) = 1 + (sin n / n) • θ^ + ((1 - cos n) / n ^ 2) • (θ^) ^ 2`. -/
theorem exp_crossProductMatrix_eq_eulerRodrigues {θ : Fin 3 → ℝ} (hθ : θ ≠ 0) :
    let n := Real.sqrt (θ ⬝ᵥ θ)
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ θ) =
      1 + (Real.sin n / n) • TauCeti.crossProductMatrix ℝ θ +
        ((1 - Real.cos n) / n ^ 2) • (TauCeti.crossProductMatrix ℝ θ) ^ 2 := by
  dsimp only
  set n := Real.sqrt (θ ⬝ᵥ θ)
  set S : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ θ
  have hn_pos : 0 < n := (sqrt_dotProduct_pos_iff θ).mpr hθ
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hnsq : θ ⬝ᵥ θ = n ^ 2 := (Real.sq_sqrt (Matrix.dotProduct_self_nonneg θ)).symm
  let M : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    1 + (Real.sin (n * s) / n) • S + ((1 - Real.cos (n * s)) / n ^ 2) • S ^ 2
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), ∀ i j,
      HasDerivAt (fun s ↦ M s i j) ((M t * S) i j) t := by
    intro t _ i j
    have ha : HasDerivAt (fun s ↦ Real.sin (n * s) / n) (Real.cos (n * t)) t := by
      have hcomp := (Real.hasDerivAt_sin (n * t)).comp t ((hasDerivAt_id t).const_mul n)
      refine (hcomp.div_const n).congr_deriv ?_
      simp only [mul_one, mul_div_cancel_right₀ _ hn_ne]
    have hb : HasDerivAt (fun s ↦ (1 - Real.cos (n * s)) / n ^ 2) (Real.sin (n * t) / n) t := by
      have hcomp := (Real.hasDerivAt_cos (n * t)).comp t ((hasDerivAt_id t).const_mul n)
      refine (((hasDerivAt_const t (1 : ℝ)).sub hcomp).div_const (n ^ 2)).congr_deriv ?_
      field_simp
      ring
    have hM_deriv : HasDerivAt (fun s ↦ M s i j)
        (Real.cos (n * t) * S i j + (Real.sin (n * t) / n) * (S ^ 2) i j) t := by
      simpa only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add] using
        ((hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
          (ha.mul_const (S i j))).fun_add (hb.mul_const ((S ^ 2) i j))
    refine hM_deriv.congr_deriv ?_
    have hS3 : S ^ 2 * S = -(n ^ 2) • S := by
      rw [← pow_succ, crossProductMatrix_cube, hnsq]
    have hMS : M t * S = Real.cos (n * t) • S + (Real.sin (n * t) / n) • S ^ 2 := by
      dsimp only [M]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul,
        ← pow_two, hS3, smul_smul]
      have hcos : ((1 - Real.cos (n * t)) / n ^ 2) * -(n ^ 2) = Real.cos (n * t) - 1 := by
        field_simp; ring
      rw [hcos]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hMS, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hsol := eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hderiv 1 (Set.mem_univ (1 : ℝ))
  have hM0 : M 0 = 1 := by simp [M]
  have hM1 : M 1 =
      1 + (Real.sin n / n) • S + ((1 - Real.cos n) / n ^ 2) • S ^ 2 := by
    simp [M]
  rw [hM0, Matrix.one_mul, sub_zero, one_smul] at hsol
  rw [← hM1, hsol]

/-- **Exponential-to-Rodrigues bridge**: whenever `Real.cos (Real.sqrt (θ ⬝ᵥ θ) / 2) ≠ 0`,
`NormedSpace.exp (TauCeti.crossProductMatrix ℝ θ) = rodriguesMatrix (eulerToRodrigues θ)`. -/
theorem exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues {θ : Fin 3 → ℝ}
    (hcos : Real.cos (Real.sqrt (θ ⬝ᵥ θ) / 2) ≠ 0) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ θ) = rodriguesMatrix (eulerToRodrigues θ) := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · set n := Real.sqrt (θ ⬝ᵥ θ)
    set S : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ θ
    have hn_pos : 0 < n := (sqrt_dotProduct_pos_iff θ).mpr hθ
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hnsq : θ ⬝ᵥ θ = n ^ 2 := (Real.sq_sqrt (Matrix.dotProduct_self_nonneg θ)).symm
    set t : ℝ := Real.tan (n / 2)
    set c : ℝ := t / (n / 2)
    have heul : eulerToRodrigues θ = c • θ := by
      rw [eulerToRodrigues_def]; dsimp only; rw [ite_eq_right hn_ne]
    have hdot : (c • θ) ⬝ᵥ (c • θ) = 4 * t ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hnsq]
      dsimp only [c]
      field_simp
      ring
    have hcos2 : Real.cos (n / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    have h4dot : 4 + (c • θ) ⬝ᵥ (c • θ) = 4 / Real.cos (n / 2) ^ 2 := by
      rw [hdot, show t = Real.sin (n / 2) / Real.cos (n / 2) from Real.tan_eq_sin_div_cos (n / 2)]
      have hpy : Real.sin (n / 2) ^ 2 + Real.cos (n / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (n / 2)
      field_simp
      linarith
    have hSα : TauCeti.crossProductMatrix ℝ (c • θ) = c • S := map_smul _ c θ
    have hSα2 : (TauCeti.crossProductMatrix ℝ (c • θ)) ^ 2 = c ^ 2 • S ^ 2 := by
      rw [hSα, pow_two, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two c,
        ← pow_two S]
    have hc1 : (4 / (4 + (c • θ) ⬝ᵥ (c • θ))) * c = Real.sin n / n := by
      rw [h4dot]
      have hsin2 : Real.sin n = 2 * Real.sin (n / 2) * Real.cos (n / 2) := by
        simpa [two_mul, add_halves] using Real.sin_two_mul (n / 2)
      dsimp only [c, t]
      rw [Real.tan_eq_sin_div_cos (n / 2), hsin2]
      field_simp
    have hc2 : (4 / (4 + (c • θ) ⬝ᵥ (c • θ))) * ((1 / 2 : ℝ) * c ^ 2) =
        (1 - Real.cos n) / n ^ 2 := by
      rw [h4dot]
      have hcos2mul : Real.cos n = 1 - 2 * Real.sin (n / 2) ^ 2 := by
        have h := Real.cos_two_mul (n / 2)
        have hpy : Real.sin (n / 2) ^ 2 + Real.cos (n / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (n / 2)
        have h2 : 2 * (n / 2) = n := by ring
        rw [h2] at h
        linarith
      dsimp only [c, t]
      rw [Real.tan_eq_sin_div_cos (n / 2), hcos2mul]
      field_simp
      ring
    rw [exp_crossProductMatrix_eq_eulerRodrigues hθ, heul, rodriguesMatrix_def, hSα2, hSα]
    simp only [smul_add, smul_smul, hc1, hc2, add_assoc]
    rfl

/-- Corollary of `exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues` on the open ball
`Real.sqrt (θ ⬝ᵥ θ) < Real.pi`. -/
theorem exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues_of_lt_pi {θ : Fin 3 → ℝ}
    (hθ : Real.sqrt (θ ⬝ᵥ θ) < Real.pi) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ θ) = rodriguesMatrix (eulerToRodrigues θ) := by
  refine exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues
    (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
  · linarith [Real.sqrt_nonneg (θ ⬝ᵥ θ), Real.pi_pos]
  · linarith

/-- **Rodrigues-to-exponential identity**: every rescaled Rodrigues matrix equals the matrix
exponential of `rodriguesToEuler α`. -/
theorem rodriguesMatrix_eq_exp_rodriguesToEuler (α : Fin 3 → ℝ) :
    rodriguesMatrix α = NormedSpace.exp (TauCeti.crossProductMatrix ℝ (rodriguesToEuler α)) := by
  rw [exp_crossProductMatrix_eq_rodriguesMatrix_eulerToRodrigues_of_lt_pi
    (sqrt_dotProduct_rodriguesToEuler_lt_pi α), eulerToRodrigues_rodriguesToEuler]

/-- **Rotation angle from trace**:
`Real.arccos (((rodriguesMatrix α).trace - 1) / 2) = 2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2)`. -/
theorem arccos_trace_sub_one_div_two_rodriguesMatrix (α : Fin 3 → ℝ) :
    Real.arccos (((rodriguesMatrix α).trace - 1) / 2) =
      2 * Real.arctan (Real.sqrt (α ⬝ᵥ α) / 2) := by
  set x : ℝ := Real.sqrt (α ⬝ᵥ α) / 2
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_sq : 4 * x ^ 2 = α ⬝ᵥ α := by
    dsimp only [x]
    rw [div_pow, Real.sq_sqrt (Matrix.dotProduct_self_nonneg α)]
    ring
  have hcos : Real.cos (2 * Real.arctan x) = ((rodriguesMatrix α).trace - 1) / 2 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan, trace_rodriguesMatrix, ← hx_sq]
    have h4 : 4 + 4 * x ^ 2 ≠ 0 := by positivity
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hlo : 0 ≤ 2 * Real.arctan x := by
    have : 0 ≤ Real.arctan x := Real.arctan_nonneg.mpr hx_nonneg
    linarith
  have hhi : 2 * Real.arctan x ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two x]
  rw [← hcos, Real.arccos_cos hlo hhi]

end ExponentialCoordinates

/-! ### 5. Quadratic inverse and small-angle branch -/

section QuadraticBranch

/-- Small-angle quadratic inverse branch solving `(4 / (4 + α ⬝ᵥ α)) • α = u` on `u ⬝ᵥ u ≤ 1`:
`rodriguesBranch u = (2 / (1 + Real.sqrt (1 - u ⬝ᵥ u))) • u`. -/
noncomputable def rodriguesBranch (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (2 / (1 + Real.sqrt (1 - u ⬝ᵥ u))) • u

/-- Definitional expansion of `Dynamics.rodriguesBranch`. -/
theorem rodriguesBranch_def (u : Fin 3 → ℝ) :
    rodriguesBranch u = (2 / (1 + Real.sqrt (1 - u ⬝ᵥ u))) • u := rfl

/-- `Dynamics.rodriguesBranch` sends `0` to `0`. -/
@[simp]
theorem rodriguesBranch_zero : rodriguesBranch 0 = 0 := by
  simp [rodriguesBranch_def]

private lemma one_add_sqrt_pos (u : Fin 3 → ℝ) : 0 < 1 + Real.sqrt (1 - u ⬝ᵥ u) := by
  linarith [Real.sqrt_nonneg (1 - u ⬝ᵥ u)]

/-- **Branch specification**: for `u ⬝ᵥ u ≤ 1`, `α = rodriguesBranch u` solves
`(4 / (4 + α ⬝ᵥ α)) • α = u`. -/
theorem rodriguesBranch_spec {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ 1) :
    (4 / (4 + rodriguesBranch u ⬝ᵥ rodriguesBranch u)) • rodriguesBranch u = u := by
  set r : ℝ := u ⬝ᵥ u
  set s : ℝ := Real.sqrt (1 - r)
  have hs_sq : s ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hu)
  have h1s : 1 + s ≠ 0 := (one_add_sqrt_pos u).ne'
  have hnorm : 4 + rodriguesBranch u ⬝ᵥ rodriguesBranch u = 8 / (1 + s) := by
    rw [rodriguesBranch_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change 4 + (2 / (1 + s)) * ((2 / (1 + s)) * r) = 8 / (1 + s)
    have hr : r = 1 - s ^ 2 := by linarith
    rw [hr]
    field_simp
    ring
  rw [hnorm, rodriguesBranch_def, smul_smul]
  have hcoef : (4 / (8 / (1 + s))) * (2 / (1 + s)) = 1 := by
    field_simp
    ring
  rw [hcoef, one_smul]

/-- On `u ⬝ᵥ u ≤ 1`, the branch solution satisfies `rodriguesBranch u ⬝ᵥ rodriguesBranch u ≤ 4`. -/
theorem dotProduct_rodriguesBranch_le_four {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ 1) :
    rodriguesBranch u ⬝ᵥ rodriguesBranch u ≤ 4 := by
  set s : ℝ := Real.sqrt (1 - u ⬝ᵥ u)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - u ⬝ᵥ u := Real.sq_sqrt (sub_nonneg.mpr hu)
  have h1s_pos : 0 < 1 + s := one_add_sqrt_pos u
  rw [rodriguesBranch_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (2 / (1 + s)) * ((2 / (1 + s)) * (u ⬝ᵥ u)) ≤ 4
  have hquad : (2 / (1 + s)) * ((2 / (1 + s)) * (u ⬝ᵥ u)) = 4 - 8 * s / (1 + s) := by
    have hr : u ⬝ᵥ u = 1 - s ^ 2 := by linarith
    rw [hr]
    field_simp
    ring
  rw [hquad]
  have hpos : 0 ≤ 8 * s / (1 + s) := by positivity
  linarith

/-- On the strict open ball `u ⬝ᵥ u < 1`, the branch solution satisfies
`rodriguesBranch u ⬝ᵥ rodriguesBranch u < 4`. -/
theorem dotProduct_rodriguesBranch_lt_four {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u < 1) :
    rodriguesBranch u ⬝ᵥ rodriguesBranch u < 4 := by
  set s : ℝ := Real.sqrt (1 - u ⬝ᵥ u)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hu)
  have hs_sq : s ^ 2 = 1 - u ⬝ᵥ u := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have h1s_pos : 0 < 1 + s := one_add_sqrt_pos u
  rw [rodriguesBranch_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  change (2 / (1 + s)) * ((2 / (1 + s)) * (u ⬝ᵥ u)) < 4
  have hquad : (2 / (1 + s)) * ((2 / (1 + s)) * (u ⬝ᵥ u)) = 4 - 8 * s / (1 + s) := by
    have hr : u ⬝ᵥ u = 1 - s ^ 2 := by linarith
    rw [hr]
    field_simp
    ring
  rw [hquad]
  have hpos : 0 < 8 * s / (1 + s) := by positivity
  linarith

/-- **Uniqueness of the small-angle branch**: if `u ⬝ᵥ u ≤ 1`, `α ⬝ᵥ α ≤ 4`, and
`(4 / (4 + α ⬝ᵥ α)) • α = u`, then `α = rodriguesBranch u`. -/
theorem rodriguesBranch_unique {u α : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ 1) (hα : α ⬝ᵥ α ≤ 4)
    (heq : (4 / (4 + α ⬝ᵥ α)) • α = u) : α = rodriguesBranch u := by
  set t : ℝ := α ⬝ᵥ α
  set r : ℝ := u ⬝ᵥ u
  have h4t_pos : 0 < 4 + t := four_add_dotProduct_pos α
  have h4t_ne : 4 + t ≠ 0 := h4t_pos.ne'
  have hr_eq : r = 16 * t / (4 + t) ^ 2 := by
    calc r = ((4 / (4 + t)) • α) ⬝ᵥ ((4 / (4 + t)) • α) := by rw [heq]
      _ = (4 / (4 + t)) ^ 2 * t := by
            rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            ring
      _ = 16 * t / (4 + t) ^ 2 := by field_simp; ring
  have hsq_eq : ((4 + t) * Real.sqrt (1 - r)) ^ 2 = (4 - t) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hu), hr_eq]
    field_simp
    ring
  have hsqrt_eq : (4 + t) * Real.sqrt (1 - r) = 4 - t := by
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
    rcases h with hpos | hneg
    · exact hpos
    · have hl : 0 ≤ (4 + t) * Real.sqrt (1 - r) := mul_nonneg h4t_pos.le (Real.sqrt_nonneg _)
      have hr0 : 0 ≤ 4 - t := sub_nonneg.mpr hα
      linarith
  have hprod : (4 + t) * (1 + Real.sqrt (1 - r)) = 8 := by linarith
  have h1s_ne : 1 + Real.sqrt (1 - r) ≠ 0 := (one_add_sqrt_pos u).ne'
  have hscale : (4 + t) / 4 = 2 / (1 + Real.sqrt (1 - r)) := by
    field_simp
    linarith
  calc α = ((4 + t) / 4) • ((4 / (4 + t)) • α) := by
          rw [smul_smul]
          have h1 : ((4 + t) / 4) * (4 / (4 + t)) = 1 := by field_simp
          rw [h1, one_smul]
    _ = (2 / (1 + Real.sqrt (1 - r))) • u := by rw [heq, hscale]
    _ = rodriguesBranch u := rfl

/-- **Cubic approximation bound** on `u ⬝ᵥ u ≤ 1`:
`(rodriguesBranch u - u) ⬝ᵥ (rodriguesBranch u - u) ≤ (u ⬝ᵥ u) ^ 3`. -/
theorem dotProduct_rodriguesBranch_sub_le {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ 1) :
    (rodriguesBranch u - u) ⬝ᵥ (rodriguesBranch u - u) ≤ (u ⬝ᵥ u) ^ 3 := by
  set r : ℝ := u ⬝ᵥ u
  set s : ℝ := Real.sqrt (1 - r)
  have hr_nn : 0 ≤ r := Matrix.dotProduct_self_nonneg u
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - r := Real.sq_sqrt (sub_nonneg.mpr hu)
  have hdiff : rodriguesBranch u - u = ((1 - s) / (1 + s)) • u := by
    rw [rodriguesBranch_def]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1s : 1 + s ≠ 0 := (one_add_sqrt_pos u).ne'
    field_simp
    ring
  have hdot : (rodriguesBranch u - u) ⬝ᵥ (rodriguesBranch u - u) = r ^ 3 / (1 + s) ^ 4 := by
    rw [hdiff, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change ((1 - s) / (1 + s)) * (((1 - s) / (1 + s)) * r) = r ^ 3 / (1 + s) ^ 4
    have h1s : 1 + s ≠ 0 := (one_add_sqrt_pos u).ne'
    have hr_id : (1 - s) * (1 + s) = r := by linarith
    have hquot : (1 - s) / (1 + s) = r / (1 + s) ^ 2 := by
      field_simp
      linarith
    rw [hquot]
    field_simp
  rw [hdot]
  have h1s_ge : (1 : ℝ) ≤ (1 + s) ^ 4 := one_le_pow₀ (by linarith)
  exact div_le_self (pow_nonneg hr_nn 3) h1s_ge

/-- Non-existence outside the closed unit ball: if `1 < u ⬝ᵥ u`, no `α : Fin 3 → ℝ` satisfies
`(4 / (4 + α ⬝ᵥ α)) • α = u`. -/
theorem not_exists_rodrigues_inverse_of_one_lt {u : Fin 3 → ℝ} (hu : 1 < u ⬝ᵥ u) :
    ¬ ∃ α : Fin 3 → ℝ, (4 / (4 + α ⬝ᵥ α)) • α = u := by
  rintro ⟨α, hα⟩
  set t : ℝ := α ⬝ᵥ α
  have h4t_pos : 0 < 4 + t := four_add_dotProduct_pos α
  have h4t_ne : 4 + t ≠ 0 := h4t_pos.ne'
  have hu_eq : u ⬝ᵥ u = 16 * t / (4 + t) ^ 2 := by
    calc u ⬝ᵥ u = ((4 / (4 + t)) • α) ⬝ᵥ ((4 / (4 + t)) • α) := by rw [hα]
      _ = 16 * t / (4 + t) ^ 2 := by
            rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            field_simp
            ring
  have hle : u ⬝ᵥ u ≤ 1 := by
    rw [hu_eq, div_le_one (pow_pos h4t_pos 2)]
    nlinarith [sq_nonneg (4 - t)]
  linarith

end QuadraticBranch

/-! ### 6. Concrete positive and negative witnesses -/

section Witnesses

/-- Exact composition evaluation for `α₁ = ![2, 0, 0]` and `α₂ = ![0, 2, 0]`:
`rodriguesCompose ![2, 0, 0] ![0, 2, 0] = ![2, 2, -2]`. -/
theorem rodriguesCompose_witness_eq :
    rodriguesCompose ![2, 0, 0] ![0, 2, 0] = ![2, 2, -2] := by
  rw [rodriguesCompose_def]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply]

/-- Positive witness for `Dynamics.rodriguesMatrix_rodriguesCompose` matching
`rodriguesMatrix α₂ * rodriguesMatrix α₁` at `α₁ = ![2, 0, 0]`, `α₂ = ![0, 2, 0]`. -/
theorem rodriguesMatrix_rodriguesCompose_witness :
    rodriguesMatrix (rodriguesCompose ![2, 0, 0] ![0, 2, 0]) =
      rodriguesMatrix ![0, 2, 0] * rodriguesMatrix ![2, 0, 0] :=
  rodriguesMatrix_rodriguesCompose <| by
    simp [dotProduct, Fin.sum_univ_three]

/-- Non-commutativity witness for `Dynamics.rodriguesCompose` at `![2, 0, 0]` and `![0, 2, 0]`. -/
theorem rodriguesCompose_witness_noncomm :
    rodriguesCompose ![2, 0, 0] ![0, 2, 0] ≠ rodriguesCompose ![0, 2, 0] ![2, 0, 0] := by
  have h12 : rodriguesCompose ![2, 0, 0] ![0, 2, 0] 2 = -2 := by
    rw [rodriguesCompose_witness_eq]
    rfl
  have h21 : rodriguesCompose ![0, 2, 0] ![2, 0, 0] 2 = 2 := by
    rw [rodriguesCompose_def]
    simp [dotProduct, Fin.sum_univ_three, cross_apply]
  intro heq
  have h2 := congrFun heq 2
  linarith

/-- Negative non-existence witness for `Dynamics.not_exists_rodrigues_inverse_of_one_lt` at
`u = ![2, 0, 0]` (`u ⬝ᵥ u = 4 > 1`). -/
theorem not_exists_rodrigues_inverse_witness :
    ¬ ∃ α : Fin 3 → ℝ, (4 / (4 + α ⬝ᵥ α)) • α = ![2, 0, 0] :=
  not_exists_rodrigues_inverse_of_one_lt <| by
    simp [dotProduct, Fin.sum_univ_three]
    norm_num

end Witnesses

end Dynamics
