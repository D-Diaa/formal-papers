module

public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Linearization

import Mathlib.Basic.Complex.Basic

/-!
# One-Sided Factorizations, Weighted Backward Errors, and Linearization Transfer

This module develops the perturbation and backward-error theory for matrix polynomials and linear
matrix pencils over an `RCLike` field `𝕜` (`ℝ` or `ℂ`):

1. **One-sided factorizations and eigenvector recovery**: exact eigenvector recovery and residual
   operator-norm transfer bounds for right factorizations $H_{\rm R} L = P(z) E_{\rm R}$
   (`MatrixPolynomial.prop_one_sided_right_recovery`), left factorizations
   $L H_{\rm L} = E_{\rm L} P(z)$ (`MatrixPolynomial.prop_one_sided_left_recovery`), and their
   scalar-multiplier forms (`MatrixPolynomial.norm_toEuclideanLin_le_of_mul_eq_smul_right`,
   `MatrixPolynomial.norm_conjTranspose_toEuclideanLin_le_of_mul_eq_smul_left`).
2. **Weighted normwise backward errors for matrix polynomials**: definitions
   `MatrixPolynomial.weightedRightBackwardError` and `MatrixPolynomial.weightedLeftBackwardError`
   together with exact attainment and closed-form residual characterizations
   (`MatrixPolynomial.isLeast_weightedRightBackwardError`,
   `MatrixPolynomial.weightedRightBackwardError_eq`,
   `MatrixPolynomial.isLeast_weightedLeftBackwardError`,
   `MatrixPolynomial.weightedLeftBackwardError_eq`).
3. **Standard norm weights, pencil backward errors, and scaling/reversal invariance**:
   `MatrixPolynomial.normWeights`, `MatrixPolynomial.polyWeightSum`,
   `MatrixPolynomial.rightBackwardError`, `MatrixPolynomial.leftBackwardError`,
   `MatrixPolynomial.pencilWeightSum`, `MatrixPolynomial.pencilRightBackwardError`,
   `MatrixPolynomial.pencilLeftBackwardError`, exact closed-form pencil formulas
   (`MatrixPolynomial.pencilRightBackwardError_eq`, `MatrixPolynomial.pencilLeftBackwardError_eq`),
   and scaling/reversal invariance (`MatrixPolynomial.polyWeightSum_scale`,
   `MatrixPolynomial.polyWeightSum_rev`, `MatrixPolynomial.rightBackwardError_scale`,
   `MatrixPolynomial.leftBackwardError_scale`, `MatrixPolynomial.rightBackwardError_rev`,
   `MatrixPolynomial.leftBackwardError_rev`).
4. **Backward-error transfer under one-sided factorizations**: residual amplification factors
   `MatrixPolynomial.rightResidualFactor`, `MatrixPolynomial.leftResidualFactor`, recovery ratio
   `MatrixPolynomial.recoveryRatio`, transfer inequalities
   `MatrixPolynomial.rightBackwardError_le_transfer`,
   `MatrixPolynomial.leftBackwardError_le_transfer`, and scalar-multiplier transfer inequalities
   `MatrixPolynomial.rightBackwardError_le_transfer_smul`,
   `MatrixPolynomial.leftBackwardError_le_transfer_smul`.
5. **Concrete example**: a grade-2 $2 \times 2$ complex matrix polynomial illustrating
   the Frobenius strong linearization theorem, zero backward error at an exact eigenpair, and
   positive backward error at a non-eigenpair.

## Main declarations

- `MatrixPolynomial.prop_one_sided_right_recovery`,
  `MatrixPolynomial.prop_one_sided_left_recovery`,
  `MatrixPolynomial.norm_toEuclideanLin_le_of_mul_eq_smul_right`,
  `MatrixPolynomial.norm_conjTranspose_toEuclideanLin_le_of_mul_eq_smul_left`.
- `MatrixPolynomial.weightedRightBackwardError`, `MatrixPolynomial.weightedLeftBackwardError`,
  `MatrixPolynomial.isLeast_weightedRightBackwardError`,
  `MatrixPolynomial.weightedRightBackwardError_eq`,
  `MatrixPolynomial.isLeast_weightedLeftBackwardError`,
  `MatrixPolynomial.weightedLeftBackwardError_eq`.
- `MatrixPolynomial.normWeights`, `MatrixPolynomial.polyWeightSum`,
  `MatrixPolynomial.rightBackwardError`, `MatrixPolynomial.leftBackwardError`,
  `MatrixPolynomial.pencilWeightSum`, `MatrixPolynomial.pencilRightBackwardError`,
  `MatrixPolynomial.pencilLeftBackwardError`, `MatrixPolynomial.pencilRightBackwardError_eq`,
  `MatrixPolynomial.pencilLeftBackwardError_eq`.
- `MatrixPolynomial.polyWeightSum_scale`, `MatrixPolynomial.polyWeightSum_rev`,
  `MatrixPolynomial.rightBackwardError_scale`, `MatrixPolynomial.leftBackwardError_scale`,
  `MatrixPolynomial.rightBackwardError_rev`, `MatrixPolynomial.leftBackwardError_rev`.
- `MatrixPolynomial.rightResidualFactor`, `MatrixPolynomial.leftResidualFactor`,
  `MatrixPolynomial.recoveryRatio`, `MatrixPolynomial.rightBackwardError_le_transfer`,
  `MatrixPolynomial.leftBackwardError_le_transfer`,
  `MatrixPolynomial.rightBackwardError_le_transfer_smul`,
  `MatrixPolynomial.leftBackwardError_le_transfer_smul`.
-/

open scoped Matrix InnerProductSpace

namespace MatrixPolynomial

/-! ### Private rank-1 perturbation and adjoint helpers -/

section PrivateHelpers
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma toEuclideanLin_mul {p q r : Type*} [Fintype q] [Fintype r]
    [DecidableEq q] [DecidableEq r]
    (A : Matrix p q 𝕜) (B : Matrix q r 𝕜) (x : EuclideanSpace 𝕜 r) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_smul {p q : Type*} [Fintype q] [DecidableEq q]
    (c : 𝕜) (A : Matrix p q 𝕜) (x : EuclideanSpace 𝕜 q) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_add {p q : Type*} [Fintype q] [DecidableEq q]
    (A B : Matrix p q 𝕜) (x : EuclideanSpace 𝕜 q) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_sum {ι p q : Type*} [Fintype q] [DecidableEq q]
    (s : Finset ι) (f : ι → Matrix p q 𝕜) (x : EuclideanSpace 𝕜 q) :
    (∑ k ∈ s, f k).toEuclideanLin x = ∑ k ∈ s, (f k).toEuclideanLin x := by
  induction s using Finset.cons_induction with
  | empty =>
    apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, toEuclideanLin_add, ih]

private noncomputable def unitPhase (c : 𝕜) : 𝕜 :=
  if c = 0 then 0 else star c / ((‖c‖ : ℝ) : 𝕜)

private lemma norm_unitPhase_le_one (c : 𝕜) : ‖unitPhase c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [unitPhase, hc]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    simp only [unitPhase, hc, ↓reduceIte, norm_div, norm_star, RCLike.norm_ofReal,
      abs_of_pos hpos, div_self hpos.ne', le_refl]

private lemma unitPhase_mul_self (c : 𝕜) : unitPhase c * c = ((‖c‖ : ℝ) : 𝕜) := by
  by_cases hc : c = 0
  · simp [unitPhase, hc]
  · have hpos : (‖c‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hc).ne'
    have hK : (((‖c‖ : ℝ) : 𝕜)) ≠ 0 := by exact_mod_cast hpos
    simp only [unitPhase, hc, ↓reduceIte]
    rw [div_mul_eq_mul_div, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, sq,
      RCLike.ofReal_mul, mul_div_cancel_right₀ _ hK]

private noncomputable def rankOneMat {m : Type*} (u v : EuclideanSpace 𝕜 m) : Matrix m m 𝕜 :=
  Matrix.of fun i j ↦ u.ofLp i * star (v.ofLp j)

private lemma toEuclideanLin_rankOneMat {m : Type*} [Fintype m] [DecidableEq m]
    (u v y : EuclideanSpace 𝕜 m) :
    (rankOneMat u v).toEuclideanLin y = ⟪v, y⟫_𝕜 • u := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [rankOneMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, ← RCLike.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma l2OpNorm_rankOneMat_le {m : Type*} [Fintype m] [DecidableEq m]
    (u v : EuclideanSpace 𝕜 m) :
    Matrix.l2OpNorm (rankOneMat u v) ≤ ‖u‖ * ‖v‖ := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun y ↦ ?_
  change ‖(rankOneMat u v).toEuclideanLin y‖ ≤ ‖u‖ * ‖v‖ * ‖y‖
  rw [toEuclideanLin_rankOneMat, norm_smul]
  calc
    ‖⟪v, y⟫_𝕜‖ * ‖u‖ ≤ (‖v‖ * ‖y‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm v y) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖y‖ := by ring

private lemma eval_conjTranspose {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (z : 𝕜) :
    (eval P z)ᴴ = eval (fun k ↦ (P k)ᴴ) (star z) := by
  ext i j
  simp only [eval_def, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, star_sum, star_mul', star_pow]

private lemma pencilEval_conjTranspose {m : Type*} (X Y : Matrix m m 𝕜) (z : 𝕜) :
    (pencilEval X Y z)ᴴ = pencilEval Xᴴ Yᴴ (star z) := by
  ext i j
  simp [pencilEval_def, Matrix.conjTranspose_apply]

end PrivateHelpers

end MatrixPolynomial

@[expose] public section

namespace MatrixPolynomial

/-! ### One-sided factorizations and eigenvector recovery -/

section OneSidedRecovery
variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Right one-sided factorization recovery and residual bound**: if $H_{\rm R} L = P_z E_{\rm R}$,
then every right eigenvector $v \in \ker L$ maps to $E_{\rm R} v \in \ker P_z$, and for every
vector $v$, $\|P_z (E_{\rm R} v)\|_2 \le \|H_{\rm R}\|_2 \|L v\|_2$. -/
theorem prop_one_sided_right_recovery {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H_R : Matrix n m 𝕜) (L : Matrix m m 𝕜) (Pz : Matrix n n 𝕜) (E_R : Matrix n m 𝕜)
    (hfac : H_R * L = Pz * E_R) (v : EuclideanSpace 𝕜 m) :
    (L.toEuclideanLin v = 0 → Pz.toEuclideanLin (E_R.toEuclideanLin v) = 0) ∧
      ‖Pz.toEuclideanLin (E_R.toEuclideanLin v)‖ ≤
        Matrix.l2OpNorm H_R * ‖L.toEuclideanLin v‖ := by
  have heq : Pz.toEuclideanLin (E_R.toEuclideanLin v) =
      H_R.toEuclideanLin (L.toEuclideanLin v) := by
    rw [← toEuclideanLin_mul, ← toEuclideanLin_mul, hfac]
  refine ⟨fun hv ↦ by rw [heq, hv, map_zero], ?_⟩
  rw [heq]
  exact norm_toEuclideanLin_le H_R (L.toEuclideanLin v)

/-- **Left one-sided factorization recovery and residual bound**: if $L H_{\rm L} = E_{\rm L} P_z$,
then every left eigenvector $w \in \ker L^*$ maps to $E_{\rm L}^* w \in \ker P_z^*$, and for every
vector $w$, $\|P_z^* (E_{\rm L}^* w)\|_2 \le \|H_{\rm L}\|_2 \|L^* w\|_2$. -/
theorem prop_one_sided_left_recovery {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (H_L : Matrix m n 𝕜) (L : Matrix m m 𝕜) (Pz : Matrix n n 𝕜) (E_L : Matrix m n 𝕜)
    (hfac : L * H_L = E_L * Pz) (w : EuclideanSpace 𝕜 m) :
    (Lᴴ.toEuclideanLin w = 0 → Pzᴴ.toEuclideanLin (E_Lᴴ.toEuclideanLin w) = 0) ∧
      ‖Pzᴴ.toEuclideanLin (E_Lᴴ.toEuclideanLin w)‖ ≤
        Matrix.l2OpNorm H_L * ‖Lᴴ.toEuclideanLin w‖ := by
  have hfac' : H_Lᴴ * Lᴴ = Pzᴴ * E_Lᴴ := by
    rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hfac]
  simpa only [Matrix.l2OpNorm_conjTranspose] using
    prop_one_sided_right_recovery H_Lᴴ Lᴴ Pzᴴ E_Lᴴ hfac' w

/-- **Right scalar-multiplier residual bound and exact recovery**: if
$G L = h_{\rm R} (P_z E_{\rm R})$ with $h_{\rm R} \neq 0$, then
$L v = 0 \implies P_z (E_{\rm R} v) = 0$ and
$\|P_z (E_{\rm R} v)\|_2 \le (\|G\|_2 / |h_{\rm R}|) \|L v\|_2$. -/
theorem norm_toEuclideanLin_le_of_mul_eq_smul_right {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (G : Matrix n m 𝕜) (L : Matrix m m 𝕜) (Pz : Matrix n n 𝕜) (E_R : Matrix n m 𝕜)
    {hR : 𝕜} (hhR : hR ≠ 0) (hfac : G * L = hR • (Pz * E_R)) (v : EuclideanSpace 𝕜 m) :
    (L.toEuclideanLin v = 0 → Pz.toEuclideanLin (E_R.toEuclideanLin v) = 0) ∧
      ‖Pz.toEuclideanLin (E_R.toEuclideanLin v)‖ ≤
        (Matrix.l2OpNorm G / ‖hR‖) * ‖L.toEuclideanLin v‖ := by
  have hfac' : (hR⁻¹ • G) * L = Pz * E_R := by
    rw [Matrix.smul_mul, hfac, smul_smul, inv_mul_cancel₀ hhR, one_smul]
  have hrec := prop_one_sided_right_recovery (hR⁻¹ • G) L Pz E_R hfac' v
  rw [Matrix.l2OpNorm_smul, norm_inv, inv_mul_eq_div] at hrec
  exact hrec

/-- **Left scalar-multiplier residual bound and exact recovery**: if
$L F = h_{\rm L} (E_{\rm L} P_z)$ with $h_{\rm L} \neq 0$, then
$L^* w = 0 \implies P_z^* (E_{\rm L}^* w) = 0$ and
$\|P_z^* (E_{\rm L}^* w)\|_2 \le (\|F\|_2 / |h_{\rm L}|) \|L^* w\|_2$. -/
theorem norm_conjTranspose_toEuclideanLin_le_of_mul_eq_smul_left {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (F : Matrix m n 𝕜) (L : Matrix m m 𝕜) (Pz : Matrix n n 𝕜) (E_L : Matrix m n 𝕜)
    {hL : 𝕜} (hhL : hL ≠ 0) (hfac : L * F = hL • (E_L * Pz)) (w : EuclideanSpace 𝕜 m) :
    (Lᴴ.toEuclideanLin w = 0 → Pzᴴ.toEuclideanLin (E_Lᴴ.toEuclideanLin w) = 0) ∧
      ‖Pzᴴ.toEuclideanLin (E_Lᴴ.toEuclideanLin w)‖ ≤
        (Matrix.l2OpNorm F / ‖hL‖) * ‖Lᴴ.toEuclideanLin w‖ := by
  have hfac' : L * (hL⁻¹ • F) = E_L * Pz := by
    rw [Matrix.mul_smul, hfac, smul_smul, inv_mul_cancel₀ hhL, one_smul]
  have hrec := prop_one_sided_left_recovery (hL⁻¹ • F) L Pz E_L hfac' w
  rw [Matrix.l2OpNorm_smul, norm_inv, inv_mul_eq_div] at hrec
  exact hrec

end OneSidedRecovery

/-! ### Weighted normwise backward errors for matrix polynomials -/

section WeightedBackwardError
variable {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}

/-- Weighted right normwise backward error of an approximate right eigenpair `(z, x)` of a
grade-`d` matrix polynomial `P` with nonnegative coefficient weights `w`. -/
noncomputable def weightedRightBackwardError
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
    (eval (P + ΔP) z).toEuclideanLin x = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k}

/-- Definitional expansion of `MatrixPolynomial.weightedRightBackwardError`. -/
theorem weightedRightBackwardError_def
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    weightedRightBackwardError P w z x =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval (P + ΔP) z).toEuclideanLin x = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k} := rfl

/-- Weighted left normwise backward error of an approximate left eigenpair `(z, y)` of a
grade-`d` matrix polynomial `P` with nonnegative coefficient weights `w`. -/
noncomputable def weightedLeftBackwardError
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
    (eval (P + ΔP) z)ᴴ.toEuclideanLin y = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k}

/-- Definitional expansion of `MatrixPolynomial.weightedLeftBackwardError`. -/
theorem weightedLeftBackwardError_def
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    weightedLeftBackwardError P w z y =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval (P + ΔP) z)ᴴ.toEuclideanLin y = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k} := rfl

/-- Left weighted backward error equals the right weighted backward error of the adjoint
polynomial $P^{\dagger}_k = P_k^*$ at $\bar{z}$. -/
theorem weightedLeftBackwardError_eq_right_conjTranspose
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    weightedLeftBackwardError P w z y =
      weightedRightBackwardError (fun k ↦ (P k)ᴴ) w (star z) y := by
  rw [weightedLeftBackwardError_def, weightedRightBackwardError_def]
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hε, ΔP, hsol, hnorm⟩
    refine ⟨hε, fun k ↦ (ΔP k)ᴴ, ?_, fun k ↦ by simpa [Matrix.l2OpNorm_conjTranspose] using hnorm k⟩
    have hadd : (fun k ↦ (P k)ᴴ) + (fun k ↦ (ΔP k)ᴴ) = fun k ↦ ((P + ΔP) k)ᴴ := by
      funext k; simp
    rw [hadd, ← eval_conjTranspose]
    exact hsol
  · rintro ⟨hε, ΔQ, hsol, hnorm⟩
    refine ⟨hε, fun k ↦ (ΔQ k)ᴴ, ?_, fun k ↦ by simpa [Matrix.l2OpNorm_conjTranspose] using hnorm k⟩
    have hadd : (fun k ↦ ((P + fun k ↦ (ΔQ k)ᴴ) k)ᴴ) = (fun k ↦ (P k)ᴴ) + ΔQ := by
      funext k; simp
    rw [eval_conjTranspose, hadd]
    exact hsol

/-- **Attainment of the weighted right normwise backward error**: for `x ≠ 0`, nonnegative weights
`w`, and `0 < ∑ k, w k * ‖z‖ ^ k.1`, the residual quotient
`‖(eval P z).toEuclideanLin x‖ / ((∑ k, w k * ‖z‖ ^ k.1) * ‖x‖)` is the least feasible
perturbation level. -/
theorem isLeast_weightedRightBackwardError
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) {x : EuclideanSpace 𝕜 (Fin n)} (hx : x ≠ 0)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval (P + ΔP) z).toEuclideanLin x = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k}
      (‖(eval P z).toEuclideanLin x‖ / ((∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) * ‖x‖)) := by
  set r : EuclideanSpace 𝕜 (Fin n) := (eval P z).toEuclideanLin x
  set s : ℝ := ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hden_pos : 0 < s * ‖x‖ := mul_pos hpos hx_pos
  set η : ℝ := ‖r‖ / (s * ‖x‖)
  constructor
  · refine ⟨div_nonneg (norm_nonneg r) hden_pos.le, ?_⟩
    let ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜 :=
      fun k ↦ (-(((w k / (s * ‖x‖ ^ 2) : ℝ) : 𝕜) * unitPhase (z ^ k.1))) • rankOneMat r x
    refine ⟨ΔP, ?_, ?_⟩
    · rw [eval_add, toEuclideanLin_add]
      have hΔ : (eval ΔP z).toEuclideanLin x = -r := by
        rw [eval_def, toEuclideanLin_sum]
        have hterm (k : Fin (d + 1)) :
            (z ^ k.1 • ΔP k).toEuclideanLin x =
              (-((w k * ‖z‖ ^ k.1 / s : ℝ) : 𝕜)) • r := by
          rw [toEuclideanLin_smul, toEuclideanLin_smul, toEuclideanLin_rankOneMat,
            smul_smul, smul_smul]
          congr 1
          rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
          have hph : z ^ k.1 * unitPhase (z ^ k.1) = ((‖z‖ ^ k.1 : ℝ) : 𝕜) := by
            rw [mul_comm, unitPhase_mul_self, norm_pow]
          calc
            z ^ k.1 * -(((w k / (s * ‖x‖ ^ 2) : ℝ) : 𝕜) * unitPhase (z ^ k.1)) *
                (((‖x‖ ^ 2 : ℝ) : 𝕜))
                = -(((w k / (s * ‖x‖ ^ 2) : ℝ) : 𝕜) * (((‖x‖ ^ 2 : ℝ) : 𝕜)) *
                    (z ^ k.1 * unitPhase (z ^ k.1))) := by ring
            _ = -(((w k / (s * ‖x‖ ^ 2) : ℝ) : 𝕜) * (((‖x‖ ^ 2 : ℝ) : 𝕜)) *
                    (((‖z‖ ^ k.1 : ℝ) : 𝕜))) := by rw [hph]
            _ = -(((w k * ‖z‖ ^ k.1 / s : ℝ) : 𝕜)) := by
              rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
              congr 2
              have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
              have hsne : s ≠ 0 := hpos.ne'
              field_simp
        simp_rw [hterm]
        rw [← Finset.sum_smul]
        have hcoef : (∑ k : Fin (d + 1), -((w k * ‖z‖ ^ k.1 / s : ℝ) : 𝕜)) = -1 := by
          rw [Finset.sum_neg_distrib, ← map_sum, ← Finset.sum_div, div_self hpos.ne', map_one]
        rw [hcoef, neg_one_smul]
      rw [hΔ, add_neg_cancel]
    · intro k
      rw [Matrix.l2OpNorm_smul, norm_neg, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg (hw k) (mul_nonneg hpos.le (sq_nonneg ‖x‖)))]
      calc
        w k / (s * ‖x‖ ^ 2) * ‖unitPhase (z ^ k.1)‖ * Matrix.l2OpNorm (rankOneMat r x)
            ≤ w k / (s * ‖x‖ ^ 2) * 1 * (‖r‖ * ‖x‖) := by
              refine mul_le_mul ?_ (l2OpNorm_rankOneMat_le r x) (Matrix.l2OpNorm_nonneg _)
                (mul_nonneg (div_nonneg (hw k) (mul_nonneg hpos.le (sq_nonneg ‖x‖))) zero_le_one)
              exact mul_le_mul_of_nonneg_left (norm_unitPhase_le_one _)
                (div_nonneg (hw k) (mul_nonneg hpos.le (sq_nonneg ‖x‖)))
        _ = η * w k := by
              have hxne : ‖x‖ ≠ 0 := hx_pos.ne'
              have hsne : s ≠ 0 := hpos.ne'
              dsimp [η]
              field_simp
  · rintro ε ⟨hε, ΔP, hsol, hnorm⟩
    rw [eval_add, toEuclideanLin_add] at hsol
    have hr : r = -(eval ΔP z).toEuclideanLin x := eq_neg_of_add_eq_zero_left hsol
    have hbound : ‖r‖ ≤ ε * (s * ‖x‖) := by
      rw [hr, norm_neg, eval_def, toEuclideanLin_sum]
      calc
        ‖∑ k : Fin (d + 1), (z ^ k.1 • ΔP k).toEuclideanLin x‖
            ≤ ∑ k : Fin (d + 1), ‖(z ^ k.1 • ΔP k).toEuclideanLin x‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin (d + 1), (ε * w k * ‖z‖ ^ k.1) * ‖x‖ := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [toEuclideanLin_smul, norm_smul, norm_pow]
              calc
                ‖z‖ ^ k.1 * ‖(ΔP k).toEuclideanLin x‖
                    ≤ ‖z‖ ^ k.1 * (Matrix.l2OpNorm (ΔP k) * ‖x‖) :=
                      mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le (ΔP k) x)
                        (pow_nonneg (norm_nonneg z) _)
                _ ≤ ‖z‖ ^ k.1 * ((ε * w k) * ‖x‖) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_right (hnorm k) (norm_nonneg x))
                        (pow_nonneg (norm_nonneg z) _)
                _ = (ε * w k * ‖z‖ ^ k.1) * ‖x‖ := by ring
        _ = ε * (s * ‖x‖) := by
              rw [show s = ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1 from rfl, ← mul_assoc,
                Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
    exact (div_le_iff₀ hden_pos).mpr hbound

/-- **Closed-form formula for the weighted right normwise backward error**: under `x ≠ 0`,
nonnegative weights `w`, and `0 < ∑ k, w k * ‖z‖ ^ k.1`,
`weightedRightBackwardError P w z x = ‖P(z) x‖₂ / ((∑ k, w_k |z|^k) ‖x‖₂)`. -/
theorem weightedRightBackwardError_eq
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) {x : EuclideanSpace 𝕜 (Fin n)} (hx : x ≠ 0)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) :
    weightedRightBackwardError P w z x =
      ‖(eval P z).toEuclideanLin x‖ / ((∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) * ‖x‖) :=
  (isLeast_weightedRightBackwardError P w z hx hw hpos).csInf_eq

/-- **Attainment of the weighted left normwise backward error**: under `y ≠ 0`, nonnegative
weights `w`, and `0 < ∑ k, w k * ‖z‖ ^ k.1`, the residual quotient
`‖P(z)ᴴ y‖₂ / ((∑ k, w_k |z|^k) ‖y‖₂)` is the least feasible perturbation level. -/
theorem isLeast_weightedLeftBackwardError
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ≠ 0)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval (P + ΔP) z)ᴴ.toEuclideanLin y = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k}
      (‖(eval P z)ᴴ.toEuclideanLin y‖ / ((∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) * ‖y‖)) := by
  have hpos' : 0 < ∑ k : Fin (d + 1), w k * ‖star z‖ ^ k.1 := by simpa [norm_star] using hpos
  have hR := isLeast_weightedRightBackwardError (fun k ↦ (P k)ᴴ) w (star z) hy hw hpos'
  have hset :
      {ε : ℝ | 0 ≤ ε ∧ ∃ ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval (P + ΔP) z)ᴴ.toEuclideanLin y = 0 ∧ ∀ k, Matrix.l2OpNorm (ΔP k) ≤ ε * w k} =
      {ε : ℝ | 0 ≤ ε ∧ ∃ ΔQ : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜,
        (eval ((fun k ↦ (P k)ᴴ) + ΔQ) (star z)).toEuclideanLin y = 0 ∧
          ∀ k, Matrix.l2OpNorm (ΔQ k) ≤ ε * w k} := by
    ext ε
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hε, ΔP, hsol, hnorm⟩
      refine ⟨hε, fun k ↦ (ΔP k)ᴴ, ?_,
        fun k ↦ by simpa [Matrix.l2OpNorm_conjTranspose] using hnorm k⟩
      have hadd : (fun k ↦ (P k)ᴴ) + (fun k ↦ (ΔP k)ᴴ) = fun k ↦ ((P + ΔP) k)ᴴ := by
        funext k; simp
      rw [hadd, ← eval_conjTranspose]; exact hsol
    · rintro ⟨hε, ΔQ, hsol, hnorm⟩
      refine ⟨hε, fun k ↦ (ΔQ k)ᴴ, ?_,
        fun k ↦ by simpa [Matrix.l2OpNorm_conjTranspose] using hnorm k⟩
      have hadd : (fun k ↦ ((P + fun k ↦ (ΔQ k)ᴴ) k)ᴴ) = (fun k ↦ (P k)ᴴ) + ΔQ := by
        funext k; simp
      rw [eval_conjTranspose, hadd]; exact hsol
  rw [hset]
  simpa only [← eval_conjTranspose, norm_star] using hR

/-- **Closed-form formula for the weighted left normwise backward error**: under `y ≠ 0`,
nonnegative weights `w`, and `0 < ∑ k, w k * ‖z‖ ^ k.1`,
`weightedLeftBackwardError P w z y = ‖P(z)ᴴ y‖₂ / ((∑ k, w_k |z|^k) ‖y‖₂)`. -/
theorem weightedLeftBackwardError_eq
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (w : Fin (d + 1) → ℝ)
    (z : 𝕜) {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ≠ 0)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) :
    weightedLeftBackwardError P w z y =
      ‖(eval P z)ᴴ.toEuclideanLin y‖ / ((∑ k : Fin (d + 1), w k * ‖z‖ ^ k.1) * ‖y‖) :=
  (isLeast_weightedLeftBackwardError P w z hy hw hpos).csInf_eq

end WeightedBackwardError

/-! ### Standard norm weights, polynomial and pencil backward errors -/

section StandardBackwardError
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Standard spectral-norm coefficient weights `w_k = ‖P_k‖₂`. -/
noncomputable def normWeights {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (k : Fin (d + 1)) : ℝ :=
  Matrix.l2OpNorm (P k)

/-- Definitional expansion of `MatrixPolynomial.normWeights`. -/
theorem normWeights_def {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (k : Fin (d + 1)) :
    normWeights P k = Matrix.l2OpNorm (P k) := rfl

@[simp] theorem normWeights_nonneg {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (k : Fin (d + 1)) :
    0 ≤ normWeights P k :=
  Matrix.l2OpNorm_nonneg (P k)

/-- Coefficient-norm weight polynomial $S_P(r) = \sum_{k=0}^d \|P_k\|_2 r^k$. -/
noncomputable def polyWeightSum {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (r : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), Matrix.l2OpNorm (P k) * r ^ k.1

/-- Definitional expansion of `MatrixPolynomial.polyWeightSum`. -/
theorem polyWeightSum_def {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (r : ℝ) :
    polyWeightSum P r = ∑ k : Fin (d + 1), Matrix.l2OpNorm (P k) * r ^ k.1 := rfl

@[simp] theorem polyWeightSum_nonneg {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ polyWeightSum P r :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Matrix.l2OpNorm_nonneg _) (pow_nonneg hr _)

/-- Standard right normwise backward error $\eta_P^{\rm R}(x, z)$ with weights `‖P_k‖₂`. -/
noncomputable def rightBackwardError {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (z : 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  weightedRightBackwardError P (normWeights P) z x

/-- Definitional expansion of `MatrixPolynomial.rightBackwardError`. -/
theorem rightBackwardError_def {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (z : 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    rightBackwardError P z x = weightedRightBackwardError P (normWeights P) z x := rfl

/-- Standard left normwise backward error $\eta_P^{\rm L}(y, z)$ with weights `‖P_k‖₂`. -/
noncomputable def leftBackwardError {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (z : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  weightedLeftBackwardError P (normWeights P) z y

/-- Definitional expansion of `MatrixPolynomial.leftBackwardError`. -/
theorem leftBackwardError_def {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (z : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    leftBackwardError P z y = weightedLeftBackwardError P (normWeights P) z y := rfl

/-- Closed-form formula for the standard right normwise backward error `rightBackwardError`. -/
theorem rightBackwardError_eq {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (z : 𝕜)
    {x : EuclideanSpace 𝕜 (Fin n)} (hx : x ≠ 0) (hpos : 0 < polyWeightSum P ‖z‖) :
    rightBackwardError P z x =
      ‖(eval P z).toEuclideanLin x‖ / (polyWeightSum P ‖z‖ * ‖x‖) :=
  weightedRightBackwardError_eq P (normWeights P) z hx (normWeights_nonneg P) hpos

/-- Closed-form formula for the standard left normwise backward error `leftBackwardError`. -/
theorem leftBackwardError_eq {d n : ℕ}
    (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) (z : 𝕜)
    {y : EuclideanSpace 𝕜 (Fin n)} (hy : y ≠ 0) (hpos : 0 < polyWeightSum P ‖z‖) :
    leftBackwardError P z y =
      ‖(eval P z)ᴴ.toEuclideanLin y‖ / (polyWeightSum P ‖z‖ * ‖y‖) :=
  weightedLeftBackwardError_eq P (normWeights P) z hy (normWeights_nonneg P) hpos

/-- Linear pencil weight function $W_L(r) = r \|X\|_2 + \|Y\|_2$. -/
noncomputable def pencilWeightSum {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (r : ℝ) : ℝ :=
  r * Matrix.l2OpNorm X + Matrix.l2OpNorm Y

/-- Definitional expansion of `MatrixPolynomial.pencilWeightSum`. -/
theorem pencilWeightSum_def {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (r : ℝ) :
    pencilWeightSum X Y r = r * Matrix.l2OpNorm X + Matrix.l2OpNorm Y := rfl

@[simp] theorem pencilWeightSum_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ pencilWeightSum X Y r :=
  add_nonneg (mul_nonneg hr (Matrix.l2OpNorm_nonneg X)) (Matrix.l2OpNorm_nonneg Y)

/-- Right normwise backward error $\eta_L^{\rm R}(v, z)$ of a linear pencil
$L(\lambda) = \lambda X + Y$. -/
noncomputable def pencilRightBackwardError {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) (v : EuclideanSpace 𝕜 m) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔX ΔY : Matrix m m 𝕜,
    (pencilEval (X + ΔX) (Y + ΔY) z).toEuclideanLin v = 0 ∧
      Matrix.l2OpNorm ΔX ≤ ε * Matrix.l2OpNorm X ∧
      Matrix.l2OpNorm ΔY ≤ ε * Matrix.l2OpNorm Y}

/-- Definitional expansion of `MatrixPolynomial.pencilRightBackwardError`. -/
theorem pencilRightBackwardError_def {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) (v : EuclideanSpace 𝕜 m) :
    pencilRightBackwardError X Y z v =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔX ΔY : Matrix m m 𝕜,
        (pencilEval (X + ΔX) (Y + ΔY) z).toEuclideanLin v = 0 ∧
          Matrix.l2OpNorm ΔX ≤ ε * Matrix.l2OpNorm X ∧
          Matrix.l2OpNorm ΔY ≤ ε * Matrix.l2OpNorm Y} := rfl

/-- Left normwise backward error $\eta_L^{\rm L}(w, z)$ of a linear pencil
$L(\lambda) = \lambda X + Y$. -/
noncomputable def pencilLeftBackwardError {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) (w : EuclideanSpace 𝕜 m) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔX ΔY : Matrix m m 𝕜,
    (pencilEval (X + ΔX) (Y + ΔY) z)ᴴ.toEuclideanLin w = 0 ∧
      Matrix.l2OpNorm ΔX ≤ ε * Matrix.l2OpNorm X ∧
      Matrix.l2OpNorm ΔY ≤ ε * Matrix.l2OpNorm Y}

/-- Definitional expansion of `MatrixPolynomial.pencilLeftBackwardError`. -/
theorem pencilLeftBackwardError_def {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) (w : EuclideanSpace 𝕜 m) :
    pencilLeftBackwardError X Y z w =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∃ ΔX ΔY : Matrix m m 𝕜,
        (pencilEval (X + ΔX) (Y + ΔY) z)ᴴ.toEuclideanLin w = 0 ∧
          Matrix.l2OpNorm ΔX ≤ ε * Matrix.l2OpNorm X ∧
          Matrix.l2OpNorm ΔY ≤ ε * Matrix.l2OpNorm Y} := rfl

/-- **Attainment of the pencil right normwise backward error**: for `v ≠ 0` and
`0 < pencilWeightSum X Y ‖z‖`, the residual quotient
`‖(pencilEval X Y z).toEuclideanLin v‖ / (pencilWeightSum X Y ‖z‖ * ‖v‖)` is the least feasible
perturbation level. -/
theorem isLeast_pencilRightBackwardError {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) {v : EuclideanSpace 𝕜 m} (hv : v ≠ 0)
    (hpos : 0 < pencilWeightSum X Y ‖z‖) :
    IsLeast
      {ε : ℝ | 0 ≤ ε ∧ ∃ ΔX ΔY : Matrix m m 𝕜,
        (pencilEval (X + ΔX) (Y + ΔY) z).toEuclideanLin v = 0 ∧
          Matrix.l2OpNorm ΔX ≤ ε * Matrix.l2OpNorm X ∧
          Matrix.l2OpNorm ΔY ≤ ε * Matrix.l2OpNorm Y}
      (‖(pencilEval X Y z).toEuclideanLin v‖ / (pencilWeightSum X Y ‖z‖ * ‖v‖)) := by
  set r : EuclideanSpace 𝕜 m := (pencilEval X Y z).toEuclideanLin v
  set s : ℝ := pencilWeightSum X Y ‖z‖
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hden_pos : 0 < s * ‖v‖ := mul_pos hpos hv_pos
  set η : ℝ := ‖r‖ / (s * ‖v‖)
  constructor
  · refine ⟨div_nonneg (norm_nonneg r) hden_pos.le, ?_⟩
    let ΔX : Matrix m m 𝕜 :=
      (-(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * unitPhase z)) • rankOneMat r v
    let ΔY : Matrix m m 𝕜 :=
      (-((Matrix.l2OpNorm Y / (s * ‖v‖ ^ 2) : ℝ) : 𝕜)) • rankOneMat r v
    refine ⟨ΔX, ΔY, ?_, ?_, ?_⟩
    · have hpen : pencilEval (X + ΔX) (Y + ΔY) z = pencilEval X Y z + pencilEval ΔX ΔY z := by
        simp only [pencilEval_def, smul_add]; abel
      rw [hpen, toEuclideanLin_add]
      have hΔ : (pencilEval ΔX ΔY z).toEuclideanLin v = -r := by
        rw [pencilEval_def, toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_smul,
          toEuclideanLin_smul, toEuclideanLin_rankOneMat, smul_smul, smul_smul, smul_smul,
          ← add_smul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
        have hph : z * unitPhase z = ((‖z‖ : ℝ) : 𝕜) := by rw [mul_comm, unitPhase_mul_self]
        have hcoef :
            z * -(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * unitPhase z) *
                (((‖v‖ ^ 2 : ℝ) : 𝕜)) +
              (-((Matrix.l2OpNorm Y / (s * ‖v‖ ^ 2) : ℝ) : 𝕜)) * (((‖v‖ ^ 2 : ℝ) : 𝕜)) = -1 := by
          have h1 :
              z * -(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * unitPhase z) *
                  (((‖v‖ ^ 2 : ℝ) : 𝕜)) =
                -(((‖z‖ * Matrix.l2OpNorm X / s : ℝ) : 𝕜)) := by
            calc
              z * -(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * unitPhase z) *
                  (((‖v‖ ^ 2 : ℝ) : 𝕜))
                  = -(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * (((‖v‖ ^ 2 : ℝ) : 𝕜)) *
                      (z * unitPhase z)) := by ring
              _ = -(((Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) : ℝ) : 𝕜) * (((‖v‖ ^ 2 : ℝ) : 𝕜)) *
                      (((‖z‖ : ℝ) : 𝕜))) := by rw [hph]
              _ = -(((‖z‖ * Matrix.l2OpNorm X / s : ℝ) : 𝕜)) := by
                rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
                congr 2
                have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
                have hsne : s ≠ 0 := hpos.ne'
                field_simp
          have h2 :
              (-((Matrix.l2OpNorm Y / (s * ‖v‖ ^ 2) : ℝ) : 𝕜)) * (((‖v‖ ^ 2 : ℝ) : 𝕜)) =
                -(((Matrix.l2OpNorm Y / s : ℝ) : 𝕜)) := by
            rw [neg_mul, ← RCLike.ofReal_mul]
            congr 2
            have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_pos.ne'
            have hsne : s ≠ 0 := hpos.ne'
            field_simp
          rw [h1, h2, ← neg_add, ← RCLike.ofReal_add, ← add_div]
          have hsEq : ‖z‖ * Matrix.l2OpNorm X + Matrix.l2OpNorm Y = s := rfl
          rw [hsEq, div_self hpos.ne', RCLike.ofReal_one]
        rw [hcoef, neg_one_smul]
      rw [hΔ, add_neg_cancel]
    · rw [Matrix.l2OpNorm_smul, norm_neg, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg (Matrix.l2OpNorm_nonneg X) (mul_nonneg hpos.le (sq_nonneg ‖v‖)))]
      calc
        Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) * ‖unitPhase z‖ * Matrix.l2OpNorm (rankOneMat r v)
            ≤ Matrix.l2OpNorm X / (s * ‖v‖ ^ 2) * 1 * (‖r‖ * ‖v‖) := by
              refine mul_le_mul ?_ (l2OpNorm_rankOneMat_le r v) (Matrix.l2OpNorm_nonneg _)
                (mul_nonneg
                  (div_nonneg (Matrix.l2OpNorm_nonneg X) (mul_nonneg hpos.le (sq_nonneg ‖v‖)))
                  zero_le_one)
              exact mul_le_mul_of_nonneg_left (norm_unitPhase_le_one z)
                (div_nonneg (Matrix.l2OpNorm_nonneg X) (mul_nonneg hpos.le (sq_nonneg ‖v‖)))
        _ = η * Matrix.l2OpNorm X := by
              have hvne : ‖v‖ ≠ 0 := hv_pos.ne'
              have hsne : s ≠ 0 := hpos.ne'
              dsimp [η]; field_simp
    · rw [Matrix.l2OpNorm_smul, norm_neg, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg (Matrix.l2OpNorm_nonneg Y) (mul_nonneg hpos.le (sq_nonneg ‖v‖)))]
      calc
        Matrix.l2OpNorm Y / (s * ‖v‖ ^ 2) * Matrix.l2OpNorm (rankOneMat r v)
            ≤ Matrix.l2OpNorm Y / (s * ‖v‖ ^ 2) * (‖r‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (l2OpNorm_rankOneMat_le r v)
                (div_nonneg (Matrix.l2OpNorm_nonneg Y) (mul_nonneg hpos.le (sq_nonneg ‖v‖)))
        _ = η * Matrix.l2OpNorm Y := by
              have hvne : ‖v‖ ≠ 0 := hv_pos.ne'
              have hsne : s ≠ 0 := hpos.ne'
              dsimp [η]; field_simp
  · rintro ε ⟨hε, ΔX, ΔY, hsol, hX, hY⟩
    have hpen : pencilEval (X + ΔX) (Y + ΔY) z = pencilEval X Y z + pencilEval ΔX ΔY z := by
      simp only [pencilEval_def, smul_add]; abel
    rw [hpen, toEuclideanLin_add] at hsol
    have hr : r = -(pencilEval ΔX ΔY z).toEuclideanLin v := eq_neg_of_add_eq_zero_left hsol
    have hbound : ‖r‖ ≤ ε * (s * ‖v‖) := by
      rw [hr, norm_neg, pencilEval_def, toEuclideanLin_add, toEuclideanLin_smul]
      calc
        ‖z • ΔX.toEuclideanLin v + ΔY.toEuclideanLin v‖
            ≤ ‖z • ΔX.toEuclideanLin v‖ + ‖ΔY.toEuclideanLin v‖ := norm_add_le _ _
        _ = ‖z‖ * ‖ΔX.toEuclideanLin v‖ + ‖ΔY.toEuclideanLin v‖ := by rw [norm_smul]
        _ ≤ ‖z‖ * (Matrix.l2OpNorm ΔX * ‖v‖) + Matrix.l2OpNorm ΔY * ‖v‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le ΔX v) (norm_nonneg z))
                (norm_toEuclideanLin_le ΔY v)
        _ ≤ ‖z‖ * ((ε * Matrix.l2OpNorm X) * ‖v‖) + (ε * Matrix.l2OpNorm Y) * ‖v‖ :=
              add_le_add
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX (norm_nonneg v))
                  (norm_nonneg z))
                (mul_le_mul_of_nonneg_right hY (norm_nonneg v))
        _ = ε * (s * ‖v‖) := by dsimp [s, pencilWeightSum]; ring
    exact (div_le_iff₀ hden_pos).mpr hbound

/-- **Closed-form formula for the pencil right normwise backward error**. -/
theorem pencilRightBackwardError_eq {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) {v : EuclideanSpace 𝕜 m} (hv : v ≠ 0)
    (hpos : 0 < pencilWeightSum X Y ‖z‖) :
    pencilRightBackwardError X Y z v =
      ‖(pencilEval X Y z).toEuclideanLin v‖ / (pencilWeightSum X Y ‖z‖ * ‖v‖) :=
  (isLeast_pencilRightBackwardError X Y z hv hpos).csInf_eq

/-- **Closed-form formula for the pencil left normwise backward error**. -/
theorem pencilLeftBackwardError_eq {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (z : 𝕜) {w : EuclideanSpace 𝕜 m} (hw : w ≠ 0)
    (hpos : 0 < pencilWeightSum X Y ‖z‖) :
    pencilLeftBackwardError X Y z w =
      ‖(pencilEval X Y z)ᴴ.toEuclideanLin w‖ / (pencilWeightSum X Y ‖z‖ * ‖w‖) := by
  have hL : pencilLeftBackwardError X Y z w = pencilRightBackwardError Xᴴ Yᴴ (star z) w := by
    rw [pencilLeftBackwardError_def, pencilRightBackwardError_def]
    congr 1
    ext ε
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hε, ΔX, ΔY, hsol, hX, hY⟩
      refine ⟨hε, ΔXᴴ, ΔYᴴ, ?_,
        by simpa [Matrix.l2OpNorm_conjTranspose] using hX,
        by simpa [Matrix.l2OpNorm_conjTranspose] using hY⟩
      have hEq : pencilEval (Xᴴ + ΔXᴴ) (Yᴴ + ΔYᴴ) (star z) = (pencilEval (X + ΔX) (Y + ΔY) z)ᴴ := by
        rw [pencilEval_conjTranspose]; simp
      rw [hEq]; exact hsol
    · rintro ⟨hε, ΔX', ΔY', hsol, hX, hY⟩
      refine ⟨hε, ΔX'ᴴ, ΔY'ᴴ, ?_,
        by simpa [Matrix.l2OpNorm_conjTranspose] using hX,
        by simpa [Matrix.l2OpNorm_conjTranspose] using hY⟩
      have hEq : (pencilEval (X + ΔX'ᴴ) (Y + ΔY'ᴴ) z)ᴴ =
          pencilEval (Xᴴ + ΔX') (Yᴴ + ΔY') (star z) := by
        rw [pencilEval_conjTranspose]; simp
      rw [hEq]; exact hsol
  have hpos' : 0 < pencilWeightSum Xᴴ Yᴴ ‖star z‖ := by
    simpa [pencilWeightSum_def, Matrix.l2OpNorm_conjTranspose, norm_star] using hpos
  rw [hL, pencilRightBackwardError_eq Xᴴ Yᴴ (star z) hw hpos']
  simp only [← pencilEval_conjTranspose, pencilWeightSum_def, Matrix.l2OpNorm_conjTranspose,
    norm_star]

end StandardBackwardError

/-! ### Scaling and reversal invariance of polynomial backward errors -/

section ScalingReversalInvariance
variable {𝕜 : Type*} [RCLike 𝕜] {d n : ℕ}

/-- Weight polynomial under scaling: for `0 ≤ γ`,
$S_{\mathrm{scale}\,\delta\,\gamma\,P}(r) = |\delta| S_P(\gamma r)$. -/
theorem polyWeightSum_scale (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (δ : 𝕜) {γ r : ℝ} (hγ : 0 ≤ γ) :
    polyWeightSum (scale δ (γ : 𝕜) P) r = ‖δ‖ * polyWeightSum P (γ * r) := by
  simp only [polyWeightSum_def, scale_apply, Matrix.l2OpNorm_smul, norm_mul, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg hγ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow]; ring

/-- Weight polynomial under reversal: for `r ≠ 0`,
$S_{\mathrm{rev}\,P}(r) = r^d S_P(r^{-1})$. -/
theorem polyWeightSum_rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜) {r : ℝ} (hr : r ≠ 0) :
    polyWeightSum (rev P) r = r ^ d * polyWeightSum P r⁻¹ := by
  simp only [polyWeightSum_def, rev_apply, Finset.mul_sum]
  refine (Equiv.sum_comp Fin.revPerm fun k : Fin (d + 1) ↦
    Matrix.l2OpNorm (P k.rev) * r ^ k.1).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  have hk : k.1 ≤ d := Nat.lt_succ_iff.mp k.2
  have hsub : d + 1 - (k.1 + 1) = d - k.1 := by omega
  rw [hsub]
  have hpow : r ^ (d - k.1) = r ^ d * (r⁻¹) ^ k.1 := by
    rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k.1 hr), ← pow_add, Nat.sub_add_cancel hk]
  rw [hpow]; ring

/-- **Right backward-error invariance under scaling**: for `δ ≠ 0`, `0 < γ`, and any `t` and `x`,
`rightBackwardError (scale δ (γ : 𝕜) P) t x = rightBackwardError P ((γ : 𝕜) * t) x`. -/
theorem rightBackwardError_scale (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    {δ : 𝕜} (hδ : δ ≠ 0) {γ : ℝ} (hγ : 0 < γ) (t : 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) :
    rightBackwardError (scale δ (γ : 𝕜) P) t x = rightBackwardError P ((γ : 𝕜) * t) x := by
  have hγK : (γ : 𝕜) ≠ 0 := by exact_mod_cast hγ.ne'
  rw [rightBackwardError_def, rightBackwardError_def, weightedRightBackwardError_def,
    weightedRightBackwardError_def]
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq, normWeights_def]
  constructor
  · rintro ⟨hε, ΔQ, hsol, hnorm⟩
    let ΔP : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜 :=
      fun k ↦ (δ⁻¹ * ((γ : 𝕜)⁻¹) ^ k.1) • ΔQ k
    refine ⟨hε, ΔP, ?_, ?_⟩
    · have hsc : scale δ (γ : 𝕜) (P + ΔP) = scale δ (γ : 𝕜) P + ΔQ := by
        funext k
        simp only [scale_apply, Pi.add_apply, ΔP, smul_add, smul_smul]
        congr 1
        have h1 : δ * (γ : 𝕜) ^ k.1 * (δ⁻¹ * ((γ : 𝕜)⁻¹) ^ k.1) = 1 := by
          rw [mul_mul_mul_comm, mul_inv_cancel₀ hδ, ← mul_pow, mul_inv_cancel₀ hγK, one_pow,
            one_mul]
        rw [h1, one_smul]
      rw [← hsc, eval_scale, toEuclideanLin_smul, smul_eq_zero] at hsol
      exact hsol.resolve_left hδ
    · intro k
      have hk := hnorm k
      simp only [scale_apply, Matrix.l2OpNorm_smul, norm_mul, norm_pow, RCLike.norm_ofReal,
        abs_of_pos hγ] at hk
      have hpos_f : 0 < ‖δ‖ * γ ^ k.1 := mul_pos (norm_pos_iff.mpr hδ) (pow_pos hγ k.1)
      simp only [ΔP, Matrix.l2OpNorm_smul, norm_mul, norm_inv, norm_pow, RCLike.norm_ofReal,
        abs_of_pos hγ]
      have hle : (‖δ‖ * γ ^ k.1)⁻¹ * Matrix.l2OpNorm (ΔQ k) ≤ ε * Matrix.l2OpNorm (P k) := by
        rw [inv_mul_le_iff₀ hpos_f]
        linarith
      simpa [mul_inv, inv_pow, mul_comm ‖δ‖⁻¹] using hle
  · rintro ⟨hε, ΔP, hsol, hnorm⟩
    refine ⟨hε, scale δ (γ : 𝕜) ΔP, ?_, ?_⟩
    · have hadd : scale δ (γ : 𝕜) P + scale δ (γ : 𝕜) ΔP = scale δ (γ : 𝕜) (P + ΔP) := by
        funext k; simp [scale_apply, smul_add]
      rw [hadd, eval_scale, toEuclideanLin_smul, hsol, smul_zero]
    · intro k
      simp only [scale_apply, Matrix.l2OpNorm_smul, norm_mul, norm_pow, RCLike.norm_ofReal,
        abs_of_pos hγ]
      have hpos_f : 0 ≤ ‖δ‖ * γ ^ k.1 := mul_nonneg (norm_nonneg δ) (pow_nonneg hγ.le k.1)
      calc
        ‖δ‖ * γ ^ k.1 * Matrix.l2OpNorm (ΔP k)
            ≤ ‖δ‖ * γ ^ k.1 * (ε * Matrix.l2OpNorm (P k)) :=
              mul_le_mul_of_nonneg_left (hnorm k) hpos_f
        _ = ε * (‖δ‖ * γ ^ k.1 * Matrix.l2OpNorm (P k)) := by ring

/-- **Left backward-error invariance under scaling**: for `δ ≠ 0`, `0 < γ`, and any `t` and `y`,
`leftBackwardError (scale δ (γ : 𝕜) P) t y = leftBackwardError P ((γ : 𝕜) * t) y`. -/
theorem leftBackwardError_scale (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    {δ : 𝕜} (hδ : δ ≠ 0) {γ : ℝ} (hγ : 0 < γ) (t : 𝕜) (y : EuclideanSpace 𝕜 (Fin n)) :
    leftBackwardError (scale δ (γ : 𝕜) P) t y = leftBackwardError P ((γ : 𝕜) * t) y := by
  have h1 : leftBackwardError (scale δ (γ : 𝕜) P) t y =
      rightBackwardError (fun k ↦ (scale δ (γ : 𝕜) P k)ᴴ) (star t) y := by
    rw [leftBackwardError_def, weightedLeftBackwardError_eq_right_conjTranspose,
      rightBackwardError_def]
    congr 1
    funext k
    simp [normWeights_def, Matrix.l2OpNorm_conjTranspose]
  have h2 : leftBackwardError P ((γ : 𝕜) * t) y =
      rightBackwardError (fun k ↦ (P k)ᴴ) (star ((γ : 𝕜) * t)) y := by
    rw [leftBackwardError_def, weightedLeftBackwardError_eq_right_conjTranspose,
      rightBackwardError_def]
    congr 1
    funext k
    simp [normWeights_def, Matrix.l2OpNorm_conjTranspose]
  rw [h1, h2]
  have hsc : (fun k ↦ (scale δ (γ : 𝕜) P k)ᴴ) = scale (star δ) (γ : 𝕜) (fun k ↦ (P k)ᴴ) := by
    funext k
    simp only [scale_apply, Matrix.conjTranspose_smul, star_mul', star_pow, RCLike.star_def,
      RCLike.conj_ofReal]
  have hst : star ((γ : 𝕜) * t) = (γ : 𝕜) * star t := by
    simp [RCLike.star_def, RCLike.conj_ofReal]
  rw [hsc, hst]
  exact rightBackwardError_scale (fun k ↦ (P k)ᴴ) (star_ne_zero.mpr hδ) hγ (star t) y

/-- **Right backward-error invariance under reversal**: for `t ≠ 0` and any `x`,
`rightBackwardError (rev P) t x = rightBackwardError P t⁻¹ x`. -/
theorem rightBackwardError_rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    {t : 𝕜} (ht : t ≠ 0) (x : EuclideanSpace 𝕜 (Fin n)) :
    rightBackwardError (rev P) t x = rightBackwardError P t⁻¹ x := by
  rw [rightBackwardError_def, rightBackwardError_def, weightedRightBackwardError_def,
    weightedRightBackwardError_def]
  congr 1
  ext ε
  simp only [Set.mem_ofPred_eq, normWeights_def]
  constructor
  · rintro ⟨hε, ΔR, hsol, hnorm⟩
    refine ⟨hε, rev ΔR, ?_, fun k ↦ by simpa [rev_apply] using hnorm k.rev⟩
    have hadd : rev P + ΔR = rev (P + rev ΔR) := by funext k; simp [rev_apply]
    rw [hadd, eval_rev _ ht, toEuclideanLin_smul, smul_eq_zero] at hsol
    exact hsol.resolve_left (pow_ne_zero d ht)
  · rintro ⟨hε, ΔP, hsol, hnorm⟩
    refine ⟨hε, rev ΔP, ?_, fun k ↦ by simpa [rev_apply] using hnorm k.rev⟩
    have hadd : rev P + rev ΔP = rev (P + ΔP) := by funext k; simp [rev_apply]
    rw [hadd, eval_rev _ ht, toEuclideanLin_smul, hsol, smul_zero]

/-- **Left backward-error invariance under reversal**: for `t ≠ 0` and any `y`,
`leftBackwardError (rev P) t y = leftBackwardError P t⁻¹ y`. -/
theorem leftBackwardError_rev (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    {t : 𝕜} (ht : t ≠ 0) (y : EuclideanSpace 𝕜 (Fin n)) :
    leftBackwardError (rev P) t y = leftBackwardError P t⁻¹ y := by
  have h1 : leftBackwardError (rev P) t y =
      rightBackwardError (fun k ↦ (rev P k)ᴴ) (star t) y := by
    rw [leftBackwardError_def, weightedLeftBackwardError_eq_right_conjTranspose,
      rightBackwardError_def]
    congr 1; funext k; simp [normWeights_def, Matrix.l2OpNorm_conjTranspose]
  have h2 : leftBackwardError P t⁻¹ y =
      rightBackwardError (fun k ↦ (P k)ᴴ) (star t⁻¹) y := by
    rw [leftBackwardError_def, weightedLeftBackwardError_eq_right_conjTranspose,
      rightBackwardError_def]
    congr 1; funext k; simp [normWeights_def, Matrix.l2OpNorm_conjTranspose]
  rw [h1, h2, star_inv₀]
  exact rightBackwardError_rev (fun k ↦ (P k)ᴴ) (star_ne_zero.mpr ht) y

end ScalingReversalInvariance

/-! ### Backward-error growth factors and transfer bounds -/

section BackwardErrorTransfer
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Right residual amplification factor
$g_{\rm R}(z) = W_L(|z|)\, \|H_{\rm R}\|_2 / S_P(|z|)$. -/
noncomputable def rightResidualFactor {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_R : Matrix (Fin n) m 𝕜) (z : 𝕜) : ℝ :=
  pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_R / polyWeightSum P ‖z‖

/-- Definitional expansion of `MatrixPolynomial.rightResidualFactor`. -/
theorem rightResidualFactor_def {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_R : Matrix (Fin n) m 𝕜) (z : 𝕜) :
    rightResidualFactor X Y P H_R z =
      pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_R / polyWeightSum P ‖z‖ := rfl

/-- Left residual amplification factor
$g_{\rm L}(z) = W_L(|z|)\, \|H_{\rm L}\|_2 / S_P(|z|)$. -/
noncomputable def leftResidualFactor {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_L : Matrix m (Fin n) 𝕜) (z : 𝕜) : ℝ :=
  pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_L / polyWeightSum P ‖z‖

/-- Definitional expansion of `MatrixPolynomial.leftResidualFactor`. -/
theorem leftResidualFactor_def {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_L : Matrix m (Fin n) 𝕜) (z : 𝕜) :
    leftResidualFactor X Y P H_L z =
      pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_L / polyWeightSum P ‖z‖ := rfl

/-- Recovery norm ratio $\rho(v, x) = \|v\|_2 / \|x\|_2$ comparing a pencil vector with its
recovered polynomial vector. -/
noncomputable def recoveryRatio {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) : ℝ :=
  ‖v‖ / ‖x‖

/-- Definitional expansion of `MatrixPolynomial.recoveryRatio`. -/
theorem recoveryRatio_def {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    recoveryRatio v x = ‖v‖ / ‖x‖ := rfl

@[simp] theorem recoveryRatio_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (v : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    0 ≤ recoveryRatio v x :=
  div_nonneg (norm_nonneg v) (norm_nonneg x)

/-- **Right backward-error transfer under a one-sided factorization**: if
$H_{\rm R} L(z) = P(z) E_{\rm R}$, $E_{\rm R} v \neq 0$, $S_P(|z|) > 0$, and $W_L(|z|) > 0$,
then $\eta_P^{\rm R}(E_{\rm R} v, z) \le g_{\rm R}(z)\, \rho(v, E_{\rm R} v)\,
\eta_L^{\rm R}(v, z)$. -/
theorem rightBackwardError_le_transfer {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_R E_R : Matrix (Fin n) m 𝕜) (z : 𝕜) (v : EuclideanSpace 𝕜 m)
    (hfac : H_R * pencilEval X Y z = eval P z * E_R)
    (hx : E_R.toEuclideanLin v ≠ 0)
    (hSP : 0 < polyWeightSum P ‖z‖) (hWL : 0 < pencilWeightSum X Y ‖z‖) :
    rightBackwardError P z (E_R.toEuclideanLin v) ≤
      rightResidualFactor X Y P H_R z * recoveryRatio v (E_R.toEuclideanLin v) *
        pencilRightBackwardError X Y z v := by
  have hv : v ≠ 0 := fun h ↦ hx (by rw [h, map_zero])
  have hx_pos : 0 < ‖E_R.toEuclideanLin v‖ := norm_pos_iff.mpr hx
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [rightBackwardError_eq P z hx hSP, pencilRightBackwardError_eq X Y z hv hWL,
    rightResidualFactor_def, recoveryRatio_def]
  have hres := (prop_one_sided_right_recovery H_R (pencilEval X Y z) (eval P z) E_R hfac v).2
  have hden_pos : 0 < polyWeightSum P ‖z‖ * ‖E_R.toEuclideanLin v‖ := mul_pos hSP hx_pos
  calc
    ‖(eval P z).toEuclideanLin (E_R.toEuclideanLin v)‖ /
        (polyWeightSum P ‖z‖ * ‖E_R.toEuclideanLin v‖)
        ≤ (Matrix.l2OpNorm H_R * ‖(pencilEval X Y z).toEuclideanLin v‖) /
            (polyWeightSum P ‖z‖ * ‖E_R.toEuclideanLin v‖) :=
          div_le_div_of_nonneg_right hres hden_pos.le
    _ = (pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_R / polyWeightSum P ‖z‖) *
          (‖v‖ / ‖E_R.toEuclideanLin v‖) *
          (‖(pencilEval X Y z).toEuclideanLin v‖ / (pencilWeightSum X Y ‖z‖ * ‖v‖)) := by
          have hWL_ne : pencilWeightSum X Y ‖z‖ ≠ 0 := hWL.ne'
          have hSP_ne : polyWeightSum P ‖z‖ ≠ 0 := hSP.ne'
          have hx_ne : ‖E_R.toEuclideanLin v‖ ≠ 0 := hx_pos.ne'
          have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
          field_simp

/-- **Left backward-error transfer under a one-sided factorization**: if
$L(z) H_{\rm L} = E_{\rm L} P(z)$, $E_{\rm L}^* w \neq 0$, $S_P(|z|) > 0$, and $W_L(|z|) > 0$,
then $\eta_P^{\rm L}(E_{\rm L}^* w, z) \le g_{\rm L}(z)\, \rho(w, E_{\rm L}^* w)\,
\eta_L^{\rm L}(w, z)$. -/
theorem leftBackwardError_le_transfer {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (H_L E_L : Matrix m (Fin n) 𝕜) (z : 𝕜) (w : EuclideanSpace 𝕜 m)
    (hfac : pencilEval X Y z * H_L = E_L * eval P z)
    (hy : E_Lᴴ.toEuclideanLin w ≠ 0)
    (hSP : 0 < polyWeightSum P ‖z‖) (hWL : 0 < pencilWeightSum X Y ‖z‖) :
    leftBackwardError P z (E_Lᴴ.toEuclideanLin w) ≤
      leftResidualFactor X Y P H_L z * recoveryRatio w (E_Lᴴ.toEuclideanLin w) *
        pencilLeftBackwardError X Y z w := by
  have hw : w ≠ 0 := fun h ↦ hy (by rw [h, map_zero])
  have hy_pos : 0 < ‖E_Lᴴ.toEuclideanLin w‖ := norm_pos_iff.mpr hy
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [leftBackwardError_eq P z hy hSP, pencilLeftBackwardError_eq X Y z hw hWL,
    leftResidualFactor_def, recoveryRatio_def]
  have hres := (prop_one_sided_left_recovery H_L (pencilEval X Y z) (eval P z) E_L hfac w).2
  have hden_pos : 0 < polyWeightSum P ‖z‖ * ‖E_Lᴴ.toEuclideanLin w‖ := mul_pos hSP hy_pos
  calc
    ‖(eval P z)ᴴ.toEuclideanLin (E_Lᴴ.toEuclideanLin w)‖ /
        (polyWeightSum P ‖z‖ * ‖E_Lᴴ.toEuclideanLin w‖)
        ≤ (Matrix.l2OpNorm H_L * ‖(pencilEval X Y z)ᴴ.toEuclideanLin w‖) /
            (polyWeightSum P ‖z‖ * ‖E_Lᴴ.toEuclideanLin w‖) :=
          div_le_div_of_nonneg_right hres hden_pos.le
    _ = (pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm H_L / polyWeightSum P ‖z‖) *
          (‖w‖ / ‖E_Lᴴ.toEuclideanLin w‖) *
          (‖(pencilEval X Y z)ᴴ.toEuclideanLin w‖ / (pencilWeightSum X Y ‖z‖ * ‖w‖)) := by
          have hWL_ne : pencilWeightSum X Y ‖z‖ ≠ 0 := hWL.ne'
          have hSP_ne : polyWeightSum P ‖z‖ ≠ 0 := hSP.ne'
          have hy_ne : ‖E_Lᴴ.toEuclideanLin w‖ ≠ 0 := hy_pos.ne'
          have hw_ne : ‖w‖ ≠ 0 := hw_pos.ne'
          field_simp

/-- **Scalar-multiplier right backward-error transfer**: if
$G L(z) = h_{\rm R} (P(z) E_{\rm R})$ with $h_{\rm R} \neq 0$, then
$\eta_P^{\rm R}(E_{\rm R} v, z) \le \frac{W_L(|z|)\|G\|_2}{|h_{\rm R}| S_P(|z|)}
\rho(v, E_{\rm R} v)\, \eta_L^{\rm R}(v, z)$. -/
theorem rightBackwardError_le_transfer_smul {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (G E_R : Matrix (Fin n) m 𝕜) {hR : 𝕜} (hhR : hR ≠ 0)
    (z : 𝕜) (v : EuclideanSpace 𝕜 m)
    (hfac : G * pencilEval X Y z = hR • (eval P z * E_R))
    (hx : E_R.toEuclideanLin v ≠ 0)
    (hSP : 0 < polyWeightSum P ‖z‖) (hWL : 0 < pencilWeightSum X Y ‖z‖) :
    rightBackwardError P z (E_R.toEuclideanLin v) ≤
      (pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm G / (‖hR‖ * polyWeightSum P ‖z‖)) *
        recoveryRatio v (E_R.toEuclideanLin v) * pencilRightBackwardError X Y z v := by
  have hfac' : (hR⁻¹ • G) * pencilEval X Y z = eval P z * E_R := by
    rw [Matrix.smul_mul, hfac, smul_smul, inv_mul_cancel₀ hhR, one_smul]
  have htr := rightBackwardError_le_transfer X Y P (hR⁻¹ • G) E_R z v hfac' hx hSP hWL
  have hrf : rightResidualFactor X Y P (hR⁻¹ • G) z =
      pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm G / (‖hR‖ * polyWeightSum P ‖z‖) := by
    rw [rightResidualFactor_def, Matrix.l2OpNorm_smul, norm_inv]
    have hhR_ne : ‖hR‖ ≠ 0 := (norm_pos_iff.mpr hhR).ne'
    have hSP_ne : polyWeightSum P ‖z‖ ≠ 0 := hSP.ne'
    field_simp
  rwa [hrf] at htr

/-- **Scalar-multiplier left backward-error transfer**: if
$L(z) F = h_{\rm L} (E_{\rm L} P(z))$ with $h_{\rm L} \neq 0$, then
$\eta_P^{\rm L}(E_{\rm L}^* w, z) \le \frac{W_L(|z|)\|F\|_2}{|h_{\rm L}| S_P(|z|)}
\rho(w, E_{\rm L}^* w)\, \eta_L^{\rm L}(w, z)$. -/
theorem leftBackwardError_le_transfer_smul {d n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (X Y : Matrix m m 𝕜) (P : Fin (d + 1) → Matrix (Fin n) (Fin n) 𝕜)
    (F E_L : Matrix m (Fin n) 𝕜) {hL : 𝕜} (hhL : hL ≠ 0)
    (z : 𝕜) (w : EuclideanSpace 𝕜 m)
    (hfac : pencilEval X Y z * F = hL • (E_L * eval P z))
    (hy : E_Lᴴ.toEuclideanLin w ≠ 0)
    (hSP : 0 < polyWeightSum P ‖z‖) (hWL : 0 < pencilWeightSum X Y ‖z‖) :
    leftBackwardError P z (E_Lᴴ.toEuclideanLin w) ≤
      (pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm F / (‖hL‖ * polyWeightSum P ‖z‖)) *
        recoveryRatio w (E_Lᴴ.toEuclideanLin w) * pencilLeftBackwardError X Y z w := by
  have hfac' : pencilEval X Y z * (hL⁻¹ • F) = E_L * eval P z := by
    rw [Matrix.mul_smul, hfac, smul_smul, inv_mul_cancel₀ hhL, one_smul]
  have htr := leftBackwardError_le_transfer X Y P (hL⁻¹ • F) E_L z w hfac' hy hSP hWL
  have hlf : leftResidualFactor X Y P (hL⁻¹ • F) z =
      pencilWeightSum X Y ‖z‖ * Matrix.l2OpNorm F / (‖hL‖ * polyWeightSum P ‖z‖) := by
    rw [leftResidualFactor_def, Matrix.l2OpNorm_smul, norm_inv]
    have hhL_ne : ‖hL‖ ≠ 0 := (norm_pos_iff.mpr hhL).ne'
    have hSP_ne : polyWeightSum P ‖z‖ ≠ 0 := hSP.ne'
    field_simp
  rwa [hlf] at htr

end BackwardErrorTransfer

/-! ### Non-vacuity witness: concrete grade-2 complex matrix polynomial -/

section ConcreteWitness

/-- Non-vacuity witness: for the concrete grade-2 $2 \times 2$ complex matrix polynomial
$P(\lambda) = \lambda^2 I_2 - \mathrm{diag}(1, 4)$, the first Frobenius companion pencil is a
strong linearization, the exact eigenpair $(1, e_0)$ has zero backward error, and the
non-eigenpair $(0, e_0)$ has strictly positive backward error. -/
theorem exists_gradeTwo_complex_strongLinearization_and_backwardError :
    ∃ (P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)),
      IsStrongLinearization (by omega : 1 ≤ 2) P
        (frobeniusCompanionX P) (frobeniusCompanionY P) ∧
      x ≠ 0 ∧
      rightBackwardError P 1 x = 0 ∧
      0 < rightBackwardError P 0 x := by
  let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun k ↦
      if k.1 = 2 then (1 : Matrix (Fin 2) (Fin 2) ℂ)
      else if k.1 = 0 then Matrix.diagonal ![-1, -4]
      else 0
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx : x ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [x] at h0
  have hSP_pos (z : ℂ) : 0 < polyWeightSum P ‖z‖ := by
    rw [polyWeightSum_def]
    have hle : Matrix.l2OpNorm (P 0) * ‖z‖ ^ (0 : Fin 3).1 ≤
        ∑ k : Fin 3, Matrix.l2OpNorm (P k) * ‖z‖ ^ k.1 :=
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (Matrix.l2OpNorm_nonneg _)
        (pow_nonneg (norm_nonneg z) _)) (Finset.mem_univ (0 : Fin 3))
    have hP0_pos : 0 < Matrix.l2OpNorm (P 0) := by
      have hne : (P 0).toEuclideanLin x ≠ 0 := by
        intro h
        have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
        simp [P, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      have h1 : 0 < ‖(P 0).toEuclideanLin x‖ := norm_pos_iff.mpr hne
      have h2 := norm_toEuclideanLin_le (P 0) x
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      by_contra hle0
      have heq0 : Matrix.l2OpNorm (P 0) = 0 :=
        le_antisymm (not_lt.mp hle0) (Matrix.l2OpNorm_nonneg _)
      rw [heq0, zero_mul] at h2
      linarith
    have h0 : Matrix.l2OpNorm (P 0) * ‖z‖ ^ (0 : Fin 3).1 = Matrix.l2OpNorm (P 0) := by simp
    linarith
  have hP1x : (eval P 1).toEuclideanLin x = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;>
      simp [eval_def, P, x, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hP0x : (eval P 0).toEuclideanLin x ≠ 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h
    simp [eval_def, P, x, Fin.sum_univ_three, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
  refine ⟨P, x, isStrongLinearization_frobeniusCompanion (by omega) P, hx, ?_, ?_⟩
  · rw [rightBackwardError_eq P 1 hx (hSP_pos 1), hP1x, norm_zero, zero_div]
  · rw [rightBackwardError_eq P 0 hx (hSP_pos 0)]
    exact div_pos (norm_pos_iff.mpr hP0x) (mul_pos (hSP_pos 0) (norm_pos_iff.mpr hx))

end ConcreteWitness

end MatrixPolynomial
