module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.Matrix.Normed

/-!
# Hermitian Inverse Matrix Calculus, Loewner Second-Derivative Criteria, and Line Concavity

This module develops real-parameter curve derivatives of the matrix inverse along
positive-definite paths, Loewner conjugation and unitary-diagonalization criteria for the second
derivative of the inverse quadratic form `s ↦ Re ⟨v, (M s)⁻¹ v⟩`, multivariate concavity from
one-dimensional line restrictions on convex subsets, and concrete `Fin 2` witnesses.

## Main declarations

- **Curve derivatives of matrix inverse**:
  - `Matrix.PosDef.hasDerivAt_inv_curve`: derivative `(M s)⁻¹' = -(M t)⁻¹ * M' * (M t)⁻¹`.
  - `Matrix.PosDef.hasDerivAt_inv_mul_curve_mul_inv`: derivative of `s ↦ (M s)⁻¹ * K s * (M s)⁻¹`.
  - `Matrix.PosDef.hasDerivAt_re_dotProduct_inv_curve`: first derivative of the complex quadratic
    form `s ↦ Complex.re (star v ⬝ᵥ (M s)⁻¹ *ᵥ v)`.
  - `Matrix.PosDef.hasDerivAt_firstDeriv_re_dotProduct_inv_curve`: second derivative of the
    inverse quadratic form via differentiating `s ↦ -Complex.re (star v ⬝ᵥ ((M s)⁻¹ * M' s *
    (M s)⁻¹) *ᵥ v)`.
  - `Matrix.IsHermitian.re_star_dotProduct_mul_vecMulVec_mul_mulVec`,
    `Matrix.PosDef.hasDerivAt_inv_add_rankOne_smul`: rank-one outer-product quadratic-form
    specialization `s ↦ A + (f s : ℂ) • vecMulVec u (star u)`.
- **Loewner conjugation and unitary diagonalization criterion**:
  - `Matrix.IsHermitian.conj_le_conj_of_le`, `Matrix.conjTranspose_mul_mul_le_of_le`,
    `Matrix.IsHermitian.re_star_dotProduct_mul_sub_mul_nonpos_of_le`: Loewner order congruence and
    nonpositivity of quadratic forms.
  - `Matrix.two_smul_mul_inv_mul_le_of_unitaryDiag`,
    `Matrix.PosDef.loewner_secondDeriv_quadForm_nonpos_of_unitaryDiag`: sufficient unitary
    diagonalization criterion `∀ i, 2 * q' i ^ 2 / s i ≤ q'' i` implying
    `2 • (Q' * R⁻¹ * Q') ≤ Q''` and nonpositivity of the inverse second-derivative quadratic form.
- **Line-restriction concavity**:
  - `Matrix.concaveOn_of_line_antitoneOn_deriv`, `Matrix.concaveOn_of_line_deriv2_nonpos`,
    `Matrix.concaveOn_of_line_hasDerivWithinAt2_nonpos`,
    `Matrix.concaveOn_of_line_hasDerivAt2_nonpos`: concavity on a convex set `U` from
    one-dimensional restrictions `t ↦ f ((1 - t) • x + t • y)` on `(0, 1)`.
- **Non-vacuity and sharpness witnesses on `Fin 2`**:
  - `Matrix.hermitianInvCalc_unitaryDiag_witness_fin_two`: noncommuting `2 × 2` complex witness.
  - `Matrix.hermitianInvCalc_sharpness_witness_fin_two`: sharpness counterexample when
    `2 * q' ^ 2 / s ≤ q''` fails.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### Curve Derivatives of Matrix Inverse -/

section CurveDerivatives

private noncomputable def quadFormReCLM {n : Type*} [Fintype n]
    (v : n → ℂ) : Matrix n n ℂ →L[ℝ] ℝ where
  toFun A := Complex.re (star v ⬝ᵥ A *ᵥ v)
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' r A := by simp [Matrix.smul_mulVec, Complex.real_smul, dotProduct_smul]
  cont := by fun_prop

/-- **Derivative of matrix inversion along a curve.** If `M : ℝ → Matrix n n 𝕜` has derivative
`M'` at `t` and `(M t).PosDef`, then `s ↦ (M s)⁻¹` has derivative `-(M t)⁻¹ * M' * (M t)⁻¹` at
`t`. -/
theorem PosDef.hasDerivAt_inv_curve
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n 𝕜} {M' : Matrix n n 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) (hMt : (M t).PosDef) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨u, hu⟩ := hMt.isUnit
  have hu_inv : ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = (M t)⁻¹ := by
    rw [← hu, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit]
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hM hu
  have h' :
      @HasDerivAt ℝ _ (Matrix n n 𝕜) Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n 𝕜) _
        (fun s ↦ (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
    simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse, hu_inv,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply, Matrix.neg_mul,
      Matrix.mul_assoc] using h
  exact h'

/-- **Derivative of a conjugated matrix curve.** If `M` and `K` have derivatives `M'` and `K'` at
`t` and `(M t).PosDef`, then `s ↦ (M s)⁻¹ * K s * (M s)⁻¹` has derivative
`(M t)⁻¹ * (K' - M' * (M t)⁻¹ * K t - K t * (M t)⁻¹ * M') * (M t)⁻¹` at `t`. -/
theorem PosDef.hasDerivAt_inv_mul_curve_mul_inv
    {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M K : ℝ → Matrix n n 𝕜} {M' K' : Matrix n n 𝕜} {t : ℝ}
    (hM : HasDerivAt M M' t) (hK : HasDerivAt K K' t) (hMt : (M t).PosDef) :
    HasDerivAt (fun s ↦ (M s)⁻¹ * K s * (M s)⁻¹)
      ((M t)⁻¹ * (K' - M' * (M t)⁻¹ * K t - K t * (M t)⁻¹ * M') * (M t)⁻¹) t := by
  open scoped Matrix.Norms.Operator in
  have hinv := hMt.hasDerivAt_inv_curve hM
  have hprod := (hinv.mul hK).mul hinv
  have halg :
      (((-(M t)⁻¹ * M' * (M t)⁻¹) * K t + (M t)⁻¹ * K') * (M t)⁻¹ +
        ((M t)⁻¹ * K t) * (-(M t)⁻¹ * M' * (M t)⁻¹)) =
      (M t)⁻¹ * (K' - M' * (M t)⁻¹ * K t - K t * (M t)⁻¹ * M') * (M t)⁻¹ := by
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    abel
  exact halg ▸ hprod

/-- **First derivative of the inverse quadratic form along a curve.** For `v : n → ℂ`,
differentiating `s ↦ Complex.re (star v ⬝ᵥ (M s)⁻¹ *ᵥ v)` at `t` where `(M t).PosDef` yields
`-Complex.re (star v ⬝ᵥ ((M t)⁻¹ * M' * (M t)⁻¹) *ᵥ v)`. -/
theorem PosDef.hasDerivAt_re_dotProduct_inv_curve
    {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hMt : (M t).PosDef) (v : n → ℂ) :
    HasDerivAt (fun s ↦ Complex.re (star v ⬝ᵥ (M s)⁻¹ *ᵥ v))
      (-Complex.re (star v ⬝ᵥ ((M t)⁻¹ * M' * (M t)⁻¹) *ᵥ v)) t := by
  open scoped Matrix.Norms.Operator in
  have h := (quadFormReCLM v).hasFDerivAt.comp_hasDerivAt t (hMt.hasDerivAt_inv_curve hM)
  have h' :
      HasDerivAt (fun s ↦ Complex.re (star v ⬝ᵥ (M s)⁻¹ *ᵥ v))
        (-Complex.re (star v ⬝ᵥ ((M t)⁻¹ * M' * (M t)⁻¹) *ᵥ v)) t := by
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    change Complex.re (star v ⬝ᵥ (-(M t)⁻¹ * M' * (M t)⁻¹) *ᵥ v) = _
    simp only [Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
  exact h'

/-- **Second derivative of the inverse quadratic form along a curve.** Differentiating
`s ↦ -Complex.re (star v ⬝ᵥ ((M s)⁻¹ * M' s * (M s)⁻¹) *ᵥ v)` at `t` where `(M t).PosDef`,
`HasDerivAt M (M' t) t`, and `HasDerivAt M' M'' t` gives
`Complex.re (star v ⬝ᵥ ((M t)⁻¹ * (2 • (M' t * (M t)⁻¹ * M' t) - M'') * (M t)⁻¹) *ᵥ v)`. -/
theorem PosDef.hasDerivAt_firstDeriv_re_dotProduct_inv_curve
    {n : Type*} [Fintype n] [DecidableEq n]
    {M M' : ℝ → Matrix n n ℂ} {M'' : Matrix n n ℂ} {t : ℝ}
    (hMt : (M t).PosDef) (hM : HasDerivAt M (M' t) t) (hM' : HasDerivAt M' M'' t)
    (v : n → ℂ) :
    HasDerivAt (fun s ↦ -Complex.re (star v ⬝ᵥ ((M s)⁻¹ * M' s * (M s)⁻¹) *ᵥ v))
      (Complex.re
        (star v ⬝ᵥ ((M t)⁻¹ * (2 • (M' t * (M t)⁻¹ * M' t) - M'') * (M t)⁻¹) *ᵥ v)) t := by
  open scoped Matrix.Norms.Operator in
  have hprod := hMt.hasDerivAt_inv_mul_curve_mul_inv hM hM'
  have hre := ((-quadFormReCLM v).hasFDerivAt.comp_hasDerivAt t hprod)
  have halg :
      -((M t)⁻¹ * (M'' - M' t * (M t)⁻¹ * M' t - M' t * (M t)⁻¹ * M' t) * (M t)⁻¹) =
        (M t)⁻¹ * (2 • (M' t * (M t)⁻¹ * M' t) - M'') * (M t)⁻¹ := by
    rw [two_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hre' :
      HasDerivAt (fun s ↦ -Complex.re (star v ⬝ᵥ ((M s)⁻¹ * M' s * (M s)⁻¹) *ᵥ v))
        (Complex.re
          (star v ⬝ᵥ ((M t)⁻¹ * (2 • (M' t * (M t)⁻¹ * M' t) - M'') * (M t)⁻¹) *ᵥ v)) t := by
    refine (hre.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    change -Complex.re (star v ⬝ᵥ
      ((M t)⁻¹ * (M'' - M' t * (M t)⁻¹ * M' t - M' t * (M t)⁻¹ * M' t) * (M t)⁻¹) *ᵥ v) = _
    rw [← Complex.neg_re, ← dotProduct_neg, ← Matrix.neg_mulVec, halg]
  exact hre'

/-- **Rank-one Hermitian sandwich quadratic form.** For Hermitian `R : Matrix n n ℂ` and
`u v : n → ℂ`, `Complex.re (star v ⬝ᵥ (R * vecMulVec u (star u) * R) *ᵥ v)` equals
`Complex.normSq (star v ⬝ᵥ R *ᵥ u)`. -/
theorem IsHermitian.re_star_dotProduct_mul_vecMulVec_mul_mulVec
    {n : Type*} [Fintype n] {R : Matrix n n ℂ} (hR : R.IsHermitian) (u v : n → ℂ) :
    Complex.re (star v ⬝ᵥ (R * vecMulVec u (star u) * R) *ᵥ v) =
      Complex.normSq (star v ⬝ᵥ R *ᵥ u) := by
  have hsymm : star u ⬝ᵥ R *ᵥ v = star (star v ⬝ᵥ R *ᵥ u) := by
    symm
    rw [star_dotProduct, star_mulVec, star_star, dotProduct_mulVec, hR.eq]
  have hmul :
      star v ⬝ᵥ (R * vecMulVec u (star u) * R) *ᵥ v =
        star (star v ⬝ᵥ R *ᵥ u) * (star v ⬝ᵥ R *ᵥ u) := by
    rw [Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, dotProduct_smul, smul_eq_mul, hsymm]
  rw [hmul, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  simp [← Complex.ofReal_pow]

/-- **Inverse quadratic form derivative along a rank-one perturbation.** Along
`s ↦ A + (f s : ℂ) • vecMulVec u (star u)` where `HasDerivAt f f' t` and
`(A + (f t : ℂ) • vecMulVec u (star u)).PosDef`, the derivative of
`s ↦ Complex.re (star v ⬝ᵥ (A + (f s : ℂ) • vecMulVec u (star u))⁻¹ *ᵥ v)` at `t` is
`-f' * Complex.normSq (star v ⬝ᵥ (A + (f t : ℂ) • vecMulVec u (star u))⁻¹ *ᵥ u)`. -/
theorem PosDef.hasDerivAt_inv_add_rankOne_smul
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {f : ℝ → ℝ} {f' t : ℝ} {u : n → ℂ}
    (hMt : (A + (f t : ℂ) • vecMulVec u (star u)).PosDef)
    (hf : HasDerivAt f f' t) (v : n → ℂ) :
    HasDerivAt
      (fun s ↦ Complex.re (star v ⬝ᵥ (A + (f s : ℂ) • vecMulVec u (star u))⁻¹ *ᵥ v))
      (-f' * Complex.normSq (star v ⬝ᵥ (A + (f t : ℂ) • vecMulVec u (star u))⁻¹ *ᵥ u)) t := by
  open scoped Matrix.Norms.Operator in
  let U : Matrix n n ℂ := vecMulVec u (star u)
  let M : ℝ → Matrix n n ℂ := fun s ↦ A + (f s : ℂ) • U
  have hM : HasDerivAt M ((f' : ℂ) • U) t := by
    have hsmul : M = fun s ↦ A + f s • U := by
      ext s i j
      simp [M, Complex.real_smul]
    rw [hsmul, show (f' : ℂ) • U = f' • U by ext i j; simp [Complex.real_smul]]
    exact (hf.smul_const U).const_add A
  have hre := hMt.hasDerivAt_re_dotProduct_inv_curve hM v
  have hpull :
      -Complex.re (star v ⬝ᵥ ((M t)⁻¹ * ((f' : ℂ) • U) * (M t)⁻¹) *ᵥ v) =
        -f' * Complex.normSq (star v ⬝ᵥ (M t)⁻¹ *ᵥ u) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, hMt.inv.isHermitian.re_star_dotProduct_mul_vecMulVec_mul_mulVec u v,
      neg_mul]
  exact hpull ▸ hre

end CurveDerivatives

/-! ### Loewner Order Conjugation and Unitary Diagonalization Criterion -/

section LoewnerConjugation

/-- **Loewner congruence by a rectangular matrix.** If `A ≤ B`, then `Cᴴ * A * C ≤ Cᴴ * B * C`. -/
theorem conjTranspose_mul_mul_le_of_le
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Finite n]
    {A B : Matrix m m 𝕜} (hab : A ≤ B) (C : Matrix m n 𝕜) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at hab ⊢
  rw [show Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact hab.conjTranspose_mul_mul_same C

/-- **Loewner conjugation by a Hermitian matrix.** If `Q` is Hermitian and `A ≤ B`, then
`Q * A * Q ≤ Q * B * Q`. -/
theorem IsHermitian.conj_le_conj_of_le
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {Q A B : Matrix n n 𝕜} (hQ : Q.IsHermitian) (hab : A ≤ B) :
    Q * A * Q ≤ Q * B * Q := by
  simpa only [hQ.eq] using conjTranspose_mul_mul_le_of_le hab Q

/-- **Nonpositivity of conjugated difference quadratic forms.** If `R` is Hermitian and `A ≤ B`,
then `RCLike.re (star v ⬝ᵥ (R * (A - B) * R) *ᵥ v) ≤ 0` for all `v : n → 𝕜`. -/
theorem IsHermitian.re_star_dotProduct_mul_sub_mul_nonpos_of_le
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {R A B : Matrix n n 𝕜} (hR : R.IsHermitian) (hab : A ≤ B) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ (R * (A - B) * R) *ᵥ v) ≤ 0 := by
  have hpsd : (R * B * R - R * A * R).PosSemidef := Matrix.le_iff.mp (hR.conj_le_conj_of_le hab)
  have hsub : R * B * R - R * A * R = -(R * (A - B) * R) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub]
  have hnonneg := hsub ▸ hpsd.re_dotProduct_nonneg v
  rw [Matrix.neg_mulVec, dotProduct_neg, map_neg, neg_nonneg] at hnonneg
  exact hnonneg

private lemma isHermitian_unitary_mul_diagonal_ofReal_mul_star
    {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix n n ℂ) (d : n → ℝ) :
    (U * diagonal (fun i ↦ (d i : ℂ)) * star U).IsHermitian := by
  have hdiag : (diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
    ext i j
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [Matrix.star_eq_conjTranspose]
  exact isHermitian_mul_mul_conjTranspose U hdiag

private lemma posDef_unitary_mul_diagonal_ofReal_mul_star
    {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {s : n → ℝ} (hs_pos : ∀ i, 0 < s i) :
    (U * diagonal (fun i ↦ (s i : ℂ)) * star U).PosDef := by
  have hdiag : (diagonal (fun i ↦ (s i : ℂ))).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ Complex.zero_lt_real.mpr (hs_pos i)
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU.2, hU.1⟩, rfl⟩
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit).mpr hdiag

private lemma inv_unitary_mul_diagonal_ofReal_mul_star
    {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {s : n → ℝ} (hs_pos : ∀ i, 0 < s i) :
    (U * diagonal (fun i ↦ (s i : ℂ)) * star U)⁻¹ =
      U * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U := by
  apply Matrix.inv_eq_right_inv
  calc
    (U * diagonal (fun i ↦ (s i : ℂ)) * star U) *
        (U * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U)
      = U * diagonal (fun i ↦ (s i : ℂ)) * (star U * U) *
          diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ (s i : ℂ)) * diagonal (fun i ↦ ((s i)⁻¹ : ℂ))) * star U := by
          rw [hU.1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = U * 1 * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag1 :
              diagonal (fun i ↦ (s i : ℂ) * ((s i)⁻¹ : ℂ)) = (1 : Matrix n n ℂ) := by
            rw [← Matrix.diagonal_one]
            refine congrArg diagonal (funext fun i ↦ ?_)
            exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs_pos i).ne')
          rw [hdiag1]
    _ = 1 := by rw [Matrix.mul_one, hU.2]

/-- **Loewner second-derivative inequality via unitary diagonalization.** If `S ≤ R`, `U` is
unitary, `S = U * diag(s) * Uᴴ` with `s > 0`, `Q' = U * diag(q') * Uᴴ`,
`Q'' = U * diag(q'') * Uᴴ`, and `∀ i, 2 * q' i ^ 2 / s i ≤ q'' i`, then
`2 • (Q' * R⁻¹ * Q') ≤ Q''`. -/
theorem two_smul_mul_inv_mul_le_of_unitaryDiag
    {n : Type*} [Fintype n] [DecidableEq n]
    {R S Q' Q'' U : Matrix n n ℂ} {s q' q'' : n → ℝ}
    (hSR : S ≤ R) (hU : U ∈ Matrix.unitaryGroup n ℂ) (hs_pos : ∀ i, 0 < s i)
    (hS : S = U * diagonal (fun i ↦ (s i : ℂ)) * star U)
    (hQ' : Q' = U * diagonal (fun i ↦ (q' i : ℂ)) * star U)
    (hQ'' : Q'' = U * diagonal (fun i ↦ (q'' i : ℂ)) * star U)
    (hle : ∀ i, 2 * q' i ^ 2 / s i ≤ q'' i) :
    2 • (Q' * R⁻¹ * Q') ≤ Q'' := by
  have hS_pos : S.PosDef := hS ▸ posDef_unitary_mul_diagonal_ofReal_mul_star hU hs_pos
  have hQ'_herm : Q'.IsHermitian :=
    hQ' ▸ isHermitian_unitary_mul_diagonal_ofReal_mul_star U q'
  have hR_inv_le : R⁻¹ ≤ S⁻¹ := hS_pos.inv_le_inv hSR
  have hconj_le : Q' * R⁻¹ * Q' ≤ Q' * S⁻¹ * Q' := hQ'_herm.conj_le_conj_of_le hR_inv_le
  have htwo_le : 2 • (Q' * R⁻¹ * Q') ≤ 2 • (Q' * S⁻¹ * Q') := by
    simpa only [two_smul] using add_le_add hconj_le hconj_le
  have hS_inv : S⁻¹ = U * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U := by
    rw [hS, inv_unitary_mul_diagonal_ofReal_mul_star hU hs_pos]
  have hQ'SinvQ' :
      2 • (Q' * S⁻¹ * Q') =
        U * diagonal (fun i ↦ ((2 * q' i ^ 2 / s i : ℝ) : ℂ)) * star U := by
    rw [hQ', hS_inv]
    have hmul :
        (U * diagonal (fun i ↦ (q' i : ℂ)) * star U) *
            (U * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U) *
            (U * diagonal (fun i ↦ (q' i : ℂ)) * star U) =
          U * diagonal (fun i ↦ ((q' i ^ 2 / s i : ℝ) : ℂ)) * star U := by
      calc
        (U * diagonal (fun i ↦ (q' i : ℂ)) * star U) *
            (U * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * star U) *
            (U * diagonal (fun i ↦ (q' i : ℂ)) * star U)
          = U * diagonal (fun i ↦ (q' i : ℂ)) * (star U * U) *
              diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) * (star U * U) *
              diagonal (fun i ↦ (q' i : ℂ)) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (q' i : ℂ)) * diagonal (fun i ↦ ((s i)⁻¹ : ℂ)) *
              diagonal (fun i ↦ (q' i : ℂ))) * star U := by
            rw [hU.1, Matrix.mul_one]
            simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = U * diagonal (fun i ↦ ((q' i ^ 2 / s i : ℝ) : ℂ)) * star U := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            refine congrArg (fun D ↦ U * D * star U) (congrArg diagonal (funext fun i ↦ ?_))
            rw [div_eq_mul_inv]
            push_cast
            ring
    rw [hmul, two_smul, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
    refine congrArg (fun D ↦ U * D * star U) (congrArg diagonal (funext fun i ↦ ?_))
    push_cast
    ring
  have hdiag_le : 2 • (Q' * S⁻¹ * Q') ≤ Q'' := by
    rw [Matrix.le_iff, hQ'', hQ'SinvQ']
    have hdiff :
        U * diagonal (fun i ↦ (q'' i : ℂ)) * star U -
          U * diagonal (fun i ↦ ((2 * q' i ^ 2 / s i : ℝ) : ℂ)) * star U =
        U * diagonal (fun i ↦ ((q'' i - 2 * q' i ^ 2 / s i : ℝ) : ℂ)) * star U := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
      refine congrArg (fun D ↦ U * D * star U) (congrArg diagonal (funext fun i ↦ ?_))
      push_cast
      ring
    rw [hdiff, Matrix.star_eq_conjTranspose]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ U
    exact Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.zero_le_real.mpr (sub_nonneg.mpr (hle i))
  exact htwo_le.trans hdiag_le

/-- **Second-derivative nonpositivity of inverse quadratic forms via unitary diagonalization.**
Under the hypotheses of `Matrix.two_smul_mul_inv_mul_le_of_unitaryDiag` together with `R.PosDef`,
every `v : n → ℂ` satisfies
`Complex.re (star v ⬝ᵥ (R⁻¹ * (2 • (Q' * R⁻¹ * Q') - Q'') * R⁻¹) *ᵥ v) ≤ 0`. -/
theorem PosDef.loewner_secondDeriv_quadForm_nonpos_of_unitaryDiag
    {n : Type*} [Fintype n] [DecidableEq n]
    {R S Q' Q'' U : Matrix n n ℂ} {s q' q'' : n → ℝ}
    (hR : R.PosDef) (hSR : S ≤ R) (hU : U ∈ Matrix.unitaryGroup n ℂ) (hs_pos : ∀ i, 0 < s i)
    (hS : S = U * diagonal (fun i ↦ (s i : ℂ)) * star U)
    (hQ' : Q' = U * diagonal (fun i ↦ (q' i : ℂ)) * star U)
    (hQ'' : Q'' = U * diagonal (fun i ↦ (q'' i : ℂ)) * star U)
    (hle : ∀ i, 2 * q' i ^ 2 / s i ≤ q'' i) (v : n → ℂ) :
    Complex.re (star v ⬝ᵥ (R⁻¹ * (2 • (Q' * R⁻¹ * Q') - Q'') * R⁻¹) *ᵥ v) ≤ 0 :=
  hR.inv.isHermitian.re_star_dotProduct_mul_sub_mul_nonpos_of_le
    (two_smul_mul_inv_mul_le_of_unitaryDiag hSR hU hs_pos hS hQ' hQ'' hle) v

end LoewnerConjugation

/-! ### Multivariate Concavity from Directional Line Restrictions -/

section LineConcavity

private lemma lineSegment_mem_convex
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {U : Set E} (hU : Convex ℝ U)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x + t • y ∈ U :=
  hU hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma continuous_lineSegment
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] (x y : E) :
    Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private lemma concaveOn_of_line_concave_Icc
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {U : Set E} (hU : Convex ℝ U) {f : E → ℝ}
    (hline : ∀ x ∈ U, ∀ y ∈ U,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ f ((1 - t) • x + t • y))) :
    ConcaveOn ℝ U f := by
  refine ⟨hU, fun x hx y hy a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hconc := (hline x hx y hy).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, zero_smul, one_smul,
    sub_self, add_zero] using hconc

/-- **Multivariate concavity from antitone directional first derivatives.** If `U` is convex, `f`
is continuous on `U`, and every line restriction `t ↦ f ((1 - t) • x + t • y)` is differentiable
on `(0, 1)` with antitone derivative, then `f` is concave on `U`. -/
theorem concaveOn_of_line_antitoneOn_deriv
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hf' : ∀ x ∈ U, ∀ y ∈ U,
      DifferentiableOn ℝ (fun t : ℝ ↦ f ((1 - t) • x + t • y)) (Set.Ioo 0 1))
    (h_anti : ∀ x ∈ U, ∀ y ∈ U,
      AntitoneOn (deriv (fun t : ℝ ↦ f ((1 - t) • x + t • y))) (Set.Ioo 0 1)) :
    ConcaveOn ℝ U f := by
  refine concaveOn_of_line_concave_Icc hU fun x hx y hy ↦ ?_
  have hcont : ContinuousOn (fun t : ℝ ↦ f ((1 - t) • x + t • y)) (Set.Icc 0 1) :=
    hf.comp (continuous_lineSegment x y).continuousOn fun _ ht ↦
      lineSegment_mem_convex hU hx hy ht
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := interior_Icc
  exact (hint ▸ h_anti x hx y hy).concaveOn_of_deriv
    (convex_Icc 0 1) hcont (hint ▸ hf' x hx y hy)

/-- **Multivariate concavity from directional second derivative.** If `U` is convex, `f` is
continuous on `U`, and every line restriction `t ↦ f ((1 - t) • x + t • y)` is twice
differentiable on `(0, 1)` with nonpositive second derivative, then `f` is concave on `U`. -/
theorem concaveOn_of_line_deriv2_nonpos
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hf' : ∀ x ∈ U, ∀ y ∈ U,
      DifferentiableOn ℝ (fun t : ℝ ↦ f ((1 - t) • x + t • y)) (Set.Ioo 0 1))
    (hf'' : ∀ x ∈ U, ∀ y ∈ U,
      DifferentiableOn ℝ (deriv (fun t : ℝ ↦ f ((1 - t) • x + t • y))) (Set.Ioo 0 1))
    (hf''_nonpos : ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv^[2] (fun s : ℝ ↦ f ((1 - s) • x + s • y)) t ≤ 0) :
    ConcaveOn ℝ U f := by
  refine concaveOn_of_line_concave_Icc hU fun x hx y hy ↦ ?_
  have hcont : ContinuousOn (fun t : ℝ ↦ f ((1 - t) • x + t • y)) (Set.Icc 0 1) :=
    hf.comp (continuous_lineSegment x y).continuousOn fun _ ht ↦
      lineSegment_mem_convex hU hx hy ht
  exact concaveOn_of_deriv2_nonpos (convex_Icc (0 : ℝ) 1) hcont
    (by simpa only [interior_Icc] using hf' x hx y hy)
    (by simpa only [interior_Icc] using hf'' x hx y hy)
    (by simpa only [interior_Icc] using hf''_nonpos x hx y hy)

/-- **Multivariate concavity from directional `HasDerivWithinAt` second derivatives.** Variant of
`Matrix.concaveOn_of_line_deriv2_nonpos` taking explicit first and second within-derivative maps
on `Set.Ioo 0 1`. -/
theorem concaveOn_of_line_hasDerivWithinAt2_nonpos
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hderiv2 : ∀ x ∈ U, ∀ y ∈ U, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt (fun s : ℝ ↦ f ((1 - s) • x + s • y)) (g' t) (Set.Ioo 0 1) t ∧
        HasDerivWithinAt g' (g'' t) (Set.Ioo 0 1) t ∧ g'' t ≤ 0)) :
    ConcaveOn ℝ U f := by
  refine concaveOn_of_line_concave_Icc hU fun x hx y hy ↦ ?_
  obtain ⟨g', g'', hg⟩ := hderiv2 x hx y hy
  have hcont : ContinuousOn (fun t : ℝ ↦ f ((1 - t) • x + t • y)) (Set.Icc 0 1) :=
    hf.comp (continuous_lineSegment x y).continuousOn fun _ ht ↦
      lineSegment_mem_convex hU hx hy ht
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 := interior_Icc
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc (0 : ℝ) 1) hcont
    (fun t ht ↦ by rw [hint]; exact (hg t (hint ▸ ht)).1)
    (fun t ht ↦ by rw [hint]; exact (hg t (hint ▸ ht)).2.1)
    (fun t ht ↦ (hg t (hint ▸ ht)).2.2)

/-- **Multivariate concavity from directional `HasDerivAt` second derivatives.** Variant of
`Matrix.concaveOn_of_line_deriv2_nonpos` taking explicit first and second `HasDerivAt` derivative
functions along each line segment on `Set.Ioo 0 1`. -/
theorem concaveOn_of_line_hasDerivAt2_nonpos
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {U : Set E} (hU : Convex ℝ U) {f : E → ℝ} (hf : ContinuousOn f U)
    (hderiv2 : ∀ x ∈ U, ∀ y ∈ U, ∃ g' g'' : ℝ → ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f ((1 - s) • x + s • y)) (g' t) t ∧
        HasDerivAt g' (g'' t) t ∧ g'' t ≤ 0)) :
    ConcaveOn ℝ U f :=
  concaveOn_of_line_hasDerivWithinAt2_nonpos hU hf fun x hx y hy ↦
    let ⟨g', g'', hg⟩ := hderiv2 x hx y hy
    ⟨g', g'', fun t ht ↦ ⟨(hg t ht).1.hasDerivWithinAt, (hg t ht).2.1.hasDerivWithinAt,
      (hg t ht).2.2⟩⟩

end LineConcavity

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- **Nontrivial `2 × 2` witness for the unitary diagonalization criterion.** Using the complex
unitary matrix `U` with diagonal `(3 / 5)` and off-diagonal `(4 / 5) * i`, `S = U * diag(1, 2) *
star U`, and `R = S + diag(1, 0)` (so `R` and `S` do not commute, `R ≠ S`, and `R 0 1 ≠ 0`), all
hypotheses and both conclusions of
`Matrix.PosDef.loewner_secondDeriv_quadForm_nonpos_of_unitaryDiag` hold. -/
theorem hermitianInvCalc_unitaryDiag_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ) * Complex.I
    let s : Fin 2 → ℝ := ![1, 2]
    let q' : Fin 2 → ℝ := ![1, 2]
    let q'' : Fin 2 → ℝ := ![2, 4]
    let S : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (s i : ℂ)) * star U
    let Q' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q' i : ℂ)) * star U
    let Q'' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q'' i : ℂ)) * star U
    let R : Matrix (Fin 2) (Fin 2) ℂ := S + diagonal ![(1 : ℂ), 0]
    R.PosDef ∧ S.PosDef ∧ S ≤ R ∧ U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ i, 0 < s i) ∧ (∀ i, 2 * q' i ^ 2 / s i ≤ q'' i) ∧
      R ≠ S ∧ R 0 1 ≠ 0 ∧ R * S ≠ S * R ∧
      2 • (Q' * R⁻¹ * Q') ≤ Q'' ∧
      ∀ v : Fin 2 → ℂ, Complex.re (star v ⬝ᵥ (R⁻¹ * (2 • (Q' * R⁻¹ * Q') - Q'') * R⁻¹) *ᵥ v) ≤
        0 := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ) * Complex.I
  set s : Fin 2 → ℝ := ![1, 2]
  set q' : Fin 2 → ℝ := ![1, 2]
  set q'' : Fin 2 → ℝ := ![2, 4]
  set S : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (s i : ℂ)) * star U
  set Q' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q' i : ℂ)) * star U
  set Q'' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q'' i : ℂ)) * star U
  set E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 0]
  set R : Matrix (Fin 2) (Fin 2) ℂ := S + E
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_div₀, map_ofNat] <;>
      norm_num
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hle : ∀ i, 2 * q' i ^ 2 / s i ≤ q'' i := fun i ↦ by fin_cases i <;> norm_num [s, q', q'']
  have hS_pos : S.PosDef := posDef_unitary_mul_diagonal_ofReal_mul_star hU hs_pos
  have hE_psd : E.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
    fin_cases i <;> norm_num [E]
  have hSR : S ≤ R := by
    rw [Matrix.le_iff]
    simpa [R, add_sub_cancel_left] using hE_psd
  have hR_pos : R.PosDef := hS_pos.add_posSemidef hE_psd
  have hR_ne_S : R ≠ S := by
    intro h
    have h00 : R 0 0 = S 0 0 := congrFun₂ h 0 0
    simp [R, E] at h00
  have hS01 : S 0 1 = ((12 / 25 : ℝ) : ℂ) * Complex.I := by
    simp only [S, U, s, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]
    apply Complex.ext <;> simp; norm_num
  have hR01 : R 0 1 ≠ 0 := by
    simp [R, E, hS01]
  have hRS_ne : R * S ≠ S * R := by
    intro h
    have h01 : (R * S) 0 1 = (S * R) 0 1 := congrFun₂ h 0 1
    have hES : (E * S) 0 1 = S 0 1 := by simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    have hSE : (S * E) 0 1 = 0 := by simp [E, Matrix.mul_apply, Fin.sum_univ_two]
    have hdiff : (E * S) 0 1 = (S * E) 0 1 := by
      have h' : ((S + E) * S) 0 1 = (S * (S + E)) 0 1 := h01
      rw [Matrix.add_mul, Matrix.mul_add] at h'
      simpa using h'
    rw [hES, hSE, hS01] at hdiff
    simp [Complex.ext_iff] at hdiff
  refine ⟨hR_pos, hS_pos, hSR, hU, hs_pos, hle, hR_ne_S, hR01, hRS_ne,
    two_smul_mul_inv_mul_le_of_unitaryDiag hSR hU hs_pos rfl rfl rfl hle,
    hR_pos.loewner_secondDeriv_quadForm_nonpos_of_unitaryDiag hSR hU hs_pos rfl rfl rfl hle⟩

/-- **Sharpness counterexample on `Fin 2`.** When the condition `2 * q' i ^ 2 / s i ≤ q'' i` fails
even at `R = S = 1`, `U = 1`, `s = ![1, 1]`, `q' = ![1, 1]`, and `q'' = ![1, 1]` (giving
`2 * 1 ^ 2 / 1 = 2 > 1`), both `2 • (Q' * R⁻¹ * Q') ≤ Q''` and the nonpositivity of the
second-derivative quadratic form at `v = ![1, 0]` fail strictly. -/
theorem hermitianInvCalc_sharpness_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let s : Fin 2 → ℝ := ![1, 1]
    let q' : Fin 2 → ℝ := ![1, 1]
    let q'' : Fin 2 → ℝ := ![1, 1]
    let S : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (s i : ℂ)) * star U
    let Q' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q' i : ℂ)) * star U
    let Q'' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q'' i : ℂ)) * star U
    let R : Matrix (Fin 2) (Fin 2) ℂ := 1
    let v : Fin 2 → ℂ := ![1, 0]
    R.PosDef ∧ S.PosDef ∧ S ≤ R ∧ U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ i, 0 < s i) ∧ ¬ (2 * q' 0 ^ 2 / s 0 ≤ q'' 0) ∧
      ¬ (2 • (Q' * R⁻¹ * Q') ≤ Q'') ∧
      0 < Complex.re (star v ⬝ᵥ (R⁻¹ * (2 • (Q' * R⁻¹ * Q') - Q'') * R⁻¹) *ᵥ v) := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℂ := 1
  set s : Fin 2 → ℝ := ![1, 1]
  set q' : Fin 2 → ℝ := ![1, 1]
  set q'' : Fin 2 → ℝ := ![1, 1]
  set S : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (s i : ℂ)) * star U
  set Q' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q' i : ℂ)) * star U
  set Q'' : Matrix (Fin 2) (Fin 2) ℂ := U * diagonal (fun i ↦ (q'' i : ℂ)) * star U
  set R : Matrix (Fin 2) (Fin 2) ℂ := 1
  set v : Fin 2 → ℂ := ![1, 0]
  have hdiag_one (f : Fin 2 → ℝ) (hf : ∀ i, f i = 1) :
      diagonal (fun i ↦ (f i : ℂ)) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    simp [hf i]
  have hS_eq : S = 1 := by
    simp [S, U, hdiag_one s (fun i ↦ by fin_cases i <;> rfl)]
  have hQ'_eq : Q' = 1 := by
    simp [Q', U, hdiag_one q' (fun i ↦ by fin_cases i <;> rfl)]
  have hQ''_eq : Q'' = 1 := by
    simp [Q'', U, hdiag_one q'' (fun i ↦ by fin_cases i <;> rfl)]
  have hR_pos : R.PosDef := Matrix.PosDef.one
  have hS_pos : S.PosDef := hS_eq ▸ Matrix.PosDef.one
  have hSR : S ≤ R := by rw [hS_eq]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := one_mem _
  have hs_pos : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hfail_ineq : ¬ (2 * q' 0 ^ 2 / s 0 ≤ q'' 0) := by norm_num [s, q', q'']
  have hval :
      Complex.re (star v ⬝ᵥ (R⁻¹ * (2 • (Q' * R⁻¹ * Q') - Q'') * R⁻¹) *ᵥ v) = 1 := by
    simp [R, hQ'_eq, hQ''_eq, two_smul, v, dotProduct, Fin.sum_univ_two]
  have hnot_le : ¬ (2 • (Q' * R⁻¹ * Q') ≤ Q'') := by
    intro hle
    have hnonpos :=
      hR_pos.inv.isHermitian.re_star_dotProduct_mul_sub_mul_nonpos_of_le hle v
    rw [RCLike.re_to_complex, hval] at hnonpos
    linarith
  exact ⟨hR_pos, hS_pos, hSR, hU, hs_pos, hfail_ineq, hnot_le, by rw [hval]; exact zero_lt_one⟩

end Witnesses

end Matrix
