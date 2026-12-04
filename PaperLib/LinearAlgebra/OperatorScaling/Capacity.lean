module

public import PaperLib.LinearAlgebra.OperatorScaling.KrausOperator
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Operator Capacity, Variational Duality, Almost-Doubly-Stochastic Regularity, and Progress

Gurvits's operator capacity $\mathrm{cap}(T_A) = \inf\{\det T_A(X) \mid X \succ 0,\, \det X = 1\}$
for completely positive Kraus maps on $M_n(\mathbb{C})$, establishing:
- Nonnegativity, homogeneous scaling $\det T_A(X) / \det X$, and $\mathrm{GL}_n(\mathbb{C})$
  equivariance $\mathrm{cap}(T_{B, C}) = |\det B|^2 |\det C|^2 \mathrm{cap}(T_A)$.
- Spectral AM--GM upper bound $\mathrm{cap}(T_A) \le 1$ for trace-preserving or unital maps.
- Gurvits's almost-doubly-stochastic regularity theorem: if $T_A$ is unital or trace-preserving and
  $\mathrm{ds}(T_A) \le \frac{1}{n + 1}$, then $T_A$ is rank non-decreasing.
- Robust AM--GM product inequality $\prod_{i=1}^n \lambda_i \le \exp(-\min(\alpha, 1) / 6)$ for
  positive reals of mean $1$ and squared deviation $\alpha$, and quantitative Sinkhorn/Gurvits
  capacity progress per normalization step.
- Symmetric bilinear variational formula for $n\,\mathrm{cap}(T_A)^{1/n}$ over unit-determinant
  positive definite pairs and Hilbert--Schmidt capacity duality $\mathrm{cap}(T_A^*) =
  \mathrm{cap}(T_A)$.

## Main declarations

- `operatorCapacitySet`, `operatorCapacity`, `operatorCapacitySet_nonempty`,
  `bddBelow_operatorCapacitySet`, `operatorCapacity_nonneg`, `operatorCapacity_le_det`,
  `PosSemidef.det_eq_ofReal_re`, `operatorCapacity_mul_det_le`.
-/

@[expose] public section

open scoped Kronecker MatrixOrder ComplexOrder

namespace Matrix

section CapacityCore

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- Set of determinant values `((krausApply A X).det).re` as `X` ranges over positive definite
matrices of determinant `1`. -/
def operatorCapacitySet (A : ι → Matrix n n ℂ) : Set ℝ :=
  { r : ℝ | ∃ X : Matrix n n ℂ, X.PosDef ∧ X.det = 1 ∧ ((krausApply A X).det).re = r }

theorem operatorCapacitySet_def (A : ι → Matrix n n ℂ) :
    operatorCapacitySet A =
      { r : ℝ | ∃ X : Matrix n n ℂ, X.PosDef ∧ X.det = 1 ∧ ((krausApply A X).det).re = r } :=
  rfl

/-- Gurvits's capacity $\mathrm{cap}(T_A) = \inf\{\det T_A(X) \mid X \succ 0,\, \det X = 1\}$ of a
completely positive Kraus operator. -/
noncomputable def operatorCapacity (A : ι → Matrix n n ℂ) : ℝ :=
  sInf (operatorCapacitySet A)

theorem operatorCapacity_def (A : ι → Matrix n n ℂ) :
    operatorCapacity A = sInf (operatorCapacitySet A) :=
  rfl

theorem operatorCapacitySet_nonempty (A : ι → Matrix n n ℂ) :
    (operatorCapacitySet A).Nonempty :=
  ⟨((krausApply A 1).det).re, 1, PosDef.one, det_one, rfl⟩

theorem bddBelow_operatorCapacitySet (A : ι → Matrix n n ℂ) :
    BddBelow (operatorCapacitySet A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨X, hX, _, rfl⟩
  exact (RCLike.nonneg_iff.mp (hX.posSemidef.krausApply A).det_nonneg).1

theorem operatorCapacity_nonneg (A : ι → Matrix n n ℂ) :
    0 ≤ operatorCapacity A := by
  refine le_csInf (operatorCapacitySet_nonempty A) ?_
  rintro _ ⟨X, hX, _, rfl⟩
  exact (RCLike.nonneg_iff.mp (hX.posSemidef.krausApply A).det_nonneg).1

theorem operatorCapacity_le_det {A : ι → Matrix n n ℂ} {X : Matrix n n ℂ}
    (hX : X.PosDef) (hdet : X.det = 1) :
    operatorCapacity A ≤ ((krausApply A X).det).re := by
  have hm : ((krausApply A X).det).re ∈ operatorCapacitySet A := ⟨X, hX, hdet, rfl⟩
  exact csInf_le (bddBelow_operatorCapacitySet A) hm

omit [Fintype n] [DecidableEq n] in
private lemma posDef_real_smul_aux [Finite n]
    {X : Matrix n n ℂ} (hX : X.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • X).PosDef := by
  cases nonempty_fintype n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [hX.isHermitian.apply], fun x hx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.pos_iff]
  have hxp := RCLike.pos_iff.mp (hX.dotProduct_mulVec_pos hx)
  have hx_im : (star x ⬝ᵥ (X *ᵥ x)).im = 0 := by simpa using hxp.2
  exact ⟨by simpa [Complex.mul_re, hx_im] using mul_pos hc hxp.1, by simp [hx_im]⟩

theorem PosSemidef.det_eq_ofReal_re {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    M.det = ((M.det).re : ℂ) := by
  have him : M.det.im = 0 := by simpa using (RCLike.nonneg_iff.mp hM.det_nonneg).2
  exact Complex.ext rfl (by simpa using him)

/-- Homogeneous upper bound `operatorCapacity A * X.det.re ≤ (krausApply A X).det.re` for arbitrary
positive definite `X` on a nonempty index type `n`. -/
theorem operatorCapacity_mul_det_le [Nonempty n] (A : ι → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : X.PosDef) :
    operatorCapacity A * X.det.re ≤ ((krausApply A X).det).re := by
  have hdet_pos : 0 < X.det.re := (RCLike.pos_iff.mp hX.det_pos).1
  have hcard_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := (X.det.re) ^ (- (1 / (Fintype.card n : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hdet_pos _
  have hcpow : c ^ Fintype.card n = (X.det.re)⁻¹ := by
    rw [← Real.rpow_natCast c (Fintype.card n), ← Real.rpow_mul hdet_pos.le]
    have hexp : - (1 / (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) = -1 := by
      field_simp [hcard_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  let Y : Matrix n n ℂ := (c : ℂ) • X
  have hY : Y.PosDef := posDef_real_smul_aux hX hc_pos
  have hYdet : Y.det = 1 := by
    dsimp only [Y]
    rw [det_smul, hX.posSemidef.det_eq_ofReal_re]
    norm_cast
    rw [hcpow, inv_mul_cancel₀ hdet_pos.ne']
  have hle := operatorCapacity_le_det (A := A) hY hYdet
  have hKY : ((krausApply A Y).det).re = c ^ Fintype.card n * ((krausApply A X).det).re := by
    simp only [Y]
    rw [krausApply_smul, det_smul, (hX.posSemidef.krausApply A).det_eq_ofReal_re]
    norm_cast
  rw [hKY, hcpow] at hle
  calc operatorCapacity A * X.det.re
      ≤ (X.det.re)⁻¹ * ((krausApply A X).det).re * X.det.re :=
        mul_le_mul_of_nonneg_right hle hdet_pos.le
    _ = ((krausApply A X).det).re := by field_simp [hdet_pos.ne']

theorem operatorCapacity_le_det_div [Nonempty n] (A : ι → Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : X.PosDef) :
    operatorCapacity A ≤ ((krausApply A X).det).re / X.det.re := by
  have hdet_pos : 0 < X.det.re := (RCLike.pos_iff.mp hX.det_pos).1
  rw [le_div_iff₀ hdet_pos]
  exact operatorCapacity_mul_det_le A hX

/-- **Left-Right Scaling Equivariance of Capacity** under invertible left-right
transformations: for invertible
`B, C : Matrix n n ℂ`, `operatorCapacity (scaleKraus B C A) =
‖B.det‖^2 * ‖C.det‖^2 * operatorCapacity A`. -/
theorem operatorCapacity_scaleKraus [Nonempty n]
    {B C : Matrix n n ℂ} (hB : IsUnit B) (hC : IsUnit C) (A : ι → Matrix n n ℂ) :
    operatorCapacity (scaleKraus B C A) =
      ‖B.det‖ ^ 2 * ‖C.det‖ ^ 2 * operatorCapacity A := by
  obtain ⟨uB, rfl⟩ := hB
  obtain ⟨uC, rfl⟩ := hC
  have hle_gen : ∀ (B₀ C₀ : (Matrix n n ℂ)ˣ) (A₀ : ι → Matrix n n ℂ),
      operatorCapacity (scaleKraus (B₀ : Matrix n n ℂ) (C₀ : Matrix n n ℂ) A₀) ≤
        ‖(B₀ : Matrix n n ℂ).det‖ ^ 2 * ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 *
          operatorCapacity A₀ := by
    intro B₀ C₀ A₀
    have hBne : (B₀ : Matrix n n ℂ).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp B₀.isUnit)
    have hCne : (C₀ : Matrix n n ℂ).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp C₀.isUnit)
    have hpos : 0 < ‖(B₀ : Matrix n n ℂ).det‖ ^ 2 * ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 := by
      positivity
    rw [← div_le_iff₀' hpos]
    refine le_csInf (operatorCapacitySet_nonempty A₀) ?_
    rintro _ ⟨Y, hY, hYdet, rfl⟩
    let X : Matrix n n ℂ := (↑C₀⁻¹ : Matrix n n ℂ) * Y * (↑C₀⁻¹ : Matrix n n ℂ)ᴴ
    have hCinv_unit : IsUnit (↑C₀⁻¹ : Matrix n n ℂ) := C₀⁻¹.isUnit
    have hX : X.PosDef := by
      simpa [X, star_eq_conjTranspose] using
        (IsUnit.posDef_star_right_conjugate_iff hCinv_unit).mpr hY
    have hCXC : (C₀ : Matrix n n ℂ) * X * (C₀ : Matrix n n ℂ)ᴴ = Y := by
      calc (C₀ : Matrix n n ℂ) * ((↑C₀⁻¹ : Matrix n n ℂ) * Y * (↑C₀⁻¹ : Matrix n n ℂ)ᴴ) *
            (C₀ : Matrix n n ℂ)ᴴ
          = ((C₀ : Matrix n n ℂ) * (↑C₀⁻¹ : Matrix n n ℂ)) * Y *
              ((C₀ : Matrix n n ℂ) * (↑C₀⁻¹ : Matrix n n ℂ))ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Y := by simp
    have hXdet : X.det.re = (‖(C₀ : Matrix n n ℂ).det‖ ^ 2)⁻¹ := by
      have h1 := congrArg Matrix.det hCXC
      rw [hYdet, det_mul, det_mul, det_conjTranspose, hX.posSemidef.det_eq_ofReal_re] at h1
      have hnorm : (C₀ : Matrix n n ℂ).det * star (C₀ : Matrix n n ℂ).det =
          ((‖(C₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.conj_mul']
        norm_cast
      have h2 : ((‖(C₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) * (X.det.re : ℂ) = 1 := by
        calc ((‖(C₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) * (X.det.re : ℂ)
            = (C₀ : Matrix n n ℂ).det * star (C₀ : Matrix n n ℂ).det * (X.det.re : ℂ) := by
              rw [hnorm]
          _ = (C₀ : Matrix n n ℂ).det * (X.det.re : ℂ) * star (C₀ : Matrix n n ℂ).det := by ring
          _ = 1 := h1
      have hre := congrArg Complex.re h2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.one_re] at hre
      exact eq_inv_of_mul_eq_one_right hre
    have hKdet : ((krausApply (scaleKraus (B₀ : Matrix n n ℂ) (C₀ : Matrix n n ℂ) A₀) X).det).re =
        ‖(B₀ : Matrix n n ℂ).det‖ ^ 2 * ((krausApply A₀ Y).det).re := by
      rw [krausApply_scaleKraus, hCXC, det_mul, det_mul, det_conjTranspose,
        (hY.posSemidef.krausApply A₀).det_eq_ofReal_re]
      have hnormB : (B₀ : Matrix n n ℂ).det * star (B₀ : Matrix n n ℂ).det =
          ((‖(B₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.conj_mul']
        norm_cast
      have h3 : (B₀ : Matrix n n ℂ).det * (((krausApply A₀ Y).det).re : ℂ) *
          star (B₀ : Matrix n n ℂ).det =
          ((‖(B₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) * (((krausApply A₀ Y).det).re : ℂ) := by
        calc (B₀ : Matrix n n ℂ).det * (((krausApply A₀ Y).det).re : ℂ) *
              star (B₀ : Matrix n n ℂ).det
            = ((B₀ : Matrix n n ℂ).det * star (B₀ : Matrix n n ℂ).det) *
                (((krausApply A₀ Y).det).re : ℂ) := by ring
          _ = ((‖(B₀ : Matrix n n ℂ).det‖ ^ 2 : ℝ) : ℂ) * (((krausApply A₀ Y).det).re : ℂ) := by
              rw [hnormB]
      simp only [h3, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hmul := operatorCapacity_mul_det_le
      (scaleKraus (B₀ : Matrix n n ℂ) (C₀ : Matrix n n ℂ) A₀) hX
    rw [hXdet, hKdet] at hmul
    have hCpos : 0 < ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 := by positivity
    rw [div_le_iff₀' hpos]
    calc operatorCapacity (scaleKraus (B₀ : Matrix n n ℂ) (C₀ : Matrix n n ℂ) A₀)
        = operatorCapacity (scaleKraus (B₀ : Matrix n n ℂ) (C₀ : Matrix n n ℂ) A₀) *
            (‖(C₀ : Matrix n n ℂ).det‖ ^ 2)⁻¹ * ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 := by
          field_simp [hCpos.ne']
      _ ≤ ‖(B₀ : Matrix n n ℂ).det‖ ^ 2 * ((krausApply A₀ Y).det).re *
            ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hmul hCpos.le
      _ = ‖(B₀ : Matrix n n ℂ).det‖ ^ 2 * ‖(C₀ : Matrix n n ℂ).det‖ ^ 2 *
            ((krausApply A₀ Y).det).re := by ring
  refine le_antisymm (hle_gen uB uC A) ?_
  have hrev := hle_gen uB⁻¹ uC⁻¹ (scaleKraus (uB : Matrix n n ℂ) (uC : Matrix n n ℂ) A)
  have heq : scaleKraus (↑uB⁻¹ : Matrix n n ℂ) (↑uC⁻¹ : Matrix n n ℂ)
      (scaleKraus (uB : Matrix n n ℂ) (uC : Matrix n n ℂ) A) = A := by
    funext i
    calc (↑uB⁻¹ : Matrix n n ℂ) * ((uB : Matrix n n ℂ) * A i * (uC : Matrix n n ℂ)) *
          (↑uC⁻¹ : Matrix n n ℂ)
        = ((↑uB⁻¹ : Matrix n n ℂ) * (uB : Matrix n n ℂ)) * A i *
            ((uC : Matrix n n ℂ) * (↑uC⁻¹ : Matrix n n ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = A i := by simp
  rw [heq] at hrev
  have hdetB : (↑uB⁻¹ : Matrix n n ℂ).det * (uB : Matrix n n ℂ).det = 1 := by
    rw [← det_mul]; simp
  have hdetC : (↑uC⁻¹ : Matrix n n ℂ).det * (uC : Matrix n n ℂ).det = 1 := by
    rw [← det_mul]; simp
  have hnB : ‖(↑uB⁻¹ : Matrix n n ℂ).det‖ * ‖(uB : Matrix n n ℂ).det‖ = 1 := by
    rw [← norm_mul, hdetB, norm_one]
  have hnC : ‖(↑uC⁻¹ : Matrix n n ℂ).det‖ * ‖(uC : Matrix n n ℂ).det‖ = 1 := by
    rw [← norm_mul, hdetC, norm_one]
  have hposBC : 0 ≤ ‖(uB : Matrix n n ℂ).det‖ ^ 2 * ‖(uC : Matrix n n ℂ).det‖ ^ 2 := by
    positivity
  calc ‖(uB : Matrix n n ℂ).det‖ ^ 2 * ‖(uC : Matrix n n ℂ).det‖ ^ 2 * operatorCapacity A
      ≤ ‖(uB : Matrix n n ℂ).det‖ ^ 2 * ‖(uC : Matrix n n ℂ).det‖ ^ 2 *
          (‖(↑uB⁻¹ : Matrix n n ℂ).det‖ ^ 2 * ‖(↑uC⁻¹ : Matrix n n ℂ).det‖ ^ 2 *
            operatorCapacity (scaleKraus (uB : Matrix n n ℂ) (uC : Matrix n n ℂ) A)) :=
        mul_le_mul_of_nonneg_left hrev hposBC
    _ = (‖(↑uB⁻¹ : Matrix n n ℂ).det‖ * ‖(uB : Matrix n n ℂ).det‖) ^ 2 *
          (‖(↑uC⁻¹ : Matrix n n ℂ).det‖ * ‖(uC : Matrix n n ℂ).det‖) ^ 2 *
          operatorCapacity (scaleKraus (uB : Matrix n n ℂ) (uC : Matrix n n ℂ) A) := by ring
    _ = operatorCapacity (scaleKraus (uB : Matrix n n ℂ) (uC : Matrix n n ℂ) A) := by
        rw [hnB, hnC]; ring

theorem operatorCapacity_rightNormalize [Nonempty n] {A : ι → Matrix n n ℂ}
    (h : (krausApply (dualKraus A) 1).PosDef) :
    operatorCapacity (rightNormalizeKraus A) =
      operatorCapacity A / ((krausApply (dualKraus A) 1).det).re := by
  rw [rightNormalizeKraus_def, operatorCapacity_scaleKraus isUnit_one h.isUnit_hermitianInvSqrt,
    det_one, norm_one, one_pow, one_mul, h.norm_sq_det_hermitianInvSqrt, div_eq_inv_mul]

theorem operatorCapacity_leftNormalize [Nonempty n] {A : ι → Matrix n n ℂ}
    (h : (krausApply A 1).PosDef) :
    operatorCapacity (leftNormalizeKraus A) =
      operatorCapacity A / ((krausApply A 1).det).re := by
  rw [leftNormalizeKraus_def, operatorCapacity_scaleKraus h.isUnit_hermitianInvSqrt isUnit_one,
    det_one, norm_one, one_pow, mul_one, h.norm_sq_det_hermitianInvSqrt, div_eq_inv_mul]

/-! ### Complex PSD AM--GM and Trace-Preserving / Unital Capacity Upper Bound -/

/-- Spectral arithmetic--geometric mean inequality for complex positive semidefinite matrices:
`(M.det).re ≤ (M.trace.re / card n) ^ card n`. -/
theorem PosSemidef.det_re_le_trace_re_div_card_pow {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (M.det).re ≤ ((M.trace).re / Fintype.card n) ^ Fintype.card n := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  set μ := hM.isHermitian.eigenvalues
  have hμ : ∀ i, 0 ≤ μ i := hM.eigenvalues_nonneg
  have hdet : (M.det).re = ∏ i, μ i := by
    have hd := congrArg Complex.re hM.isHermitian.det_eq_prod_eigenvalues
    have hprod_re : (∏ i, (μ i : ℂ)).re = ∏ i, μ i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ μ i), Complex.ofReal_re]
    exact hd.trans hprod_re
  have htr : (M.trace).re = ∑ i, μ i := by
    simpa using congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ (Fintype.card n : ℝ)⁻¹) μ (fun _ _ ↦ by positivity)
    (by simp [Finset.card_univ, hcard]) fun i _ ↦ hμ i
  rw [Real.finsetProd_rpow _ _ fun i _ ↦ hμ i, ← Finset.mul_sum, ← div_eq_inv_mul] at hamgm
  have hprod : 0 ≤ ∏ i, μ i := Finset.prod_nonneg fun i _ ↦ hμ i
  rw [hdet, htr, ← Real.rpow_inv_natCast_pow hprod (Fintype.card_ne_zero (α := n))]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hamgm _

/-- **Capacity Upper Bound** for normalized completely positive maps: if `T_A` is
trace-preserving or unital,
then `operatorCapacity A ≤ 1`. -/
theorem operatorCapacity_le_one_of_isTracePreserving_or_isUnital {A : ι → Matrix n n ℂ}
    (h : IsTracePreservingKraus A ∨ IsUnitalKraus A) :
    operatorCapacity A ≤ 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine (operatorCapacity_le_det PosDef.one det_one).trans ?_
    simp
  have htr : ((krausApply A 1).trace).re = Fintype.card n := by
    rcases h with htp | hun
    · rw [htp.trace_krausApply 1]
      simp
    · rw [isUnitalKraus_def] at hun
      rw [hun]
      simp
  calc operatorCapacity A
      ≤ ((krausApply A 1).det).re := operatorCapacity_le_det PosDef.one det_one
    _ ≤ (((krausApply A 1).trace).re / Fintype.card n) ^ Fintype.card n :=
        (posSemidef_krausApply_one A).det_re_le_trace_re_div_card_pow
    _ = 1 := by
        rw [htr, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_pow]

/-! ### Almost Doubly Stochastic Implies Rank Non-Decreasing (`Theorem 2.11`) -/

private lemma trace_mul_hermitian_sq_le {P Δ : Matrix n n ℂ}
    (hP : P.IsHermitian) (hΔ : Δ.IsHermitian) :
    ((P * Δ).trace.re) ^ 2 ≤ ((P ^ 2).trace).re * ((Δ ^ 2).trace).re := by
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * ((P ^ 2).trace).re + 2 * t * ((P * Δ).trace).re + ((Δ ^ 2).trace).re := by
    intro t
    have hH : ((t : ℂ) • P + Δ).IsHermitian := by
      refine IsHermitian.add ?_ hΔ
      ext i j; simp [hP.apply]
    have hnn := trace_sq_hermitian_nonneg hH
    have hexp : (((t : ℂ) • P + Δ) ^ 2).trace =
        (t : ℂ) ^ 2 * (P ^ 2).trace + (t : ℂ) * ((P * Δ).trace + (Δ * P).trace) +
          (Δ ^ 2).trace := by
      simp only [sq, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        trace_add, trace_smul, smul_eq_mul]
      ring
    have hcomm : (Δ * P).trace = (P * Δ).trace := trace_mul_comm Δ P
    have hPD_im : (P * Δ).trace.im = 0 := by
      have hconj : star (P * Δ).trace = (P * Δ).trace := by
        rw [← trace_conjTranspose, conjTranspose_mul, hP.eq, hΔ.eq, trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    rw [hcomm, ← two_mul] at hexp
    have hre := congrArg Complex.re hexp
    have hre' : (((t : ℂ) • P + Δ) ^ 2).trace.re =
        t ^ 2 * ((P ^ 2).trace).re + 2 * t * ((P * Δ).trace).re + ((Δ ^ 2).trace).re := by
      rw [hre]
      simp [sq, Complex.mul_re, hPD_im]
      ring
    linarith
  by_cases ha : ((P ^ 2).trace).re = 0
  · rw [ha, zero_mul]
    by_contra! hpos
    have hb_ne : ((P * Δ).trace).re ≠ 0 := fun h0 ↦ by rw [h0] at hpos; norm_num at hpos
    set t := - (((Δ ^ 2).trace).re + 1) / (2 * ((P * Δ).trace).re)
    have hqt := hquad t
    rw [ha, mul_zero, zero_add] at hqt
    have hcalc : 2 * t * ((P * Δ).trace).re = - (((Δ ^ 2).trace).re + 1) := by
      simp only [t]
      field_simp [hb_ne]
    linarith
  · have ha_pos : 0 < ((P ^ 2).trace).re :=
      lt_of_le_of_ne (trace_sq_hermitian_nonneg hP) (Ne.symm ha)
    have hqt := hquad (- ((P * Δ).trace).re / ((P ^ 2).trace).re)
    have hmul := mul_le_mul_of_nonneg_left hqt ha_pos.le
    rw [mul_zero] at hmul
    have hid : ((P ^ 2).trace).re *
        ((- ((P * Δ).trace).re / ((P ^ 2).trace).re) ^ 2 * ((P ^ 2).trace).re +
          2 * (- ((P * Δ).trace).re / ((P ^ 2).trace).re) * ((P * Δ).trace).re +
          ((Δ ^ 2).trace).re) =
        ((P ^ 2).trace).re * ((Δ ^ 2).trace).re - (((P * Δ).trace).re) ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    linarith

private lemma spectral_decomp_eq {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    M = hM.eigenvectorUnitary.1 *
      diagonal (fun i ↦ (hM.eigenvalues i : ℂ)) * (hM.eigenvectorUnitary.1)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Matrix.mul_assoc,
    Function.comp_def] using hM.spectral_theorem

private lemma trace_re_le_rank_of_posSemidef_sub_one {Q : Matrix n n ℂ}
    (hQ : Q.PosSemidef) (h1Q : (1 - Q).PosSemidef) :
    (Q.trace).re ≤ Q.rank := by
  set μ := hQ.isHermitian.eigenvalues
  set U : Matrix n n ℂ := hQ.isHermitian.eigenvectorUnitary.1
  have hU'U : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hQ.isHermitian.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hQeq : Q = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_eq hQ.isHermitian
  have hμ1 : ∀ i, μ i ≤ 1 := by
    intro i
    have hpsd_conj : (Uᴴ * (1 - Q) * U).PosSemidef := h1Q.conjTranspose_mul_mul_same U
    have hdiag_eq : Uᴴ * (1 - Q) * U = 1 - diagonal (fun k ↦ (μ k : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU'U, hQeq]
      congr 1
      calc Uᴴ * (U * diagonal (fun k ↦ (μ k : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun k ↦ (μ k : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun k ↦ (μ k : ℂ)) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
    have hnn := (RCLike.nonneg_iff.mp (hpsd_conj.diag_nonneg (i := i))).1
    rw [hdiag_eq] at hnn
    have h1d : ((1 : Matrix n n ℂ) - diagonal (fun k ↦ (μ k : ℂ))) i i = 1 - (μ i : ℂ) := by
      simp
    rw [h1d] at hnn
    simp at hnn
    linarith
  have htr : (Q.trace).re = ∑ i, μ i := by
    simpa using congrArg Complex.re hQ.isHermitian.trace_eq_sum_eigenvalues
  have hrank : Q.rank = (Finset.univ.filter fun i : n ↦ μ i ≠ 0).card := by
    have hrkD : Q.rank = (diagonal (fun i ↦ (μ i : ℂ))).rank := by
      rw [hQeq]
      have hle1 : (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ).rank ≤
          (diagonal (fun i ↦ (μ i : ℂ))).rank :=
        (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      have hle2 : (diagonal (fun i ↦ (μ i : ℂ))).rank ≤
          (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ).rank := by
        have hback : diagonal (fun i ↦ (μ i : ℂ)) =
            Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U := by
          symm
          calc Uᴴ * (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = diagonal (fun i ↦ (μ i : ℂ)) := by rw [hU'U, Matrix.one_mul, Matrix.mul_one]
        conv_lhs => rw [hback]
        exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
      omega
    rw [hrkD]
    have hrn := LinearMap.finrank_range_add_finrank_ker (diagonal (fun i ↦ (μ i : ℂ))).mulVecLin
    change (diagonal (fun i ↦ (μ i : ℂ))).rank + _ = _ at hrn
    rw [Module.finrank_pi] at hrn
    let Z := Finset.univ.filter fun i : n ↦ μ i = 0
    have hkerZ : Module.finrank ℂ (LinearMap.ker (diagonal (fun i ↦ (μ i : ℂ))).mulVecLin) =
        Z.card := by
      let f : (Z → ℂ) ≃ₗ[ℂ] LinearMap.ker (diagonal (fun i ↦ (μ i : ℂ))).mulVecLin :=
        { toFun := fun g ↦ ⟨fun i ↦ if hi : i ∈ Z then g ⟨i, hi⟩ else 0, by
            rw [LinearMap.mem_ker]
            ext i
            simp only [mulVecLin_apply, mulVec_diagonal]
            by_cases hi : i ∈ Z
            · have h0 : μ i = 0 := (Finset.mem_filter.mp hi).2
              simp [hi, h0]
            · simp [hi]⟩
          map_add' := fun g₁ g₂ ↦ by ext i; by_cases hi : i ∈ Z <;> simp [hi]
          map_smul' := fun c g ↦ by ext i; by_cases hi : i ∈ Z <;> simp [hi]
          invFun := fun v j ↦ v.1 j.1
          left_inv := fun g ↦ by ext ⟨i, hi⟩; simp [hi]
          right_inv := fun ⟨v, hv⟩ ↦ by
            ext i
            by_cases hi : i ∈ Z
            · simp [hi]
            · simp only [hi, ↓reduceDIte]
              have hne : μ i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
              have hvi : ((diagonal fun k ↦ (μ k : ℂ)) *ᵥ v) i = 0 :=
                congrFun (LinearMap.mem_ker.mp hv) i
              rw [mulVec_diagonal] at hvi
              exact ((mul_eq_zero.mp hvi).resolve_left (Complex.ofReal_ne_zero.mpr hne)).symm }
      simpa [Module.finrank_pi] using f.finrank_eq.symm
    have hcompl : Z.card + (Finset.univ.filter fun i : n ↦ μ i ≠ 0).card = Fintype.card n := by
      simpa [Z, Finset.card_univ] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : n ↦ μ i = 0)
    omega
  rw [htr, hrank]
  calc ∑ i : n, μ i
      = ∑ i ∈ Finset.univ.filter (fun i : n ↦ μ i ≠ 0), μ i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        exact hi
    _ ≤ ∑ _ ∈ Finset.univ.filter (fun i : n ↦ μ i ≠ 0), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hμ1 i
    _ = ((Finset.univ.filter fun i : n ↦ μ i ≠ 0).card : ℝ) := by simp

/-- **Almost Doubly Stochastic Operators Are Rank Non-Decreasing** for normalized
completely positive maps:
if `T_A` is trace-preserving or unital and `dsDist A ≤ 1 / (card n + 1)`, then `T_A` is rank
non-decreasing. -/
theorem not_isRankDecreasingKraus_of_dsDist_le {A : ι → Matrix n n ℂ}
    (hnorm : IsTracePreservingKraus A ∨ IsUnitalKraus A)
    (hds : dsDist A ≤ 1 / (Fintype.card n + 1 : ℝ)) :
    ¬ IsRankDecreasingKraus A := by
  have hunital_case : ∀ B : ι → Matrix n n ℂ,
      IsUnitalKraus B → dsDist B ≤ 1 / (Fintype.card n + 1 : ℝ) → ¬ IsRankDecreasingKraus B := by
    intro B hBu hBds hrd
    rw [isRankDecreasingKraus_iff_one, isCRankDecreasingKraus_iff_exists_subspace] at hrd
    obtain ⟨U, hU⟩ := hrd
    let b := Module.finBasis ℂ U
    let r := Module.finrank ℂ U
    have hrN : r ≤ Fintype.card n := by
      simpa [r, Module.finrank_pi] using Submodule.finrank_le U
    let M : Matrix n (Fin r) ℂ := Matrix.of fun j k ↦ (b k : n → ℂ) j
    have hM_inj : Function.Injective M.mulVec := by
      intro x y hxy
      have hsub : M *ᵥ (x - y) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact hxy
      have hsum : (∑ k : Fin r, (x k - y k) • b k : U) = 0 := by
        ext j
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, Pi.zero_apply]
        have hj := congrFun hsub j
        simpa [M, mulVec, dotProduct, mul_comm] using hj
      have hlin := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hlin
      ext k
      exact sub_eq_zero.mp (hlin (fun k ↦ x k - y k) hsum k)
    have hMM_pd : (Mᴴ * M).PosDef := PosDef.conjTranspose_mul_self M hM_inj
    let C : Matrix n (Fin r) ℂ := M * hermitianInvSqrt (Mᴴ * M)
    have hCC : Cᴴ * C = 1 := by
      simp only [C, conjTranspose_mul]
      rw [hMM_pd.isHermitian_hermitianInvSqrt.eq]
      calc hermitianInvSqrt (Mᴴ * M) * Mᴴ * (M * hermitianInvSqrt (Mᴴ * M))
          = hermitianInvSqrt (Mᴴ * M) * (Mᴴ * M) * (hermitianInvSqrt (Mᴴ * M))ᴴ := by
            rw [hMM_pd.isHermitian_hermitianInvSqrt.eq]; simp only [Matrix.mul_assoc]
        _ = 1 := hMM_pd.hermitianInvSqrt_mul_self_mul
    let P : Matrix n n ℂ := C * Cᴴ
    have hP_psd : P.PosSemidef := posSemidef_self_mul_conjTranspose C
    have hP_herm : P.IsHermitian := hP_psd.isHermitian
    have hP_idem : P * P = P := by
      calc (C * Cᴴ) * (C * Cᴴ)
          = C * (Cᴴ * C) * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = P := by rw [hCC, Matrix.mul_one]
    have h1P_psd : (1 - P).PosSemidef := by
      have hid : (1 - P) * (1 - P)ᴴ = 1 - P := by
        rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP_idem]
        abel
      rw [← hid]
      exact posSemidef_self_mul_conjTranspose (1 - P)
    have hPtr : P.trace = (r : ℂ) := by
      calc (C * Cᴴ).trace = (Cᴴ * C).trace := trace_mul_comm C Cᴴ
        _ = (1 : Matrix (Fin r) (Fin r) ℂ).trace := by rw [hCC]
        _ = (r : ℂ) := by simp
    have hPrange : LinearMap.range P.mulVecLin = U := by
      rw [range_mul_conjTranspose_self]
      have hCrange : LinearMap.range C.mulVecLin = LinearMap.range M.mulVecLin := by
        obtain ⟨u, hu⟩ := hMM_pd.isUnit_hermitianInvSqrt
        refine le_antisymm ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact ⟨hermitianInvSqrt (Mᴴ * M) *ᵥ x, by simp [C, mulVec_mulVec]⟩
        · rintro _ ⟨y, rfl⟩
          refine ⟨(↑u⁻¹ : Matrix (Fin r) (Fin r) ℂ) *ᵥ y, ?_⟩
          simp only [C, mulVecLin_apply, ← hu]
          rw [mulVec_mulVec]
          congr 1
          simp [Matrix.mul_assoc]
      rw [hCrange]
      ext v
      simp only [LinearMap.mem_range, mulVecLin_apply]
      constructor
      · rintro ⟨x, rfl⟩
        have hv : M *ᵥ x = ∑ k : Fin r, x k • (b k : n → ℂ) := by
          ext j; simp [M, mulVec, dotProduct, mul_comm]
        rw [hv]
        exact Submodule.sum_mem U fun k _ ↦ Submodule.smul_mem U (x k) (b k).2
      · intro hv
        refine ⟨b.repr ⟨v, hv⟩, ?_⟩
        have hrepr := b.sum_repr ⟨v, hv⟩
        ext j
        have hj : ((∑ k : Fin r, b.repr ⟨v, hv⟩ k • b k : U) : n → ℂ) j = v j :=
          congrArg (fun u : U ↦ (u : n → ℂ) j) hrepr
        rw [Submodule.coe_sum] at hj
        simpa [M, mulVec, dotProduct, mul_comm] using hj
    let Q := krausApply B P
    have hQ_psd : Q.PosSemidef := hP_psd.krausApply B
    have h1Q_psd : (1 - Q).PosSemidef := by
      have hBu_eq := hBu
      rw [isUnitalKraus_def] at hBu_eq
      have hsub : 1 - Q = krausApply B (1 - P) := by
        have hadd := krausApply_add B P (1 - P)
        rw [add_sub_cancel, hBu_eq] at hadd
        exact (eq_sub_of_add_eq' hadd.symm).symm
      rw [hsub]
      exact h1P_psd.krausApply B
    have hQtr_le : (Q.trace).re ≤ r - 1 := by
      have h1 := trace_re_le_rank_of_posSemidef_sub_one hQ_psd h1Q_psd
      have hQrk : Q.rank = Module.finrank ℂ ↥(⨆ i : ι, Submodule.map (B i).mulVecLin U) := by
        change Module.finrank ℂ ↥(LinearMap.range (krausApply B P).mulVecLin) = _
        rw [hP_psd.range_krausApply B, hPrange]
      have hrk_le : (Q.rank : ℝ) ≤ (r : ℝ) - 1 := by
        have hnat : Q.rank + 1 ≤ r := by rwa [hQrk]
        have hcast : (Q.rank : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    let Δ := krausApply (dualKraus B) 1 - 1
    have hΔ_herm : Δ.IsHermitian := (isHermitian_one.krausApply (dualKraus B)).sub isHermitian_one
    have hΔ2 : ((Δ ^ 2).trace).re ≤ 1 / (Fintype.card n + 1 : ℝ) := by
      rwa [dsDist_of_isUnital hBu] at hBds
    have hP2 : ((P ^ 2).trace).re = r := by
      rw [sq, hP_idem, hPtr]
      simp
    have hQtr_eq : (Q.trace).re = (r : ℝ) + ((P * Δ).trace).re := by
      have hc : Q.trace = P.trace + (P * Δ).trace := by
        calc Q.trace = (krausApply B P * 1).trace := by rw [Matrix.mul_one]
          _ = (P * krausApply (dualKraus B) 1).trace := trace_krausApply_mul B P 1
          _ = P.trace + (P * Δ).trace := by
              have : krausApply (dualKraus B) 1 = 1 + Δ := by simp [Δ]
              rw [this, Matrix.mul_add, Matrix.mul_one, trace_add]
      rw [hPtr] at hc
      simpa using congrArg Complex.re hc
    have hcs := trace_mul_hermitian_sq_le hP_herm hΔ_herm
    rw [hP2] at hcs
    have hsq_lt : (((P * Δ).trace).re) ^ 2 < 1 := by
      have hNpos : (0 : ℝ) < Fintype.card n + 1 := by positivity
      have hr_nonneg : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hr_lt : (r : ℝ) < Fintype.card n + 1 := by exact_mod_cast Nat.lt_succ_of_le hrN
      calc (((P * Δ).trace).re) ^ 2
          ≤ (r : ℝ) * ((Δ ^ 2).trace).re := hcs
        _ ≤ (r : ℝ) * (1 / (Fintype.card n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hΔ2 hr_nonneg
        _ < (Fintype.card n + 1 : ℝ) * (1 / (Fintype.card n + 1 : ℝ)) :=
            mul_lt_mul_of_pos_right hr_lt (by positivity)
        _ = 1 := by field_simp [hNpos.ne']
    have habs : -1 < ((P * Δ).trace).re := by nlinarith
    linarith
  rcases hnorm with htp | hun
  · rw [← isRankDecreasingKraus_dualKraus_iff]
    refine hunital_case (dualKraus A) ?_ ?_
    · exact htp
    · rwa [dsDist_dualKraus]
  · exact hunital_case A hun hds

/-! ### Robust AM--GM (`Lemma 5.1`) and Quantitative Progress (`Lemma 5.2`) -/

private lemma log_one_add_le_sub_sq_div_six {u : ℝ} (hu_gt : -1 < u) (hu_le : u ≤ 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 6 := by
  have h1u : 0 < 1 + u := by linarith
  rw [Real.log_le_iff_le_exp h1u]
  by_cases hu0 : u ≤ 0
  · set t := -u
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t < 1 := by linarith
    set z := t / 2 + t ^ 2 / 12
    have hz1 : 0 ≤ 1 - z := by simp only [z]; nlinarith
    have hexp_z : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
    have hsq_z : (1 - z) ^ 2 ≤ Real.exp (u - u ^ 2 / 6) := by
      have hmul : (1 - z) ^ 2 ≤ Real.exp (-z) * Real.exp (-z) := by
        simpa [sq] using mul_le_mul hexp_z hexp_z hz1 (Real.exp_pos (-z)).le
      rw [← Real.exp_add] at hmul
      have harg : -z + -z = u - u ^ 2 / 6 := by simp only [z, t]; ring
      rwa [harg] at hmul
    have hpoly : 1 + u ≤ (1 - z) ^ 2 := by
      have hid : (1 - z) ^ 2 - (1 + u) = t ^ 2 / 12 + t ^ 3 / 12 + t ^ 4 / 144 := by
        simp only [z, t]; ring
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht0 3
      have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
      linarith
    exact hpoly.trans hsq_z
  · push Not at hu0
    set x := u - u ^ 2 / 6
    have hx0 : 0 ≤ x := by simp only [x]; nlinarith
    have hquad := Real.quadratic_le_exp_of_nonneg hx0
    have hpoly : 1 + u ≤ 1 + x + x ^ 2 / 2 := by
      have hid : (1 + x + x ^ 2 / 2) - (1 + u) = u ^ 2 * ((6 - u) ^ 2 - 12) / 72 := by
        simp only [x]; ring
      have h6 : 16 ≤ (6 - u) ^ 2 := by nlinarith
      have hnn : 0 ≤ u ^ 2 * ((6 - u) ^ 2 - 12) / 72 := by nlinarith
      linarith
    exact hpoly.trans hquad

private lemma log_one_add_le_sub_inv_six_of_two_le {u : ℝ} (hu : 2 ≤ u) :
    Real.log (1 + u) ≤ u - 1 / 6 := by
  have h2 := log_one_add_le_sub_sq_div_six (u := 2) (by norm_num) le_rfl
  have hlog3 : Real.log 3 ≤ 4 / 3 := by
    have h12 : (1 + 2 : ℝ) = 3 := by norm_num
    have hrhs : (2 : ℝ) - 2 ^ 2 / 6 = 4 / 3 := by norm_num
    rwa [h12, hrhs] at h2
  have hq_pos : 0 < (1 + u) / 3 := by linarith
  have hlogq : Real.log ((1 + u) / 3) ≤ (1 + u) / 3 - 1 := Real.log_le_sub_one_of_pos hq_pos
  have hsplit : Real.log (1 + u) = Real.log 3 + Real.log ((1 + u) / 3) := by
    rw [← Real.log_mul (by norm_num) hq_pos.ne']
    congr 1
    ring
  linarith

omit [DecidableEq n] in
/-- **Robust AM--GM Product Upper Bound** for positive reals of unit mean: if positive reals
`λ_i > 0` satisfy `∑ i, λ_i = card n` and `∑ i, (λ_i - 1)^2 = α`, then
`∏ i, λ_i ≤ Real.exp (- min α 1 / 6)`. -/
theorem prod_le_exp_neg_min_div_six {lam : n → ℝ} (hpos : ∀ i, 0 < lam i)
    (hsum : ∑ i, lam i = Fintype.card n) {α : ℝ} (hsq : ∑ i, (lam i - 1) ^ 2 = α) :
    ∏ i, lam i ≤ Real.exp (- min α 1 / 6) := by
  have hprod_pos : 0 < ∏ i, lam i := Finset.prod_pos fun i _ ↦ hpos i
  rw [← Real.log_le_iff_le_exp hprod_pos, Real.log_prod fun i _ ↦ (hpos i).ne']
  set u : n → ℝ := fun i ↦ lam i - 1
  have hu_gt : ∀ i, -1 < u i := fun i ↦ by simp only [u]; linarith [hpos i]
  have hu_sum : ∑ i, u i = 0 := by
    simp only [u, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_self]
  have hlam_eq : ∀ i, lam i = 1 + u i := fun i ↦ by simp [u]
  by_cases hall : ∀ i, u i ≤ 2
  · have hterm : ∀ i ∈ (Finset.univ : Finset n), Real.log (lam i) ≤ u i - (u i) ^ 2 / 6 :=
      fun i _ ↦ by rw [hlam_eq i]; exact log_one_add_le_sub_sq_div_six (hu_gt i) (hall i)
    calc ∑ i, Real.log (lam i)
        ≤ ∑ i, (u i - (u i) ^ 2 / 6) := Finset.sum_le_sum hterm
      _ = ∑ i, u i - (∑ i, (u i) ^ 2) / 6 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div]
      _ = - α / 6 := by rw [hu_sum, hsq]; ring
      _ ≤ - min α 1 / 6 := by linarith [min_le_left α 1]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    let decN : DecidableEq n := Classical.decEq n
    have hα_ge : 1 ≤ α := by
      have hi₀_sq : 4 ≤ (u i₀) ^ 2 := by nlinarith
      have hle_sum : (u i₀) ^ 2 ≤ ∑ i, (u i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ i₀)
      linarith
    have hmin : min α 1 = 1 := min_eq_right hα_ge
    have hi₀_bound : Real.log (lam i₀) ≤ u i₀ - 1 / 6 := by
      rw [hlam_eq i₀]; exact log_one_add_le_sub_inv_six_of_two_le hi₀.le
    let S_er : Finset n := @Finset.erase n decN Finset.univ i₀
    have hadd_er : Real.log (lam i₀) + ∑ i ∈ S_er, Real.log (lam i) = ∑ i, Real.log (lam i) :=
      @Finset.add_sum_erase n ℝ _ decN Finset.univ (fun i ↦ Real.log (lam i)) i₀
        (Finset.mem_univ i₀)
    have hadd_u : u i₀ + ∑ i ∈ S_er, u i = ∑ i, u i :=
      @Finset.add_sum_erase n ℝ _ decN Finset.univ u i₀ (Finset.mem_univ i₀)
    have hother : ∀ i ∈ S_er, Real.log (lam i) ≤ u i := fun i _ ↦ by
      have h := Real.log_le_sub_one_of_pos (hpos i)
      simpa [u] using h
    calc ∑ i, Real.log (lam i)
        = Real.log (lam i₀) + ∑ i ∈ S_er, Real.log (lam i) := hadd_er.symm
      _ ≤ (u i₀ - 1 / 6) + ∑ i ∈ S_er, u i :=
          add_le_add hi₀_bound (Finset.sum_le_sum hother)
      _ = (u i₀ + ∑ i ∈ S_er, u i) - 1 / 6 := by ring
      _ = - min α 1 / 6 := by rw [hadd_u, hu_sum, hmin]; ring

/-- Determinant progress bound: for positive definite `M` with `(M.trace).re = card n`,
`(M.det).re ≤ Real.exp (- min (((M - 1)^2).trace.re) 1 / 6)`. -/
theorem PosDef.det_re_le_exp_neg_min_div_six {M : Matrix n n ℂ} (hM : M.PosDef)
    (htr : (M.trace).re = Fintype.card n) :
    (M.det).re ≤ Real.exp (- min ((((M - 1) ^ 2).trace).re) 1 / 6) := by
  set μ := hM.isHermitian.eigenvalues
  set U : Matrix n n ℂ := hM.isHermitian.eigenvectorUnitary.1
  have hμ : ∀ i, 0 < μ i := hM.eigenvalues_pos
  have hdet : (M.det).re = ∏ i, μ i := by
    have hd := congrArg Complex.re hM.isHermitian.det_eq_prod_eigenvalues
    have hprod_re : (∏ i, (μ i : ℂ)).re = ∏ i, μ i := by
      rw [← Complex.ofReal_prod Finset.univ (fun i ↦ μ i), Complex.ofReal_re]
    exact hd.trans hprod_re
  have hsum : ∑ i, μ i = Fintype.card n := by
    have ht : (M.trace).re = ∑ i, μ i := by
      simpa using congrArg Complex.re hM.isHermitian.trace_eq_sum_eigenvalues
    linarith
  have hsq : ∑ i, (μ i - 1) ^ 2 = (((M - 1) ^ 2).trace).re := by
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
    have hU'U : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
    have hMeq : M = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ := spectral_decomp_eq hM.isHermitian
    have hM1 : M - 1 = U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ := by
      have hd_sub : diagonal (fun i ↦ (μ i : ℂ)) - 1 =
          diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      calc M - 1
          = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ - U * (1 : Matrix n n ℂ) * Uᴴ := by
            rw [← hMeq, Matrix.mul_one, hUU']
        _ = U * (diagonal (fun i ↦ (μ i : ℂ)) - 1) * Uᴴ := by
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        _ = U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ := by rw [hd_sub]
    have hM1_sq : (M - 1) ^ 2 = U * diagonal (fun i ↦ (((μ i - 1) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [sq, hM1]
      calc (U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ) *
            (U * diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * Uᴴ)
          = U * (diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ)) * (Uᴴ * U) *
              diagonal (fun i ↦ ((μ i - 1 : ℝ) : ℂ))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i ↦ (((μ i - 1) ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            rw [hU'U, Matrix.mul_one, diagonal_mul_diagonal]
            congr 2; funext i; simp [sq]
    have htr_sq : ((M - 1) ^ 2).trace = ∑ i, (((μ i - 1) ^ 2 : ℝ) : ℂ) := by
      rw [hM1_sq, trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul, trace_diagonal]
    have hre := congrArg Complex.re htr_sq
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    exact hre.symm
  rw [hdet]
  exact prod_le_exp_neg_min_div_six hμ hsum hsq

/-- **Quantitative Capacity Progress** (right-normalized input):
if `T_A` is trace-preserving (`T_A^*(I) = I`) and `T_A(I)` is positive definite, left normalization
increases capacity by at least `Real.exp (min (dsDist A) 1 / 6)`. -/
theorem operatorCapacity_progress_leftNormalize [Nonempty n] {A : ι → Matrix n n ℂ}
    (htp : IsTracePreservingKraus A) (hpd : (krausApply A 1).PosDef) :
    Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A ≤
      operatorCapacity (leftNormalizeKraus A) := by
  rw [operatorCapacity_leftNormalize hpd]
  have htr : ((krausApply A 1).trace).re = Fintype.card n := by
    rw [htp.trace_krausApply 1]; simp
  have hdet_pos : 0 < ((krausApply A 1).det).re := (RCLike.pos_iff.mp hpd.det_pos).1
  have hdet_le := hpd.det_re_le_exp_neg_min_div_six htr
  rw [← dsDist_of_isTracePreserving htp] at hdet_le
  rw [le_div_iff₀ hdet_pos]
  calc Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A * ((krausApply A 1).det).re
      ≤ Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A *
          Real.exp (- min (dsDist A) 1 / 6) :=
        mul_le_mul_of_nonneg_left hdet_le
          (mul_nonneg (Real.exp_pos _).le (operatorCapacity_nonneg A))
    _ = operatorCapacity A *
          (Real.exp (min (dsDist A) 1 / 6) * Real.exp (- min (dsDist A) 1 / 6)) := by ring
    _ = operatorCapacity A := by
        rw [← Real.exp_add]
        have hz : min (dsDist A) 1 / 6 + - min (dsDist A) 1 / 6 = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]

/-- **Quantitative Capacity Progress** (left-normalized input):
if `T_A` is unital (`T_A(I) = I`) and `T_A^*(I)` is positive definite, right normalization
increases capacity by at least `Real.exp (min (dsDist A) 1 / 6)`. -/
theorem operatorCapacity_progress_rightNormalize [Nonempty n] {A : ι → Matrix n n ℂ}
    (hun : IsUnitalKraus A) (hpd : (krausApply (dualKraus A) 1).PosDef) :
    Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A ≤
      operatorCapacity (rightNormalizeKraus A) := by
  rw [operatorCapacity_rightNormalize hpd]
  have htp_dual : IsTracePreservingKraus (dualKraus A) := by
    rw [isTracePreservingKraus_def, dualKraus_dualKraus]; exact (isUnitalKraus_def A).mp hun
  have htr : ((krausApply (dualKraus A) 1).trace).re = Fintype.card n := by
    rw [htp_dual.trace_krausApply 1]; simp
  have hdet_pos : 0 < ((krausApply (dualKraus A) 1).det).re := (RCLike.pos_iff.mp hpd.det_pos).1
  have hdet_le := hpd.det_re_le_exp_neg_min_div_six htr
  rw [← dsDist_of_isUnital hun] at hdet_le
  rw [le_div_iff₀ hdet_pos]
  calc Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A *
          ((krausApply (dualKraus A) 1).det).re
      ≤ Real.exp (min (dsDist A) 1 / 6) * operatorCapacity A *
          Real.exp (- min (dsDist A) 1 / 6) :=
        mul_le_mul_of_nonneg_left hdet_le
          (mul_nonneg (Real.exp_pos _).le (operatorCapacity_nonneg A))
    _ = operatorCapacity A *
          (Real.exp (min (dsDist A) 1 / 6) * Real.exp (- min (dsDist A) 1 / 6)) := by ring
    _ = operatorCapacity A := by
        rw [← Real.exp_add]
        have hz : min (dsDist A) 1 / 6 + - min (dsDist A) 1 / 6 = 0 := by ring
        rw [hz, Real.exp_zero, mul_one]

/-! ### Symmetric Variational Formula and Capacity Duality -/

/-- Set of bilinear trace values `((krausApply A X * Y).trace).re` over unit-determinant positive
definite pairs `(X, Y)`. -/
def bilinearCapacitySet (A : ι → Matrix n n ℂ) : Set ℝ :=
  { r : ℝ | ∃ X Y : Matrix n n ℂ,
      X.PosDef ∧ Y.PosDef ∧ X.det = 1 ∧ Y.det = 1 ∧ ((krausApply A X * Y).trace).re = r }

theorem bilinearCapacitySet_def (A : ι → Matrix n n ℂ) :
    bilinearCapacitySet A =
      { r : ℝ | ∃ X Y : Matrix n n ℂ,
          X.PosDef ∧ Y.PosDef ∧ X.det = 1 ∧ Y.det = 1 ∧ ((krausApply A X * Y).trace).re = r } :=
  rfl

@[simp]
theorem bilinearCapacitySet_dualKraus (A : ι → Matrix n n ℂ) :
    bilinearCapacitySet (dualKraus A) = bilinearCapacitySet A := by
  ext r
  constructor
  · rintro ⟨X, Y, hX, hY, hdX, hdY, rfl⟩
    refine ⟨Y, X, hY, hX, hdY, hdX, ?_⟩
    rw [trace_krausApply_mul, trace_mul_comm]
  · rintro ⟨X, Y, hX, hY, hdX, hdY, rfl⟩
    refine ⟨Y, X, hY, hX, hdY, hdX, ?_⟩
    rw [trace_krausApply_mul, dualKraus_dualKraus, trace_mul_comm]

private lemma exists_bilinearCapacitySet_lt_of_not_posDef
    {A : ι → Matrix n n ℂ} {X : Matrix n n ℂ} (hX : X.PosDef) (hdX : X.det = 1)
    (hQ_pd : ¬ (krausApply A X).PosDef) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ bilinearCapacitySet A, r < ε := by
  set N : ℕ := Fintype.card n
  set Q := krausApply A X
  have hQ_psd : Q.PosSemidef := hX.posSemidef.krausApply A
  set μ := hQ_psd.isHermitian.eigenvalues
  set U : Matrix n n ℂ := hQ_psd.isHermitian.eigenvectorUnitary.1
  have hex0 : ∃ i₀ : n, μ i₀ = 0 := by
    by_contra! hall_ne
    have hall_pos : ∀ i, 0 < μ i := fun i ↦
      lt_of_le_of_ne (hQ_psd.eigenvalues_nonneg i) (hall_ne i).symm
    exact hQ_pd (hQ_psd.isHermitian.posDef_iff_eigenvalues_pos.mpr hall_pos)
  obtain ⟨i₀, hi₀⟩ := hex0
  by_cases hN1 : N = 1
  · have hsub : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hQ0 : Q = 0 := by
      have hMeq : Q = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ :=
        spectral_decomp_eq hQ_psd.isHermitian
      have hd0 : diagonal (fun i ↦ (μ i : ℂ)) = 0 := by
        ext i j
        rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, diagonal_apply_eq, hi₀]
        rfl
      rw [hMeq, hd0, Matrix.mul_zero, Matrix.zero_mul]
    exact ⟨0, ⟨X, 1, hX, PosDef.one, hdX, det_one,
      by change ((Q * 1).trace).re = 0; simp [hQ0]⟩, hε⟩
  · set S_sum : ℝ := ∑ i ∈ Finset.univ.erase i₀, μ i
    have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun i _ ↦ hQ_psd.eigenvalues_nonneg i
    set t : ℝ := ε / (2 * (S_sum + 1))
    have ht_pos : 0 < t := div_pos hε (by positivity)
    let w : n → ℝ := fun i ↦ if i = i₀ then t ^ (-((N - 1 : ℕ) : ℝ)) else t
    have hw_pos : ∀ i, 0 < w i := fun i ↦ by
      simp only [w]; split_ifs
      · exact Real.rpow_pos_of_pos ht_pos _
      · exact ht_pos
    let Y : Matrix n n ℂ := U * diagonal (fun i ↦ (w i : ℂ)) * Uᴴ
    have hU'U : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hQ_psd.isHermitian.eigenvectorUnitary
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hQ_psd.isHermitian.eigenvectorUnitary
    have hU'unit : IsUnit Uᴴ := isUnit_iff_exists.mpr ⟨U, hU'U, hUU'⟩
    have hY_pd : Y.PosDef := by
      have hd_pd : (diagonal (fun i ↦ (w i : ℂ))).PosDef := by
        rw [posDef_diagonal_iff]; intro i; rw [RCLike.pos_iff]; exact ⟨hw_pos i, rfl⟩
      simpa [Y, star_eq_conjTranspose] using
        (IsUnit.posDef_star_left_conjugate_iff hU'unit).mpr hd_pd
    have hY_det : Y.det = 1 := by
      have h1 : Y.det = (diagonal (fun i ↦ (w i : ℂ))).det := by
        simp only [Y]
        rw [det_mul, det_mul, mul_comm _ Uᴴ.det, ← mul_assoc, ← det_mul, hU'U, det_one, one_mul]
      rw [h1, det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have herase : ∏ i ∈ Finset.univ.erase i₀, (w i : ℂ) = ((t ^ (N - 1) : ℝ) : ℂ) := by
        have heq : ∀ i ∈ Finset.univ.erase i₀, (w i : ℂ) = (t : ℂ) := fun i hi ↦ by
          simp [w, Finset.ne_of_mem_erase hi]
        rw [Finset.prod_congr rfl heq, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
        norm_cast
      rw [herase]; simp only [w, ↓reduceIte, ← Complex.ofReal_mul]
      rw [← Complex.ofReal_one]; congr 1
      rw [← Real.rpow_natCast t (N - 1), ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
    have htr_QY : ((Q * Y).trace).re = t * S_sum := by
      have hQeq : Q = U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ :=
        spectral_decomp_eq hQ_psd.isHermitian
      have hQY_tr : (Q * Y).trace = ∑ i, ((μ i * w i : ℝ) : ℂ) := by
        rw [hQeq]; simp only [Y]
        calc (U * diagonal (fun i ↦ (μ i : ℂ)) * Uᴴ *
              (U * diagonal (fun i ↦ (w i : ℂ)) * Uᴴ)).trace
            = (U * (diagonal (fun i ↦ (μ i : ℂ)) * (Uᴴ * U) *
                diagonal (fun i ↦ (w i : ℂ))) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (diagonal (fun i ↦ ((μ i * w i : ℝ) : ℂ))).trace := by
              rw [hU'U, Matrix.mul_one, diagonal_mul_diagonal, trace_mul_comm,
                ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
              congr 2; funext i; simp
          _ = ∑ i, ((μ i * w i : ℝ) : ℂ) := trace_diagonal _
      have hre := congrArg Complex.re hQY_tr
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      rw [hre, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀, zero_mul, zero_add]
      have heq : ∀ i ∈ Finset.univ.erase i₀, μ i * w i = t * μ i := fun i hi ↦ by
        simp [w, Finset.ne_of_mem_erase hi, mul_comm]
      rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hstrict : t * S_sum < ε := by
      calc t * S_sum < t * (S_sum + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
        _ = ε / 2 := by simp only [t]; field_simp [(by positivity : (0 : ℝ) < S_sum + 1).ne']
        _ < ε := by linarith
    exact ⟨t * S_sum, ⟨X, Y, hX, hY_pd, hdX, hY_det, htr_QY⟩, hstrict⟩

/-- **Symmetric Bilinear Variational Formula for Operator Capacity**: on a nonempty index type `n`,
`card n * (operatorCapacity A) ^ (1 / card n) = sInf (bilinearCapacitySet A)`. -/
theorem card_mul_operatorCapacity_rpow_eq_sInf [Nonempty n] (A : ι → Matrix n n ℂ) :
    (Fintype.card n : ℝ) * (operatorCapacity A) ^ (1 / (Fintype.card n : ℝ)) =
      sInf (bilinearCapacitySet A) := by
  set N : ℕ := Fintype.card n
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := Fintype.card_ne_zero
  have hne : (bilinearCapacitySet A).Nonempty :=
    ⟨((krausApply A 1 * 1).trace).re, 1, 1, PosDef.one, PosDef.one, det_one, det_one, rfl⟩
  have hlb : ∀ r ∈ bilinearCapacitySet A,
      (N : ℝ) * (operatorCapacity A) ^ (1 / (N : ℝ)) ≤ r := by
    rintro _ ⟨X, Y, hX, hY, hdX, hdY, rfl⟩
    let S := posSemidefSqrt hY.posSemidef
    have hSherm : S.IsHermitian := posSemidefSqrt_isHermitian hY.posSemidef
    have hSS : S * S = Y := posSemidefSqrt_mul_self hY.posSemidef
    let M := S * krausApply A X * Sᴴ
    have hM_psd : M.PosSemidef := (hX.posSemidef.krausApply A).mul_mul_conjTranspose_same S
    have hM_tr : M.trace = (krausApply A X * Y).trace := by
      simp only [M, hSherm.eq]
      rw [trace_mul_comm, ← Matrix.mul_assoc, hSS, trace_mul_comm]
    have hSdet : S.det * S.det = 1 := by rw [← det_mul, hSS, hdY]
    have hM_det : (M.det).re = ((krausApply A X).det).re := by
      simp only [M, hSherm.eq, det_mul]
      calc (S.det * (krausApply A X).det * S.det).re
          = ((S.det * S.det) * (krausApply A X).det).re := by ring_nf
        _ = ((krausApply A X).det).re := by rw [hSdet, one_mul]
    have hcap_le : operatorCapacity A ≤ (M.det).re := by
      rw [hM_det]
      exact operatorCapacity_le_det hX hdX
    have hamgm : (M.det).re ≤ ((M.trace).re / N) ^ N := hM_psd.det_re_le_trace_re_div_card_pow
    have htr_nn : 0 ≤ (M.trace).re / N :=
      div_nonneg (RCLike.nonneg_iff.mp hM_psd.trace_nonneg).1 hN_pos.le
    have h1N_nn : (0 : ℝ) ≤ 1 / (N : ℝ) := div_nonneg zero_le_one hN_pos.le
    have hrpow := Real.rpow_le_rpow (operatorCapacity_nonneg A) (hcap_le.trans hamgm) h1N_nn
    have hcancel : (((M.trace).re / N) ^ N) ^ (1 / (N : ℝ)) = (M.trace).re / N := by
      rw [← Real.rpow_natCast ((M.trace).re / N) N, ← Real.rpow_mul htr_nn]
      have hexp : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [hcancel, hM_tr, le_div_iff₀' hN_pos] at hrpow
    exact hrpow
  have hbdd : BddBelow (bilinearCapacitySet A) :=
    ⟨(N : ℝ) * (operatorCapacity A) ^ (1 / (N : ℝ)), hlb⟩
  refine le_antisymm (le_csInf hne hlb) ?_
  by_contra! hlt
  set gap := sInf (bilinearCapacitySet A) - (N : ℝ) * (operatorCapacity A) ^ (1 / (N : ℝ))
  have hgap_pos : 0 < gap := sub_pos.mpr hlt
  set target_r := (operatorCapacity A) ^ (1 / (N : ℝ)) + gap / (2 * N)
  have htr_gt : (operatorCapacity A) ^ (1 / (N : ℝ)) < target_r := by
    simp only [target_r]
    have h2N : (0 : ℝ) < 2 * N := by positivity
    linarith [div_pos hgap_pos h2N]
  have hpow_gt : operatorCapacity A < target_r ^ N := by
    have hbase_nn : 0 ≤ (operatorCapacity A) ^ (1 / (N : ℝ)) :=
      Real.rpow_nonneg (operatorCapacity_nonneg A) _
    have h1 : ((operatorCapacity A) ^ (1 / (N : ℝ))) ^ N = operatorCapacity A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg A)]
      have hexp : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [← h1]
    exact pow_lt_pow_left₀ htr_gt hbase_nn hN_ne
  obtain ⟨_, ⟨X, hX, hdX, rfl⟩, hd_lt⟩ :=
    exists_lt_of_csInf_lt (operatorCapacitySet_nonempty A) hpow_gt
  set Q := krausApply A X
  have hQ_psd : Q.PosSemidef := hX.posSemidef.krausApply A
  by_cases hQ_pd : Q.PosDef
  · have hd_pos : 0 < (Q.det).re := (RCLike.pos_iff.mp hQ_pd.det_pos).1
    set c : ℝ := ((Q.det).re) ^ (1 / (N : ℝ))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hd_pos _
    have hcpow : c ^ N = (Q.det).re := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
      have hexp : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_one]
    have hc_lt : c < target_r := by
      by_contra! hge
      have htr_nn : 0 ≤ target_r :=
        le_trans (Real.rpow_nonneg (operatorCapacity_nonneg A) _) htr_gt.le
      have := pow_le_pow_left₀ htr_nn hge N
      linarith
    let Y : Matrix n n ℂ := (c : ℂ) • Q⁻¹
    have hY_pd : Y.PosDef := posDef_real_smul_aux (posDef_inv_iff.mpr hQ_pd) hc_pos
    have hQdet_unit : IsUnit Q.det :=
      isUnit_iff_ne_zero.mpr (hQ_pd.posSemidef.posDef_iff_det_ne_zero.mp hQ_pd)
    have hY_det : Y.det = 1 := by
      have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hQdet_unit
      have hdQinv : Q.det * (Q⁻¹).det = 1 := by rw [← det_mul, hQQ, det_one]
      rw [hQ_psd.det_eq_ofReal_re] at hdQinv
      simp only [Y, det_smul]
      have h1 : ((c : ℂ) ^ N) = ((Q.det).re : ℂ) := by
        norm_cast
      simpa [N, h1] using hdQinv
    have htr_QY : ((Q * Y).trace).re = (N : ℝ) * c := by
      have hQY : Q * Y = (c : ℂ) • (1 : Matrix n n ℂ) := by
        simp only [Y, Matrix.mul_smul, mul_nonsing_inv Q hQdet_unit]
      rw [hQY, trace_smul]
      simp [N, mul_comm]
    have hmem : (N : ℝ) * c ∈ bilinearCapacitySet A :=
      ⟨X, Y, hX, hY_pd, hdX, hY_det, htr_QY⟩
    have hle_inf := csInf_le hbdd hmem
    have hstrict : (N : ℝ) * c < sInf (bilinearCapacitySet A) := by
      calc (N : ℝ) * c < (N : ℝ) * target_r := mul_lt_mul_of_pos_left hc_lt hN_pos
        _ = (N : ℝ) * (operatorCapacity A) ^ (1 / (N : ℝ)) + gap / 2 := by
            simp only [target_r]; field_simp [hN_pos.ne']
        _ < sInf (bilinearCapacitySet A) := by simp only [gap]; linarith
    linarith
  · have hQdet0 : (Q.det).re = 0 := by
      have hnn := (RCLike.nonneg_iff.mp hQ_psd.det_nonneg).1
      refine le_antisymm ?_ hnn
      by_contra! hpos
      have hne : Q.det ≠ 0 := by
        intro h0; rw [h0] at hpos; simp at hpos
      exact hQ_pd (hQ_psd.posDef_iff_det_ne_zero.mpr hne)
    have hcap0 : operatorCapacity A = 0 :=
      le_antisymm (hQdet0 ▸ operatorCapacity_le_det hX hdX) (operatorCapacity_nonneg A)
    have hinf_pos : 0 < sInf (bilinearCapacitySet A) := by
      have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hN_pos
      have hr0 : (operatorCapacity A) ^ (1 / (N : ℝ)) = 0 := by
        rw [hcap0, Real.zero_rpow h1N_pos.ne']
      simp only [gap, hr0, mul_zero, sub_zero] at hgap_pos
      exact hgap_pos
    obtain ⟨r, hr_mem, hr_lt⟩ :=
      exists_bilinearCapacitySet_lt_of_not_posDef hX hdX hQ_pd hinf_pos
    linarith [csInf_le hbdd hr_mem]

/-- **Hilbert--Schmidt Duality of Capacity**: $\mathrm{cap}(T_A^*) = \mathrm{cap}(T_A)$. -/
theorem operatorCapacity_dualKraus (A : ι → Matrix n n ℂ) :
    operatorCapacity (dualKraus A) = operatorCapacity A := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have h1 : ∀ B : ι → Matrix n n ℂ, operatorCapacitySet B = {1} := fun B ↦ by
      ext r
      constructor
      · rintro ⟨X, _, _, rfl⟩; simp
      · rintro rfl; exact ⟨1, PosDef.one, det_one, by simp⟩
    simp [operatorCapacity, h1]
  · set N := Fintype.card n
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
    have h1 := card_mul_operatorCapacity_rpow_eq_sInf (dualKraus A)
    have h2 := card_mul_operatorCapacity_rpow_eq_sInf A
    rw [bilinearCapacitySet_dualKraus, ← h2] at h1
    have hrpow_eq : (operatorCapacity (dualKraus A)) ^ (1 / (N : ℝ)) =
        (operatorCapacity A) ^ (1 / (N : ℝ)) :=
      mul_left_cancel₀ hN_pos.ne' h1
    have hpow := congrArg (fun x : ℝ ↦ x ^ N) hrpow_eq
    have hc1 : ((operatorCapacity (dualKraus A)) ^ (1 / (N : ℝ))) ^ N =
        operatorCapacity (dualKraus A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg _)]
      have hexp : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_one]
    have hc2 : ((operatorCapacity A) ^ (1 / (N : ℝ))) ^ N = operatorCapacity A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (operatorCapacity_nonneg _)]
      have hexp : (1 / (N : ℝ)) * (N : ℝ) = 1 := by field_simp [hN_pos.ne']
      rw [hexp, Real.rpow_one]
    rwa [hc1, hc2] at hpow

end CapacityCore

end Matrix
