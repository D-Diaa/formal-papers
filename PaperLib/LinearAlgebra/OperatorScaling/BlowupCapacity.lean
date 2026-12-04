/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.OperatorScaling.SpectralNorm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Blow-Up Capacity Bounds, Null-Cone Vanishing, and Rational Conditioning

Analytical, invariant-theoretic, and rational bit-complexity foundations for operator capacity:
- Loewner determinant monotonicity `PosDef.det_re_le_det_re_of_sub_posSemidef`.
- Complex matrix Kronecker Cauchy--Schwarz inequality `trace_sum_kronecker_mul_conjTranspose_le`.
- Universal capacity lower bound from a nonvanishing Kronecker blow-up determinant
  `operatorCapacity_ge_of_blowup_det_ne_zero`.
- Left-right $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$ orbit-closure null-cone
  `InLeftRightNullCone`, invariance of Kronecker blow-up determinants, 1-parameter subgroup
  degeneration `inLeftRightNullCone_of_isRankDecreasingKraus`, and capacity vanishing
  `operatorCapacity_eq_zero_of_inLeftRightNullCone` and
  `operatorCapacity_eq_zero_of_isRankDecreasingKraus`.
- Dimension-controlled rational bit-complexity determinant lower bound `ratKraus_det_re_ge`
  (independent of the number of Kraus operators $m$) and spectral conditioning envelope
  `hasKrausSpectralEnvelope_ratKraus`.

## Main declarations

- `PosDef.det_re_le_det_re_of_sub_posSemidef`, `trace_sum_kronecker_mul_conjTranspose_le`,
  `operatorCapacity_ge_of_blowup_det_ne_zero`, `InLeftRightNullCone`,
  `IsLeftRightInvariantPoly`, `InAlgLeftRightNullCone`,
  `det_sum_kronecker_scaleKraus_eq`, `operatorCapacity_eq_zero_of_inLeftRightNullCone`,
  `det_sum_kronecker_eq_zero_of_inLeftRightNullCone`,
  `inLeftRightNullCone_of_isRankDecreasingKraus`.
-/

@[expose] public section

open scoped Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

section BlowupAndLoewner

/-- **Loewner Determinant Monotonicity**: if $0 \prec P$ and $Q - P \succeq 0$, then $Q \succ 0$
and $\det(P) \le \det(Q)$. -/
theorem PosDef.det_re_le_det_re_of_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosDef) (hQP : (Q - P).PosSemidef) :
    Q.PosDef ∧ P.det.re ≤ Q.det.re := by
  have hQ_pd : Q.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hsum : Q = (Q - P) + P := (sub_add_cancel Q P).symm
      rw [hsum]
      exact hQP.isHermitian.add hP.isHermitian
    · have hp := RCLike.pos_iff.mp (hP.dotProduct_mulVec_pos hx)
      have hqp := RCLike.nonneg_iff.mp (hQP.dotProduct_mulVec_nonneg x)
      rw [RCLike.re_to_complex, RCLike.im_to_complex] at hp hqp
      have hsplit : star x ⬝ᵥ (Q *ᵥ x) =
          star x ⬝ᵥ ((Q - P) *ᵥ x) + star x ⬝ᵥ (P *ᵥ x) := by
        rw [← dotProduct_add, ← add_mulVec, sub_add_cancel]
      rw [hsplit, RCLike.pos_iff, RCLike.re_to_complex, RCLike.im_to_complex,
        Complex.add_re, Complex.add_im]
      exact ⟨by linarith [hp.1, hqp.1], by linarith [hp.2, hqp.2]⟩
  refine ⟨hQ_pd, ?_⟩
  rcases isEmpty_or_nonempty n with _ | _
  · simp [det_isEmpty]
  · set R := hermitianInvSqrt P
    have hR_herm : R.IsHermitian := hP.isHermitian_hermitianInvSqrt
    have hP_det_pos : 0 < P.det.re := by simpa using (RCLike.pos_iff.mp hP.det_pos).1
    have hRPR : R * P * Rᴴ = 1 := by
      have heq : R = (posSemidefSqrt hP.posSemidef)⁻¹ := by
        have hR_eq : R = hermitianInvSqrt P := rfl
        rw [hR_eq, hermitianInvSqrt_def]
        split_ifs with h
        · rfl
        · exact absurd hP.posSemidef h
      have hS := posSemidefSqrt_mul_self hP.posSemidef
      have hdetS : IsUnit (posSemidefSqrt hP.posSemidef).det :=
        isUnit_iff_ne_zero.mpr fun h0 ↦ by
          have : P.det = 0 := by rw [← hS, det_mul, h0, zero_mul]
          simp [this] at hP_det_pos
      rw [hR_herm.eq, heq]
      conv_lhs => enter [1, 2]; rw [← hS]
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdetS, Matrix.one_mul, mul_nonsing_inv _ hdetS]
    have hconj_psd : (R * Q * Rᴴ - ((1 : ℝ) : ℂ) • 1).PosSemidef := by
      have h1 : R * (Q - P) * Rᴴ = R * Q * Rᴴ - ((1 : ℝ) : ℂ) • 1 := by
        simp [Matrix.mul_sub, Matrix.sub_mul, hRPR]
      rw [← h1]
      exact hQP.mul_mul_conjTranspose_same R
    have hRQR_herm : (R * Q * Rᴴ).IsHermitian :=
      (hQ_pd.posSemidef.mul_mul_conjTranspose_same R).isHermitian
    have hmin1 : 1 ≤ hRQR_herm.minEigenvalue :=
      (posSemidef_sub_smul_one_iff_le_minEigenvalue hRQR_herm).mp hconj_psd
    have hRQR_pd : (R * Q * Rᴴ).PosDef :=
      hRQR_herm.posDef_of_minEigenvalue_pos (zero_lt_one.trans_le hmin1)
    have hdet_ge1 : 1 ≤ (R * Q * Rᴴ).det.re := by
      have heig : (R * Q * Rᴴ).det.re = ∏ i : n, hRQR_herm.eigenvalues i := by
        have h := hRQR_herm.det_eq_prod_eigenvalues
        have hcast : (∏ i : n, ((hRQR_herm.eigenvalues i : ℝ) : ℂ)) =
            ((∏ i : n, hRQR_herm.eigenvalues i : ℝ) : ℂ) :=
          (Complex.ofReal_prod Finset.univ hRQR_herm.eigenvalues).symm
        rw [hRQR_pd.posSemidef.det_eq_ofReal_re] at h
        exact Complex.ofReal_injective (h.trans hcast)
      rw [heig]
      exact Finset.prod_induction _ (fun x ↦ 1 ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun i _ ↦ hmin1.trans (hRQR_herm.minEigenvalue_le_eigenvalues i)
    have hR_prod : ‖R.det‖ ^ 2 * P.det.re = 1 := by
      have hd := congrArg Matrix.det hRPR
      rw [det_mul, det_mul, det_conjTranspose, det_one, hP.posSemidef.det_eq_ofReal_re,
        Complex.star_def] at hd
      have hre : (((‖R.det‖ ^ 2 * P.det.re : ℝ) : ℂ)) = 1 := by
        calc (((‖R.det‖ ^ 2 * P.det.re : ℝ) : ℂ))
            = ((starRingEnd ℂ) R.det * R.det) * (P.det.re : ℂ) := by
                rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          _ = R.det * (P.det.re : ℂ) * (starRingEnd ℂ) R.det := by ring
          _ = 1 := hd
      exact_mod_cast hre
    have hQ_prod : (R * Q * Rᴴ).det.re = ‖R.det‖ ^ 2 * Q.det.re := by
      have hd : (R * Q * Rᴴ).det = (((‖R.det‖ ^ 2 * Q.det.re : ℝ) : ℂ)) := by
        rw [det_mul, det_mul, det_conjTranspose, hQ_pd.posSemidef.det_eq_ofReal_re,
          Complex.star_def]
        calc R.det * (Q.det.re : ℂ) * (starRingEnd ℂ) R.det
            = ((starRingEnd ℂ) R.det * R.det) * (Q.det.re : ℂ) := by ring
          _ = (((‖R.det‖ ^ 2 * Q.det.re : ℝ) : ℂ)) := by
              rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
      rw [hd, Complex.ofReal_re]
    rw [hQ_prod, ← hR_prod] at hdet_ge1
    have hR_pos : 0 < ‖R.det‖ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left hdet_ge1 hR_pos

/-! ### Matrix Kronecker Cauchy--Schwarz Inequality -/

/-- **Matrix Kronecker Cauchy--Schwarz Inequality**: for complex matrix families
`C : ι → Matrix d₁ d₁ ℂ` and `D : ι → Matrix d₂ d₂ ℂ`,
$\mathrm{tr}[(\sum_i C_i \otimes D_i)(\sum_j C_j^\dagger \otimes D_j^\dagger)] \le
\mathrm{tr}(\sum_i C_i C_i^\dagger) \cdot \mathrm{tr}(\sum_j D_j D_j^\dagger)$. -/
theorem trace_sum_kronecker_mul_conjTranspose_le {ι d₁ d₂ : Type*}
    [Fintype ι] [Fintype d₁] [Fintype d₂]
    (C : ι → Matrix d₁ d₁ ℂ) (D : ι → Matrix d₂ d₂ ℂ) :
    (((∑ i, C i ⊗ₖ D i) * (∑ j, (C j)ᴴ ⊗ₖ (D j)ᴴ)).trace).re ≤
      (((∑ i, C i * (C i)ᴴ).trace).re) * (((∑ j, D j * (D j)ᴴ).trace).re) := by
  let B : ι → Matrix d₂ d₂ ℂ := fun k ↦ (D k).map star
  have hB_tr_pair : ∀ i j, (B j * (B i)ᴴ).trace = (D i * (D j)ᴴ).trace := fun i j ↦ by
    rw [Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [B, mul_comm]
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι,
      (((C i ⊗ₖ B j - C j ⊗ₖ B i) * (C i ⊗ₖ B j - C j ⊗ₖ B i)ᴴ).trace).re := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    have hpsd : ((C i ⊗ₖ B j - C j ⊗ₖ B i) * (C i ⊗ₖ B j - C j ⊗ₖ B i)ᴴ).PosSemidef :=
      posSemidef_self_mul_conjTranspose _
    exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1
  have hterm : ∀ i j : ι,
      (((C i ⊗ₖ B j - C j ⊗ₖ B i) * (C i ⊗ₖ B j - C j ⊗ₖ B i)ᴴ).trace).re =
        ((C i * (C i)ᴴ).trace).re * ((D j * (D j)ᴴ).trace).re +
        ((C j * (C j)ᴴ).trace).re * ((D i * (D i)ᴴ).trace).re -
        (((C i * (C j)ᴴ).trace * (D i * (D j)ᴴ).trace).re +
         ((C j * (C i)ᴴ).trace * (D j * (D i)ᴴ).trace).re) := fun i j ↦ by
    have hexp : (C i ⊗ₖ B j - C j ⊗ₖ B i) * (C i ⊗ₖ B j - C j ⊗ₖ B i)ᴴ =
        (C i * (C i)ᴴ) ⊗ₖ (B j * (B j)ᴴ) + (C j * (C j)ᴴ) ⊗ₖ (B i * (B i)ᴴ) -
        ((C i * (C j)ᴴ) ⊗ₖ (B j * (B i)ᴴ) + (C j * (C i)ᴴ) ⊗ₖ (B i * (B j)ᴴ)) := by
      rw [conjTranspose_sub, conjTranspose_kronecker, conjTranspose_kronecker,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      simp only [← mul_kronecker_mul]
      abel
    have hCi_im : ((C i * (C i)ᴴ).trace).im = 0 :=
      by simpa using (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (C i)).trace_nonneg).2
    have hCj_im : ((C j * (C j)ᴴ).trace).im = 0 :=
      by simpa using (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (C j)).trace_nonneg).2
    have hDi_im : ((D i * (D i)ᴴ).trace).im = 0 :=
      by simpa using (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (D i)).trace_nonneg).2
    have hDj_im : ((D j * (D j)ᴴ).trace).im = 0 :=
      by simpa using (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (D j)).trace_nonneg).2
    rw [hexp, trace_sub, trace_add, trace_add,
      trace_kronecker, trace_kronecker, trace_kronecker, trace_kronecker,
      hB_tr_pair j j, hB_tr_pair i i, hB_tr_pair i j, hB_tr_pair j i]
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hCi_im, hCj_im, hDi_im, hDj_im]
  simp_rw [hterm] at hnonneg
  have hlhs : (((∑ i, C i ⊗ₖ D i) * (∑ j, (C j)ᴴ ⊗ₖ (D j)ᴴ)).trace).re =
      ∑ i : ι, ∑ j : ι, ((C i * (C j)ᴴ).trace * (D i * (D j)ᴴ).trace).re := by
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_kronecker_mul, trace_kronecker]
  have hrhs : (((∑ i, C i * (C i)ᴴ).trace).re) * (((∑ j, D j * (D j)ᴴ).trace).re) =
      ∑ i : ι, ∑ j : ι, ((C i * (C i)ᴴ).trace).re * ((D j * (D j)ᴴ).trace).re := by
    rw [Matrix.trace_sum, Matrix.trace_sum, Complex.re_sum, Complex.re_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hcomm1 : (∑ i : ι, ∑ j : ι, ((C j * (C j)ᴴ).trace).re * ((D i * (D i)ᴴ).trace).re) =
      ∑ i : ι, ∑ j : ι, ((C i * (C i)ᴴ).trace).re * ((D j * (D j)ᴴ).trace).re := by
    rw [Finset.sum_comm]
  have hcomm2 : (∑ i : ι, ∑ j : ι, ((C j * (C i)ᴴ).trace * (D j * (D i)ᴴ).trace).re) =
      ∑ i : ι, ∑ j : ι, ((C i * (C j)ᴴ).trace * (D i * (D j)ᴴ).trace).re := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hnonneg
  linarith

/-! ### Universal Capacity Lower Bound from Kronecker Blow-Up Determinant -/

private lemma posDef_krausApply_of_blowup_det_ne_zero {ι n d : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] [Nonempty d]
    {A : ι → Matrix n n ℂ} {D : ι → Matrix d d ℂ} {X : Matrix n n ℂ}
    (hdet : (∑ i, D i ⊗ₖ A i).det ≠ 0) (hX : X.PosDef) (hdetX : X.det = 1) :
    (krausApply A X).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨(hX.posSemidef.krausApply A).isHermitian, fun v hv ↦ ?_⟩
  have hnn := RCLike.nonneg_iff.mp ((hX.posSemidef.krausApply A).dotProduct_mulVec_nonneg v)
  by_contra hnot_pos
  have hre_le : (star v ⬝ᵥ (krausApply A X *ᵥ v)).re ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact hnot_pos (RCLike.pos_iff.mpr ⟨hgt, hnn.2⟩)
  have hzero : star v ⬝ᵥ (krausApply A X *ᵥ v) = 0 :=
    Complex.ext (le_antisymm hre_le hnn.1) hnn.2
  set S := posSemidefSqrt hX.posSemidef
  have hSS : S * S = X := posSemidefSqrt_mul_self hX.posSemidef
  have hS_herm : Sᴴ = S := (posSemidefSqrt_isHermitian hX.posSemidef).eq
  have hS_det : IsUnit S.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have : X.det = 0 := by rw [← hSS, det_mul, h0, zero_mul]
    rw [hdetX] at this; exact one_ne_zero this
  have hAv_zero : ∀ i : ι, (A i)ᴴ *ᵥ v = 0 := by
    have hB_eq : krausApply A X = krausApply (fun i ↦ A i * S) 1 := by
      rw [krausApply_def, krausApply_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_one, conjTranspose_mul, hS_herm]
      calc A i * X * (A i)ᴴ = A i * (S * S) * (A i)ᴴ := by rw [hSS]
        _ = A i * S * (S * (A i)ᴴ) := by simp only [Matrix.mul_assoc]
    have hkv0 : krausApply (fun i ↦ A i * S) 1 *ᵥ v = 0 := by
      have hx0 : krausApply A X *ᵥ v = 0 :=
        (hX.posSemidef.krausApply A).dotProduct_mulVec_zero_iff.mp hzero
      rwa [← hB_eq]
    have hall := (mulVec_krausApply_one_eq_zero_iff (fun i ↦ A i * S) v).mp hkv0
    intro i
    have hi := hall i
    rw [conjTranspose_mul, hS_herm, ← Matrix.mulVec_mulVec] at hi
    have hmul : S⁻¹ *ᵥ (S *ᵥ ((A i)ᴴ *ᵥ v)) = 0 := by rw [hi, mulVec_zero]
    have hassoc : S⁻¹ *ᵥ (S *ᵥ ((A i)ᴴ *ᵥ v)) = (S⁻¹ * S) *ᵥ ((A i)ᴴ *ᵥ v) :=
      Matrix.mulVec_mulVec ((A i)ᴴ *ᵥ v) S⁻¹ S
    rwa [hassoc, nonsing_inv_mul _ hS_det, one_mulVec] at hmul
  obtain ⟨u₀⟩ := ‹Nonempty d›
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  let w : d × n → ℂ := fun p ↦ if p.1 = u₀ then v p.2 else 0
  have hw_ne : w ≠ 0 := by
    intro hw0
    have : w (u₀, j₀) = 0 := congrFun hw0 (u₀, j₀)
    simp only [w, ↓reduceIte] at this
    exact hj₀ this
  have hw_ker : (∑ i, D i ⊗ₖ A i)ᴴ *ᵥ w = 0 := by
    ext ⟨u, l⟩
    simp only [Pi.zero_apply, conjTranspose_sum, sum_mulVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [conjTranspose_kronecker]
    have hterm : ((D i)ᴴ ⊗ₖ (A i)ᴴ *ᵥ w) (u, l) =
        (D i)ᴴ u u₀ * ((A i)ᴴ *ᵥ v) l := by
      simp only [mulVec, dotProduct, kroneckerMap_apply, w]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u₀]
      · simp only [↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
      · intro x _ hxu
        exact Finset.sum_eq_zero fun k _ ↦ by simp [hxu]
      · intro hu₀
        exact absurd (Finset.mem_univ u₀) hu₀
    rw [hterm, hAv_zero i, Pi.zero_apply, mul_zero]
  have hdet_conj : (∑ i, D i ⊗ₖ A i)ᴴ.det ≠ 0 := by
    rw [det_conjTranspose]
    exact star_ne_zero.mpr hdet
  exact hw_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet_conj hw_ker)

/-- **Universal Blow-Up Capacity Lower Bound**: if `D : ι → Matrix d d ℂ` (`[Nonempty d]`,
`[Nonempty n]`) satisfies `(∑ i, D i ⊗ₖ A i).det ≠ 0` and
`((∑ i, D i * (D i)ᴴ).trace).re ≤ B * Fintype.card d` (`0 < B`), then
`‖(∑ i, D i ⊗ₖ A i).det‖ ^ (2 / (Fintype.card d : ℝ)) / B ^ Fintype.card n ≤ operatorCapacity A`. -/
theorem operatorCapacity_ge_of_blowup_det_ne_zero {ι n d : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] [Nonempty d] [Nonempty n]
    {A : ι → Matrix n n ℂ} {D : ι → Matrix d d ℂ} {B : ℝ}
    (hdet : (∑ i, D i ⊗ₖ A i).det ≠ 0)
    (hB_pos : 0 < B)
    (hD_tr : ((∑ i, D i * (D i)ᴴ).trace).re ≤ B * (Fintype.card d : ℝ)) :
    ‖(∑ i, D i ⊗ₖ A i).det‖ ^ (2 / (Fintype.card d : ℝ)) / B ^ Fintype.card n ≤
      operatorCapacity A := by
  set c0 : ℝ := ‖(∑ i, D i ⊗ₖ A i).det‖
  have hc0_pos : 0 < c0 := norm_pos_iff.mpr hdet
  have hd_pos : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_csInf (operatorCapacitySet_nonempty A) ?_
  rintro _ ⟨X, hX, hdetX, rfl⟩
  have hTX_pd : (krausApply A X).PosDef := posDef_krausApply_of_blowup_det_ne_zero hdet hX hdetX
  set L := hermitianInvSqrt (krausApply A X)
  set R := posSemidefSqrt hX.posSemidef
  have hL_herm : Lᴴ = L := hTX_pd.isHermitian_hermitianInvSqrt.eq
  have hR_herm : Rᴴ = R := (posSemidefSqrt_isHermitian hX.posSemidef).eq
  have hRR : R * R = X := posSemidefSqrt_mul_self hX.posSemidef
  let C : ι → Matrix n n ℂ := fun i ↦ L * A i * R
  have hsumC : ∑ i, C i * (C i)ᴴ = L * krausApply A X * Lᴴ := by
    rw [krausApply_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [C, conjTranspose_mul, hR_herm, Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc R R, hRR]
  have hTC_one : ∑ i, C i * (C i)ᴴ = 1 := by
    rw [hsumC]
    have heqL : L = (posSemidefSqrt hTX_pd.posSemidef)⁻¹ := by
      have hL_eq : L = hermitianInvSqrt (krausApply A X) := rfl
      rw [hL_eq, hermitianInvSqrt_def]
      split_ifs with h
      · rfl
      · exact absurd hTX_pd.posSemidef h
    have hS := posSemidefSqrt_mul_self hTX_pd.posSemidef
    have hTX_pos : 0 < (krausApply A X).det.re :=
      by simpa using (RCLike.pos_iff.mp hTX_pd.det_pos).1
    have hdetS : IsUnit (posSemidefSqrt hTX_pd.posSemidef).det :=
      isUnit_iff_ne_zero.mpr fun h0 ↦ by
        have : (krausApply A X).det = 0 := by rw [← hS, det_mul, h0, zero_mul]
        simp [this] at hTX_pos
    rw [hL_herm, heqL]
    conv_lhs => enter [1, 2]; rw [← hS]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdetS, Matrix.one_mul, mul_nonsing_inv _ hdetS]
  let Y : Matrix (d × n) (d × n) ℂ := ∑ i, D i ⊗ₖ C i
  have hY_fac : Y = ((1 : Matrix d d ℂ) ⊗ₖ L) * (∑ i, D i ⊗ₖ A i) *
      ((1 : Matrix d d ℂ) ⊗ₖ R) := by
    simp only [Y, C, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hL_det_sq : ‖L.det‖ ^ 2 = ((krausApply A X).det.re)⁻¹ := by
    have hd : (L * krausApply A X * Lᴴ).det = 1 := by rw [← hsumC, hTC_one, det_one]
    rw [det_mul, det_mul, det_conjTranspose, hTX_pd.posSemidef.det_eq_ofReal_re,
      Complex.star_def] at hd
    have hre : ‖L.det‖ ^ 2 * (krausApply A X).det.re = 1 := by
      have hc : (((‖L.det‖ ^ 2 * (krausApply A X).det.re : ℝ) : ℂ)) = 1 := by
        calc (((‖L.det‖ ^ 2 * (krausApply A X).det.re : ℝ) : ℂ))
            = ((starRingEnd ℂ) L.det * L.det) * ((krausApply A X).det.re : ℂ) := by
                rw [Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          _ = L.det * ((krausApply A X).det.re : ℂ) * (starRingEnd ℂ) L.det := by ring
          _ = 1 := hd
      exact_mod_cast hc
    exact eq_inv_of_mul_eq_one_left hre
  have hR_det_sq : ‖R.det‖ ^ 2 = 1 := by
    have hd := congrArg Matrix.det hRR
    rw [det_mul, hdetX] at hd
    have hc := congrArg Complex.normSq hd
    rw [map_mul, Complex.normSq_one, Complex.normSq_eq_norm_sq] at hc
    nlinarith [sq_nonneg (‖R.det‖ ^ 2 - 1)]
  have hY_det : (Y * Yᴴ).det.re =
      c0 ^ 2 * (((krausApply A X).det.re)⁻¹) ^ Fintype.card d := by
    have hdY : Y.det = L.det ^ Fintype.card d * (∑ i, D i ⊗ₖ A i).det *
        R.det ^ Fintype.card d := by
      rw [hY_fac, det_mul, det_mul, det_kronecker, det_kronecker, det_one]
      simp only [one_pow, one_mul]
    have hYY : (Y * Yᴴ).det = ((‖Y.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hYY, Complex.ofReal_re, hdY, norm_mul, norm_mul, norm_pow, norm_pow]
    calc (‖L.det‖ ^ Fintype.card d * c0 * ‖R.det‖ ^ Fintype.card d) ^ 2
        = c0 ^ 2 * (‖L.det‖ ^ 2) ^ Fintype.card d * (‖R.det‖ ^ 2) ^ Fintype.card d := by ring
      _ = c0 ^ 2 * (((krausApply A X).det.re)⁻¹) ^ Fintype.card d := by
          rw [hL_det_sq, hR_det_sq, one_pow, mul_one]
  have hY_tr : ((Y * Yᴴ).trace).re ≤ B * Fintype.card d * Fintype.card n := by
    have hyh : Yᴴ = ∑ j, (D j)ᴴ ⊗ₖ (C j)ᴴ := by
      simp [Y, conjTranspose_sum, conjTranspose_kronecker]
    have hcs := trace_sum_kronecker_mul_conjTranspose_le D C
    rw [← hyh] at hcs
    have hC_tr : ((∑ j, C j * (C j)ᴴ).trace).re = Fintype.card n := by
      rw [hTC_one, trace_one]; simp
    rw [hC_tr] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hD_tr hn_pos.le)
  have hYY_psd : (Y * Yᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Y
  have hamgm := hYY_psd.det_re_le_trace_re_div_card_pow
  rw [Fintype.card_prod, Nat.cast_mul, hY_det] at hamgm
  have hquot_le : ((Y * Yᴴ).trace).re / ((Fintype.card d : ℝ) * Fintype.card n) ≤ B := by
    rw [div_le_iff₀ (mul_pos hd_pos hn_pos)]; linarith
  have htr_nn : 0 ≤ ((Y * Yᴴ).trace).re / ((Fintype.card d : ℝ) * Fintype.card n) :=
    div_nonneg (by simpa using (RCLike.nonneg_iff.mp hYY_psd.trace_nonneg).1)
      (mul_pos hd_pos hn_pos).le
  have hpow_le : c0 ^ 2 * (((krausApply A X).det.re)⁻¹) ^ Fintype.card d ≤
      (B ^ Fintype.card n) ^ Fintype.card d := by
    refine hamgm.trans ?_
    rw [← pow_mul, mul_comm (Fintype.card n) (Fintype.card d)]
    exact pow_le_pow_left₀ htr_nn hquot_le _
  have hTX_pos : 0 < (krausApply A X).det.re :=
    by simpa using (RCLike.pos_iff.mp hTX_pd.det_pos).1
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_le
    (div_nonneg zero_le_one hd_pos.le : (0 : ℝ) ≤ 1 / Fintype.card d)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast c0 2, Nat.cast_ofNat, ← Real.rpow_mul hc0_pos.le,
    ← Real.rpow_natCast (((krausApply A X).det.re)⁻¹) (Fintype.card d),
    ← Real.rpow_mul (inv_nonneg.mpr hTX_pos.le),
    ← Real.rpow_natCast (B ^ Fintype.card n) (Fintype.card d),
    ← Real.rpow_mul (by positivity)] at hrpow
  have hexp1 : (2 : ℝ) * (1 / (Fintype.card d : ℝ)) = 2 / (Fintype.card d : ℝ) := mul_one_div _ _
  have hexp2 : (Fintype.card d : ℝ) * (1 / (Fintype.card d : ℝ)) = 1 :=
    mul_one_div_cancel hd_pos.ne'
  rw [hexp1, hexp2, Real.rpow_one, Real.rpow_one] at hrpow
  rw [div_le_iff₀ (pow_pos hB_pos _)]
  have hm := mul_le_mul_of_nonneg_right hrpow hTX_pos.le
  rwa [mul_assoc, inv_mul_cancel₀ hTX_pos.ne', mul_one, mul_comm] at hm

/-! ### Left-Right $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$ Null-Cone -/

/-- Membership of a matrix tuple `A : ι → Matrix n n ℂ` in the Euclidean closure of the
$\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$-orbit
$\{(B A_i C)_i \mid \det B = \det C = 1\} \ni 0$. -/
def InLeftRightNullCone {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ B C : Matrix n n ℂ, B.det = 1 ∧ C.det = 1 ∧ ∀ i k l, ‖(B * A i * C) k l‖ < ε

/-- Unfolding theorem for `InLeftRightNullCone`. -/
theorem inLeftRightNullCone_def {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) :
    InLeftRightNullCone A ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ B C : Matrix n n ℂ, B.det = 1 ∧ C.det = 1 ∧ ∀ i k l, ‖(B * A i * C) k l‖ < ε :=
  Iff.rfl

/-- Left-right $\mathrm{SL}_n(F) \times \mathrm{SL}_n(F)$-invariance of a multivariate
polynomial `P` in the matrix-entry variables `ι × n × n`. -/
def IsLeftRightInvariantPoly {ι n F : Type*} [Fintype n] [DecidableEq n] [CommRing F]
    (P : MvPolynomial (ι × n × n) F) : Prop :=
  ∀ B C : Matrix n n F, B.det = 1 → C.det = 1 → ∀ Y : ι → Matrix n n F,
    MvPolynomial.eval (fun q ↦ (B * Y q.1 * C) q.2.1 q.2.2) P =
      MvPolynomial.eval (fun q ↦ Y q.1 q.2.1 q.2.2) P

/-- Unfolding theorem for `IsLeftRightInvariantPoly`. -/
theorem isLeftRightInvariantPoly_def {ι n F : Type*} [Fintype n] [DecidableEq n] [CommRing F]
    (P : MvPolynomial (ι × n × n) F) :
    IsLeftRightInvariantPoly P ↔
      ∀ B C : Matrix n n F, B.det = 1 → C.det = 1 → ∀ Y : ι → Matrix n n F,
        MvPolynomial.eval (fun q ↦ (B * Y q.1 * C) q.2.1 q.2.2) P =
          MvPolynomial.eval (fun q ↦ Y q.1 q.2.1 q.2.2) P :=
  Iff.rfl

/-- Algebraic membership of `A : ι → Matrix n n F` in the left-right
$\mathrm{SL}_n(F) \times \mathrm{SL}_n(F)$ null-cone: every positive-degree homogeneous
$\mathrm{SL}_n(F) \times \mathrm{SL}_n(F)$-invariant polynomial in the matrix entries vanishes
at `A`. -/
def InAlgLeftRightNullCone {ι n F : Type*} [Fintype n] [DecidableEq n] [CommRing F]
    (A : ι → Matrix n n F) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ P : MvPolynomial (ι × n × n) F,
    P.IsHomogeneous d → IsLeftRightInvariantPoly P →
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P = 0

/-- Unfolding theorem for `InAlgLeftRightNullCone`. -/
theorem inAlgLeftRightNullCone_def {ι n F : Type*} [Fintype n] [DecidableEq n] [CommRing F]
    (A : ι → Matrix n n F) :
    InAlgLeftRightNullCone A ↔
      ∀ d : ℕ, 1 ≤ d → ∀ P : MvPolynomial (ι × n × n) F,
        P.IsHomogeneous d → IsLeftRightInvariantPoly P →
          MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) P = 0 :=
  Iff.rfl

/-- Every Kronecker blow-up determinant $\det(\sum_i D_i \otimes A_i)$ is an
$\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$-invariant polynomial in $A$. -/
theorem det_sum_kronecker_scaleKraus_eq {ι n d : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
    (D : ι → Matrix d d ℂ) (A : ι → Matrix n n ℂ)
    {B C : Matrix n n ℂ} (hB : B.det = 1) (hC : C.det = 1) :
    (∑ i, D i ⊗ₖ scaleKraus B C A i).det = (∑ i, D i ⊗ₖ A i).det := by
  have hfac : (∑ i, D i ⊗ₖ scaleKraus B C A i) =
      ((1 : Matrix d d ℂ) ⊗ₖ B) * (∑ i, D i ⊗ₖ A i) * ((1 : Matrix d d ℂ) ⊗ₖ C) := by
    rw [scaleKraus_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hfac, det_mul, det_mul, det_kronecker, det_kronecker, det_one, hB, hC]
  simp only [one_pow, one_mul, mul_one]

/-- Every tuple in the $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$ null-cone
(`[Nonempty n]`) has `operatorCapacity A = 0`. -/
theorem operatorCapacity_eq_zero_of_inLeftRightNullCone {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ι → Matrix n n ℂ} (hnc : InLeftRightNullCone A) :
    operatorCapacity A = 0 := by
  refine le_antisymm ?_ (operatorCapacity_nonneg A)
  by_contra hgt
  push Not at hgt
  have hn_pos : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set c_cap := operatorCapacity A
  set δ : ℝ := Real.sqrt ((c_cap / 2) ^ (1 / (Fintype.card n : ℝ)) /
    ((Fintype.card ι : ℝ) * Fintype.card n + 1))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (by positivity))
  obtain ⟨B, C, hBdet, hCdet, hentry⟩ := hnc δ hδ_pos
  have hBunit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (by rw [hBdet]; exact isUnit_one)
  have hCunit : IsUnit C := (isUnit_iff_isUnit_det C).mpr (by rw [hCdet]; exact isUnit_one)
  have hcap_eq : operatorCapacity (scaleKraus B C A) = c_cap := by
    rw [operatorCapacity_scaleKraus hBunit hCunit, hBdet, hCdet, norm_one, one_pow, one_mul,
      one_mul]
  have hle_det := operatorCapacity_le_det (A := scaleKraus B C A) PosDef.one det_one
  rw [hcap_eq] at hle_det
  have hpsd_sc := PosDef.one.posSemidef.krausApply (scaleKraus B C A)
  have hamgm := hpsd_sc.det_re_le_trace_re_div_card_pow
  have htr_le : ((krausApply (scaleKraus B C A) 1).trace).re ≤
      (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * δ ^ 2 := by
    rw [krausApply_def, Matrix.trace_sum, Complex.re_sum]
    calc (∑ i : ι, ((scaleKraus B C A i * 1 * (scaleKraus B C A i)ᴴ).trace).re)
        ≤ ∑ _ : ι, (Fintype.card n : ℝ) ^ 2 * δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Matrix.mul_one, Matrix.trace]
          simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply]
          simp_rw [Complex.re_sum]
          calc (∑ k : n, ∑ l : n, (scaleKraus B C A i k l * star (scaleKraus B C A i k l)).re)
              = ∑ k : n, ∑ l : n, ‖scaleKraus B C A i k l‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
                  rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
                    Complex.ofReal_re]
            _ ≤ ∑ _ : n, ∑ _ : n, δ ^ 2 := by
                  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
                  rw [scaleKraus_def]
                  exact pow_le_pow_left₀ (norm_nonneg _) (hentry i k l).le 2
            _ = (Fintype.card n : ℝ) ^ 2 * δ ^ 2 := by simp [Finset.sum_const, sq, mul_assoc]
      _ = (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * δ ^ 2 := by
          simp [Finset.sum_const, mul_assoc]
  have hquot_le : ((krausApply (scaleKraus B C A) 1).trace).re / Fintype.card n ≤
      (c_cap / 2) ^ (1 / (Fintype.card n : ℝ)) := by
    have hδ_sq : δ ^ 2 = (c_cap / 2) ^ (1 / (Fintype.card n : ℝ)) /
        ((Fintype.card ι : ℝ) * Fintype.card n + 1) :=
      Real.sq_sqrt (div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity))
    calc ((krausApply (scaleKraus B C A) 1).trace).re / Fintype.card n
        ≤ ((Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * δ ^ 2) / Fintype.card n :=
            div_le_div_of_nonneg_right htr_le hn_pos.le
      _ = ((Fintype.card ι : ℝ) * Fintype.card n) * δ ^ 2 := by field_simp [hn_pos.ne']
      _ ≤ ((Fintype.card ι : ℝ) * Fintype.card n + 1) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = (c_cap / 2) ^ (1 / (Fintype.card n : ℝ)) := by
            rw [hδ_sq, mul_div_cancel₀ _ (by positivity)]
  have htr_nn : 0 ≤ ((krausApply (scaleKraus B C A) 1).trace).re / Fintype.card n :=
    div_nonneg (by simpa using (RCLike.nonneg_iff.mp hpsd_sc.trace_nonneg).1) hn_pos.le
  have hpow : (((krausApply (scaleKraus B C A) 1).trace).re / Fintype.card n) ^ Fintype.card n ≤
      c_cap / 2 := by
    calc (((krausApply (scaleKraus B C A) 1).trace).re / Fintype.card n) ^ Fintype.card n
        ≤ ((c_cap / 2) ^ (1 / (Fintype.card n : ℝ))) ^ Fintype.card n :=
            pow_le_pow_left₀ htr_nn hquot_le _
      _ = c_cap / 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
              one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  linarith [hle_det.trans (hamgm.trans hpow)]

/-- If `A` lies in the $\mathrm{SL}_n(\mathbb{C}) \times \mathrm{SL}_n(\mathbb{C})$ null-cone
(`[Nonempty n]`), then every non-empty Kronecker blow-up determinant $\det(\sum_i D_i \otimes A_i)$
vanishes. -/
theorem det_sum_kronecker_eq_zero_of_inLeftRightNullCone {ι n d : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d] [Nonempty d] [Nonempty n]
    {A : ι → Matrix n n ℂ} (hnc : InLeftRightNullCone A) (D : ι → Matrix d d ℂ) :
    (∑ i, D i ⊗ₖ A i).det = 0 := by
  by_contra hne
  have hpos : 0 < ‖(∑ i, D i ⊗ₖ A i).det‖ := norm_pos_iff.mpr hne
  let B_tr : ℝ := ((∑ i, D i * (D i)ᴴ).trace).re / (Fintype.card d : ℝ) + 1
  have hd_pos : 0 < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : 0 < B_tr := by
    have hnn : 0 ≤ ((∑ i, D i * (D i)ᴴ).trace).re := by
      rw [Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦
        (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose (D i)).trace_nonneg).1
    positivity
  have hD_tr : ((∑ i, D i * (D i)ᴴ).trace).re ≤ B_tr * (Fintype.card d : ℝ) := by
    dsimp [B_tr]
    rw [add_mul, div_mul_cancel₀ _ hd_pos.ne']
    linarith
  have hcap_pos : 0 < operatorCapacity A :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos hpos _) (pow_pos hB_pos _))
      (operatorCapacity_ge_of_blowup_det_ne_zero hne hB_pos hD_tr)
  have hcap_zero := operatorCapacity_eq_zero_of_inLeftRightNullCone hnc
  linarith

private lemma det_diagonal_oneParamSL {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) {t : ℝ} (ht : 0 < t) :
    (diagonal fun l : n ↦
      ((if l ∈ S then t ^ ((Fintype.card n : ℤ) - (S.card : ℤ))
        else t ^ (- (S.card : ℤ)) : ℝ) : ℂ)).det = 1 := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [det_diagonal, ← Finset.prod_sdiff (Finset.subset_univ S)]
  have h1 : (∏ l ∈ Finset.univ \ S,
      ((if l ∈ S then t ^ ((Fintype.card n : ℤ) - (S.card : ℤ))
        else t ^ (- (S.card : ℤ)) : ℝ) : ℂ)) =
      (t : ℂ) ^ ((- (S.card : ℤ)) * ((Fintype.card n - S.card : ℕ) : ℤ)) := by
    have hcongr : (∏ l ∈ Finset.univ \ S,
        ((if l ∈ S then t ^ ((Fintype.card n : ℤ) - (S.card : ℤ))
          else t ^ (- (S.card : ℤ)) : ℝ) : ℂ)) =
        ∏ _ ∈ Finset.univ \ S, ((t : ℂ) ^ (- (S.card : ℤ))) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hnot : l ∉ S := (Finset.mem_sdiff.mp hl).2
      simp [hnot]
    rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ]
    exact (zpow_natCast ((t : ℂ) ^ _) _).symm.trans (_root_.zpow_mul (t : ℂ) _ _).symm
  have h2 : (∏ l ∈ S,
      ((if l ∈ S then t ^ ((Fintype.card n : ℤ) - (S.card : ℤ))
        else t ^ (- (S.card : ℤ)) : ℝ) : ℂ)) =
      (t : ℂ) ^ (((Fintype.card n : ℤ) - (S.card : ℤ)) * (S.card : ℤ)) := by
    have hcongr : (∏ l ∈ S,
        ((if l ∈ S then t ^ ((Fintype.card n : ℤ) - (S.card : ℤ))
          else t ^ (- (S.card : ℤ)) : ℝ) : ℂ)) =
        ∏ _ ∈ S, ((t : ℂ) ^ ((Fintype.card n : ℤ) - (S.card : ℤ))) :=
      Finset.prod_congr rfl fun l hl ↦ by simp [hl]
    rw [hcongr, Finset.prod_const]
    exact (zpow_natCast ((t : ℂ) ^ _) _).symm.trans (_root_.zpow_mul (t : ℂ) _ _).symm
  rw [h1, h2, ← zpow_add₀ ht_ne]
  have hle : S.card ≤ Fintype.card n := S.card_le_univ
  have hexp : (- (S.card : ℤ)) * ((Fintype.card n - S.card : ℕ) : ℤ) +
      ((Fintype.card n : ℤ) - (S.card : ℤ)) * (S.card : ℤ) = 0 := by
    rw [Nat.cast_sub hle]; ring
  rw [hexp, zpow_zero]

private lemma basis_colMatrix_mul_reprMatrix {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (b : Module.Basis n R (n → R)) :
    (Matrix.of fun r k : n ↦ b k r) *
      (Matrix.of fun k m : n ↦ b.repr (Pi.single m 1) k) = 1 := by
  ext r m
  rw [Matrix.mul_apply]
  dsimp only [of_apply]
  have hsum : ∑ k : n, b k r * b.repr (Pi.single m 1) k =
      (∑ k : n, b.repr (Pi.single m 1) k • b k) r := by
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hsum, b.sum_repr]
  simp [Pi.single_apply, Matrix.one_apply]

private lemma exists_sl_block_zero {ι n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : ι → Matrix n n ℂ} (U W : Submodule ℂ (n → ℂ))
    (hmap : ∀ i, Submodule.map (A i).mulVecLin U ≤ W)
    (hdim : Module.finrank ℂ W + 1 ≤ Module.finrank ℂ U) :
    ∃ (B₁ C₁ : Matrix n n ℂ) (S T : Finset n),
      B₁.det = 1 ∧ C₁.det = 1 ∧ T.card + 1 ≤ S.card ∧
      ∀ i l k, l ∉ T → k ∈ S → (B₁ * A i * C₁) l k = 0 := by
  obtain ⟨U', hUU'⟩ := U.exists_isCompl
  obtain ⟨W', hWW'⟩ := W.exists_isCompl
  set a := Module.finrank ℂ U
  set a' := Module.finrank ℂ U'
  set b := Module.finrank ℂ W
  set b' := Module.finrank ℂ W'
  have ha_sum : a + a' = Fintype.card n := by
    have h := Submodule.finrank_add_eq_of_isCompl hUU'
    rwa [Module.finrank_pi] at h
  have hb_sum : b + b' = Fintype.card n := by
    have h := Submodule.finrank_add_eq_of_isCompl hWW'
    rwa [Module.finrank_pi] at h
  let bU := Module.finBasis ℂ U
  let bU' := Module.finBasis ℂ U'
  let bW := Module.finBasis ℂ W
  let bW' := Module.finBasis ℂ W'
  let eU : (Fin a ⊕ Fin a') ≃ n :=
    finSumFinEquiv.trans ((Equiv.cast (congrArg Fin ha_sum)).trans (Fintype.equivFin n).symm)
  let eW : (Fin b ⊕ Fin b') ≃ n :=
    finSumFinEquiv.trans ((Equiv.cast (congrArg Fin hb_sum)).trans (Fintype.equivFin n).symm)
  let basisU : Module.Basis n ℂ (n → ℂ) :=
    ((bU.prod bU').map (Submodule.prodEquivOfIsCompl U U' hUU')).reindex eU
  let basisW : Module.Basis n ℂ (n → ℂ) :=
    ((bW.prod bW').map (Submodule.prodEquivOfIsCompl W W' hWW')).reindex eW
  let S : Finset n := Finset.univ.image (fun x : Fin a ↦ eU (Sum.inl x))
  let T : Finset n := Finset.univ.image (fun y : Fin b ↦ eW (Sum.inl y))
  have hS_card : S.card = a := by
    have hinj : Function.Injective (fun x : Fin a ↦ eU (Sum.inl x)) :=
      fun x y h ↦ Sum.inl_injective (eU.injective h)
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hT_card : T.card = b := by
    have hinj : Function.Injective (fun y : Fin b ↦ eW (Sum.inl y)) :=
      fun x y h ↦ Sum.inl_injective (eW.injective h)
    dsimp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hbasisU_mem : ∀ k ∈ S, basisU k ∈ U := by
    intro k hk
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
    simp [basisU]
  have hreprW_zero : ∀ w ∈ W, ∀ l ∉ T, basisW.repr w l = 0 := by
    intro w hw l hl
    have hw_exp : w = ∑ y : Fin b, bW.repr ⟨w, hw⟩ y • basisW (eW (Sum.inl y)) := by
      have hval : w = ↑(∑ y : Fin b, bW.repr ⟨w, hw⟩ y • bW y) :=
        (congrArg Subtype.val (bW.sum_repr ⟨w, hw⟩)).symm
      rw [Submodule.coe_sum] at hval
      exact hval.trans (Finset.sum_congr rfl fun y _ ↦ by simp [basisW])
    change basisW.coord l w = 0
    rw [hw_exp, map_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    have hne : eW (Sum.inl y) ≠ l := fun heq ↦
      hl (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, heq⟩)
    simp [hne]
  let C₀ : Matrix n n ℂ := Matrix.of fun r k ↦ basisU k r
  let B₀ : Matrix n n ℂ := Matrix.of fun l m ↦ basisW.repr (Pi.single m 1) l
  have hC₀_det : C₀.det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det (basis_colMatrix_mul_reprMatrix basisU)
    simp [C₀, h0] at hd
  have hB₀_det : B₀.det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det (basis_colMatrix_mul_reprMatrix basisW)
    simp [B₀, h0] at hd
  obtain ⟨k₀⟩ := ‹Nonempty n›
  let dB : Matrix n n ℂ := diagonal fun l ↦ if l = k₀ then B₀.det⁻¹ else 1
  let dC : Matrix n n ℂ := diagonal fun k ↦ if k = k₀ then C₀.det⁻¹ else 1
  have hdB_det : dB.det = B₀.det⁻¹ := by
    rw [det_diagonal, Finset.prod_eq_single k₀]
    · simp
    · intro l _ hl; simp [hl]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  have hdC_det : dC.det = C₀.det⁻¹ := by
    rw [det_diagonal, Finset.prod_eq_single k₀]
    · simp
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  refine ⟨dB * B₀, C₀ * dC, S, T, ?_, ?_, by omega, ?_⟩
  · rw [det_mul, hdB_det, inv_mul_cancel₀ hB₀_det]
  · rw [det_mul, hdC_det, mul_inv_cancel₀ hC₀_det]
  · intro i l k hl hk
    have hzero₀ : (B₀ * A i * C₀) l k = 0 := by
      have hCcol : C₀ *ᵥ Pi.single k 1 = basisU k := by
        ext r
        rw [mulVec, dotProduct, Finset.sum_eq_single k]
        · simp [C₀]
        · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
        · intro hk'; exact absurd (Finset.mem_univ k) hk'
      have hBmul : ∀ v : n → ℂ, (B₀ *ᵥ v) l = basisW.repr v l := fun v ↦ by
        have hv_eq : v = ∑ m : n, v m • Pi.single m 1 := by
          ext m'; simp [Finset.sum_apply, Pi.single_apply]
        change (B₀ *ᵥ v) l = basisW.coord l v
        conv_rhs => rw [hv_eq, map_sum]
        rw [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [B₀, mul_comm]
      have hent : (B₀ * A i * C₀) l k = ((B₀ * A i * C₀) *ᵥ Pi.single k 1) l := by
        rw [mulVec_single_one]; rfl
      rw [hent, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCcol, hBmul]
      exact hreprW_zero (A i *ᵥ basisU k) (hmap i ⟨basisU k, hbasisU_mem k hk, rfl⟩) l hl
    have hentry : (dB * B₀ * A i * (C₀ * dC)) l k =
        (if l = k₀ then B₀.det⁻¹ else 1) * (B₀ * A i * C₀) l k *
          (if k = k₀ then C₀.det⁻¹ else 1) := by
      have hassoc : dB * B₀ * A i * (C₀ * dC) = dB * (B₀ * A i * C₀) * dC := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [dB, dC, diagonal_mul, mul_diagonal]
    rw [hentry, hzero₀, mul_zero, zero_mul]

private lemma entry_norm_le_sum_norm {ι n : Type*} [Fintype ι] [Fintype n]
    (M : ι → Matrix n n ℂ) (i : ι) (l k : n) :
    ‖M i l k‖ ≤ ∑ i' : ι, ∑ l' : n, ∑ k' : n, ‖M i' l' k'‖ := by
  have h1 : ‖M i l k‖ ≤ ∑ k' : n, ‖M i l k'‖ :=
    Finset.single_le_sum (f := fun k' ↦ ‖M i l k'‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  have h2 : (∑ k' : n, ‖M i l k'‖) ≤ ∑ l' : n, ∑ k' : n, ‖M i l' k'‖ :=
    Finset.single_le_sum (f := fun l' ↦ ∑ k' : n, ‖M i l' k'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  have h3 : (∑ l' : n, ∑ k' : n, ‖M i l' k'‖) ≤
      ∑ i' : ι, ∑ l' : n, ∑ k' : n, ‖M i' l' k'‖ :=
    Finset.single_le_sum (f := fun i' ↦ ∑ l' : n, ∑ k' : n, ‖M i' l' k'‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
  exact h1.trans (h2.trans h3)

/-- Every rank-decreasing Kraus tuple `A` lies in the $\mathrm{SL}_n(\mathbb{C}) \times
\mathrm{SL}_n(\mathbb{C})$ null-cone via a Kempf--Ness 1-parameter subgroup. -/
theorem inLeftRightNullCone_of_isRankDecreasingKraus {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] {A : ι → Matrix n n ℂ}
    (hrk : IsRankDecreasingKraus A) :
    InLeftRightNullCone A := by
  rcases isEmpty_or_nonempty n with _ | _
  · intro ε _
    exact ⟨1, 1, det_isEmpty, det_isEmpty, fun _ k _ ↦ IsEmpty.elim ‹IsEmpty n› k⟩
  · have h1 : IsCRankDecreasingKraus 1 A := (isRankDecreasingKraus_iff_one A).mp hrk
    obtain ⟨U, hU⟩ := (isCRankDecreasingKraus_iff_exists_subspace 1 A).mp h1
    set W : Submodule ℂ (n → ℂ) := ⨆ i : ι, Submodule.map (A i).mulVecLin U
    have hmap : ∀ i, Submodule.map (A i).mulVecLin U ≤ W :=
      fun i ↦ le_iSup (fun j ↦ Submodule.map (A j).mulVecLin U) i
    obtain ⟨B₁, C₁, S, T, hB₁_det, hC₁_det, hTS, hzero⟩ := exists_sl_block_zero U W hmap hU
    intro ε hε
    let M_sup : ℝ := ∑ i : ι, ∑ l : n, ∑ k : n, ‖(B₁ * A i * C₁) l k‖
    have hM_nn : 0 ≤ M_sup :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        norm_nonneg _
    have hMp1_ne : M_sup + 1 ≠ 0 := by positivity
    set t : ℝ := min (1 / 2) (ε / (2 * (M_sup + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let DL : Matrix n n ℂ := diagonal fun l ↦
      ((if l ∈ T then t ^ ((Fintype.card n : ℤ) - (T.card : ℤ))
        else t ^ (- (T.card : ℤ)) : ℝ) : ℂ)
    let DR : Matrix n n ℂ := diagonal fun k ↦
      ((if k ∈ Sᶜ then t ^ ((Fintype.card n : ℤ) - (Sᶜ.card : ℤ))
        else t ^ (- (Sᶜ.card : ℤ)) : ℝ) : ℂ)
    have hDL_det : DL.det = 1 := det_diagonal_oneParamSL T ht_pos
    have hDR_det : DR.det = 1 := det_diagonal_oneParamSL Sᶜ ht_pos
    have hnorm_le_all : ∀ i l k, ‖(B₁ * A i * C₁) l k‖ ≤ M_sup :=
      entry_norm_le_sum_norm (fun i ↦ B₁ * A i * C₁)
    have hbound_exp : ∀ (c : ℂ) (e : ℤ), ‖c‖ ≤ M_sup → (1 : ℤ) ≤ e →
        ‖c‖ * t ^ e < ε := fun c e hc he ↦ by
      have hzpow_le : t ^ e ≤ t := by
        simpa using zpow_le_zpow_right_of_le_one₀ ht_pos ht_le1 he
      calc ‖c‖ * t ^ e ≤ (M_sup + 1) * t := by nlinarith [norm_nonneg c]
        _ ≤ (M_sup + 1) * (ε / (2 * (M_sup + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 2 := by field_simp [hMp1_ne]
        _ < ε := half_lt_self hε
    refine ⟨DL * B₁, C₁ * DR, ?_, ?_, ?_⟩
    · rw [det_mul, hDL_det, hB₁_det, one_mul]
    · rw [det_mul, hC₁_det, hDR_det, mul_one]
    · intro i l k
      have hassoc : DL * B₁ * A i * (C₁ * DR) = DL * (B₁ * A i * C₁) * DR := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [DL, DR, diagonal_mul, mul_diagonal]
      have hcard_compl : Sᶜ.card = Fintype.card n - S.card := Finset.card_compl S
      have hS_le : S.card ≤ Fintype.card n := S.card_le_univ
      by_cases hl : l ∈ T <;> by_cases hk : k ∈ S
      · have hnot_compl : k ∉ Sᶜ := by simp [hk]
        simp only [hl, hnot_compl, ↓reduceIte, hcard_compl]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _),
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _), mul_comm _ ‖_‖, mul_assoc,
          ← zpow_add₀ ht_pos.ne']
        exact hbound_exp _ _ (hnorm_le_all i l k) (by rw [Nat.cast_sub hS_le]; omega)
      · have hmem_compl : k ∈ Sᶜ := Finset.mem_compl.mpr hk
        simp only [hl, hmem_compl, ↓reduceIte, hcard_compl]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _),
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _), mul_comm _ ‖_‖, mul_assoc,
          ← zpow_add₀ ht_pos.ne']
        have hT_le : T.card ≤ Fintype.card n := T.card_le_univ
        exact hbound_exp _ _ (hnorm_le_all i l k) (by rw [Nat.cast_sub hS_le]; omega)
      · rw [hzero i l k hl hk, mul_zero, zero_mul, norm_zero]
        exact hε
      · have hmem_compl : k ∈ Sᶜ := Finset.mem_compl.mpr hk
        simp only [hl, hmem_compl, ↓reduceIte, hcard_compl]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _),
          Real.norm_of_nonneg (zpow_nonneg ht_pos.le _), mul_comm _ ‖_‖, mul_assoc,
          ← zpow_add₀ ht_pos.ne']
        exact hbound_exp _ _ (hnorm_le_all i l k) (by rw [Nat.cast_sub hS_le]; omega)

/-- Every rank-decreasing Kraus tuple `A` satisfies `operatorCapacity A = 0`. -/
theorem operatorCapacity_eq_zero_of_isRankDecreasingKraus {ι n : Type*}
    [Fintype ι] [Fintype n] [DecidableEq n] {A : ι → Matrix n n ℂ}
    (hrk : IsRankDecreasingKraus A) :
    operatorCapacity A = 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · obtain ⟨X, _, hlt⟩ := (isRankDecreasingKraus_def A).mp hrk
    have h0 : X.rank ≤ 0 := (rank_le_card_height X).trans (by simp [Fintype.card_eq_zero])
    omega
  · exact operatorCapacity_eq_zero_of_inLeftRightNullCone
      (inLeftRightNullCone_of_isRankDecreasingKraus hrk)

/-! ### Rational Bit-Complexity Conditioning Bounds Independent of $m$ -/

/-- Entrywise binary bit-complexity bound `b` on a rational Kraus family: every numerator absolute
value and positive denominator is at most `2 ^ b`. -/
def IsRatBitBounded {ι n : Type*} (b : ℕ) (A : ι → Matrix n n ℚ) : Prop :=
  ∀ i k l, (A i k l).num.natAbs ≤ 2 ^ b ∧ (A i k l).den ≤ 2 ^ b

/-- Unfolding theorem for `IsRatBitBounded`. -/
theorem isRatBitBounded_def {ι n : Type*} (b : ℕ) (A : ι → Matrix n n ℚ) :
    IsRatBitBounded b A ↔ ∀ i k l, (A i k l).num.natAbs ≤ 2 ^ b ∧ (A i k l).den ≤ 2 ^ b :=
  Iff.rfl

/-- Complex embedding of a rational Kraus family `A : ι → Matrix n n ℚ`. -/
noncomputable def ratKrausToComplex {ι n : Type*} (A : ι → Matrix n n ℚ) : ι → Matrix n n ℂ :=
  fun i ↦ (A i).map (algebraMap ℚ ℂ)

/-- Unfolding theorem for `ratKrausToComplex`. -/
theorem ratKrausToComplex_def {ι n : Type*} (A : ι → Matrix n n ℚ) :
    ratKrausToComplex A = fun i ↦ (A i).map (algebraMap ℚ ℂ) :=
  rfl

/-- Conditioning parameter $\alpha_{\mathbb{Q}}(b, n, m) = \max(1, (m n^2 2^{2b})^n 2^{2 b n^3})$
for a rational Kraus family of bit-complexity `b`. Notice $\ln \alpha_{\mathbb{Q}} =
O(n \ln m + b n^3)$ depends only logarithmically on $m$. -/
noncomputable def ratKrausAlpha (b card_n card_ι : ℕ) : ℝ :=
  max 1 (((card_ι : ℝ) * (card_n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b)) ^ card_n *
    (2 : ℝ) ^ (2 * b * card_n ^ 3))

/-- Unfolding theorem for `ratKrausAlpha`. -/
theorem ratKrausAlpha_def (b card_n card_ι : ℕ) :
    ratKrausAlpha b card_n card_ι =
      max 1 (((card_ι : ℝ) * (card_n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b)) ^ card_n *
        (2 : ℝ) ^ (2 * b * card_n ^ 3)) :=
  rfl

private lemma rat_abs_le_two_pow {b : ℕ} {q : ℚ} (hnum : q.num.natAbs ≤ 2 ^ b) :
    |(q : ℝ)| ≤ (2 : ℝ) ^ b := by
  have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  rw [h1, abs_div]
  have hd1 : (1 : ℝ) ≤ |(q.den : ℝ)| := by
    rw [abs_of_pos (Nat.cast_pos.mpr q.den_pos)]
    exact_mod_cast Nat.succ_le_of_lt q.den_pos
  have hn_le : |(q.num : ℝ)| ≤ (2 : ℝ) ^ b := by
    have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact_mod_cast hnum
  calc |(q.num : ℝ)| / |(q.den : ℝ)| ≤ |(q.num : ℝ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hd1
    _ = |(q.num : ℝ)| := div_one _
    _ ≤ (2 : ℝ) ^ b := hn_le

private lemma prod_le_const_pow_nat {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ)
    (hf : ∀ a ∈ s, f a ≤ c) :
    ∏ a ∈ s, f a ≤ c ^ s.card := by
  refine Finset.cons_induction (by simp) (fun a t hat ih hft ↦ ?_) s hf
  rw [Finset.prod_cons, Finset.card_cons, pow_succ']
  exact Nat.mul_le_mul (hft a (Finset.mem_cons_self a t))
    (ih fun x hx ↦ hft x (Finset.mem_cons_of_mem hx))

private lemma exists_int_matrix_mul_den_prod {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℚ) {b : ℕ} (hden : ∀ k p, (G k p).den ≤ 2 ^ b) (hdet : G.det ≠ 0) :
    ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 3))⁻¹ ≤ ‖(G.map (algebraMap ℚ ℂ)).det‖ ^ 2 := by
  let L : ℕ := ∏ k : n, ∏ p : n, (G k p).den
  have hL_pos : 0 < L := Finset.prod_pos fun k _ ↦ Finset.prod_pos fun p _ ↦ (G k p).den_pos
  have hL_le : L ≤ 2 ^ (b * Fintype.card n ^ 2) := by
    have hrow : ∀ k : n, ∏ p : n, (G k p).den ≤ (2 ^ b) ^ Fintype.card n := fun k ↦ by
      simpa using prod_le_const_pow_nat Finset.univ (fun p ↦ (G k p).den) (2 ^ b)
        (fun p _ ↦ hden k p)
    calc L ≤ ((2 ^ b) ^ Fintype.card n) ^ Fintype.card n := by
          simpa using prod_le_const_pow_nat Finset.univ (fun k ↦ ∏ p : n, (G k p).den)
            ((2 ^ b) ^ Fintype.card n) (fun k _ ↦ hrow k)
      _ = 2 ^ (b * Fintype.card n ^ 2) := by
          rw [← pow_mul, ← pow_mul, sq]
  have hdvd : ∀ k p, (G k p).den ∣ L := fun k p ↦ by
    have h1 : (G k p).den ∣ ∏ p' : n, (G k p').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact dvd_trans h1 (Finset.dvd_prod_of_mem (fun k' ↦ ∏ p' : n, (G k' p').den)
      (Finset.mem_univ k))
  let GZ : Matrix n n ℤ := Matrix.of fun k p ↦
    (G k p).num * ((L / (G k p).den : ℕ) : ℤ)
  have hGZ_eq : GZ.map (algebraMap ℤ ℚ) = (L : ℚ) • G := by
    ext k p
    obtain ⟨q_div, hq_div⟩ := hdvd k p
    have hdiv : L / (G k p).den = q_div :=
      Nat.div_eq_of_eq_mul_right (G k p).den_pos hq_div
    rw [map_apply, Matrix.smul_apply]
    dsimp only [GZ, of_apply]
    rw [hdiv, eq_intCast, Int.cast_mul, Int.cast_natCast, smul_eq_mul]
    have hL_cast : (L : ℚ) = ((G k p).den : ℚ) * (q_div : ℚ) := by exact_mod_cast hq_div
    rw [hL_cast]
    calc ((G k p).num : ℚ) * (q_div : ℚ)
        = (G k p * ((G k p).den : ℚ)) * (q_div : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = ((G k p).den : ℚ) * (q_div : ℚ) * G k p := by ring
  have hGZ_det_ne : GZ.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hGZ_eq
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero, det_smul] at hd
    have hL_ne : (L : ℚ) ^ Fintype.card n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hL_pos.ne')
    exact absurd (mul_eq_zero.mp hd.symm) (not_or.mpr ⟨hL_ne, hdet⟩)
  have hGZ_ge1 : (1 : ℝ) ≤ ‖(GZ.det : ℂ)‖ := by
    have h1 : 1 ≤ GZ.det.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hGZ_det_ne)
    have habs : |(GZ.det : ℝ)| = (GZ.det.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [Complex.norm_intCast, habs]
    exact_mod_cast h1
  have hGC_det : ((L : ℂ) ^ Fintype.card n) * (G.map (algebraMap ℚ ℂ)).det = (GZ.det : ℂ) := by
    have hmap : ((L : ℚ) • G).map (algebraMap ℚ ℂ) = (GZ.map (algebraMap ℤ ℚ)).map
        (algebraMap ℚ ℂ) := by rw [hGZ_eq]
    have hlhs : (((L : ℚ) • G).map (algebraMap ℚ ℂ)).det =
        ((L : ℂ) ^ Fintype.card n) * (G.map (algebraMap ℚ ℂ)).det := by
      have hsmul : ((L : ℚ) • G).map (algebraMap ℚ ℂ) = (L : ℂ) • G.map (algebraMap ℚ ℂ) := by
        ext k p; simp
      rw [hsmul, det_smul]
    rw [← hlhs, hmap, Matrix.map_map]
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext; simp
    rw [← RingHom.coe_comp, hcomp, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hL_pow_le : (L : ℝ) ^ Fintype.card n ≤ (2 : ℝ) ^ (b * Fintype.card n ^ 3) := by
    have hcast : (L : ℝ) ≤ (2 : ℝ) ^ (b * Fintype.card n ^ 2) := by exact_mod_cast hL_le
    calc (L : ℝ) ^ Fintype.card n
        ≤ ((2 : ℝ) ^ (b * Fintype.card n ^ 2)) ^ Fintype.card n :=
            pow_le_pow_left₀ (Nat.cast_nonneg L) hcast _
      _ = (2 : ℝ) ^ (b * Fintype.card n ^ 3) := by rw [← pow_mul]; congr 1; ring
  have hnorm_prod : (1 : ℝ) ≤ ((2 : ℝ) ^ (b * Fintype.card n ^ 3)) *
      ‖(G.map (algebraMap ℚ ℂ)).det‖ := by
    have hn := congrArg Norm.norm hGC_det
    rw [norm_mul, norm_pow, Complex.norm_natCast] at hn
    calc (1 : ℝ) ≤ ‖(GZ.det : ℂ)‖ := hGZ_ge1
      _ = (L : ℝ) ^ Fintype.card n * ‖(G.map (algebraMap ℚ ℂ)).det‖ := hn.symm
      _ ≤ (2 : ℝ) ^ (b * Fintype.card n ^ 3) * ‖(G.map (algebraMap ℚ ℂ)).det‖ :=
          mul_le_mul_of_nonneg_right hL_pow_le (norm_nonneg _)
  have hsq : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 3)) *
      ‖(G.map (algebraMap ℚ ℂ)).det‖ ^ 2 := by
    have hmul := mul_le_mul hnorm_prod hnorm_prod zero_le_one (by positivity)
    rw [mul_one] at hmul
    refine hmul.trans_eq ?_
    calc ((2 : ℝ) ^ (b * Fintype.card n ^ 3) * ‖(G.map (algebraMap ℚ ℂ)).det‖) *
          ((2 : ℝ) ^ (b * Fintype.card n ^ 3) * ‖(G.map (algebraMap ℚ ℂ)).det‖)
        = ((2 : ℝ) ^ (b * Fintype.card n ^ 3) * (2 : ℝ) ^ (b * Fintype.card n ^ 3)) *
            ‖(G.map (algebraMap ℚ ℂ)).det‖ ^ 2 := by ring
      _ = (2 : ℝ) ^ (2 * b * Fintype.card n ^ 3) * ‖(G.map (algebraMap ℚ ℂ)).det‖ ^ 2 := by
            rw [← pow_add]; congr 2; ring
  rwa [inv_le_iff_one_le_mul₀' (by positivity)]

private lemma exists_fin_basis_subset_range {α V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : α → V) (hspan : Submodule.span ℚ (Set.range f) = ⊤) :
    ∃ g : Fin (Module.finrank ℚ V) → α,
      Function.Injective g ∧ LinearIndependent ℚ (f ∘ g) := by
  suffices hstep : ∀ k ≤ Module.finrank ℚ V,
      ∃ g : Fin k → α, Function.Injective g ∧ LinearIndependent ℚ (f ∘ g) from
    hstep (Module.finrank ℚ V) le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨g, hg_inj, hg_li⟩ := ih (Nat.le_of_succ_le hk)
    let S_cur := Submodule.span ℚ (Set.range (f ∘ g))
    have hfin_cur : Module.finrank ℚ S_cur = k := by
      rw [finrank_span_eq_card hg_li, Fintype.card_fin]
    have hne_top : S_cur ≠ ⊤ := fun htop ↦ by
      have : Module.finrank ℚ S_cur = Module.finrank ℚ V := by rw [htop, finrank_top]
      omega
    have hnot_le : ¬ (⊤ : Submodule ℚ V) ≤ S_cur := fun hle ↦ hne_top (top_unique hle)
    rw [← hspan, Submodule.span_le] at hnot_le
    obtain ⟨_, ⟨a₀, rfl⟩, ha₀_not_mem⟩ := Set.not_subset.mp hnot_le
    let g' : Fin (k + 1) → α := Fin.cons a₀ g
    have hg'_comp : f ∘ g' = Fin.cons (f a₀) (f ∘ g) := by
      funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
    refine ⟨g', ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro h
        dsimp only [g', Fin.cons_zero, Fin.cons_succ] at h
        have hmem : f a₀ ∈ S_cur := (congrArg f h) ▸ Submodule.subset_span ⟨j', rfl⟩
        exact absurd hmem ha₀_not_mem
      · intro h
        dsimp only [g', Fin.cons_zero, Fin.cons_succ] at h
        have hmem : f a₀ ∈ S_cur := (congrArg f h.symm) ▸ Submodule.subset_span ⟨i', rfl⟩
        exact absurd hmem ha₀_not_mem
      · intro h
        exact congrArg Fin.succ (hg_inj h)
    · rw [hg'_comp]
      refine LinearIndependent.finCons' (f a₀) (f ∘ g) hg_li fun c y hy hc ↦ ?_
      by_contra hc0
      have hmem : f a₀ ∈ S_cur := by
        have heq : f a₀ = (-c⁻¹) • y := by
          calc f a₀ = c⁻¹ • (c • f a₀) := (inv_smul_smul₀ hc0 _).symm
            _ = c⁻¹ • (-y) := by rw [eq_neg_of_add_eq_zero_left hc]
            _ = (-c⁻¹) • y := by rw [smul_neg, neg_smul]
        rw [heq]
        exact S_cur.smul_mem (-c⁻¹) hy
      exact ha₀_not_mem hmem

private lemma span_ratKraus_cols_eq_top {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {A : ι → Matrix n n ℚ} (hpd : (krausApply (ratKrausToComplex A) 1).PosDef) :
    Submodule.span ℚ (Set.range (fun pq : ι × n ↦ fun k : n ↦ A pq.1 k pq.2)) = ⊤ := by
  let cols : ι × n → (n → ℚ) := fun pq k ↦ A pq.1 k pq.2
  change Submodule.span ℚ (Set.range cols) = ⊤
  by_contra hne_top
  set W_col := Submodule.span ℚ (Set.range cols)
  obtain ⟨W_c, hcompl⟩ := W_col.exists_isCompl
  have hWc_ne : W_c ≠ ⊥ := fun hbot ↦ hne_top (by
    have := hcompl.sup_eq_top
    rwa [hbot, sup_bot_eq] at this)
  have hWc_pos : 0 < Module.finrank ℚ W_c := by
    by_contra h0
    exact hWc_ne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)))
  let bCol := Module.finBasis ℚ W_col
  let bWc := Module.finBasis ℚ W_c
  let bFull := (bCol.prod bWc).map (Submodule.prodEquivOfIsCompl W_col W_c hcompl)
  let φ : (n → ℚ) →ₗ[ℚ] ℚ := bFull.coord (Sum.inr ⟨0, hWc_pos⟩)
  let v : n → ℚ := fun k ↦ φ (Pi.single k 1)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hφ1 : φ (bFull (Sum.inr ⟨0, hWc_pos⟩)) = 1 := by simp [φ]
    have hu_eq : bFull (Sum.inr ⟨0, hWc_pos⟩) =
        ∑ k : n, bFull (Sum.inr ⟨0, hWc_pos⟩) k • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu_eq, map_sum] at hφ1
    have h0 : ∑ k : n, φ (bFull (Sum.inr ⟨0, hWc_pos⟩) k • Pi.single k 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, show φ (Pi.single k 1) = v k from rfl, hv0, Pi.zero_apply, smul_zero]
    exact one_ne_zero (hφ1.symm.trans h0)
  have hv_orth : ∀ pq : ι × n, ∑ k : n, v k * cols pq k = 0 := fun pq ↦ by
    have hmem : cols pq ∈ W_col := Submodule.subset_span ⟨pq, rfl⟩
    have hw_exp : cols pq = ∑ x : Fin (Module.finrank ℚ W_col),
        bCol.repr ⟨cols pq, hmem⟩ x • bFull (Sum.inl x) := by
      have hr : cols pq = ↑(∑ x : Fin (Module.finrank ℚ W_col),
          bCol.repr ⟨cols pq, hmem⟩ x • bCol x) :=
        (congrArg Subtype.val (bCol.sum_repr ⟨cols pq, hmem⟩)).symm
      rw [Submodule.coe_sum] at hr
      exact hr.trans (Finset.sum_congr rfl fun x _ ↦ by simp [bFull])
    have hφ0 : φ (cols pq) = 0 := by
      rw [hw_exp, map_sum]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [φ]
    have hcol_eq : cols pq = ∑ k : n, cols pq k • Pi.single k 1 := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [hcol_eq, map_sum] at hφ0
    simpa [mul_comm] using hφ0
  let vC : n → ℂ := fun k ↦ algebraMap ℚ ℂ (v k)
  have hvC_ne : vC ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
    intro h0
    exact hk₀ (RingHom.injective (algebraMap ℚ ℂ) (by simpa [vC] using congrFun h0 k₀))
  have hall0 : ∀ i : ι, (ratKrausToComplex A i)ᴴ *ᵥ vC = 0 := fun i ↦ by
    ext l
    rw [Pi.zero_apply, mulVec, dotProduct]
    have hsum_eq : (∑ k : n, (ratKrausToComplex A i)ᴴ l k * vC k) =
        algebraMap ℚ ℂ (∑ k : n, v k * cols (i, l) k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [conjTranspose_apply, ratKrausToComplex_def]
      dsimp only [map_apply, vC, cols]
      have hst : star (algebraMap ℚ ℂ (A i k l)) = algebraMap ℚ ℂ (A i k l) := by simp
      rw [hst, map_mul, mul_comm]
    rw [hsum_eq, hv_orth (i, l), map_zero]
  have hkv := (mulVec_krausApply_one_eq_zero_iff (ratKrausToComplex A) vC).mpr hall0
  exact hvC_ne (hpd.mulVec_injective (by simpa using hkv))

/-- **Dimension-Controlled Rational Kraus Determinant Bound**: for any rational Kraus family
`A : ι → Matrix n n ℚ` of bit-complexity `b`, if `T_A(I_n)` is positive definite, then
`det(T_A(I_n)) ≥ 2 ^ (- 2 b n^3)` — completely independent of the number of Kraus matrices `|ι|`. -/
theorem ratKraus_det_re_ge {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    {b : ℕ} {A : ι → Matrix n n ℚ}
    (hb : IsRatBitBounded b A) (hpd : (krausApply (ratKrausToComplex A) 1).PosDef) :
    ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 3))⁻¹ ≤
      (krausApply (ratKrausToComplex A) 1).det.re := by
  let cols : ι × n → (n → ℚ) := fun pq k ↦ A pq.1 k pq.2
  have hspan_top : Submodule.span ℚ (Set.range cols) = ⊤ := span_ratKraus_cols_eq_top hpd
  obtain ⟨g₀, hg₀_inj, hg₀_li⟩ := exists_fin_basis_subset_range cols hspan_top
  have hfin_eq : Module.finrank ℚ (n → ℚ) = Fintype.card n := Module.finrank_pi ℚ
  let en : n ≃ Fin (Module.finrank ℚ (n → ℚ)) :=
    (Fintype.equivFin n).trans (Equiv.cast (congrArg Fin hfin_eq.symm))
  let g : n → ι × n := g₀ ∘ en
  have hg_inj : Function.Injective g := hg₀_inj.comp en.injective
  have hg_li : LinearIndependent ℚ (cols ∘ g) := hg₀_li.comp en en.injective
  let bN : Module.Basis n ℚ (n → ℚ) :=
    Module.Basis.mk hg_li (by
      have htop : Module.finrank ℚ (Submodule.span ℚ (Set.range (cols ∘ g))) =
          Module.finrank ℚ (n → ℚ) := by
        rw [finrank_span_eq_card hg_li, hfin_eq]
      exact (Submodule.eq_top_of_finrank_eq htop).ge)
  let G : Matrix n n ℚ := Matrix.of fun k p ↦ cols (g p) k
  have hG_det : G.det ≠ 0 := fun h0 ↦ by
    have hinv := basis_colMatrix_mul_reprMatrix bN
    have hG_eq : (Matrix.of fun r p : n ↦ bN p r) = G := by
      ext r p; simp [bN, G]
    rw [hG_eq] at hinv
    have hd := congrArg Matrix.det hinv
    simp [h0] at hd
  let colMat : ι × n → Matrix n Unit ℂ := fun pq ↦
    Matrix.of fun k _ ↦ algebraMap ℚ ℂ (cols pq k)
  let GC : Matrix n n ℂ := G.map (algebraMap ℚ ℂ)
  have hGG_pd : (GC * GCᴴ).PosDef := by
    have hGC_det : GC.det ≠ 0 := fun h0 ↦ by
      dsimp only [GC] at h0
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h0
      exact hG_det (RingHom.injective (algebraMap ℚ ℂ) (by simpa using h0))
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨(posSemidef_self_mul_conjTranspose GC).isHermitian, fun x hx ↦ ?_⟩
    have hv_eq : star x ᵥ* GC = star (GCᴴ *ᵥ x) := by
      ext p; simp [vecMul, mulVec, dotProduct, mul_comm]
    have h2 : star x ⬝ᵥ ((GC * GCᴴ) *ᵥ x) = star (GCᴴ *ᵥ x) ⬝ᵥ (GCᴴ *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, hv_eq]
    have hne : GCᴴ *ᵥ x ≠ 0 := fun h0 ↦ hx (Matrix.eq_zero_of_mulVec_eq_zero
      (by rw [det_conjTranspose]; exact star_ne_zero.mpr hGC_det) h0)
    rw [h2]
    exact dotProduct_star_self_pos_iff.mpr hne
  have hdiff_psd : (krausApply (ratKrausToComplex A) 1 - GC * GCᴴ).PosSemidef := by
    let inImg : ι × n → Prop := fun pq ↦ ∃ p : n, g p = pq
    let mainTerm : ι × n → Matrix n n ℂ := fun pq ↦
      @ite _ (inImg pq) (Classical.dec _) (colMat pq * (colMat pq)ᴴ) 0
    let remTerm : ι × n → Matrix n n ℂ := fun pq ↦
      @ite _ (inImg pq) (Classical.dec _) 0 (colMat pq * (colMat pq)ᴴ)
    have hT_decomp : krausApply (ratKrausToComplex A) 1 =
        ∑ pq : ι × n, colMat pq * (colMat pq)ᴴ := by
      ext u v
      rw [krausApply_def, Matrix.sum_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_one, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [colMat, ratKrausToComplex_def, cols, Matrix.mul_apply]
    have hG_decomp : GC * GCᴴ = ∑ pq : ι × n, mainTerm pq := by
      have hG_sum : GC * GCᴴ = ∑ p : n, colMat (g p) * (colMat (g p))ᴴ := by
        ext u v
        rw [Matrix.mul_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [GC, G, colMat, Matrix.mul_apply]
      rw [hG_sum]
      have hpart : ∀ p : n, colMat (g p) * (colMat (g p))ᴴ =
          ∑ pq : ι × n, @ite _ (g p = pq) (Classical.dec _)
            (colMat pq * (colMat pq)ᴴ) 0 := fun p ↦ by
        rw [Finset.sum_eq_single (g p)]
        · simp
        · intro pq _ hpq; simp [Ne.symm hpq]
        · intro hmem; exact absurd (Finset.mem_univ (g p)) hmem
      simp_rw [hpart]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      by_cases h : inImg pq
      · have ⟨p₀, hp₀⟩ := h
        rw [Finset.sum_eq_single p₀]
        · simp [mainTerm, h, hp₀]
        · intro p _ hp
          have hne : g p ≠ pq := fun heq ↦ hp (hg_inj (heq.trans hp₀.symm))
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ p₀) hm
      · have hall : ∀ p : n, g p ≠ pq := fun p hp ↦ h ⟨p, hp⟩
        simp [mainTerm, h, hall]
    have hsplit_sum : (∑ pq : ι × n, colMat pq * (colMat pq)ᴴ) =
        (∑ pq : ι × n, mainTerm pq) + ∑ pq : ι × n, remTerm pq := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      dsimp only [mainTerm, remTerm]
      split_ifs <;> simp
    have hsub : krausApply (ratKrausToComplex A) 1 - GC * GCᴴ =
        ∑ pq : ι × n, remTerm pq := by
      rw [hT_decomp, hG_decomp, hsplit_sum, add_sub_cancel_left]
    rw [hsub]
    refine posSemidef_sum _ fun pq _ ↦ ?_
    dsimp only [remTerm]
    split_ifs
    · exact PosSemidef.zero
    · exact posSemidef_self_mul_conjTranspose (colMat pq)
  have hle_det := (hGG_pd.det_re_le_det_re_of_sub_posSemidef hdiff_psd).2
  have hGG_det_eq : (GC * GCᴴ).det.re = ‖(G.map (algebraMap ℚ ℂ)).det‖ ^ 2 := by
    have hd : (GC * GCᴴ).det = ((‖GC.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [det_mul, det_conjTranspose, Complex.star_def, mul_comm, Complex.conj_mul',
        Complex.ofReal_pow]
    rw [hd, Complex.ofReal_re]
  rw [hGG_det_eq] at hle_det
  exact le_trans (exists_int_matrix_mul_den_prod G (fun k p ↦ (hb (g p).1 k (g p).2).2) hG_det)
    hle_det

/-- **Dimension-Controlled Rational Kraus Spectral Envelope**: if `A : ι → Matrix n n ℚ`
(`[Nonempty ι]`, `[Nonempty n]`) has bit-complexity `b` and `T_A(I_n), T_A^*(I_n) \succ 0`, then
`ratKrausToComplex A` satisfies `HasKrausSpectralEnvelope` with conditioning parameter
`ratKrausAlpha b (Fintype.card n) (Fintype.card ι)`. -/
theorem hasKrausSpectralEnvelope_ratKraus {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    [Nonempty ι] [Nonempty n] {b : ℕ} {A : ι → Matrix n n ℚ} (hb : IsRatBitBounded b A)
    (h1 : (krausApply (ratKrausToComplex A) 1).PosDef)
    (h2 : (krausApply (dualKraus (ratKrausToComplex A)) 1).PosDef) :
    HasKrausSpectralEnvelope (ratKrausToComplex A)
      (ratKrausAlpha b (Fintype.card n) (Fintype.card ι)) := by
  have haux : ∀ (B : ι → Matrix n n ℚ), IsRatBitBounded b B →
      (krausApply (ratKrausToComplex B) 1).PosDef →
      let α := ratKrausAlpha b (Fintype.card n) (Fintype.card ι)
      (krausApply (ratKrausToComplex B) 1 - ((α⁻¹ : ℝ) : ℂ) • 1).PosSemidef ∧
      (((α : ℝ) : ℂ) • 1 - krausApply (ratKrausToComplex B) 1).PosSemidef := by
    intro B hbB hBpd α
    set Q := krausApply (ratKrausToComplex B) 1
    have hQ_herm : Q.IsHermitian := hBpd.isHermitian
    set T_ub : ℝ := (Fintype.card ι : ℝ) * (Fintype.card n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b)
    have hTub_ge1 : 1 ≤ T_ub := by
      have hι : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
      have hn : (1 : ℝ) ≤ (Fintype.card n : ℝ) ^ 2 :=
        one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos)
      have h2b : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * b) := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul hι hn zero_le_one (by positivity)) h2b zero_le_one
            (by positivity)
    have htr_le : Q.trace.re ≤ T_ub := by
      have hQ_def : Q = krausApply (ratKrausToComplex B) 1 := rfl
      rw [hQ_def, krausApply_def, Matrix.trace_sum, Complex.re_sum]
      calc (∑ i : ι, ((ratKrausToComplex B i * 1 * (ratKrausToComplex B i)ᴴ).trace).re)
          ≤ ∑ _ : ι, (Fintype.card n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Matrix.mul_one, Matrix.trace]
            simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, ratKrausToComplex_def,
              map_apply]
            simp_rw [Complex.re_sum]
            calc (∑ k : n, ∑ l : n,
                  (algebraMap ℚ ℂ (B i k l) * star (algebraMap ℚ ℂ (B i k l))).re)
                = ∑ k : n, ∑ l : n, |(B i k l : ℝ)| ^ 2 := by
                    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
                    have hc : (algebraMap ℚ ℂ (B i k l)) = ((B i k l : ℝ) : ℂ) := by simp
                    rw [hc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
                      Complex.ofReal_re, ← sq, sq_abs]
              _ ≤ ∑ _ : n, ∑ _ : n, (2 : ℝ) ^ (2 * b) := by
                    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
                    have hle := rat_abs_le_two_pow (hbB i k l).1
                    calc |(B i k l : ℝ)| ^ 2 ≤ ((2 : ℝ) ^ b) ^ 2 :=
                          pow_le_pow_left₀ (abs_nonneg _) hle 2
                      _ = (2 : ℝ) ^ (2 * b) := by rw [← pow_mul, mul_comm]
              _ = (Fintype.card n : ℝ) ^ 2 * (2 : ℝ) ^ (2 * b) := by
                    simp [Finset.sum_const, sq, mul_assoc]
        _ = T_ub := by simp [T_ub, Finset.sum_const, mul_assoc]
    have heig_le : ∀ k : n, hQ_herm.eigenvalues k ≤ T_ub := fun k ↦ by
      have hsum : ∑ j : n, hQ_herm.eigenvalues j = Q.trace.re := by
        have ht := hQ_herm.trace_eq_sum_eigenvalues
        have hc : (∑ j : n, ((hQ_herm.eigenvalues j : ℝ) : ℂ)) =
            ((∑ j : n, hQ_herm.eigenvalues j : ℝ) : ℂ) :=
          (Complex.ofReal_sum Finset.univ hQ_herm.eigenvalues).symm
        simpa using (congrArg Complex.re (ht.trans hc)).symm
      have hsingle : hQ_herm.eigenvalues k ≤ ∑ j : n, hQ_herm.eigenvalues j :=
        Finset.single_le_sum (fun j _ ↦ hBpd.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ k)
      exact hsingle.trans (hsum ▸ htr_le)
    have hmax_le : hQ_herm.maxEigenvalue ≤ α := by
      have h1 : hQ_herm.maxEigenvalue ≤ T_ub := by
        rw [IsHermitian.maxEigenvalue_eq_sup']
        exact Finset.sup'_le _ _ fun k _ ↦ heig_le k
      have h2 : T_ub ≤ α := by
        have hn1 : 1 ≤ Fintype.card n := Fintype.card_pos
        calc T_ub = T_ub ^ 1 * 1 := by ring
          _ ≤ T_ub ^ Fintype.card n * (2 : ℝ) ^ (2 * b * Fintype.card n ^ 3) :=
              mul_le_mul (pow_le_pow_right₀ hTub_ge1 hn1) (one_le_pow₀ (by norm_num))
                zero_le_one (by positivity)
          _ ≤ α := le_max_right _ _
      exact h1.trans h2
    have hmin_ge : α⁻¹ ≤ hQ_herm.minEigenvalue := by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hQ_herm.eigenvalues
      have hmin_eq : hQ_herm.minEigenvalue = hQ_herm.eigenvalues k₀ := by
        rw [IsHermitian.minEigenvalue_eq_inf']; exact hk₀
      have hdet_eq : Q.det.re = ∏ j : n, hQ_herm.eigenvalues j := by
        have h := hQ_herm.det_eq_prod_eigenvalues
        have hc : (∏ j : n, ((hQ_herm.eigenvalues j : ℝ) : ℂ)) =
            ((∏ j : n, hQ_herm.eigenvalues j : ℝ) : ℂ) :=
          (Complex.ofReal_prod Finset.univ hQ_herm.eigenvalues).symm
        rw [hBpd.posSemidef.det_eq_ofReal_re] at h
        exact Complex.ofReal_injective (h.trans hc)
      have hprod_le : (∏ j : n, hQ_herm.eigenvalues j) ≤
          hQ_herm.minEigenvalue * T_ub ^ (Fintype.card n - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ hQ_herm.eigenvalues (Finset.mem_univ k₀), ← hmin_eq]
        refine mul_le_mul_of_nonneg_left ?_ (hmin_eq ▸ (hBpd.eigenvalues_pos k₀).le)
        have herase : ∀ s : Finset n, ∏ j ∈ s, hQ_herm.eigenvalues j ≤ T_ub ^ s.card := fun s ↦ by
          refine Finset.cons_induction (by simp) (fun a t _ ih ↦ ?_) s
          rw [Finset.prod_cons, Finset.card_cons, pow_succ']
          exact mul_le_mul (heig_le a) ih
            (Finset.prod_nonneg fun j _ ↦ hBpd.posSemidef.eigenvalues_nonneg j) (by positivity)
        simpa [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ] using
          herase (Finset.univ.erase k₀)
      have hdet_lb := ratKraus_det_re_ge hbB hBpd
      have hprod_ge : ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 3))⁻¹ ≤
          hQ_herm.minEigenvalue * T_ub ^ Fintype.card n := by
        calc ((2 : ℝ) ^ (2 * b * Fintype.card n ^ 3))⁻¹
            ≤ hQ_herm.minEigenvalue * T_ub ^ (Fintype.card n - 1) :=
              hdet_lb.trans (hdet_eq ▸ hprod_le)
          _ ≤ hQ_herm.minEigenvalue * T_ub ^ Fintype.card n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hTub_ge1 (Nat.sub_le (Fintype.card n) 1))
                (hmin_eq ▸ (hBpd.eigenvalues_pos k₀).le)
      have h1_le : 1 ≤ hQ_herm.minEigenvalue *
          (T_ub ^ Fintype.card n * (2 : ℝ) ^ (2 * b * Fintype.card n ^ 3)) := by
        have hm := mul_le_mul_of_nonneg_right hprod_ge
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * b * Fintype.card n ^ 3))
        rwa [inv_mul_cancel₀ (by positivity), mul_assoc] at hm
      have h1_le_α : 1 ≤ hQ_herm.minEigenvalue * α :=
        h1_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (hmin_eq ▸ (hBpd.eigenvalues_pos k₀).le))
      have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact (inv_le_iff_one_le_mul₀' hα_pos).mpr (by rwa [mul_comm])
    exact ⟨(posSemidef_sub_smul_one_iff_le_minEigenvalue hQ_herm).mpr hmin_ge,
      (posSemidef_smul_one_sub_iff_maxEigenvalue_le hQ_herm).mpr hmax_le⟩
  have hdual_eq : dualKraus (ratKrausToComplex A) = ratKrausToComplex (fun i ↦ (A i)ᵀ) := by
    rw [dualKraus_def, ratKrausToComplex_def, ratKrausToComplex_def]
    funext i; ext k l
    simp
  have hb_dual : IsRatBitBounded b (fun i ↦ (A i)ᵀ) := fun i k l ↦ hb i l k
  have hd1 := haux A hb h1
  have hd2 := haux (fun i ↦ (A i)ᵀ) hb_dual (hdual_eq ▸ h2)
  rw [← hdual_eq] at hd2
  rw [hasKrausSpectralEnvelope_def]
  exact ⟨le_max_left _ _, hd1.1, hd1.2, hd2.1, hd2.2⟩

/-- The zero rational Kraus family satisfies `IsRatBitBounded b` for every bit bound `b`. -/
@[simp]
theorem isRatBitBounded_zero {ι n : Type*} (b : ℕ) :
    IsRatBitBounded b (0 : ι → Matrix n n ℚ) :=
  fun _ _ _ ↦ ⟨by simp, Nat.one_le_two_pow⟩

end BlowupAndLoewner

end Matrix
