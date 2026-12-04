/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Controllability.OutputFeedback
public import PaperLib.Optimization.Control.KalmanYakubovichPopov

import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Strict Positive Realness and Sector Kalman–Yakubovich–Popov Bridge

This module develops the algebraic and frequency-domain theory of sector-transformed
single-input single-output (SISO) linear time-invariant systems $(A, B, C)$ and **strict
positive realness** (`Matrix.IsStrictlyPositiveReal`), bridging directly to the finite-dimensional
Kalman–Yakubovich–Popov (KYP) Linear Matrix Inequality theorem
(`Matrix.exists_posDef_kyp_of_hurwitz_freq_lt`):

1. **Sector closed-loop matrix and feedback invariants**: the rank-one shifted matrix
   `Matrix.sectorClosedLoopMatrix A B C lam_m = A - lam_m • Matrix.vecMulVec B C`, its
   characteristic polynomial `χ_{A - lam_m B Cᵀ} = χ_A + lam_m N_{A, B, C}`, unconditional
   invariance of the SISO numerator polynomial `Matrix.sisoNumerPoly` under rank-one output
   feedback over any commutative ring (`Matrix.sisoNumerPoly_add_smul_vecMulVec`,
   `Matrix.sisoNumerPoly_sectorClosedLoopMatrix`), controllability/observability invariance
   (`Matrix.isControllable_sectorClosedLoopMatrix_iff`,
   `Matrix.isObservable_sectorClosedLoopMatrix_iff`), and coprimality of the sector numerator and
   denominator polynomials `D + lam_M N` and `D + lam_m N` for minimal triples with
   `lam_m ≠ lam_M`.
2. **Sherman–Morrison transfer identities and sector transform**: the closed-loop transfer identity
   `G̃(s) = G(s) / (1 + lam_m G(s))` away from eigenvalues of `A` and `A - lam_m B Cᵀ`, the
   totalization-free sector-transformed rational transfer function
   `Matrix.sisoSectorTransform` (`1 + (lam_M - lam_m) G̃(s)`), its imaginary-axis frequency
   response `Matrix.sisoSectorTransformResp`, Hermitian conjugate symmetry, and exact agreement
   with `(1 + lam_M G(jω)) (1 + lam_m G(jω))⁻¹` whenever `det (jω I - A) ≠ 0`.
3. **Strict positive realness and sector KYP LMI bridge**: `Matrix.IsStrictlyPositiveReal`,
   exact equivalence with the shifted frequency-domain inequality
   `Re G̃_{-B}(jω) < (lam_M - lam_m)⁻¹` for `lam_m < lam_M`
   (`Matrix.isStrictlyPositiveReal_iff_hurwitz_and_freq_lt`), strict and Lyapunov-perturbed KYP
   LMI existence (`Matrix.exists_posDef_kyp_strict_of_isStrictlyPositiveReal`,
   `Matrix.exists_posDef_kyp_of_isStrictlyPositiveReal`), sector quadratic dissipation
   (`Matrix.dotProduct_sector_kyp_le_neg_mul`, `Matrix.dotProduct_sector_lyapunov_le_neg_mul`),
   and concrete `Fin 2` positive and negative sharpness witnesses
   (`Matrix.isStrictlyPositiveReal_finTwo_witnesses`).

## Main declarations

* `Matrix.sectorClosedLoopMatrix`, `Matrix.sectorClosedLoopMatrix_mulVec`,
  `Matrix.charpoly_sectorClosedLoopMatrix`, `Matrix.sisoDenomPoly_sectorClosedLoopMatrix`,
  `Matrix.sisoNumerPoly_add_smul_vecMulVec`, `Matrix.sisoNumerPoly_sectorClosedLoopMatrix`.
* `Matrix.isControllable_sectorClosedLoopMatrix_iff`,
  `Matrix.isObservable_sectorClosedLoopMatrix_iff`,
  `Matrix.isCoprime_sector_polys_of_minimal`, `Matrix.isCoprime_sector_polys_real`.
* `Matrix.sisoTransferFun_sectorClosedLoopMatrix`, `Matrix.sisoSectorTransform`,
  `Matrix.sisoSectorTransform_eq_div`, `Matrix.sisoSectorTransform_eq_mul_inv`,
  `Matrix.sisoSectorTransformResp`, `Matrix.sisoSectorTransformResp_neg_eq_star`,
  `Matrix.sisoSectorTransformResp_eq_mul_inv_of_isHurwitzStable`.
* `Matrix.IsStrictlyPositiveReal`, `Matrix.isStrictlyPositiveReal_iff_ratio_of_denom_ne_zero`,
  `Matrix.isStrictlyPositiveReal_iff_hurwitz_and_freq_lt`,
  `Matrix.exists_posDef_kyp_strict_of_isStrictlyPositiveReal`,
  `Matrix.exists_posDef_kyp_of_isStrictlyPositiveReal`,
  `Matrix.dotProduct_sector_kyp_le_neg_mul`, `Matrix.dotProduct_sector_lyapunov_le_neg_mul`.
* `Matrix.isStrictlyPositiveReal_finTwo_witnesses`.
-/

public section

open Matrix Polynomial

namespace Matrix

/-! ### 1. Sector closed-loop matrix, polynomial invariants, and minimality -/

section SectorClosedLoop

variable {n R : Type*}

/-- Closed-loop state matrix `A - lam_m • (B Cᵀ)` obtained from static negative output feedback
`u = -lam_m (C · x)` on a SISO system `(A, B, C)`. -/
def sectorClosedLoopMatrix [Ring R] (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    Matrix n n R :=
  A - lam_m • Matrix.vecMulVec B C

/-- Definitional expansion of `Matrix.sectorClosedLoopMatrix`. -/
theorem sectorClosedLoopMatrix_def [Ring R] (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    sectorClosedLoopMatrix A B C lam_m = A - lam_m • Matrix.vecMulVec B C := by
  rfl

/-- Entrywise evaluation of `Matrix.sectorClosedLoopMatrix`. -/
@[simp, grind =]
theorem sectorClosedLoopMatrix_apply [Ring R] (A : Matrix n n R) (B C : n → R) (lam_m : R)
    (i j : n) :
    sectorClosedLoopMatrix A B C lam_m i j = A i j - lam_m * (B i * C j) := by
  rfl

/-- Additive rank-one form `A + (-lam_m) • (B Cᵀ)` of `Matrix.sectorClosedLoopMatrix`. -/
theorem sectorClosedLoopMatrix_eq_add_neg [Ring R] (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    sectorClosedLoopMatrix A B C lam_m = A + (-lam_m) • Matrix.vecMulVec B C := by
  rw [sectorClosedLoopMatrix_def, neg_smul, sub_eq_add_neg]

/-- Entrywise functoriality of `Matrix.sectorClosedLoopMatrix` along a ring homomorphism. -/
theorem sectorClosedLoopMatrix_map {S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    (sectorClosedLoopMatrix A B C lam_m).map f =
      sectorClosedLoopMatrix (A.map f) (f ∘ B) (f ∘ C) (f lam_m) := by
  ext i j
  simp [sectorClosedLoopMatrix_apply]

private lemma sectorClosedLoopMatrix_map_ofReal (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m : ℝ) :
    (sectorClosedLoopMatrix A B C lam_m).map Complex.ofReal =
      sectorClosedLoopMatrix (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)
        (lam_m : ℂ) := by
  ext i j
  simp [sectorClosedLoopMatrix_apply]

/-- Action of `Matrix.sectorClosedLoopMatrix A B C lam_m` on a state vector `x`. -/
theorem sectorClosedLoopMatrix_mulVec [Fintype n] [CommRing R] (A : Matrix n n R) (B C : n → R)
    (lam_m : R) (x : n → R) :
    sectorClosedLoopMatrix A B C lam_m *ᵥ x = A *ᵥ x - (lam_m * dotProduct C x) • B := by
  rw [sectorClosedLoopMatrix_def, sub_mulVec, smul_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, mulVec, dotProduct, vecMulVec_apply, smul_eq_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sectorClosedLoopMatrix_eq_add_mul_mul [CommRing R] (A : Matrix n n R)
    (B C : n → R) (lam_m : R) :
    sectorClosedLoopMatrix A B C lam_m =
      A + replicateCol (Fin 1) B * (Matrix.of fun (_ _ : Fin 1) ↦ -lam_m) *
        replicateRow (Fin 1) C := by
  ext i j
  simp only [sectorClosedLoopMatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Fin.sum_univ_one, replicateCol_apply, replicateRow_apply, Matrix.of_apply]
  ring

/-- Characteristic polynomial of `sectorClosedLoopMatrix A B C lam_m`:
`χ_{A - lam_m B Cᵀ} = χ_A + C(lam_m) * sisoNumerPoly A B C`. -/
theorem charpoly_sectorClosedLoopMatrix [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    (sectorClosedLoopMatrix A B C lam_m).charpoly =
      A.charpoly + Polynomial.C lam_m * sisoNumerPoly A B C := by
  rw [sectorClosedLoopMatrix_eq_add_neg, charpoly_add_smul_vecMulVec, map_neg, neg_mul,
    sub_neg_eq_add]

/-- Denominator polynomial of `sectorClosedLoopMatrix A B C lam_m`:
`sisoDenomPoly (A - lam_m B Cᵀ) = sisoDenomPoly A + C(lam_m) * sisoNumerPoly A B C`. -/
theorem sisoDenomPoly_sectorClosedLoopMatrix [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m) =
      sisoDenomPoly A + Polynomial.C lam_m * sisoNumerPoly A B C := by
  simpa only [sisoDenomPoly_def] using charpoly_sectorClosedLoopMatrix A B C lam_m

/-- **Unconditional invariance of `Matrix.sisoNumerPoly` under rank-one output feedback**:
over any commutative ring `R`, `sisoNumerPoly (A + α • B Cᵀ) B C = sisoNumerPoly A B C`. -/
theorem sisoNumerPoly_add_smul_vecMulVec [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (α : R) :
    sisoNumerPoly (A + α • Matrix.vecMulVec B C) B C = sisoNumerPoly A B C := by
  set A' : Matrix n n R := A + α • Matrix.vecMulVec B C
  set M : Matrix n n R[X] := A.charmatrix
  set M' : Matrix n n R[X] := A'.charmatrix
  set bC : n → R[X] := Polynomial.C ∘ B
  set cC : n → R[X] := Polynomial.C ∘ C
  have hM' : M' = M - Polynomial.C α • Matrix.vecMulVec bC cC := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [M', M, A', bC, cC, charmatrix_apply_eq, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Function.comp_apply, map_add, map_mul]
      ring
    · simp only [M', M, A', bC, cC, charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Function.comp_apply,
        map_add, map_mul]
      ring
  have hvec : M' *ᵥ (M.adjugate *ᵥ bC) = M'.det • bC := by
    have hdet : M'.det = M.det - Polynomial.C α * dotProduct cC (M.adjugate *ᵥ bC) := by
      simpa only [M', M, A', bC, cC, charpoly, sisoNumerPoly_def] using
        charpoly_add_smul_vecMulVec A B C α
    have hrank : (Matrix.vecMulVec bC cC) *ᵥ (M.adjugate *ᵥ bC) =
        dotProduct cC (M.adjugate *ᵥ bC) • bC := funext fun i ↦ by
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    conv_lhs => rw [hM']
    rw [sub_mulVec, smul_mulVec, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec,
      one_mulVec, hrank, smul_smul, ← sub_smul, ← hdet]
  have heq_mul : M'.det • (M.adjugate *ᵥ bC) = M'.det • (M'.adjugate *ᵥ bC) := by
    calc M'.det • (M.adjugate *ᵥ bC)
        = (M'.adjugate * M') *ᵥ (M.adjugate *ᵥ bC) := by
          rw [Matrix.adjugate_mul, smul_mulVec, one_mulVec]
      _ = M'.adjugate *ᵥ (M' *ᵥ (M.adjugate *ᵥ bC)) := (mulVec_mulVec _ _ _).symm
      _ = M'.adjugate *ᵥ (M'.det • bC) := by rw [hvec]
      _ = M'.det • (M'.adjugate *ᵥ bC) := by rw [mulVec_smul]
  have hreg : IsLeftRegular M'.det := (A'.charpoly_monic).isRegular.left
  have hadj_vec : M'.adjugate *ᵥ bC = M.adjugate *ᵥ bC := funext fun i ↦
    (hreg (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun heq_mul i)).symm
  rw [sisoNumerPoly_def, sisoNumerPoly_def]
  exact congrArg (dotProduct cC) hadj_vec

/-- Invariance of `Matrix.sisoNumerPoly` under `Matrix.sectorClosedLoopMatrix`. -/
theorem sisoNumerPoly_sectorClosedLoopMatrix [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    sisoNumerPoly (sectorClosedLoopMatrix A B C lam_m) B C = sisoNumerPoly A B C := by
  rw [sectorClosedLoopMatrix_eq_add_neg, sisoNumerPoly_add_smul_vecMulVec]

/-- Static output feedback `A - lam_m B Cᵀ` preserves Kalman controllability over any commutative
ring. -/
theorem isControllable_sectorClosedLoopMatrix_iff [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    IsControllable (sectorClosedLoopMatrix A B C lam_m) (replicateCol (Fin 1) B) ↔
      IsControllable A (replicateCol (Fin 1) B) := by
  rw [sectorClosedLoopMatrix_eq_add_mul_mul]
  exact isControllable_add_mul_mul_iff (Matrix.of fun (_ _ : Fin 1) ↦ -lam_m)
    (replicateRow (Fin 1) C)

/-- Static output feedback `A - lam_m B Cᵀ` preserves Kalman observability over any commutative
ring. -/
theorem isObservable_sectorClosedLoopMatrix_iff [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (B C : n → R) (lam_m : R) :
    IsObservable (sectorClosedLoopMatrix A B C lam_m) (replicateRow (Fin 1) C) ↔
      IsObservable A (replicateRow (Fin 1) C) := by
  rw [sectorClosedLoopMatrix_eq_add_mul_mul]
  exact isObservable_add_mul_mul_iff (replicateCol (Fin 1) B)
    (Matrix.of fun (_ _ : Fin 1) ↦ -lam_m)

private lemma isCoprime_add_C_mul_of_ne {K : Type*} [Field K] {D N : K[X]}
    (hcop : IsCoprime D N) {lam_m lam_M : K} (hne : lam_m ≠ lam_M) :
    IsCoprime (D + Polynomial.C lam_M * N) (D + Polynomial.C lam_m * N) := by
  rcases hcop with ⟨a, b, hab⟩
  have hdiff : lam_M - lam_m ≠ 0 := sub_ne_zero.mpr hne.symm
  set c : K[X] := Polynomial.C (lam_M - lam_m)⁻¹
  refine ⟨c * (b - a * Polynomial.C lam_m), c * (a * Polynomial.C lam_M - b), ?_⟩
  have hcmul : c * Polynomial.C (lam_M - lam_m) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hdiff, map_one]
  have hcomb :
      c * (b - a * Polynomial.C lam_m) * (D + Polynomial.C lam_M * N) +
        c * (a * Polynomial.C lam_M - b) * (D + Polynomial.C lam_m * N) =
      (c * Polynomial.C (lam_M - lam_m)) * (a * D + b * N) := by
    rw [map_sub]
    ring
  rw [hcomb, hcmul, one_mul, hab]

/-- Over an algebraically closed field, the sector numerator `D + lam_M N` and denominator
`D + lam_m N` are coprime whenever `(A, B, C)` is minimal and `lam_m ≠ lam_M`. -/
theorem isCoprime_sector_polys_of_minimal {K : Type*} [Field K] [IsAlgClosed K]
    [Fintype n] [DecidableEq n] {A : Matrix n n K} {B C : n → K}
    (hctrl : IsControllable A (replicateCol (Fin 1) B))
    (hobs : IsObservable A (replicateRow (Fin 1) C))
    {lam_m lam_M : K} (hne : lam_m ≠ lam_M) :
    IsCoprime (sisoDenomPoly A + Polynomial.C lam_M * sisoNumerPoly A B C)
      (sisoDenomPoly A + Polynomial.C lam_m * sisoNumerPoly A B C) := by
  rw [sisoDenomPoly_def]
  exact isCoprime_add_C_mul_of_ne (isCoprime_charpoly_sisoNumerPoly_of_minimal hctrl hobs) hne

/-- Over `ℝ`, the sector numerator `D + lam_M N` and denominator `D + lam_m N` are coprime whenever
`(A, B, C)` is minimal and `lam_m ≠ lam_M`. -/
theorem isCoprime_sector_polys_real [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} {B C : n → ℝ}
    (hctrl : IsControllable A (replicateCol (Fin 1) B))
    (hobs : IsObservable A (replicateRow (Fin 1) C))
    {lam_m lam_M : ℝ} (hne : lam_m ≠ lam_M) :
    IsCoprime (sisoDenomPoly A + Polynomial.C lam_M * sisoNumerPoly A B C)
      (sisoDenomPoly A + Polynomial.C lam_m * sisoNumerPoly A B C) := by
  rw [sisoDenomPoly_def]
  exact isCoprime_add_C_mul_of_ne (isCoprime_charpoly_sisoNumerPoly_real hctrl hobs) hne

end SectorClosedLoop

/-! ### 2. Sherman–Morrison transfer identities and sector transform -/

section SectorTransform

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- Negating the input vector `b` negates `Matrix.sisoTransferFun`. -/
theorem sisoTransferFun_neg_right [Field K] (A : Matrix n n K) (b c : n → K) (s : K) :
    sisoTransferFun A (-b) c s = -sisoTransferFun A b c s := by
  simp only [sisoTransferFun_def, mulVec_neg, dotProduct_neg]

/-- Negating the input vector `B` negates `Matrix.sisoFreqResp`. -/
theorem sisoFreqResp_neg_right (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    sisoFreqResp A (-B) C ω = -sisoFreqResp A B C ω := by
  have hcomp : Complex.ofReal ∘ (-B) = -(Complex.ofReal ∘ B) := by
    ext i; simp
  rw [sisoFreqResp_eq_sisoTransferFun, hcomp, sisoTransferFun_neg_right,
    ← sisoFreqResp_eq_sisoTransferFun]

/-- Return-difference identity away from eigenvalues of `A`:
`1 + lam_m * G(s) = D_{A - lam_m B Cᵀ}(s) / D_A(s)`. -/
theorem one_add_mul_sisoTransferFun_eq_div [Field K] (A : Matrix n n K) (B C : n → K)
    (lam_m : K) {s : K} (hden : (sisoDenomPoly A).eval s ≠ 0) :
    1 + lam_m * sisoTransferFun A B C s =
      (sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m)).eval s / (sisoDenomPoly A).eval s := by
  rw [sisoDenomPoly_sectorClosedLoopMatrix, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, sisoTransferFun_eq_div A B C hden, mul_div_assoc', one_add_div hden]

/-- Away from eigenvalues of `A`, `1 + lam_m * G(s) ≠ 0` holds if and only if
`det (s I - (A - lam_m B Cᵀ)) ≠ 0`. -/
theorem one_add_mul_sisoTransferFun_ne_zero_iff [Field K] (A : Matrix n n K) (B C : n → K)
    (lam_m : K) {s : K} (hden : (sisoDenomPoly A).eval s ≠ 0) :
    1 + lam_m * sisoTransferFun A B C s ≠ 0 ↔
      (sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m)).eval s ≠ 0 := by
  rw [one_add_mul_sisoTransferFun_eq_div A B C lam_m hden, div_ne_zero_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hden⟩⟩

/-- **Sherman–Morrison SISO closed-loop transfer identity**: whenever `D_A(s) ≠ 0` and
`1 + lam_m * G(s) ≠ 0`, the closed-loop transfer function equals
`G(s) / (1 + lam_m * G(s))`. -/
theorem sisoTransferFun_sectorClosedLoopMatrix [Field K] (A : Matrix n n K) (B C : n → K)
    (lam_m : K) {s : K} (hden : (sisoDenomPoly A).eval s ≠ 0)
    (hret : 1 + lam_m * sisoTransferFun A B C s ≠ 0) :
    sisoTransferFun (sectorClosedLoopMatrix A B C lam_m) B C s =
      sisoTransferFun A B C s / (1 + lam_m * sisoTransferFun A B C s) := by
  have hden' : (sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m)).eval s ≠ 0 :=
    (one_add_mul_sisoTransferFun_ne_zero_iff A B C lam_m hden).mp hret
  rw [sisoTransferFun_eq_div _ B C hden', sisoNumerPoly_sectorClosedLoopMatrix,
    one_add_mul_sisoTransferFun_eq_div A B C lam_m hden, sisoTransferFun_eq_div A B C hden,
    div_div_div_cancel_right₀ hden]

/-- Totalization-free sector-transformed SISO transfer function
`Ḡ(s) = 1 + (lam_M - lam_m) * G_{A - lam_m B Cᵀ}(s)` over a field `K`. Away from eigenvalues of
`A` and `A - lam_m B Cᵀ`, this coincides with `(1 + lam_M G(s)) (1 + lam_m G(s))⁻¹`, and at poles
of `A` that are not poles of `A - lam_m B Cᵀ` it yields the true rational analytic continuation
`(D(s) + lam_M N(s)) / (D(s) + lam_m N(s))`. -/
noncomputable def sisoSectorTransform [Field K] (A : Matrix n n K) (B C : n → K)
    (lam_m lam_M s : K) : K :=
  1 + (lam_M - lam_m) * sisoTransferFun (sectorClosedLoopMatrix A B C lam_m) B C s

/-- Definitional expansion of `Matrix.sisoSectorTransform`. -/
theorem sisoSectorTransform_def [Field K] (A : Matrix n n K) (B C : n → K) (lam_m lam_M s : K) :
    sisoSectorTransform A B C lam_m lam_M s =
      1 + (lam_M - lam_m) * sisoTransferFun (sectorClosedLoopMatrix A B C lam_m) B C s := by
  rfl

/-- Rational polynomial-ratio formula for `Matrix.sisoSectorTransform`:
whenever `D_{A - lam_m B Cᵀ}(s) ≠ 0`, `Ḡ(s) = (D_A(s) + lam_M N(s)) / (D_A(s) + lam_m N(s))`. -/
theorem sisoSectorTransform_eq_div [Field K] (A : Matrix n n K) (B C : n → K) (lam_m lam_M : K)
    {s : K} (hden' : (sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m)).eval s ≠ 0) :
    sisoSectorTransform A B C lam_m lam_M s =
      ((sisoDenomPoly A).eval s + lam_M * (sisoNumerPoly A B C).eval s) /
        ((sisoDenomPoly A).eval s + lam_m * (sisoNumerPoly A B C).eval s) := by
  have hden_eq : (sisoDenomPoly (sectorClosedLoopMatrix A B C lam_m)).eval s =
      (sisoDenomPoly A).eval s + lam_m * (sisoNumerPoly A B C).eval s := by
    rw [sisoDenomPoly_sectorClosedLoopMatrix, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C]
  have hden_ne : (sisoDenomPoly A).eval s + lam_m * (sisoNumerPoly A B C).eval s ≠ 0 :=
    hden_eq ▸ hden'
  rw [sisoSectorTransform_def, sisoTransferFun_eq_div _ B C hden',
    sisoNumerPoly_sectorClosedLoopMatrix, hden_eq, mul_div_assoc', one_add_div hden_ne]
  congr 1
  ring

/-- Fractional-linear form of `Matrix.sisoSectorTransform`: whenever `D_A(s) ≠ 0` and
`1 + lam_m G(s) ≠ 0`, `Ḡ(s) = (1 + lam_M G(s)) (1 + lam_m G(s))⁻¹`. -/
theorem sisoSectorTransform_eq_mul_inv [Field K] (A : Matrix n n K) (B C : n → K)
    (lam_m lam_M : K) {s : K} (hden : (sisoDenomPoly A).eval s ≠ 0)
    (hret : 1 + lam_m * sisoTransferFun A B C s ≠ 0) :
    sisoSectorTransform A B C lam_m lam_M s =
      (1 + lam_M * sisoTransferFun A B C s) * (1 + lam_m * sisoTransferFun A B C s)⁻¹ := by
  rw [sisoSectorTransform_def, sisoTransferFun_sectorClosedLoopMatrix A B C lam_m hden hret,
    mul_div_assoc', one_add_div hret, div_eq_mul_inv]
  congr 1
  ring

/-- Imaginary-axis frequency response of the sector-transformed SISO system:
`Ḡ(jω) = 1 + (lam_M - lam_m) * G_{A - lam_m B Cᵀ}(jω)`. -/
noncomputable def sisoSectorTransformResp (A : Matrix n n ℝ) (B C : n → ℝ)
    (lam_m lam_M ω : ℝ) : ℂ :=
  1 + ((lam_M - lam_m : ℝ) : ℂ) * sisoFreqResp (sectorClosedLoopMatrix A B C lam_m) B C ω

/-- Definitional expansion of `Matrix.sisoSectorTransformResp`. -/
theorem sisoSectorTransformResp_def (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m lam_M ω : ℝ) :
    sisoSectorTransformResp A B C lam_m lam_M ω =
      1 + ((lam_M - lam_m : ℝ) : ℂ) * sisoFreqResp (sectorClosedLoopMatrix A B C lam_m) B C ω := by
  rfl

/-- Bridge expressing `Matrix.sisoSectorTransformResp` via `Matrix.sisoSectorTransform` at
`s = jω`. -/
theorem sisoSectorTransformResp_eq_sisoSectorTransform (A : Matrix n n ℝ) (B C : n → ℝ)
    (lam_m lam_M ω : ℝ) :
    sisoSectorTransformResp A B C lam_m lam_M ω =
      sisoSectorTransform (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)
        (lam_m : ℂ) (lam_M : ℂ) (Complex.I * (ω : ℂ)) := by
  rw [sisoSectorTransformResp_def, sisoSectorTransform_def, sisoFreqResp_eq_sisoTransferFun,
    sectorClosedLoopMatrix_map_ofReal, Complex.ofReal_sub]

/-- Hermitian conjugate symmetry `Ḡ(-jω) = star (Ḡ(jω))` of `Matrix.sisoSectorTransformResp`. -/
@[simp, grind =]
theorem sisoSectorTransformResp_neg_eq_star (A : Matrix n n ℝ) (B C : n → ℝ)
    (lam_m lam_M ω : ℝ) :
    sisoSectorTransformResp A B C lam_m lam_M (-ω) =
      star (sisoSectorTransformResp A B C lam_m lam_M ω) := by
  rw [sisoSectorTransformResp_def, sisoSectorTransformResp_def, sisoFreqResp_neg_eq_star,
    star_add, star_one, star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Evenness `Re Ḡ(-jω) = Re Ḡ(jω)` of the real part of `Matrix.sisoSectorTransformResp`. -/
@[grind =]
theorem re_sisoSectorTransformResp_neg (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m lam_M ω : ℝ) :
    (sisoSectorTransformResp A B C lam_m lam_M (-ω)).re =
      (sisoSectorTransformResp A B C lam_m lam_M ω).re := by
  rw [sisoSectorTransformResp_neg_eq_star, Complex.star_def, Complex.conj_re]

/-- Polynomial-ratio formula along `jℝ` when `A - lam_m B Cᵀ` is Hurwitz-stable. -/
theorem sisoSectorTransformResp_eq_div_of_isHurwitzStable {A : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m : ℝ} (hH : (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable) (lam_M ω : ℝ) :
    sisoSectorTransformResp A B C lam_m lam_M ω =
      ((sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) +
          (lam_M : ℂ) * (sisoNumerPoly (A.map Complex.ofReal) (Complex.ofReal ∘ B)
            (Complex.ofReal ∘ C)).eval (Complex.I * (ω : ℂ))) /
        ((sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) +
          (lam_m : ℂ) * (sisoNumerPoly (A.map Complex.ofReal) (Complex.ofReal ∘ B)
            (Complex.ofReal ∘ C)).eval (Complex.I * (ω : ℂ))) := by
  have hden' : (sisoDenomPoly (sectorClosedLoopMatrix (A.map Complex.ofReal) (Complex.ofReal ∘ B)
      (Complex.ofReal ∘ C) (lam_m : ℂ))).eval (Complex.I * (ω : ℂ)) ≠ 0 := by
    rw [← sectorClosedLoopMatrix_map_ofReal]
    exact sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hH ω
  rw [sisoSectorTransformResp_eq_sisoSectorTransform,
    sisoSectorTransform_eq_div _ _ _ _ _ hden']

/-- When `A - lam_m B Cᵀ` is Hurwitz-stable and `jω` is not an eigenvalue of `A`, the return
difference `1 + lam_m G(jω)` is nonzero. -/
theorem one_add_mul_sisoFreqResp_ne_zero_of_isHurwitzStable {A : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m : ℝ} (hH : (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable) {ω : ℝ}
    (hden : (sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) ≠ 0) :
    1 + (lam_m : ℂ) * sisoFreqResp A B C ω ≠ 0 := by
  rw [sisoFreqResp_eq_sisoTransferFun,
    one_add_mul_sisoTransferFun_ne_zero_iff _ _ _ _ hden, ← sectorClosedLoopMatrix_map_ofReal]
  exact sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hH ω

/-- Fractional-linear frequency-response identity: when `A - lam_m B Cᵀ` is Hurwitz-stable and
`jω` is not an eigenvalue of `A`,
`Ḡ(jω) = (1 + lam_M G(jω)) (1 + lam_m G(jω))⁻¹`. -/
theorem sisoSectorTransformResp_eq_mul_inv_of_isHurwitzStable {A : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m : ℝ} (hH : (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable) (lam_M : ℝ) {ω : ℝ}
    (hden : (sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) ≠ 0) :
    sisoSectorTransformResp A B C lam_m lam_M ω =
      (1 + (lam_M : ℂ) * sisoFreqResp A B C ω) * (1 + (lam_m : ℂ) * sisoFreqResp A B C ω)⁻¹ := by
  have hret := one_add_mul_sisoFreqResp_ne_zero_of_isHurwitzStable hH hden
  rw [sisoSectorTransformResp_eq_sisoSectorTransform, sisoFreqResp_eq_sisoTransferFun]
  exact sisoSectorTransform_eq_mul_inv _ _ _ _ _ hden hret

end SectorTransform

/-! ### 3. Strict positive realness and the sector KYP LMI bridge -/

section StrictlyPositiveReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Strict positive realness** of the sector-transformed biproper transfer function
`Ḡ(s) = 1 + (lam_M - lam_m) G_{A - lam_m B Cᵀ}(s)` (which equals
`(1 + lam_M G(s)) (1 + lam_m G(s))⁻¹` away from eigenvalues of `A`): the closed-loop matrix
`A - lam_m B Cᵀ` is Hurwitz-stable and `Re Ḡ(jω) > 0` for all `ω : ℝ`. Because `Ḡ(∞) = 1 > 0`,
the infinite-frequency condition holds automatically. -/
def IsStrictlyPositiveReal (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m lam_M : ℝ) : Prop :=
  (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable ∧
    ∀ ω : ℝ, 0 < (sisoSectorTransformResp A B C lam_m lam_M ω).re

/-- Definitional expansion of `Matrix.IsStrictlyPositiveReal`. -/
theorem isStrictlyPositiveReal_def (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m lam_M : ℝ) :
    IsStrictlyPositiveReal A B C lam_m lam_M =
      ((sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable ∧
        ∀ ω : ℝ, 0 < (sisoSectorTransformResp A B C lam_m lam_M ω).re) := by
  rfl

/-- Characterization of `Matrix.IsStrictlyPositiveReal`. -/
@[simp, grind =]
theorem isStrictlyPositiveReal_iff (A : Matrix n n ℝ) (B C : n → ℝ) (lam_m lam_M : ℝ) :
    IsStrictlyPositiveReal A B C lam_m lam_M ↔
      (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable ∧
        ∀ ω : ℝ, 0 < (sisoSectorTransformResp A B C lam_m lam_M ω).re := by
  rfl

/-- Equivalence between `Matrix.IsStrictlyPositiveReal` and the direct fractional-linear formula
`(1 + lam_M G(jω)) (1 + lam_m G(jω))⁻¹` whenever `A` has no imaginary-axis eigenvalues. -/
theorem isStrictlyPositiveReal_iff_ratio_of_denom_ne_zero {A : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m lam_M : ℝ}
    (hden : ∀ ω : ℝ, (sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) ≠ 0) :
    IsStrictlyPositiveReal A B C lam_m lam_M ↔
      (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable ∧
        ∀ ω : ℝ, 1 + (lam_m : ℂ) * sisoFreqResp A B C ω ≠ 0 ∧
          0 < ((1 + (lam_M : ℂ) * sisoFreqResp A B C ω) *
            (1 + (lam_m : ℂ) * sisoFreqResp A B C ω)⁻¹).re := by
  refine ⟨fun ⟨hH, hpos⟩ ↦ ⟨hH, fun ω ↦ ?_⟩, fun ⟨hH, hratio⟩ ↦ ⟨hH, fun ω ↦ ?_⟩⟩
  · refine ⟨one_add_mul_sisoFreqResp_ne_zero_of_isHurwitzStable hH (hden ω), ?_⟩
    rw [← sisoSectorTransformResp_eq_mul_inv_of_isHurwitzStable hH lam_M (hden ω)]
    exact hpos ω
  · rw [sisoSectorTransformResp_eq_mul_inv_of_isHurwitzStable hH lam_M (hden ω)]
    exact (hratio ω).2

/-- Pointwise frequency-domain equivalence for `lam_m < lam_M`:
`0 < Re Ḡ(jω)` holds if and only if `Re G_{A - lam_m B Cᵀ, -B, C}(jω) < (lam_M - lam_m)⁻¹`. -/
theorem re_sisoSectorTransformResp_pos_iff_re_sisoFreqResp_neg_lt (A : Matrix n n ℝ)
    (B C : n → ℝ) {lam_m lam_M : ℝ} (hlam : lam_m < lam_M) (ω : ℝ) :
    0 < (sisoSectorTransformResp A B C lam_m lam_M ω).re ↔
      (sisoFreqResp (sectorClosedLoopMatrix A B C lam_m) (-B) C ω).re < (lam_M - lam_m)⁻¹ := by
  have hk : 0 < lam_M - lam_m := sub_pos.mpr hlam
  have hre : (sisoSectorTransformResp A B C lam_m lam_M ω).re =
      1 - (lam_M - lam_m) * (sisoFreqResp (sectorClosedLoopMatrix A B C lam_m) (-B) C ω).re := by
    rw [sisoSectorTransformResp_def, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sisoFreqResp_neg_right,
      Complex.neg_re]
    ring
  rw [hre, sub_pos, ← one_div, lt_div_iff₀' hk]

/-- **Frequency-domain equivalence of strict positive realness with the KYP sector inequality**:
for `lam_m < lam_M`, `IsStrictlyPositiveReal A B C lam_m lam_M` holds if and only if
`A - lam_m B Cᵀ` is Hurwitz-stable and `Re G_{A - lam_m B Cᵀ, -B, C}(jω) < (lam_M - lam_m)⁻¹`
for all `ω : ℝ`. -/
theorem isStrictlyPositiveReal_iff_hurwitz_and_freq_lt (A : Matrix n n ℝ) (B C : n → ℝ)
    {lam_m lam_M : ℝ} (hlam : lam_m < lam_M) :
    IsStrictlyPositiveReal A B C lam_m lam_M ↔
      (sectorClosedLoopMatrix A B C lam_m).IsHurwitzStable ∧
        ∀ ω : ℝ, (sisoFreqResp (sectorClosedLoopMatrix A B C lam_m) (-B) C ω).re <
          (lam_M - lam_m)⁻¹ := by
  simp only [isStrictlyPositiveReal_iff,
    re_sisoSectorTransformResp_pos_iff_re_sisoFreqResp_neg_lt A B C hlam]

/-- **Strict KYP LMI theorem from strict positive realness (unperturbed)**: if `lam_m < lam_M` and
`IsStrictlyPositiveReal A B C lam_m lam_M`, then there exists a symmetric positive-definite `P`
satisfying the strict KYP LMI for `(A - lam_m B Cᵀ, -B, C)` with sector gain `lam_M - lam_m`. -/
theorem exists_posDef_kyp_strict_of_isStrictlyPositiveReal (A : Matrix n n ℝ) (B C : n → ℝ)
    {lam_m lam_M : ℝ} (hlam : lam_m < lam_M) (hspr : IsStrictlyPositiveReal A B C lam_m lam_M) :
    ∃ P : Matrix n n ℝ, P.IsSymm ∧ P.PosDef ∧
      (-(PaperLib.Dynamics.kypMatrix (sectorClosedLoopMatrix A B C lam_m) (-B) C 0 P
        (2 * (lam_M - lam_m)⁻¹) (-1) 0)).PosDef := by
  obtain ⟨hH, hfreq⟩ := (isStrictlyPositiveReal_iff_hurwitz_and_freq_lt A B C hlam).mp hspr
  exact exists_posDef_kyp_strict_of_hurwitz_freq_lt
    (sectorClosedLoopMatrix A B C lam_m) hH (-B) C (sub_pos.mpr hlam) hfreq

/-- **Perturbed KYP LMI theorem from strict positive realness (with Lyapunov decay margin)**:
if `lam_m < lam_M` and `IsStrictlyPositiveReal A B C lam_m lam_M`, then there exist a symmetric
positive-definite `P` and `ε > 0` satisfying the Lyapunov-perturbed strict KYP LMI for
`(A - lam_m B Cᵀ, -B, C)` with sector gain `lam_M - lam_m`. -/
theorem exists_posDef_kyp_of_isStrictlyPositiveReal (A : Matrix n n ℝ) (B C : n → ℝ)
    {lam_m lam_M : ℝ} (hlam : lam_m < lam_M) (hspr : IsStrictlyPositiveReal A B C lam_m lam_M) :
    ∃ (P : Matrix n n ℝ) (ε : ℝ), P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧
      (-(PaperLib.Dynamics.kypMatrix
          (sectorClosedLoopMatrix A B C lam_m + (ε / 2) • (1 : Matrix n n ℝ))
          (-B) C 0 P (2 * (lam_M - lam_m)⁻¹) (-1) 0)).PosDef := by
  obtain ⟨hH, hfreq⟩ := (isStrictlyPositiveReal_iff_hurwitz_and_freq_lt A B C hlam).mp hspr
  exact exists_posDef_kyp_of_hurwitz_freq_lt
    (sectorClosedLoopMatrix A B C lam_m) hH (-B) C (sub_pos.mpr hlam) hfreq

/-- **Sector quadratic dissipation inequality**: from a perturbed KYP LMI certificate on
`(A - lam_m B Cᵀ, -B, C)` with `lam_m < lam_M`, every state `x` and scalar feedback value `φ`
satisfy the dissipation inequality with sector supply
`2 (lam_M - lam_m)⁻¹ (φ - lam_m (C · x)) (lam_M (C · x) - φ)`. -/
theorem dotProduct_sector_kyp_le_neg_mul {A P : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m lam_M ε : ℝ} (hlam : lam_m < lam_M) (hP : P.IsSymm)
    (hkyp : (-(PaperLib.Dynamics.kypMatrix
        (sectorClosedLoopMatrix A B C lam_m + (ε / 2) • (1 : Matrix n n ℝ))
        (-B) C 0 P (2 * (lam_M - lam_m)⁻¹) (-1) 0)).PosDef)
    (x : n → ℝ) (φ : ℝ) :
    2 * dotProduct x (P *ᵥ (A *ᵥ x - φ • B)) +
        2 * (lam_M - lam_m)⁻¹ * (φ - lam_m * dotProduct C x) * (lam_M * dotProduct C x - φ) ≤
      -ε * dotProduct x (P *ᵥ x) := by
  set y : ℝ := dotProduct C x
  set u : ℝ := φ - lam_m * y
  have hbase := dotProduct_kyp_le_neg_mul hP hkyp x u
  have hdrift : sectorClosedLoopMatrix A B C lam_m *ᵥ x + u • (-B) = A *ᵥ x - φ • B := by
    rw [sectorClosedLoopMatrix_mulVec, smul_neg]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, u, y]
    ring
  have hne : lam_M - lam_m ≠ 0 := (sub_pos.mpr hlam).ne'
  have hsupply : 2 * u * (y - (lam_M - lam_m)⁻¹ * u) =
      2 * (lam_M - lam_m)⁻¹ * (φ - lam_m * y) * (lam_M * y - φ) := by
    have hy : y = (lam_M - lam_m)⁻¹ * ((lam_M - lam_m) * y) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    conv_lhs => rw [hy]
    dsimp only [u]
    ring
  rwa [hdrift, hsupply] at hbase

/-- **Exponential Lyapunov decay for sector-bounded feedback**: under a perturbed sector KYP LMI
certificate with `lam_m < lam_M`, any scalar `φ` satisfying the sector condition
`0 ≤ (φ - lam_m (C · x)) * (lam_M (C · x) - φ)` obeys
`2 x · (P (A x - φ B)) ≤ -ε x · (P x)`. -/
theorem dotProduct_sector_lyapunov_le_neg_mul {A P : Matrix n n ℝ} {B C : n → ℝ}
    {lam_m lam_M ε : ℝ} (hlam : lam_m < lam_M) (hP : P.IsSymm)
    (hkyp : (-(PaperLib.Dynamics.kypMatrix
        (sectorClosedLoopMatrix A B C lam_m + (ε / 2) • (1 : Matrix n n ℝ))
        (-B) C 0 P (2 * (lam_M - lam_m)⁻¹) (-1) 0)).PosDef)
    (x : n → ℝ) {φ : ℝ}
    (hsec : 0 ≤ (φ - lam_m * dotProduct C x) * (lam_M * dotProduct C x - φ)) :
    2 * dotProduct x (P *ᵥ (A *ᵥ x - φ • B)) ≤ -ε * dotProduct x (P *ᵥ x) := by
  have hbase := dotProduct_sector_kyp_le_neg_mul hlam hP hkyp x φ
  have hnonneg :
      0 ≤ 2 * (lam_M - lam_m)⁻¹ * (φ - lam_m * dotProduct C x) * (lam_M * dotProduct C x - φ) := by
    have hcoeff : 0 ≤ 2 * (lam_M - lam_m)⁻¹ := by
      have hk : 0 < lam_M - lam_m := sub_pos.mpr hlam
      positivity
    simpa only [mul_assoc] using mul_nonneg hcoeff hsec
  linarith

end StrictlyPositiveReal

/-! ### 4. Concrete `Fin 2` strict positive realness and sharpness witnesses -/

section Witnesses

private def sprOscA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -2 | _, _ => 0

private def sprOscB : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1

private def sprOscC : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 0

private lemma isHurwitzStable_sectorClosedLoop_sprOsc {lam_m : ℝ} (hlam : -1 < lam_m) :
    (sectorClosedLoopMatrix sprOscA sprOscB sprOscC lam_m).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [sectorClosedLoopMatrix_apply, sprOscA, sprOscB, sprOscC, Matrix.of_apply]
  constructor <;> linarith

private lemma re_sisoFreqResp_sectorClosedLoop_sprOsc {lam_m : ℝ} (hlam : -1 < lam_m) (ω : ℝ) :
    (sisoFreqResp (sectorClosedLoopMatrix sprOscA sprOscB sprOscC lam_m) sprOscB sprOscC ω).re =
      (1 + lam_m - ω ^ 2) / ((1 + lam_m - ω ^ 2) ^ 2 + (2 * ω) ^ 2) := by
  set A' : Matrix (Fin 2) (Fin 2) ℝ := sectorClosedLoopMatrix sprOscA sprOscB sprOscC lam_m
  set z : ℂ := Complex.I * (ω : ℂ)
  set M : Matrix (Fin 2) (Fin 2) ℂ := z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A'.map Complex.ofReal
  have hdet : M.det = z ^ 2 + 2 * z + ((1 + lam_m : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [M, A', sectorClosedLoopMatrix_apply, sprOscA, sprOscB, sprOscC, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    push_cast
    ring
  have hdet_ne : M.det ≠ 0 := by
    simpa only [sisoDenomPoly_eval] using
      sisoDenomPoly_imag_ne_zero_of_isHurwitzStable
        (isHurwitzStable_sectorClosedLoop_sprOsc hlam) ω
  have hsol : M *ᵥ (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) =
      Complex.ofReal ∘ sprOscB := by
    ext i
    fin_cases i
    · simp only [M, A', sectorClosedLoopMatrix_apply, sprOscA, sprOscB, sprOscC, mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.map_apply, Matrix.of_apply, smul_eq_mul, Function.comp_apply]
      push_cast
      ring
    · change (M *ᵥ fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) 1 =
        (Complex.ofReal ∘ sprOscB) 1
      have hrow : (M *ᵥ fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) 1 =
          M 1 0 * (1 / M.det) + M 1 1 * (z / M.det) := by
        simp [mulVec, dotProduct, Fin.sum_univ_two]
      have hM10 : M 1 0 = ((1 + lam_m : ℝ) : ℂ) := by
        simp only [M, A', sectorClosedLoopMatrix_apply, sprOscA, sprOscB, sprOscC,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Matrix.of_apply, smul_eq_mul]
        push_cast
        ring
      have hM11 : M 1 1 = z + 2 := by
        simp only [M, A', sectorClosedLoopMatrix_apply, sprOscA, sprOscB, sprOscC,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
          Matrix.of_apply, smul_eq_mul]
        push_cast
        ring
      rw [hrow, hM10, hM11,
        show ((1 + lam_m : ℝ) : ℂ) * (1 / M.det) + (z + 2) * (z / M.det) =
          (z ^ 2 + 2 * z + ((1 + lam_m : ℝ) : ℂ)) / M.det by ring,
        ← hdet, div_self hdet_ne]
      rfl
  have hMinv : M⁻¹ *ᵥ (Complex.ofReal ∘ sprOscB) =
      (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) := by
    rw [← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne),
      one_mulVec]
  rw [sisoFreqResp_def]
  change (dotProduct (Complex.ofReal ∘ sprOscC) (M⁻¹ *ᵥ (Complex.ofReal ∘ sprOscB))).re = _
  rw [hMinv]
  have hdot : dotProduct (Complex.ofReal ∘ sprOscC)
      (fun i : Fin 2 ↦ match i with | 0 => 1 / M.det | 1 => z / M.det) =
      1 / (z ^ 2 + 2 * z + ((1 + lam_m : ℝ) : ℂ)) := by
    simp [sprOscC, dotProduct, Fin.sum_univ_two, hdet]
  rw [hdot]
  have hdenom_eq : (z ^ 2 + 2 * z + ((1 + lam_m : ℝ) : ℂ)) =
      ((1 + lam_m - ω ^ 2 : ℝ) : ℂ) + ((2 * ω : ℝ) : ℂ) * Complex.I := by
    dsimp only [z]
    apply Complex.ext
    · simp [sq]; ring
    · simp [sq]
  have hnum_eq : (1 : ℂ) = ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by simp
  rw [hdenom_eq, hnum_eq, Complex.div_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.normSq_apply]
  ring

private lemma re_sisoSectorTransformResp_sprOsc {lam_m : ℝ} (hlam : -1 < lam_m) (lam_M ω : ℝ) :
    (sisoSectorTransformResp sprOscA sprOscB sprOscC lam_m lam_M ω).re =
      (ω ^ 4 + (4 - 2 * (1 + lam_m) - (lam_M - lam_m)) * ω ^ 2 + (1 + lam_m) * (1 + lam_M)) /
        ((1 + lam_m - ω ^ 2) ^ 2 + (2 * ω) ^ 2) := by
  have hden_pos : 0 < (1 + lam_m - ω ^ 2) ^ 2 + (2 * ω) ^ 2 := by
    by_cases hω : ω = 0
    · subst hω; nlinarith
    · have h2 : 0 < (2 * ω) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hω)
      nlinarith [sq_nonneg (1 + lam_m - ω ^ 2)]
  rw [sisoSectorTransformResp_def, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_sisoFreqResp_sectorClosedLoop_sprOsc hlam ω, mul_div_assoc', one_add_div hden_pos.ne']
  congr 1
  ring

/-- **Positive strict positive realness witness and negative sharpness witnesses on `Fin 2`**:
on the damped-oscillator triple `(A, B, C)` on `Fin 2`,
1. `(A, B, C)` is strictly positive real on the two-sided sector `(-1/2, 1/2)` (with
   `lam_m < 0 < lam_M`) and admits a symmetric positive-definite `P` and `ε > 0` solving the
   perturbed sector KYP LMI;
2. on the wider sector `(-1/2, 9)`, `A - lam_m B Cᵀ` remains Hurwitz-stable and `Re Ḡ(0) > 0`,
   yet `Re Ḡ(2) < 0`, so `¬ IsStrictlyPositiveReal A B C (-1/2) 9`;
3. on the sign-flipped triple `(A, -B, C)` with sector `(0, 1)`, `A` is Hurwitz-stable yet
   `Re Ḡ(0) = 0 ≤ 0`, so `¬ IsStrictlyPositiveReal A (-B) C 0 1`. -/
theorem isStrictlyPositiveReal_finTwo_witnesses :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B C : Fin 2 → ℝ),
      IsStrictlyPositiveReal A B C (-1 / 2) (1 / 2) ∧
      (∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (ε : ℝ), P.IsSymm ∧ P.PosDef ∧ 0 < ε ∧
        (-(PaperLib.Dynamics.kypMatrix
            (sectorClosedLoopMatrix A B C (-1 / 2) + (ε / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (-B) C 0 P (2 * ((1 / 2 : ℝ) - (-1 / 2))⁻¹) (-1) 0)).PosDef) ∧
      ((sectorClosedLoopMatrix A B C (-1 / 2)).IsHurwitzStable ∧
        0 < (sisoSectorTransformResp A B C (-1 / 2) 9 0).re ∧
        (sisoSectorTransformResp A B C (-1 / 2) 9 2).re < 0 ∧
        ¬ IsStrictlyPositiveReal A B C (-1 / 2) 9) ∧
      ((sectorClosedLoopMatrix A (-B) C 0).IsHurwitzStable ∧
        (sisoSectorTransformResp A (-B) C 0 1 0).re = 0 ∧
        ¬ IsStrictlyPositiveReal A (-B) C 0 1) := by
  have hm : (-1 : ℝ) < -1 / 2 := by norm_num
  have hspr : IsStrictlyPositiveReal sprOscA sprOscB sprOscC (-1 / 2) (1 / 2) := by
    refine ⟨isHurwitzStable_sectorClosedLoop_sprOsc hm, fun ω ↦ ?_⟩
    rw [re_sisoSectorTransformResp_sprOsc hm (1 / 2) ω]
    have hnum : 0 < ω ^ 4 + (4 - 2 * (1 + (-1 / 2 : ℝ)) - ((1 / 2 : ℝ) - (-1 / 2))) * ω ^ 2 +
        (1 + (-1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) := by
      have hsq : 0 ≤ ω ^ 2 := sq_nonneg ω
      have h4 : 0 ≤ ω ^ 4 := by positivity
      nlinarith
    have hden : 0 < (1 + (-1 / 2 : ℝ) - ω ^ 2) ^ 2 + (2 * ω) ^ 2 := by
      by_cases hω : ω = 0
      · subst hω; norm_num
      · have h2 : 0 < (2 * ω) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hω)
        nlinarith [sq_nonneg (1 + (-1 / 2 : ℝ) - ω ^ 2)]
    exact div_pos hnum hden
  have hkyp := exists_posDef_kyp_of_isStrictlyPositiveReal sprOscA sprOscB sprOscC
    (by norm_num : (-1 / 2 : ℝ) < 1 / 2) hspr
  have hre0_wide : 0 < (sisoSectorTransformResp sprOscA sprOscB sprOscC (-1 / 2) 9 0).re := by
    rw [re_sisoSectorTransformResp_sprOsc hm 9 0]
    norm_num
  have hre2_wide : (sisoSectorTransformResp sprOscA sprOscB sprOscC (-1 / 2) 9 2).re < 0 := by
    rw [re_sisoSectorTransformResp_sprOsc hm 9 2]
    norm_num
  have hnspr_wide : ¬ IsStrictlyPositiveReal sprOscA sprOscB sprOscC (-1 / 2) 9 := fun h ↦ by
    linarith [h.2 2]
  have hzero_mat : sectorClosedLoopMatrix sprOscA (-sprOscB) sprOscC 0 =
      sectorClosedLoopMatrix sprOscA sprOscB sprOscC 0 := by
    ext i j; simp [sectorClosedLoopMatrix_apply]
  have hH0 : (sectorClosedLoopMatrix sprOscA (-sprOscB) sprOscC 0).IsHurwitzStable := by
    rw [hzero_mat]
    exact isHurwitzStable_sectorClosedLoop_sprOsc (by norm_num)
  have hre0_neg : (sisoSectorTransformResp sprOscA (-sprOscB) sprOscC 0 1 0).re = 0 := by
    rw [sisoSectorTransformResp_def, hzero_mat, sisoFreqResp_neg_right, Complex.add_re,
      Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.neg_re, re_sisoFreqResp_sectorClosedLoop_sprOsc (by norm_num : (-1 : ℝ) < 0) 0]
    norm_num
  have hnspr_neg : ¬ IsStrictlyPositiveReal sprOscA (-sprOscB) sprOscC 0 1 := fun h ↦ by
    linarith [h.2 0]
  exact ⟨sprOscA, sprOscB, sprOscC, hspr, hkyp,
    ⟨isHurwitzStable_sectorClosedLoop_sprOsc hm, hre0_wide, hre2_wide, hnspr_wide⟩,
    ⟨hH0, hre0_neg, hnspr_neg⟩⟩

end Witnesses

end Matrix
