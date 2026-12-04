/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.LMIRegion.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Chilali--Gahinet LMI Stability Criterion and Dissipative-Hamiltonian Characterization

Lyapunov-type linear matrix inequality (LMI) characterizations of regional $\Omega$-stability for
complex and real square matrices over arbitrary finite index types, together with their
dissipative-Hamiltonian (DH) factorizations and lifted convex feasible sets:

1. **LMI stability and DH operators**: `PaperLib.Matrix.extLMIStabOp`,
   `PaperLib.Matrix.realLMIStabOp`, `PaperLib.Matrix.extDHLMIOp`, `PaperLib.Matrix.realDHLMIOp`,
   complete `_def`/`_apply`/Hermitian/symmetric/complexification/algebraic-identity APIs, and the
   standard real DH matrix predicate `PaperLib.Matrix.IsDissipativeHamiltonian` with spectral
   nonpositivity and Hurwitz stability.
2. **Kronecker quadratic, diagonal, and similarity congruence laws**: rank-one left-eigenvector
   evaluation (`PaperLib.Matrix.extLMIStabOp_quadForm_left_eigenvector`), diagonal reduction
   (`PaperLib.Matrix.posDef_neg_extLMIStabOp_diagonal_one`), and similarity congruence
   (`PaperLib.Matrix.extLMIStabOp_conj_similarity`).
3. **Complex and real Chilali--Gahinet theorems**:
   `PaperLib.Matrix.isComplexOmegaStable_extLMIRegion_iff` (proved via Schur unitary
   triangularization and upper-triangular diagonal scaling, with no Jordan normal form) and
   `PaperLib.Matrix.isOmegaStable_lmiRegion_iff` (proved by taking the real part
   $X_{\mathrm{re}} = \frac{1}{2}(X + \bar{X})$ of a complex certificate).
4. **Complex and real DH characterizations and lifted convexity**:
   `PaperLib.Matrix.isComplexOmegaStable_extLMIRegion_iff_dh`,
   `PaperLib.Matrix.isOmegaStable_lmiRegion_iff_dh`, the lifted feasible sets
   `PaperLib.Matrix.extDHFeasibleSet` and `PaperLib.Matrix.realDHFeasibleSet`, their real
   convexity, and concrete `Fin 2` Hurwitz and Schur DH witnesses.

## Main definitions

* `PaperLib.Matrix.extLMIStabOp`, `PaperLib.Matrix.realLMIStabOp`,
  `PaperLib.Matrix.extDHLMIOp`, `PaperLib.Matrix.realDHLMIOp`.
* `PaperLib.Matrix.IsDissipativeHamiltonian`.
* `PaperLib.Matrix.extDHFeasibleSet`, `PaperLib.Matrix.realDHFeasibleSet`.
* `PaperLib.Matrix.hurwitzWitnessJ`, `PaperLib.Matrix.hurwitzWitnessR`,
  `PaperLib.Matrix.hurwitzWitnessQ`, `PaperLib.Matrix.hurwitzWitnessP`.

## Main results

* `PaperLib.Matrix.isHermitian_extLMIStabOp`, `PaperLib.Matrix.isSymm_realLMIStabOp`,
  `PaperLib.Matrix.realLMIStabOp_map_ofReal`, `PaperLib.Matrix.isHermitian_extDHLMIOp`,
  `PaperLib.Matrix.extDHLMIOp_eq_extLMIStabOp`, `PaperLib.Matrix.isSymm_realDHLMIOp`,
  `PaperLib.Matrix.realDHLMIOp_map_ofReal`, `PaperLib.Matrix.realDHLMIOp_eq_realLMIStabOp`.
* `PaperLib.Matrix.IsDissipativeHamiltonian.re_eigenvalue_nonpos`,
  `PaperLib.Matrix.isHurwitzStable_of_dh_posDef`.
* `PaperLib.Matrix.extLMIStabOp_quadForm_left_eigenvector`,
  `PaperLib.Matrix.posDef_neg_extLMIStabOp_diagonal_one`,
  `PaperLib.Matrix.extLMIStabOp_conj_similarity`.
* `PaperLib.Matrix.isComplexOmegaStable_extLMIRegion_iff`,
  `PaperLib.Matrix.isOmegaStable_lmiRegion_iff`.
* `PaperLib.Matrix.isComplexOmegaStable_extLMIRegion_iff_dh`,
  `PaperLib.Matrix.isOmegaStable_lmiRegion_iff_dh`.
* `PaperLib.Matrix.convex_extDHFeasibleSet`,
  `PaperLib.Matrix.isComplexOmegaStable_extLMIRegion_iff_mem_extDHFeasibleSet`,
  `PaperLib.Matrix.convex_realDHFeasibleSet`,
  `PaperLib.Matrix.isOmegaStable_lmiRegion_iff_mem_realDHFeasibleSet`.
* `PaperLib.Matrix.mem_lmiRegion_hurwitz_iff`,
  `PaperLib.Matrix.hurwitzWitness_mem_realDHFeasibleSet`,
  `PaperLib.Matrix.isOmegaStable_hurwitzWitness`,
  `PaperLib.Matrix.schurDHWitness_mem_realDHFeasibleSet`,
  `PaperLib.Matrix.isOmegaStable_half_one_unitDisk_via_dh`.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*, SIAM, 1994, DOI: 10.1137/1.9781611970777.
* M. Chilali and P. Gahinet, *$H_\infty$ design with pole placement constraints: an LMI approach*,
  IEEE Trans. Automat. Control 41 (1996), 358–367, DOI: 10.1109/9.486637.
* G.-R. Duan and H.-H. Yu, *LMIs in Control Systems*, CRC Press, 2013, DOI: 10.1201/b15060.
* N. Gillis, V. Mehrmann, and P. Sharma, *Computing the nearest stable matrix pairs*,
  Numer. Linear Algebra Appl. 25 (2018), DOI: 10.1002/nla.2153.
* C. Mehl, V. Mehrmann, and M. Wojtylak, *Distance problems for dissipative Hamiltonian systems
  and related matrix polynomials*, Linear Algebra Appl. 623 (2020), 335–366,
  DOI: 10.1016/j.laa.2020.05.026.
-/

public section

open Matrix Polynomial
open scoped ComplexOrder ComplexConjugate Kronecker Matrix

namespace PaperLib.Matrix

/-! ### Private Transfer Lemmas for Real/Complex Definiteness and Conjugation -/

section PrivateHelpers

private lemma re_star_dotProduct_map_ofReal_mulVec {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ (M.map Complex.ofRealHom) *ᵥ v).re =
      (fun i ↦ (v i).re) ⬝ᵥ M *ᵥ (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ M *ᵥ (fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.re_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma isHermitian_of_isSymm_map_ofReal {s : Type*} {B : Matrix s s ℝ} (hB : B.IsSymm) :
    (B.map Complex.ofRealHom).IsHermitian := by
  rw [IsHermitian, conjTranspose_map_ofReal, hB.eq]

private lemma posSemidef_map_ofReal {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (M.map Complex.ofRealHom).PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  have hH : (M.map Complex.ofRealHom).IsHermitian := by
    rw [IsHermitian, conjTranspose_map_ofReal, ← conjTranspose_eq_transpose_of_trivial,
      hM.isHermitian.eq]
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦
    Complex.nonneg_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
  rw [re_star_dotProduct_map_ofReal_mulVec]
  exact add_nonneg (hM.dotProduct_mulVec_nonneg _) (hM.dotProduct_mulVec_nonneg _)

private lemma posDef_map_ofReal_iff {n : Type*} [Finite n] {M : Matrix n n ℝ} :
    (M.map Complex.ofRealHom).PosDef ↔ M.PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  constructor
  · intro hM
    have hH : M.IsHermitian := by
      ext i j; have h := hM.isHermitian.apply i j
      simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_inj] at h; simpa using h
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
    have hv : (fun i ↦ (x i : ℂ)) ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by simpa using congrFun h0 i)
    have hpos := (Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hv)).1
    rw [re_star_dotProduct_map_ofReal_mulVec] at hpos; simpa using hpos
  · intro hM
    have hH : (M.map Complex.ofRealHom).IsHermitian := by
      rw [IsHermitian, conjTranspose_map_ofReal, ← conjTranspose_eq_transpose_of_trivial,
        hM.isHermitian.eq]
    refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦
      Complex.pos_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self v).symm⟩
    rw [re_star_dotProduct_map_ofReal_mulVec]
    by_cases hre : (fun i ↦ (v i).re) = 0
    · have him : (fun i ↦ (v i).im) ≠ 0 := fun h0 ↦ hv (funext fun i ↦
        Complex.ext (congrFun hre i) (congrFun h0 i))
      rw [hre]; simpa using hM.dotProduct_mulVec_pos him
    · exact add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hre)
        (hM.posSemidef.dotProduct_mulVec_nonneg _)

private lemma posDef_map_conj {n : Type*} [Finite n] {M : Matrix n n ℂ} (hM : M.PosDef) :
    (M.map (starRingEnd ℂ)).PosDef := by
  let _ : Fintype n := Fintype.ofFinite n
  have hH : (M.map (starRingEnd ℂ)).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, Matrix.map_apply, starRingEnd_apply, star_star]
    exact (hM.isHermitian.apply j i).symm
  refine PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  let w : n → ℂ := fun i ↦ star (v i)
  have hw : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by simpa [w] using congrArg star (congrFun h0 i))
  have hquad : star v ⬝ᵥ (M.map (starRingEnd ℂ)) *ᵥ v = star (star w ⬝ᵥ M *ᵥ w) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.map_apply, star_sum, star_mul',
      star_star, w, starRingEnd_apply]
  have hpos := Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hw)
  rw [hquad, Complex.pos_iff]
  exact ⟨by simpa [Complex.star_def] using hpos.1, by simp [hpos.2.symm]⟩

private lemma map_ofReal_mul {m k n : Type*} [Fintype k] (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_conj_mul_ofReal {m k n : Type*} [Fintype k]
    (A : Matrix m k ℝ) (X : Matrix k n ℂ) :
    (A.map Complex.ofRealHom * X).map (starRingEnd ℂ) =
      A.map Complex.ofRealHom * X.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

end PrivateHelpers

/-! ### LMI Stability Operators and Dissipative-Hamiltonian Matrices -/

section LMIStabilityOperators

variable {s n : Type*}

/-- The **complex extended-LMI stability operator**
`B ⊗ₖ X + C ⊗ₖ (A * X) + Cᴴ ⊗ₖ (A * X)ᴴ` for complex square matrices
`B C : Matrix s s ℂ` and `A X : Matrix n n ℂ`. -/
def extLMIStabOp [Fintype n] (B C : Matrix s s ℂ) (A X : Matrix n n ℂ) :
    Matrix (s × n) (s × n) ℂ :=
  B ⊗ₖ X + C ⊗ₖ (A * X) + Cᴴ ⊗ₖ (A * X)ᴴ

/-- Definitional unfolding of `PaperLib.Matrix.extLMIStabOp`. -/
theorem extLMIStabOp_def [Fintype n] (B C : Matrix s s ℂ) (A X : Matrix n n ℂ) :
    extLMIStabOp B C A X = B ⊗ₖ X + C ⊗ₖ (A * X) + Cᴴ ⊗ₖ (A * X)ᴴ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.extLMIStabOp`. -/
@[simp, grind =]
theorem extLMIStabOp_apply [Fintype n] (B C : Matrix s s ℂ) (A X : Matrix n n ℂ)
    (p q : s × n) :
    extLMIStabOp B C A X p q =
      B p.1 q.1 * X p.2 q.2 + C p.1 q.1 * (A * X) p.2 q.2 +
        star (C q.1 p.1) * star ((A * X) q.2 p.2) := by
  simp only [extLMIStabOp, Matrix.add_apply, kroneckerMap_apply, conjTranspose_apply]

/-- If `B` and `X` are Hermitian, then `extLMIStabOp B C A X` is Hermitian. -/
theorem isHermitian_extLMIStabOp [Fintype n] {B : Matrix s s ℂ} (hB : B.IsHermitian)
    (C : Matrix s s ℂ) (A : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (extLMIStabOp B C A X).IsHermitian := by
  rw [extLMIStabOp_def, add_assoc]
  refine IsHermitian.add (by rw [IsHermitian, conjTranspose_kronecker, hB.eq, hX.eq]) ?_
  rw [IsHermitian, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]

/-- The **real LMI stability operator**
`B ⊗ₖ X + C ⊗ₖ (A * X) + Cᵀ ⊗ₖ (A * X)ᵀ` for real square matrices
`B C : Matrix s s ℝ` and `A X : Matrix n n ℝ`. -/
def realLMIStabOp [Fintype n] (B C : Matrix s s ℝ) (A X : Matrix n n ℝ) :
    Matrix (s × n) (s × n) ℝ :=
  B ⊗ₖ X + C ⊗ₖ (A * X) + Cᵀ ⊗ₖ (A * X)ᵀ

/-- Definitional unfolding of `PaperLib.Matrix.realLMIStabOp`. -/
theorem realLMIStabOp_def [Fintype n] (B C : Matrix s s ℝ) (A X : Matrix n n ℝ) :
    realLMIStabOp B C A X = B ⊗ₖ X + C ⊗ₖ (A * X) + Cᵀ ⊗ₖ (A * X)ᵀ := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.realLMIStabOp`. -/
@[simp, grind =]
theorem realLMIStabOp_apply [Fintype n] (B C : Matrix s s ℝ) (A X : Matrix n n ℝ)
    (p q : s × n) :
    realLMIStabOp B C A X p q =
      B p.1 q.1 * X p.2 q.2 + C p.1 q.1 * (A * X) p.2 q.2 +
        C q.1 p.1 * (A * X) q.2 p.2 := by
  simp only [realLMIStabOp, Matrix.add_apply, kroneckerMap_apply, transpose_apply]

/-- If `B` and `X` are symmetric, then `realLMIStabOp B C A X` is symmetric. -/
theorem isSymm_realLMIStabOp [Fintype n] {B : Matrix s s ℝ} (hB : B.IsSymm)
    (C : Matrix s s ℝ) (A : Matrix n n ℝ) {X : Matrix n n ℝ} (hX : X.IsSymm) :
    (realLMIStabOp B C A X).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [transpose_apply, realLMIStabOp_apply, hB.apply b a, hX.apply j i]; ring

/-- Embedding `realLMIStabOp B C A X` into `ℂ` yields `extLMIStabOp` on the complexified
matrices. -/
theorem realLMIStabOp_map_ofReal [Fintype n] (B C : Matrix s s ℝ) (A X : Matrix n n ℝ) :
    (realLMIStabOp B C A X).map Complex.ofRealHom =
      extLMIStabOp (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (A.map Complex.ofRealHom) (X.map Complex.ofRealHom) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, realLMIStabOp_apply, extLMIStabOp_apply,
    ← map_ofReal_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- The **complex dissipative-Hamiltonian LMI operator**
$B \otimes P + (C - C^{\mathsf{H}}) \otimes J - (C + C^{\mathsf{H}}) \otimes R$, linear in the
lifted triple `(J, R, P)` (where `P = Q⁻¹` in the DH factorization `A = (J - R) * Q`). -/
def extDHLMIOp (B C : Matrix s s ℂ) (J R P : Matrix n n ℂ) : Matrix (s × n) (s × n) ℂ :=
  B ⊗ₖ P + (C - Cᴴ) ⊗ₖ J - (C + Cᴴ) ⊗ₖ R

/-- Definitional unfolding of `PaperLib.Matrix.extDHLMIOp`. -/
theorem extDHLMIOp_def (B C : Matrix s s ℂ) (J R P : Matrix n n ℂ) :
    extDHLMIOp B C J R P = B ⊗ₖ P + (C - Cᴴ) ⊗ₖ J - (C + Cᴴ) ⊗ₖ R := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.extDHLMIOp`. -/
@[simp, grind =]
theorem extDHLMIOp_apply (B C : Matrix s s ℂ) (J R P : Matrix n n ℂ) (p q : s × n) :
    extDHLMIOp B C J R P p q =
      B p.1 q.1 * P p.2 q.2 + (C p.1 q.1 - star (C q.1 p.1)) * J p.2 q.2 -
        (C p.1 q.1 + star (C q.1 p.1)) * R p.2 q.2 := by
  simp only [extDHLMIOp, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply,
    conjTranspose_apply]

/-- If `B`, `R`, `P` are Hermitian and `J` is skew-Hermitian (`Jᴴ = -J`), then
`extDHLMIOp B C J R P` is Hermitian. -/
theorem isHermitian_extDHLMIOp {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ)
    {J R P : Matrix n n ℂ} (hJ : Jᴴ = -J) (hR : R.IsHermitian) (hP : P.IsHermitian) :
    (extDHLMIOp B C J R P).IsHermitian := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hJi : star (J j i) = -J i j := by
    simpa [conjTranspose_apply] using congrFun (congrFun hJ i) j
  simp only [conjTranspose_apply, extDHLMIOp_apply, star_sub, star_add, star_mul', star_star,
    hB.apply a b, hP.apply i j, hR.apply i j, hJi]; ring

/-- Algebraic identification of `extDHLMIOp B C J R Q⁻¹` with `extLMIStabOp B C A Q⁻¹` whenever
`A = (J - R) * Q` with `Jᴴ = -J`, `R.IsHermitian`, and `Q.PosDef`. -/
theorem extDHLMIOp_eq_extLMIStabOp [Fintype n] [DecidableEq n] (B C : Matrix s s ℂ)
    {A J R Q : Matrix n n ℂ} (hJ : Jᴴ = -J) (hR : R.IsHermitian) (hQ : Q.PosDef)
    (hA : A = (J - R) * Q) :
    extDHLMIOp B C J R Q⁻¹ = extLMIStabOp B C A Q⁻¹ := by
  have hAQ : A * Q⁻¹ = J - R := by
    rw [hA, Matrix.mul_assoc, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.mul_one]
  have hAQH : (A * Q⁻¹)ᴴ = -J - R := by rw [hAQ, conjTranspose_sub, hJ, hR.eq]
  rw [extDHLMIOp_def, extLMIStabOp_def, hAQH, hAQ]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, kroneckerMap_apply,
    conjTranspose_apply]; ring

/-- The **real dissipative-Hamiltonian LMI operator**
$B \otimes P + (C - C^{\mathsf{T}}) \otimes J - (C + C^{\mathsf{T}}) \otimes R$, linear in the
lifted triple `(J, R, P)`. -/
def realDHLMIOp (B C : Matrix s s ℝ) (J R P : Matrix n n ℝ) : Matrix (s × n) (s × n) ℝ :=
  B ⊗ₖ P + (C - Cᵀ) ⊗ₖ J - (C + Cᵀ) ⊗ₖ R

/-- Definitional unfolding of `PaperLib.Matrix.realDHLMIOp`. -/
theorem realDHLMIOp_def (B C : Matrix s s ℝ) (J R P : Matrix n n ℝ) :
    realDHLMIOp B C J R P = B ⊗ₖ P + (C - Cᵀ) ⊗ₖ J - (C + Cᵀ) ⊗ₖ R := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.realDHLMIOp`. -/
@[simp, grind =]
theorem realDHLMIOp_apply (B C : Matrix s s ℝ) (J R P : Matrix n n ℝ) (p q : s × n) :
    realDHLMIOp B C J R P p q =
      B p.1 q.1 * P p.2 q.2 + (C p.1 q.1 - C q.1 p.1) * J p.2 q.2 -
        (C p.1 q.1 + C q.1 p.1) * R p.2 q.2 := by
  simp only [realDHLMIOp, Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, transpose_apply]

/-- If `B`, `R`, `P` are symmetric and `J` is skew-symmetric (`Jᵀ = -J`), then
`realDHLMIOp B C J R P` is symmetric. -/
theorem isSymm_realDHLMIOp {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ)
    {J R P : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.IsSymm) (hP : P.IsSymm) :
    (realDHLMIOp B C J R P).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩
  have hJi : J j i = -J i j := by simpa [transpose_apply] using congrFun (congrFun hJ i) j
  simp only [transpose_apply, realDHLMIOp_apply, hB.apply b a, hP.apply j i, hR.apply j i, hJi]
  ring

/-- Embedding `realDHLMIOp B C J R P` into `ℂ` yields `extDHLMIOp` on the complexified
matrices. -/
theorem realDHLMIOp_map_ofReal (B C : Matrix s s ℝ) (J R P : Matrix n n ℝ) :
    (realDHLMIOp B C J R P).map Complex.ofRealHom =
      extDHLMIOp (B.map Complex.ofRealHom) (C.map Complex.ofRealHom)
        (J.map Complex.ofRealHom) (R.map Complex.ofRealHom) (P.map Complex.ofRealHom) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, realDHLMIOp_apply, extDHLMIOp_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- Algebraic identification of `realDHLMIOp B C J R Q⁻¹` with `realLMIStabOp B C A Q⁻¹` whenever
`A = (J - R) * Q` with `Jᵀ = -J`, `R.IsSymm`, and `Q.PosDef`. -/
theorem realDHLMIOp_eq_realLMIStabOp [Fintype n] [DecidableEq n] (B C : Matrix s s ℝ)
    {A J R Q : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.IsSymm) (hQ : Q.PosDef)
    (hA : A = (J - R) * Q) :
    realDHLMIOp B C J R Q⁻¹ = realLMIStabOp B C A Q⁻¹ := by
  have hAQ : A * Q⁻¹ = J - R := by
    rw [hA, Matrix.mul_assoc, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.mul_one]
  have hAQT : (A * Q⁻¹)ᵀ = -J - R := by rw [hAQ, transpose_sub, hJ, hR.eq]
  rw [realDHLMIOp_def, realLMIStabOp_def, hAQT, hAQ]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, kroneckerMap_apply,
    transpose_apply]; ring

/-- A real square matrix `A : Matrix n n ℝ` is **dissipative-Hamiltonian (DH)** if
`A = (J - R) * Q` with `J` skew-symmetric (`Jᵀ = -J`), `R` positive semidefinite, and
`Q` positive definite. -/
def IsDissipativeHamiltonian [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∃ J R Q : Matrix n n ℝ, Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef ∧ A = (J - R) * Q

/-- Definitional unfolding of `PaperLib.Matrix.IsDissipativeHamiltonian`. -/
theorem isDissipativeHamiltonian_def [Fintype n] (A : Matrix n n ℝ) :
    IsDissipativeHamiltonian A =
      (∃ J R Q : Matrix n n ℝ, Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef ∧ A = (J - R) * Q) := by rfl

/-- Characterization of `PaperLib.Matrix.IsDissipativeHamiltonian`. -/
@[grind =]
theorem isDissipativeHamiltonian_iff [Fintype n] {A : Matrix n n ℝ} :
    IsDissipativeHamiltonian A ↔
      ∃ J R Q : Matrix n n ℝ, Jᵀ = -J ∧ R.PosSemidef ∧ Q.PosDef ∧ A = (J - R) * Q := by rfl

private lemma re_eig_eq_neg_quad_of_dh [Fintype n]
    {A J R Q : Matrix n n ℝ} (hJ : Jᵀ = -J) (hQ : Q.PosDef) (hA : A = (J - R) * Q)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0) (hAv : (A.map Complex.ofRealHom) *ᵥ v = μ • v) :
    let Qc := Q.map Complex.ofRealHom; let w := Qc *ᵥ v
    w ≠ 0 ∧ 0 < (star v ⬝ᵥ Qc *ᵥ v).re ∧
      μ.re * (star v ⬝ᵥ Qc *ᵥ v).re = -(star w ⬝ᵥ (R.map Complex.ofRealHom) *ᵥ w).re := by
  intro Qc w
  have hQc : Qc.PosDef := posDef_map_ofReal_iff.mpr hQ
  have hw_ne : w ≠ 0 := fun h0 ↦ hv (hQc.mulVec_injective (by simpa [w] using h0))
  have hQv_pos := Complex.pos_iff.mp (hQc.dotProduct_mulVec_pos hv)
  let Jc := J.map Complex.ofRealHom; let Rc := R.map Complex.ofRealHom
  have hJcH : Jcᴴ = -Jc := by rw [conjTranspose_map_ofReal, hJ]; ext i j; simp [Jc]
  have hJw_re : (star w ⬝ᵥ Jc *ᵥ w).re = 0 := by
    have hstar : star (star w ⬝ᵥ Jc *ᵥ w) = -(star w ⬝ᵥ Jc *ᵥ w) := by
      calc star (star w ⬝ᵥ Jc *ᵥ w) = star w ⬝ᵥ Jcᴴ *ᵥ w := by
            simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum,
              star_mul', star_star, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = -(star w ⬝ᵥ Jc *ᵥ w) := by rw [hJcH, neg_mulVec, dotProduct_neg]
    have hre := congrArg Complex.re hstar
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
  have hAc : A.map Complex.ofRealHom = (Jc - Rc) * Qc := by
    rw [hA, map_ofReal_mul]; congr 1; ext i j; simp [Jc, Rc]
  have hvec : star v ᵥ* Qc = star w := by
    ext j; simp only [vecMul, dotProduct, Pi.star_apply, w, mulVec, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ by rw [← hQc.isHermitian.apply i j, mul_comm]
  have hcalc : μ * (star v ⬝ᵥ Qc *ᵥ v) = star w ⬝ᵥ Jc *ᵥ w - star w ⬝ᵥ Rc *ᵥ w := by
    calc μ * (star v ⬝ᵥ Qc *ᵥ v)
        = star v ⬝ᵥ (Qc * (A.map Complex.ofRealHom)) *ᵥ v := by
          rw [← mulVec_mulVec, hAv, mulVec_smul, dotProduct_smul, smul_eq_mul]
      _ = star w ⬝ᵥ Jc *ᵥ w - star w ⬝ᵥ Rc *ᵥ w := by
          rw [hAc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec, sub_mulVec,
            dotProduct_sub]
  have hre := congrArg Complex.re hcalc
  rw [Complex.mul_re, hQv_pos.2.symm, mul_zero, sub_zero, Complex.sub_re, hJw_re, zero_sub] at hre
  exact ⟨hw_ne, hQv_pos.1, hre⟩

/-- Every complex eigenvalue of a dissipative-Hamiltonian matrix `A = (J - R) * Q` has
nonpositive real part (`μ.re ≤ 0`). -/
theorem IsDissipativeHamiltonian.re_eigenvalue_nonpos [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsDissipativeHamiltonian A) {μ : ℂ}
    (hμ : Polynomial.aeval μ A.charpoly = 0) : μ.re ≤ 0 := by
  obtain ⟨J, R, Q, hJ, hR, hQ, hAeq⟩ := hA
  have hmem : μ ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_map]
    change (A.charpoly.map (algebraMap ℝ ℂ)).eval μ = 0; rwa [Polynomial.eval_map_algebraMap]
  obtain ⟨v, hv, hAv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hmem
  obtain ⟨_, hQv_pos, hre⟩ := re_eig_eq_neg_quad_of_dh hJ hQ hAeq hv hAv
  have hR_nonneg : 0 ≤ (star ((Q.map Complex.ofRealHom) *ᵥ v) ⬝ᵥ
      (R.map Complex.ofRealHom) *ᵥ ((Q.map Complex.ofRealHom) *ᵥ v)).re :=
    (Complex.nonneg_iff.mp ((posSemidef_map_ofReal hR).dotProduct_mulVec_nonneg _)).1
  exact nonpos_of_mul_nonpos_left (by linarith) hQv_pos

/-- A dissipative-Hamiltonian matrix `A = (J - R) * Q` with strictly positive definite dissipation
`R.PosDef` is Hurwitz stable. -/
theorem isHurwitzStable_of_dh_posDef [Fintype n] [DecidableEq n]
    {A J R Q : Matrix n n ℝ} (hJ : Jᵀ = -J) (hR : R.PosDef) (hQ : Q.PosDef)
    (hA : A = (J - R) * Q) : A.IsHurwitzStable := by
  rw [← isOmegaStable_iff_isHurwitzStable, isOmegaStable_iff_forall_eigenvector]
  intro μ v hv hAv
  obtain ⟨hw_ne, hQv_pos, hre⟩ := re_eig_eq_neg_quad_of_dh hJ hQ hA hv hAv
  have hR_pos : 0 < (star ((Q.map Complex.ofRealHom) *ᵥ v) ⬝ᵥ
      (R.map Complex.ofRealHom) *ᵥ ((Q.map Complex.ofRealHom) *ᵥ v)).re :=
    (Complex.pos_iff.mp ((posDef_map_ofReal_iff.mpr hR).dotProduct_mulVec_pos hw_ne)).1
  exact neg_of_mul_neg_left (by linarith) hQv_pos.le

end LMIStabilityOperators

/-! ### Kronecker Quadratic, Diagonal, and Similarity Congruence Lemmas -/

section KroneckerCongruence

variable {s n : Type*}

private lemma star_rankOne_dotProduct_kronecker_mulVec [Fintype s] [Fintype n]
    (M : Matrix s s ℂ) (N : Matrix n n ℂ) (u : s → ℂ) (x : n → ℂ) :
    star (fun p : s × n ↦ u p.1 * x p.2) ⬝ᵥ
        ((M ⊗ₖ N) *ᵥ (fun p : s × n ↦ u p.1 * x p.2)) =
      (star u ⬝ᵥ (M *ᵥ u)) * (star x ⬝ᵥ (N *ᵥ x)) := by
  simp only [dotProduct, mulVec, Pi.star_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    star_mul']
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc star (u a) * star (x i) * ∑ b : s, ∑ j : n, M a b * N i j * (u b * x j)
      = star (u a) * star (x i) * ((∑ b : s, M a b * u b) * (∑ j : n, N i j * x j)) := by
        congr 1; rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = star (u a) * (∑ b : s, M a b * u b) * (star (x i) * ∑ j : n, N i j * x j) := by ring

/-- Rank-one quadratic form identity for `extLMIStabOp B C A X` on a tensor product of a test
vector `u : s → ℂ` with a left eigenvector `x : n → ℂ` (`Aᴴ *ᵥ x = star μ • x`). -/
theorem extLMIStabOp_quadForm_left_eigenvector [Fintype s] [Fintype n]
    (B C : Matrix s s ℂ) (A : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {μ : ℂ} {x : n → ℂ} (hx : Aᴴ *ᵥ x = star μ • x) (u : s → ℂ) :
    star (fun p : s × n ↦ u p.1 * x p.2) ⬝ᵥ
        (extLMIStabOp B C A X *ᵥ (fun p : s × n ↦ u p.1 * x p.2)) =
      (star u ⬝ᵥ (lmiCharFun B C μ *ᵥ u)) * (star x ⬝ᵥ (X *ᵥ x)) := by
  have hAX : star x ⬝ᵥ ((A * X) *ᵥ x) = μ * (star x ⬝ᵥ (X *ᵥ x)) := by
    have hvec : star x ᵥ* A = μ • star x := by
      ext j; have hxj := congrArg star (congrFun hx j)
      simp only [vecMul, dotProduct, mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        conjTranspose_apply, star_sum, star_mul', star_star] at hxj ⊢
      simpa [mul_comm] using hxj
    rw [← mulVec_mulVec, dotProduct_mulVec, hvec, smul_dotProduct, smul_eq_mul]
  have hAXH : star x ⬝ᵥ ((A * X)ᴴ *ᵥ x) = star μ * (star x ⬝ᵥ (X *ᵥ x)) := by
    rw [conjTranspose_mul, hX.eq, ← mulVec_mulVec, hx, mulVec_smul, dotProduct_smul, smul_eq_mul]
  rw [extLMIStabOp_def, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    star_rankOne_dotProduct_kronecker_mulVec, star_rankOne_dotProduct_kronecker_mulVec,
    star_rankOne_dotProduct_kronecker_mulVec, hAX, hAXH, lmiCharFun_def, add_mulVec, add_mulVec,
    smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]; ring

/-- If `B` is Hermitian and every diagonal entry `d i` lies in `extLMIRegion B C`, then
`-extLMIStabOp B C (diagonal d) 1` is positive definite. -/
theorem posDef_neg_extLMIStabOp_diagonal_one [Finite s] [Fintype n] [DecidableEq n]
    {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ) {d : n → ℂ}
    (hd : ∀ i : n, d i ∈ extLMIRegion B C) :
    (-extLMIStabOp B C (diagonal d) 1).PosDef := by
  let _ : Fintype s := Fintype.ofFinite s
  have hH : (-extLMIStabOp B C (diagonal d) 1).IsHermitian :=
    (isHermitian_extLMIStabOp hB C _ isHermitian_one).neg
  refine PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦
    Complex.pos_iff.mpr ⟨?_, (hH.im_star_dotProduct_mulVec_self w).symm⟩
  have hquad : star w ⬝ᵥ ((-extLMIStabOp B C (diagonal d) 1) *ᵥ w) =
      ∑ i : n, star (fun a ↦ w (a, i)) ⬝ᵥ ((-lmiCharFun B C (d i)) *ᵥ (fun a ↦ w (a, i))) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.neg_apply, extLMIStabOp_apply,
      lmiCharFun_apply, Matrix.mul_one, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.one_apply_eq, diagonal_apply_eq]; ring
    · intro j _ hji
      simp [Matrix.one_apply_ne' hji, diagonal_apply_ne' d hji, diagonal_apply_ne d hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hquad, Complex.re_sum]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, (fun a : s ↦ w (a, i₀)) ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext fun ⟨a, i⟩ ↦ congrFun (hall i) a)
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hdi := mem_extLMIRegion_iff.mp (hd i)
    exact (Complex.nonneg_iff.mp (hdi.posSemidef.dotProduct_mulVec_nonneg _)).1
  · exact (Complex.pos_iff.mp ((mem_extLMIRegion_iff.mp (hd i₀)).dotProduct_mulVec_pos hi₀)).1

/-- Similarity congruence law for `extLMIStabOp`: conjugating `extLMIStabOp B C (G⁻¹ * A * G) 1`
by `1 ⊗ₖ G` produces `extLMIStabOp B C A (G * Gᴴ)`. -/
theorem extLMIStabOp_conj_similarity [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]
    (B C : Matrix s s ℂ) (A : Matrix n n ℂ) {G : Matrix n n ℂ} (hG : IsUnit G) :
    ((1 : Matrix s s ℂ) ⊗ₖ G) * extLMIStabOp B C (G⁻¹ * A * G) 1 *
        ((1 : Matrix s s ℂ) ⊗ₖ G)ᴴ =
      extLMIStabOp B C A (G * Gᴴ) := by
  have hGG : G * G⁻¹ = 1 := mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG)
  have hsim : G * (G⁻¹ * A * G) * Gᴴ = A * (G * Gᴴ) := by
    calc G * (G⁻¹ * A * G) * Gᴴ = (G * G⁻¹) * A * (G * Gᴴ) := by simp only [Matrix.mul_assoc]
      _ = A * (G * Gᴴ) := by rw [hGG, Matrix.one_mul]
  have hsimH : G * (G⁻¹ * A * G)ᴴ * Gᴴ = (A * (G * Gᴴ))ᴴ := by
    calc G * (G⁻¹ * A * G)ᴴ * Gᴴ = (G * (G⁻¹ * A * G) * Gᴴ)ᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (A * (G * Gᴴ))ᴴ := by rw [hsim]
  rw [extLMIStabOp_def, extLMIStabOp_def, conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one, hsim, hsimH]

end KroneckerCongruence

/-! ### Complex and Real Chilali--Gahinet LMI Stability Theorems -/

section ChilaliGahinet

variable {s n : Type*}

private lemma isUnit_one_kronecker [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : IsUnit G) : IsUnit ((1 : Matrix s s ℂ) ⊗ₖ G) := by
  obtain ⟨u, rfl⟩ := hG
  refine ⟨⟨(1 : Matrix s s ℂ) ⊗ₖ (u : Matrix n n ℂ),
    (1 : Matrix s s ℂ) ⊗ₖ (↑u⁻¹ : Matrix n n ℂ), ?_, ?_⟩, rfl⟩
  · rw [← mul_kronecker_mul, Matrix.one_mul, Units.mul_inv, one_kronecker_one]
  · rw [← mul_kronecker_mul, Matrix.one_mul, Units.inv_mul, one_kronecker_one]

private lemma exists_posDef_neg_extLMIStabOp_fin [Finite s] {d : ℕ}
    {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ)
    {A' : Matrix (Fin d) (Fin d) ℂ} (hA' : IsComplexOmegaStable (extLMIRegion B C) A') :
    ∃ X' : Matrix (Fin d) (Fin d) ℂ, X'.PosDef ∧ (-extLMIStabOp B C A' X').PosDef := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
  let T : Matrix (Fin d) (Fin d) ℂ := star U * A' * U
  have hdiag : ∀ i : Fin d, T i i ∈ extLMIRegion B C := fun i ↦ by
    refine isComplexOmegaStable_iff.mp hA' (T i i) ?_
    rw [Polynomial.IsRoot, charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT,
      Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [T])
  let Teps : ℝ → Matrix (Fin d) (Fin d) ℂ := fun ε ↦
    Matrix.of fun i j ↦ if i ≤ j then ((ε : ℂ) ^ ((j : ℕ) - (i : ℕ))) * T i j else 0
  have hTeps_zero : Teps 0 = diagonal fun i ↦ T i i := by
    ext i j; simp only [Teps, Matrix.of_apply, diagonal_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.le, hij.ne, zero_pow (show (j : ℕ) - (i : ℕ) ≠ 0 by omega)]
    · simp
    · simp [not_le_of_gt hji, hji.ne']
  let f : ℝ → selfAdjoint (Matrix (s × Fin d) (s × Fin d) ℂ) := fun ε ↦
    ⟨-extLMIStabOp B C (Teps ε) 1,
      isHermitian_iff_isSelfAdjoint.mp (isHermitian_extLMIStabOp hB C _ isHermitian_one).neg⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun p ↦ continuous_pi fun q ↦ ?_) _
    have hTeps_cont : ∀ i j : Fin d, Continuous fun ε : ℝ ↦ Teps ε i j := fun i j ↦ by
      simp only [Teps, Matrix.of_apply]; split_ifs <;> fun_prop
    change Continuous fun ε : ℝ ↦ -(extLMIStabOp B C (Teps ε) 1 p q)
    simp only [extLMIStabOp_apply, Matrix.mul_one]
    exact ((continuous_const.add (continuous_const.mul (hTeps_cont p.2 q.2))).add
      (continuous_const.mul (continuous_star.comp (hTeps_cont q.2 p.2)))).neg
  have h0_mem : (0 : ℝ) ∈ f ⁻¹' {M | (M : Matrix (s × Fin d) (s × Fin d) ℂ).PosDef} := by
    simpa [f, hTeps_zero] using posDef_neg_extLMIStabOp_diagonal_one hB C hdiag
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf_cont) 0 h0_mem
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
  have hTeps_pos : (-extLMIStabOp B C (Teps ε) 1).PosDef :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
  let D : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ (ε : ℂ) ^ (i : ℕ)
  let Dinv : Matrix (Fin d) (Fin d) ℂ := diagonal fun i ↦ ((ε : ℂ) ^ (i : ℕ))⁻¹
  have hD_mul : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (pow_ne_zero _ hε_ne)]
    · simp [D, Dinv, hij]
  have hDinv_mul : Dinv * D = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (pow_ne_zero _ hε_ne)]
    · simp [D, Dinv, hij]
  have hU_unit : IsUnit U :=
    ⟨⟨U, star U, mem_unitaryGroup_iff.mp hU, mem_unitaryGroup_iff'.mp hU⟩, rfl⟩
  let G' : Matrix (Fin d) (Fin d) ℂ := U * D
  have hG'_unit : IsUnit G' := hU_unit.mul ⟨⟨D, Dinv, hD_mul, hDinv_mul⟩, rfl⟩
  have hG'_inv : G'⁻¹ = Dinv * star U := by
    have h1 : (Dinv * star U) * G' = 1 := by
      calc (Dinv * star U) * (U * D) = Dinv * (star U * U) * D := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mem_unitaryGroup_iff'.mp hU, Matrix.mul_one, hDinv_mul]
    rw [← Matrix.one_mul G'⁻¹, ← h1, Matrix.mul_assoc,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det G').mp hG'_unit), Matrix.mul_one]
  have hG'_sim : G'⁻¹ * A' * G' = Teps ε := by
    rw [show G'⁻¹ * A' * G' = Dinv * T * D by simp only [hG'_inv, G', T, Matrix.mul_assoc]]
    ext i j; simp only [Dinv, D, Teps, Matrix.of_apply, diagonal_mul, mul_diagonal]
    by_cases hij : i ≤ j
    · have hj : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
      have hpow : ((ε : ℂ) ^ (i : ℕ))⁻¹ * T i j * (ε : ℂ) ^ (j : ℕ) =
          (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) * T i j := by
        conv_lhs => rw [hj, pow_add]
        rw [mul_comm (((ε : ℂ) ^ (i : ℕ))⁻¹) (T i j), mul_assoc,
          ← mul_assoc _ ((ε : ℂ) ^ (i : ℕ)),
          inv_mul_cancel₀ (pow_ne_zero _ hε_ne), one_mul, mul_comm]
      simp [hij, hpow]
    · have hT0 : T i j = 0 := hT (lt_of_not_ge hij)
      simp [hij, hT0]
  refine ⟨G' * G'ᴴ, by
    simpa [star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hG'_unit).mpr PosDef.one, ?_⟩
  have hconj := extLMIStabOp_conj_similarity B C A' hG'_unit; rw [hG'_sim] at hconj
  have hneg : -extLMIStabOp B C A' (G' * G'ᴴ) =
      ((1 : Matrix s s ℂ) ⊗ₖ G') * (-extLMIStabOp B C (Teps ε) 1) *
        star ((1 : Matrix s s ℂ) ⊗ₖ G') := by
    rw [star_eq_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, hconj]
  rw [hneg]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff (isUnit_one_kronecker hG'_unit)).mpr
    hTeps_pos

/-- **Complex extended-LMI stability criterion** (complex Chilali--Gahinet theorem): for Hermitian
`B : Matrix s s ℂ` and arbitrary `C : Matrix s s ℂ`, a complex matrix `A : Matrix n n ℂ` is
complex `extLMIRegion B C`-stable if and only if there exists a positive definite matrix
`X : Matrix n n ℂ` such that `-extLMIStabOp B C A X` is positive definite. -/
theorem isComplexOmegaStable_extLMIRegion_iff [Finite s] [Fintype n] [DecidableEq n]
    {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ) (A : Matrix n n ℂ) :
    IsComplexOmegaStable (extLMIRegion B C) A ↔
      ∃ X : Matrix n n ℂ, X.PosDef ∧ (-extLMIStabOp B C A X).PosDef := by
  classical
  let _ : Fintype s := Fintype.ofFinite s
  constructor
  · intro hA
    let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let A' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) ℂ := reindex e e A
    have hA' : IsComplexOmegaStable (extLMIRegion B C) A' := by
      rw [isComplexOmegaStable_iff, charpoly_reindex]; exact isComplexOmegaStable_iff.mp hA
    obtain ⟨X', hX'_pos, hM'_pos⟩ := exists_posDef_neg_extLMIStabOp_fin hB C hA'
    let X : Matrix n n ℂ := X'.submatrix e e
    refine ⟨X, hX'_pos.submatrix e.injective, ?_⟩
    have hAX : ∀ i j : n, (A * X) i j = (A' * X') (e i) (e j) := fun i j ↦ by
      rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [A', X, reindex_apply]
    have hsub : -extLMIStabOp B C A X =
        (-extLMIStabOp B C A' X').submatrix (Prod.map id e) (Prod.map id e) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [extLMIStabOp_apply, X, hAX]
    rw [hsub]
    exact hM'_pos.submatrix (Function.Injective.prodMap Function.injective_id e.injective)
  · rintro ⟨X, hX, hM⟩
    rw [isComplexOmegaStable_iff_forall_left_eigenvector]
    intro μ x hx hAx
    rw [mem_extLMIRegion_iff]
    have hμH := (isHermitian_lmiCharFun hB C μ).neg
    refine PosDef.of_dotProduct_mulVec_pos hμH fun u hu ↦
      Complex.pos_iff.mpr ⟨?_, (hμH.im_star_dotProduct_mulVec_self u).symm⟩
    let w : s × n → ℂ := fun p ↦ u p.1 * x p.2
    have hw : w ≠ 0 := by
      obtain ⟨a, ha⟩ := Function.ne_iff.mp hu; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact fun h0 ↦ mul_ne_zero ha hi (congrFun h0 (a, i))
    have hquad : star w ⬝ᵥ ((-extLMIStabOp B C A X) *ᵥ w) =
        (star u ⬝ᵥ ((-lmiCharFun B C μ) *ᵥ u)) * (star x ⬝ᵥ (X *ᵥ x)) := by
      simpa only [w, neg_mulVec, dotProduct_neg, neg_mul] using
        congrArg Neg.neg (extLMIStabOp_quadForm_left_eigenvector B C A hX.isHermitian hAx u)
    have hMpos := Complex.pos_iff.mp (hM.dotProduct_mulVec_pos hw)
    have hXpos := Complex.pos_iff.mp (hX.dotProduct_mulVec_pos hx)
    have hre_eq : (star w ⬝ᵥ ((-extLMIStabOp B C A X) *ᵥ w)).re =
        (star u ⬝ᵥ ((-lmiCharFun B C μ) *ᵥ u)).re * (star x ⬝ᵥ (X *ᵥ x)).re := by
      rw [hquad, Complex.mul_re, hXpos.2.symm, mul_zero, sub_zero]
    exact pos_of_mul_pos_left (hre_eq ▸ hMpos.1) hXpos.1.le

/-- **Real Chilali--Gahinet LMI stability criterion**: for symmetric `B : Matrix s s ℝ` and
arbitrary `C : Matrix s s ℝ`, a real matrix `A : Matrix n n ℝ` is `lmiRegion B C`-stable if and
only if there exists a real positive definite matrix `X : Matrix n n ℝ` such that
`-realLMIStabOp B C A X` is positive definite. -/
theorem isOmegaStable_lmiRegion_iff [Finite s] [Fintype n] [DecidableEq n]
    {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ) (A : Matrix n n ℝ) :
    IsOmegaStable (lmiRegion B C) A ↔
      ∃ X : Matrix n n ℝ, X.PosDef ∧ (-realLMIStabOp B C A X).PosDef := by
  let Bc := B.map Complex.ofRealHom; let Cc := C.map Complex.ofRealHom
  let Ac := A.map Complex.ofRealHom
  rw [isOmegaStable_iff, lmiRegion_def,
    isComplexOmegaStable_extLMIRegion_iff (isHermitian_of_isSymm_map_ofReal hB) Cc Ac]
  constructor
  · rintro ⟨Xc, hXc, hMc⟩
    let X : Matrix n n ℝ := Xc.map Complex.re
    have hX_avg : X.map Complex.ofRealHom =
        (1 / 2 : ℝ) • Xc + (1 / 2 : ℝ) • Xc.map (starRingEnd ℂ) := by
      ext i j; simp only [X, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, starRingEnd_apply]
      apply Complex.ext <;> simp; ring
    have hX_pos : X.PosDef := by
      rw [← posDef_map_ofReal_iff, hX_avg]
      exact (hXc.smul (by norm_num : (0 : ℝ) < 1 / 2)).add
        ((posDef_map_conj hXc).smul (by norm_num : (0 : ℝ) < 1 / 2))
    have hM_avg : (-realLMIStabOp B C A X).map Complex.ofRealHom =
        (1 / 2 : ℝ) • (-extLMIStabOp Bc Cc Ac Xc) +
          (1 / 2 : ℝ) • (-extLMIStabOp Bc Cc Ac Xc).map (starRingEnd ℂ) := by
      have hAX_avg : Ac * X.map Complex.ofRealHom =
          (1 / 2 : ℝ) • (Ac * Xc) + (1 / 2 : ℝ) • (Ac * Xc).map (starRingEnd ℂ) := by
        rw [hX_avg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, map_conj_mul_ofReal]
      have hmap_neg : (-realLMIStabOp B C A X).map Complex.ofRealHom =
          -extLMIStabOp Bc Cc Ac (X.map Complex.ofRealHom) := by
        rw [← realLMIStabOp_map_ofReal]; ext p q; simp
      rw [hmap_neg]; ext ⟨a, i⟩ ⟨b, j⟩
      have hX_ij : (X i j : ℂ) =
          ((1 / 2 : ℝ) : ℂ) * Xc i j + ((1 / 2 : ℝ) : ℂ) * star (Xc i j) := by
        simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, Complex.real_smul, starRingEnd_apply] using
          congrFun (congrFun hX_avg i) j
      have hAX_ij : (Ac * X.map Complex.ofRealHom) i j =
          ((1 / 2 : ℝ) : ℂ) * (Ac * Xc) i j + ((1 / 2 : ℝ) : ℂ) * star ((Ac * Xc) i j) := by
        simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul,
          starRingEnd_apply] using congrFun (congrFun hAX_avg i) j
      have hAX_ji : (Ac * X.map Complex.ofRealHom) j i =
          ((1 / 2 : ℝ) : ℂ) * (Ac * Xc) j i + ((1 / 2 : ℝ) : ℂ) * star ((Ac * Xc) j i) := by
        simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul,
          starRingEnd_apply] using congrFun (congrFun hAX_avg j) i
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        extLMIStabOp_apply, Bc, Cc, Complex.ofRealHom_eq_coe, hX_ij, hAX_ij, hAX_ji,
        Complex.real_smul, starRingEnd_apply, star_neg, star_add, star_mul', star_star]
      simp only [Complex.star_def, Complex.conj_ofReal]; ring
    exact ⟨X, hX_pos, by
      rw [← posDef_map_ofReal_iff, hM_avg]
      exact (hMc.smul (by norm_num : (0 : ℝ) < 1 / 2)).add
        ((posDef_map_conj hMc).smul (by norm_num : (0 : ℝ) < 1 / 2))⟩
  · rintro ⟨X, hX, hM⟩
    refine ⟨X.map Complex.ofRealHom, posDef_map_ofReal_iff.mpr hX, ?_⟩
    have hmap : (-realLMIStabOp B C A X).map Complex.ofRealHom =
        -extLMIStabOp Bc Cc Ac (X.map Complex.ofRealHom) := by
      rw [← realLMIStabOp_map_ofReal]; ext p q; simp
    rw [← hmap]; exact posDef_map_ofReal_iff.mpr hM

end ChilaliGahinet

/-! ### Complex and Real Dissipative-Hamiltonian Characterizations -/

section DHCharacterization

variable {s n : Type*}

/-- **Complex dissipative-Hamiltonian LMI characterization**: for Hermitian `B : Matrix s s ℂ`
and arbitrary `C : Matrix s s ℂ`, a complex matrix `A : Matrix n n ℂ` is complex
`extLMIRegion B C`-stable if and only if `A = (J - R) * Q` with `Jᴴ = -J`, `R.IsHermitian`,
`Q.PosDef`, and `(-extDHLMIOp B C J R Q⁻¹).PosDef`. -/
theorem isComplexOmegaStable_extLMIRegion_iff_dh [Finite s] [Fintype n] [DecidableEq n]
    {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ) (A : Matrix n n ℂ) :
    IsComplexOmegaStable (extLMIRegion B C) A ↔
      ∃ J R Q : Matrix n n ℂ, Jᴴ = -J ∧ R.IsHermitian ∧ Q.PosDef ∧
        A = (J - R) * Q ∧ (-extDHLMIOp B C J R Q⁻¹).PosDef := by
  rw [isComplexOmegaStable_extLMIRegion_iff hB C A]
  constructor
  · rintro ⟨X, hX, hM⟩
    let Q := X⁻¹; let J := (1 / 2 : ℂ) • (A * X - (A * X)ᴴ)
    let R := -((1 / 2 : ℂ) • (A * X + (A * X)ᴴ))
    have hQinv : Q⁻¹ = X := by
      let _ := hX.isUnit.invertible; exact Matrix.inv_inv_of_invertible X
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    have hJ : Jᴴ = -J := by
      ext i j; simp only [J, conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, star_mul', star_sub, star_star, hhalf]; ring
    have hR : R.IsHermitian := by
      ext i j; simp only [R, conjTranspose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul, star_neg, star_mul', star_add, star_star, hhalf]; ring
    have hJR : J - R = A * X := by
      ext i j; simp only [J, R, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]; ring
    have hA : A = (J - R) * Q := by
      rw [hJR, Matrix.mul_assoc, mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hX.isUnit),
        Matrix.mul_one]
    refine ⟨J, R, Q, hJ, hR, hX.inv, hA, ?_⟩
    rw [extDHLMIOp_eq_extLMIStabOp B C hJ hR hX.inv hA, hQinv]; exact hM
  · rintro ⟨J, R, Q, hJ, hR, hQ, hA, hM⟩
    exact ⟨Q⁻¹, hQ.inv, by rwa [← extDHLMIOp_eq_extLMIStabOp B C hJ hR hQ hA]⟩

/-- **Real dissipative-Hamiltonian LMI characterization**: for symmetric `B : Matrix s s ℝ` and
arbitrary `C : Matrix s s ℝ`, a real matrix `A : Matrix n n ℝ` is `lmiRegion B C`-stable if and
only if `A = (J - R) * Q` with `Jᵀ = -J`, `R.IsSymm`, `Q.PosDef`, and
`(-realDHLMIOp B C J R Q⁻¹).PosDef`. -/
theorem isOmegaStable_lmiRegion_iff_dh [Finite s] [Fintype n] [DecidableEq n]
    {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ) (A : Matrix n n ℝ) :
    IsOmegaStable (lmiRegion B C) A ↔
      ∃ J R Q : Matrix n n ℝ, Jᵀ = -J ∧ R.IsSymm ∧ Q.PosDef ∧
        A = (J - R) * Q ∧ (-realDHLMIOp B C J R Q⁻¹).PosDef := by
  rw [isOmegaStable_lmiRegion_iff hB C A]
  constructor
  · rintro ⟨X, hX, hM⟩
    let Q := X⁻¹; let J := (1 / 2 : ℝ) • (A * X - (A * X)ᵀ)
    let R := -((1 / 2 : ℝ) • (A * X + (A * X)ᵀ))
    have hQinv : Q⁻¹ = X := by
      let _ := hX.isUnit.invertible; exact Matrix.inv_inv_of_invertible X
    have hJ : Jᵀ = -J := by
      ext i j; simp only [J, transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]; ring
    have hR : R.IsSymm := by
      ext i j; simp only [R, transpose_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]; ring
    have hJR : J - R = A * X := by
      ext i j; simp only [J, R, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul]; ring
    have hA : A = (J - R) * Q := by
      rw [hJR, Matrix.mul_assoc, mul_nonsing_inv X ((isUnit_iff_isUnit_det X).mp hX.isUnit),
        Matrix.mul_one]
    refine ⟨J, R, Q, hJ, hR, hX.inv, hA, ?_⟩
    rw [realDHLMIOp_eq_realLMIStabOp B C hJ hR hX.inv hA, hQinv]; exact hM
  · rintro ⟨J, R, Q, hJ, hR, hQ, hA, hM⟩
    exact ⟨Q⁻¹, hQ.inv, by rwa [← realDHLMIOp_eq_realLMIStabOp B C hJ hR hQ hA]⟩

end DHCharacterization

/-! ### Lifted Dissipative-Hamiltonian Feasible Sets and Convexity -/

section DHFeasibleSets

variable {s : Type*}

/-- The lifted complex dissipative-Hamiltonian feasible set in `(J, R, P)` (where `P = Q⁻¹`),
cut out by linear constraints and strict LMIs. -/
def extDHFeasibleSet (B C : Matrix s s ℂ) (n : Type*) :
    Set (Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ) :=
  {t | t.1ᴴ = -t.1 ∧ t.2.1.IsHermitian ∧ t.2.2.PosDef ∧ (-extDHLMIOp B C t.1 t.2.1 t.2.2).PosDef}

/-- Definitional unfolding of `PaperLib.Matrix.extDHFeasibleSet`. -/
theorem extDHFeasibleSet_def (B C : Matrix s s ℂ) (n : Type*) :
    extDHFeasibleSet B C n =
      {t | t.1ᴴ = -t.1 ∧ t.2.1.IsHermitian ∧ t.2.2.PosDef ∧
        (-extDHLMIOp B C t.1 t.2.1 t.2.2).PosDef} := by rfl

/-- Membership characterization for `PaperLib.Matrix.extDHFeasibleSet`. -/
@[grind =]
theorem mem_extDHFeasibleSet_iff {B C : Matrix s s ℂ} {n : Type*}
    {t : Matrix n n ℂ × Matrix n n ℂ × Matrix n n ℂ} :
    t ∈ extDHFeasibleSet B C n ↔
      t.1ᴴ = -t.1 ∧ t.2.1.IsHermitian ∧ t.2.2.PosDef ∧
        (-extDHLMIOp B C t.1 t.2.1 t.2.2).PosDef := by rfl

/-- The lifted complex DH feasible set `extDHFeasibleSet B C n` is convex over `ℝ`. -/
theorem convex_extDHFeasibleSet (B C : Matrix s s ℂ) (n : Type*) :
    Convex ℝ (extDHFeasibleSet B C n) := by
  rw [convex_iff_forall_pos]
  rintro ⟨J₁, R₁, P₁⟩ ⟨hJ₁, hR₁, hP₁, hM₁⟩ ⟨J₂, R₂, P₂⟩ ⟨hJ₂, hR₂, hP₂, hM₂⟩ a b ha hb _
  refine ⟨?_, ?_, (hP₁.smul ha).add (hP₂.smul hb), ?_⟩
  · change (a • J₁ + b • J₂)ᴴ = -(a • J₁ + b • J₂)
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
      hJ₁, hJ₂, smul_neg, smul_neg, neg_add]
  · change (a • R₁ + b • R₂).IsHermitian
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial,
      star_trivial, hR₁.eq, hR₂.eq]
  · have hlin : -extDHLMIOp B C (a • J₁ + b • J₂) (a • R₁ + b • R₂) (a • P₁ + b • P₂) =
        a • (-extDHLMIOp B C J₁ R₁ P₁) + b • (-extDHLMIOp B C J₂ R₂ P₂) := by
      ext ⟨u, i⟩ ⟨v, j⟩
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, extDHLMIOp_apply,
        Complex.real_smul]; ring
    change (-extDHLMIOp B C (a • J₁ + b • J₂) (a • R₁ + b • R₂) (a • P₁ + b • P₂)).PosDef
    rw [hlin]; exact (hM₁.smul ha).add (hM₂.smul hb)

/-- Parametrization of complex `extLMIRegion B C`-stable matrices as the image of
`extDHFeasibleSet B C n` under `(J, R, P) ↦ (J - R) * P⁻¹`. -/
theorem isComplexOmegaStable_extLMIRegion_iff_mem_extDHFeasibleSet
    [Finite s] {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix s s ℂ} (hB : B.IsHermitian) (C : Matrix s s ℂ) (A : Matrix n n ℂ) :
    IsComplexOmegaStable (extLMIRegion B C) A ↔
      ∃ t ∈ extDHFeasibleSet B C n, A = (t.1 - t.2.1) * t.2.2⁻¹ := by
  rw [isComplexOmegaStable_extLMIRegion_iff_dh hB C A]
  constructor
  · rintro ⟨J, R, Q, hJ, hR, hQ, hA, hM⟩
    let _ := hQ.isUnit.invertible
    exact ⟨(J, R, Q⁻¹), ⟨hJ, hR, hQ.inv, hM⟩, by simpa [Matrix.inv_inv_of_invertible Q] using hA⟩
  · rintro ⟨⟨J, R, P⟩, ⟨hJ, hR, hP, hM⟩, hA⟩
    let _ := hP.isUnit.invertible
    exact ⟨J, R, P⁻¹, hJ, hR, hP.inv, hA, by simpa [Matrix.inv_inv_of_invertible P] using hM⟩

/-- The lifted real dissipative-Hamiltonian feasible set in `(J, R, P)` (where `P = Q⁻¹`),
cut out by linear constraints and strict LMIs. -/
def realDHFeasibleSet (B C : Matrix s s ℝ) (n : Type*) :
    Set (Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ) :=
  {t | t.1ᵀ = -t.1 ∧ t.2.1.IsSymm ∧ t.2.2.PosDef ∧ (-realDHLMIOp B C t.1 t.2.1 t.2.2).PosDef}

/-- Definitional unfolding of `PaperLib.Matrix.realDHFeasibleSet`. -/
theorem realDHFeasibleSet_def (B C : Matrix s s ℝ) (n : Type*) :
    realDHFeasibleSet B C n =
      {t | t.1ᵀ = -t.1 ∧ t.2.1.IsSymm ∧ t.2.2.PosDef ∧
        (-realDHLMIOp B C t.1 t.2.1 t.2.2).PosDef} := by rfl

/-- Membership characterization for `PaperLib.Matrix.realDHFeasibleSet`. -/
@[grind =]
theorem mem_realDHFeasibleSet_iff {B C : Matrix s s ℝ} {n : Type*}
    {t : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ} :
    t ∈ realDHFeasibleSet B C n ↔
      t.1ᵀ = -t.1 ∧ t.2.1.IsSymm ∧ t.2.2.PosDef ∧
        (-realDHLMIOp B C t.1 t.2.1 t.2.2).PosDef := by rfl

/-- The lifted real DH feasible set `realDHFeasibleSet B C n` is convex over `ℝ`. -/
theorem convex_realDHFeasibleSet (B C : Matrix s s ℝ) (n : Type*) :
    Convex ℝ (realDHFeasibleSet B C n) := by
  rw [convex_iff_forall_pos]
  rintro ⟨J₁, R₁, P₁⟩ ⟨hJ₁, hR₁, hP₁, hM₁⟩ ⟨J₂, R₂, P₂⟩ ⟨hJ₂, hR₂, hP₂, hM₂⟩ a b ha hb _
  refine ⟨?_, ?_, (hP₁.smul ha).add (hP₂.smul hb), ?_⟩
  · change (a • J₁ + b • J₂)ᵀ = -(a • J₁ + b • J₂)
    rw [transpose_add, transpose_smul, transpose_smul, hJ₁, hJ₂, smul_neg, smul_neg, neg_add]
  · change (a • R₁ + b • R₂).IsSymm
    rw [IsSymm, transpose_add, transpose_smul, transpose_smul, hR₁.eq, hR₂.eq]
  · have hlin : -realDHLMIOp B C (a • J₁ + b • J₂) (a • R₁ + b • R₂) (a • P₁ + b • P₂) =
        a • (-realDHLMIOp B C J₁ R₁ P₁) + b • (-realDHLMIOp B C J₂ R₂ P₂) := by
      ext ⟨u, i⟩ ⟨v, j⟩
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, realDHLMIOp_apply,
        smul_eq_mul]; ring
    change (-realDHLMIOp B C (a • J₁ + b • J₂) (a • R₁ + b • R₂) (a • P₁ + b • P₂)).PosDef
    rw [hlin]; exact (hM₁.smul ha).add (hM₂.smul hb)

/-- Parametrization of real `lmiRegion B C`-stable matrices as the image of
`realDHFeasibleSet B C n` under `(J, R, P) ↦ (J - R) * P⁻¹`. -/
theorem isOmegaStable_lmiRegion_iff_mem_realDHFeasibleSet
    [Finite s] {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix s s ℝ} (hB : B.IsSymm) (C : Matrix s s ℝ) (A : Matrix n n ℝ) :
    IsOmegaStable (lmiRegion B C) A ↔
      ∃ t ∈ realDHFeasibleSet B C n, A = (t.1 - t.2.1) * t.2.2⁻¹ := by
  rw [isOmegaStable_lmiRegion_iff_dh hB C A]
  constructor
  · rintro ⟨J, R, Q, hJ, hR, hQ, hA, hM⟩
    let _ := hQ.isUnit.invertible
    exact ⟨(J, R, Q⁻¹), ⟨hJ, hR, hQ.inv, hM⟩, by simpa [Matrix.inv_inv_of_invertible Q] using hA⟩
  · rintro ⟨⟨J, R, P⟩, ⟨hJ, hR, hP, hM⟩, hA⟩
    let _ := hP.isUnit.invertible
    exact ⟨J, R, P⁻¹, hJ, hR, hP.inv, hA, by simpa [Matrix.inv_inv_of_invertible P] using hM⟩

end DHFeasibleSets

/-! ### Concrete `Fin 2` Hurwitz and Schur DH Witnesses -/

section Witnesses

/-- The `1 × 1` real LMI region with `B = 0` and `C = 1` is the open left half-plane
`{z : ℂ | z.re < 0}`. -/
theorem mem_lmiRegion_hurwitz_iff (z : ℂ) :
    z ∈ lmiRegion (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 ↔ z.re < 0 := by
  have hB : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := by simp [IsSymm]
  rw [mem_lmiRegion_iff, neg_posDef_fin_one_iff (isHermitian_realLMICharFun hB 1 z)]
  have h00 : (realLMICharFun (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 z 0 0).re = 2 * z.re := by
    simp only [realLMICharFun_apply, Matrix.zero_apply, Matrix.one_apply_eq, Complex.ofReal_zero,
      Complex.ofReal_one, zero_add, mul_one, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  rw [h00]; constructor <;> intro h <;> linarith

/-- Skew-symmetric `2 × 2` witness matrix `J` with `J 0 1 = 1` and `J 1 0 = -1`. -/
@[expose]
def hurwitzWitnessJ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Diagonal positive definite `2 × 2` dissipation matrix `R = diag(1, 2)`. -/
@[expose]
def hurwitzWitnessR : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]

/-- Diagonal positive definite `2 × 2` energy matrix `Q = diag(2, 1)`. -/
@[expose]
def hurwitzWitnessQ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]

/-- Inverse energy matrix `P = Q⁻¹ = diag(1 / 2, 1)`. -/
@[expose]
noncomputable def hurwitzWitnessP : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 2, 1]

/-- The concrete `2 × 2` triple `(hurwitzWitnessJ, hurwitzWitnessR, hurwitzWitnessP)` belongs to
the lifted Hurwitz DH feasible set `realDHFeasibleSet 0 1 (Fin 2)`. -/
theorem hurwitzWitness_mem_realDHFeasibleSet :
    (hurwitzWitnessJ, hurwitzWitnessR, hurwitzWitnessP) ∈
      realDHFeasibleSet (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 (Fin 2) := by
  have hJ : hurwitzWitnessJᵀ = -hurwitzWitnessJ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzWitnessJ]
  have hR : hurwitzWitnessR.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzWitnessR]
  have hP : hurwitzWitnessP.PosDef := by
    rw [hurwitzWitnessP, posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  refine ⟨hJ, hR, hP, ?_⟩
  have hH : (-realDHLMIOp (0 : Matrix (Fin 1) (Fin 1) ℝ) 1
      hurwitzWitnessJ hurwitzWitnessR hurwitzWitnessP).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact (isSymm_realDHLMIOp (by simp [IsSymm]) 1 hJ hR hP.isHermitian).neg.eq
  refine PosDef.of_dotProduct_mulVec_pos hH fun w hw ↦ ?_
  have hsum : star w ⬝ᵥ ((-realDHLMIOp (0 : Matrix (Fin 1) (Fin 1) ℝ) 1
      hurwitzWitnessJ hurwitzWitnessR hurwitzWitnessP) *ᵥ w) =
      2 * (w (0, 0)) ^ 2 + 4 * (w (0, 1)) ^ 2 := by
    simp only [dotProduct, mulVec, star_trivial, Fintype.sum_prod_type, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.neg_apply, realDHLMIOp_apply, hurwitzWitnessR,
      Matrix.zero_apply, Matrix.one_apply_eq, diagonal_apply]; norm_num; ring
  rw [hsum]
  by_cases h0 : w (0, 0) = 0
  · have h1 : w (0, 1) ≠ 0 := fun h1 ↦ hw (funext fun ⟨a, i⟩ ↦ by
      fin_cases a; fin_cases i <;> assumption)
    nlinarith [sq_pos_of_ne_zero h1]
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (w (0, 1))]

/-- The `2 × 2` DH matrix `(hurwitzWitnessJ - hurwitzWitnessR) * hurwitzWitnessQ` is Hurwitz
stable, certified via the lifted DH characterization. -/
theorem isOmegaStable_hurwitzWitness :
    IsOmegaStable {z : ℂ | z.re < 0}
      ((hurwitzWitnessJ - hurwitzWitnessR) * hurwitzWitnessQ) := by
  have hreg : lmiRegion (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 = {z : ℂ | z.re < 0} :=
    Set.ext mem_lmiRegion_hurwitz_iff
  have hPinv : hurwitzWitnessP⁻¹ = hurwitzWitnessQ := by
    have hPQ : hurwitzWitnessP * hurwitzWitnessQ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzWitnessP, hurwitzWitnessQ]
    have hQP : hurwitzWitnessQ * hurwitzWitnessP = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hurwitzWitnessP, hurwitzWitnessQ]
    have hPunit : IsUnit hurwitzWitnessP := ⟨⟨hurwitzWitnessP, hurwitzWitnessQ, hPQ, hQP⟩, rfl⟩
    rw [← Matrix.mul_one hurwitzWitnessP⁻¹, ← hPQ, ← Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPunit), Matrix.one_mul]
  rw [← hreg, isOmegaStable_lmiRegion_iff_mem_realDHFeasibleSet (by simp [IsSymm]) 1]
  exact ⟨(hurwitzWitnessJ, hurwitzWitnessR, hurwitzWitnessP),
    hurwitzWitness_mem_realDHFeasibleSet, by rw [hPinv]⟩

private lemma isSymm_unitDiskLMIB : unitDiskLMIB.IsSymm := by
  have h0 : (-realLMICharFun unitDiskLMIB unitDiskLMIC 0).PosDef :=
    mem_lmiRegion_iff.mp ((mem_lmiRegion_unitDisk_iff 0).mpr (by norm_num))
  have hneg : -(unitDiskLMIB.map Complex.ofRealHom) =
      -realLMICharFun unitDiskLMIB unitDiskLMIC 0 := by
    rw [realLMICharFun_def, lmiCharFun_def]; simp
  have hH : (unitDiskLMIB.map Complex.ofRealHom).IsHermitian := by
    have hnegH := hneg ▸ h0.isHermitian
    simpa only [neg_neg] using hnegH.neg
  ext i j
  have hij := hH.apply i j
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_inj] at hij
  exact hij

/-- Concrete `Fin 2` Schur DH witness: `(0, -(1 / 2) • 1, 1)` belongs to the lifted unit-disk DH
feasible set `realDHFeasibleSet unitDiskLMIB unitDiskLMIC (Fin 2)`. -/
theorem schurDHWitness_mem_realDHFeasibleSet :
    ((0 : Matrix (Fin 2) (Fin 2) ℝ), (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      realDHFeasibleSet unitDiskLMIB unitDiskLMIC (Fin 2) := by
  have hJ : (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = -(0 : Matrix (Fin 2) (Fin 2) ℝ) := by simp
  have hR : ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsSymm := by
    rw [IsSymm, transpose_smul, transpose_one]
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  refine ⟨hJ, hR, hP, ?_⟩
  have hhalf : (1 / 2 : ℂ) ∈
      extLMIRegion (unitDiskLMIB.map Complex.ofRealHom) (unitDiskLMIC.map Complex.ofRealHom) := by
    rw [← lmiRegion_def]; exact (mem_lmiRegion_unitDisk_iff (1 / 2 : ℂ)).mpr (by norm_num)
  have hdiag : (-extLMIStabOp (unitDiskLMIB.map Complex.ofRealHom)
      (unitDiskLMIC.map Complex.ofRealHom)
      (diagonal fun _ : Fin 2 ↦ (1 / 2 : ℂ)) 1).PosDef :=
    posDef_neg_extLMIStabOp_diagonal_one (isHermitian_of_isSymm_map_ofReal isSymm_unitDiskLMIB)
      _ (fun _ ↦ hhalf)
  have hmap_half : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofRealHom =
      diagonal fun _ : Fin 2 ↦ (1 / 2 : ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hmap_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdh : realDHLMIOp unitDiskLMIB unitDiskLMIC
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ((-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      realLMIStabOp unitDiskLMIB unitDiskLMIC
        ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
    simpa using realDHLMIOp_eq_realLMIStabOp unitDiskLMIB unitDiskLMIC
      (A := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (Q := 1) hJ hR hP (by simp)
  rw [hdh, ← posDef_map_ofReal_iff]
  have heq : (-realLMIStabOp unitDiskLMIB unitDiskLMIC
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1).map Complex.ofRealHom =
      -extLMIStabOp (unitDiskLMIB.map Complex.ofRealHom) (unitDiskLMIC.map Complex.ofRealHom)
        (diagonal fun _ : Fin 2 ↦ (1 / 2 : ℂ)) 1 := by
    rw [← hmap_half, ← hmap_one, ← realLMIStabOp_map_ofReal]; ext p q; simp
  rwa [heq]

/-- Certification of Schur stability for `(1 / 2) • 1` on `Fin 2` via the lifted unit-disk DH
feasible set. -/
theorem isOmegaStable_half_one_unitDisk_via_dh :
    IsOmegaStable (lmiRegion unitDiskLMIB unitDiskLMIC)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [isOmegaStable_lmiRegion_iff_mem_realDHFeasibleSet isSymm_unitDiskLMIB unitDiskLMIC]
  exact ⟨((0 : Matrix (Fin 2) (Fin 2) ℝ), (-(1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ),
      (1 : Matrix (Fin 2) (Fin 2) ℝ)), schurDHWitness_mem_realDHFeasibleSet, by simp⟩

end Witnesses

end PaperLib.Matrix
