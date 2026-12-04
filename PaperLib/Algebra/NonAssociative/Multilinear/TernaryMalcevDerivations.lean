module

public import PaperLib.Algebra.NonAssociative.Multilinear.TernaryMalcev

/-!
# Derivation Lie Algebra of the Ternary Malcev Algebra $M_8$

Following Pozhidaev–Saraiva (2006), over any field $K$ of characteristic zero, the derivation Lie
algebra $\mathrm{Der}_K(M_8(K))$ of the $8$-dimensional ternary Malcev algebra $M_8(K)$
(`PaperLib.MultilinearMap.ternaryMalcevMul K`) is characterized in the standard orthonormal octonion
basis `PaperLib.MultilinearMap.octonionBasis K` by a $21$-parameter family of zero-diagonal
skew-symmetric $8 \times 8$ matrices `PaperLib.MultilinearMap.ternaryMalcevDerMatrix`:

1. *Parametrization of $\mathrm{Der}(M_8)$*: `ternaryMalcevDerGamma`, `ternaryMalcevDerMatrix`,
   `ternaryMalcevDerEnd`, and `isDerivation_ternaryMalcevDerEnd` over any commutative ring `R`.
2. *Necessity, sufficiency, and $21$-dimensionality*:
   `mem_derivationLieAlgebra_ternaryMalcevMul_iff`,
   `isSkewSymmetric_toMatrix_of_mem_derivationLieAlgebra_ternaryMalcevMul`,
   `derivationLieAlgebraTernaryMalcevEquiv`, and `finrank_derivationLieAlgebra_ternaryMalcevMul`
   over any characteristic-zero field `K`.

## Main definitions

* `PaperLib.MultilinearMap.ternaryMalcevDerGamma`,
  `PaperLib.MultilinearMap.ternaryMalcevDerMatrix`,
  `PaperLib.MultilinearMap.ternaryMalcevDerEnd`,
  `PaperLib.MultilinearMap.derivationLieAlgebraTernaryMalcevEquiv`:
  Pozhidaev–Saraiva's $21$-parameter family of derivations of $M_8$ and linear equivalence
  $\mathrm{Der}_K(M_8(K)) \simeq K^{21}$.

## Main results

* `PaperLib.MultilinearMap.ternaryMalcevDerMatrix_diag`,
  `PaperLib.MultilinearMap.ternaryMalcevDerMatrix_transpose`,
  `PaperLib.MultilinearMap.isDerivation_ternaryMalcevDerEnd`: zero-diagonal skew-symmetry and
  derivation property of `PaperLib.MultilinearMap.ternaryMalcevDerEnd`.
* `PaperLib.MultilinearMap.mem_derivationLieAlgebra_ternaryMalcevMul_iff`,
  `PaperLib.MultilinearMap.isSkewSymmetric_toMatrix_of_mem_derivationLieAlgebra_ternaryMalcevMul`,
  `PaperLib.MultilinearMap.finrank_derivationLieAlgebra_ternaryMalcevMul`:
  characterization, skew-symmetry, and $21$-dimensionality of $\mathrm{Der}(M_8)$.

## References

* A. P. Pojidaev and P. Saraiva, *On Derivations of the Ternary Malcev Algebra $M_8$*, Comm.
  Algebra **34** (2006), no. 10, 3593–3608, DOI `10.1080/00927870600850743`.
* A. P. Pozhidaev, *$n$-Ary Mal'tsev Algebras*, Algebra and Logic **40** (2001), no. 3, 170–182,
  DOI `10.1023/a:1010212318874`.
* K. A. Zhevlakov, A. M. Slin'ko, I. P. Shestakov, and A. I. Shirshov, *Rings that are nearly
  associative*, Academic Press, 1982.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York-Berlin, 1972, DOI `10.1007/978-1-4612-6398-2`.
-/

public section

open Function Finset TauCeti.CayleyDickson
open scoped Matrix Quaternion

namespace PaperLib.MultilinearMap

section DerivationCharacterizationM8
variable {R : Type*} [CommRing R]

/-- The $7$ first-column parameters $(\gamma_1, \dots, \gamma_7)$ determined by the $21$ free
parameters $(\alpha_1, \dots, \alpha_{21})$ (`0`-indexed `Fin 21 → R`) in Pozhidaev–Saraiva's
matrix characterization of $\mathrm{Der}(M_8)$:
$\gamma_1 = -\alpha_7 - \alpha_{16} + \alpha_{21}$,
$\gamma_2 = \alpha_2 - \alpha_{17} - \alpha_{20}$,
$\gamma_3 = -\alpha_1 - \alpha_{18} + \alpha_{19}$,
$\gamma_4 = \alpha_4 + \alpha_{10} + \alpha_{15}$,
$\gamma_5 = -\alpha_3 + \alpha_{11} - \alpha_{14}$,
$\gamma_6 = -\alpha_6 - \alpha_8 + \alpha_{13}$,
$\gamma_7 = \alpha_5 - \alpha_9 - \alpha_{12}$. -/
def ternaryMalcevDerGamma (α : Fin 21 → R) : Fin 7 → R
  | 0 => -α 6 - α 15 + α 20
  | 1 => α 1 - α 16 - α 19
  | 2 => -α 0 - α 17 + α 18
  | 3 => α 3 + α 9 + α 14
  | 4 => -α 2 + α 10 - α 13
  | 5 => -α 5 - α 7 + α 12
  | 6 => α 4 - α 8 - α 11

/-- Unfolding lemma for `ternaryMalcevDerGamma`. -/
theorem ternaryMalcevDerGamma_def (α : Fin 21 → R) :
    ternaryMalcevDerGamma α =
      ![-α 6 - α 15 + α 20, α 1 - α 16 - α 19, -α 0 - α 17 + α 18,
        α 3 + α 9 + α 14, -α 2 + α 10 - α 13, -α 5 - α 7 + α 12,
        α 4 - α 8 - α 11] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem ternaryMalcevDerGamma_zero (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 0 = -α 6 - α 15 + α 20 := by rfl

@[simp] theorem ternaryMalcevDerGamma_one (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 1 = α 1 - α 16 - α 19 := by rfl

@[simp] theorem ternaryMalcevDerGamma_two (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 2 = -α 0 - α 17 + α 18 := by rfl

@[simp] theorem ternaryMalcevDerGamma_three (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 3 = α 3 + α 9 + α 14 := by rfl

@[simp] theorem ternaryMalcevDerGamma_four (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 4 = -α 2 + α 10 - α 13 := by rfl

@[simp] theorem ternaryMalcevDerGamma_five (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 5 = -α 5 - α 7 + α 12 := by rfl

@[simp] theorem ternaryMalcevDerGamma_six (α : Fin 21 → R) :
    ternaryMalcevDerGamma α 6 = α 4 - α 8 - α 11 := by rfl

/-- The $8 \times 8$ skew-symmetric derivation matrix $[\mathfrak{D}]_{\mathcal{B}}$ of $M_8$
parametrized by $\alpha = (\alpha_1, \dots, \alpha_{21}) \in R^{21}$. -/
def ternaryMalcevDerMatrix (α : Fin 21 → R) : Matrix (Fin 8) (Fin 8) R :=
  let γ := ternaryMalcevDerGamma α
  ![![0, -γ 0, -γ 1, -γ 2, -γ 3, -γ 4, -γ 5, -γ 6],
    ![γ 0, 0, -α 0, -α 1, -α 2, -α 3, -α 4, -α 5],
    ![γ 1, α 0, 0, -α 6, -α 7, -α 8, -α 9, -α 10],
    ![γ 2, α 1, α 6, 0, -α 11, -α 12, -α 13, -α 14],
    ![γ 3, α 2, α 7, α 11, 0, -α 15, -α 16, -α 17],
    ![γ 4, α 3, α 8, α 12, α 15, 0, -α 18, -α 19],
    ![γ 5, α 4, α 9, α 13, α 16, α 18, 0, -α 20],
    ![γ 6, α 5, α 10, α 14, α 17, α 19, α 20, 0]]

/-- Unfolding lemma for `ternaryMalcevDerMatrix`. -/
theorem ternaryMalcevDerMatrix_def (α : Fin 21 → R) :
    ternaryMalcevDerMatrix α =
      let γ := ternaryMalcevDerGamma α
      ![![0, -γ 0, -γ 1, -γ 2, -γ 3, -γ 4, -γ 5, -γ 6],
        ![γ 0, 0, -α 0, -α 1, -α 2, -α 3, -α 4, -α 5],
        ![γ 1, α 0, 0, -α 6, -α 7, -α 8, -α 9, -α 10],
        ![γ 2, α 1, α 6, 0, -α 11, -α 12, -α 13, -α 14],
        ![γ 3, α 2, α 7, α 11, 0, -α 15, -α 16, -α 17],
        ![γ 4, α 3, α 8, α 12, α 15, 0, -α 18, -α 19],
        ![γ 5, α 4, α 9, α 13, α 16, α 18, 0, -α 20],
        ![γ 6, α 5, α 10, α 14, α 17, α 19, α 20, 0]] := by rfl

/-- Every matrix `ternaryMalcevDerMatrix α` has zero diagonal. -/
theorem ternaryMalcevDerMatrix_diag (α : Fin 21 → R) (i : Fin 8) :
    ternaryMalcevDerMatrix α i i = 0 := by
  fin_cases i <;> rfl

private def ternaryMalcevDerPair (r s : Fin 8) : ℤ × Fin 21 :=
  match r, s with
  | 1, 2 => (-1, 0) | 1, 3 => (-1, 1) | 1, 4 => (-1, 2) | 1, 5 => (-1, 3)
  | 1, 6 => (-1, 4) | 1, 7 => (-1, 5)
  | 2, 1 => (1, 0) | 2, 3 => (-1, 6) | 2, 4 => (-1, 7) | 2, 5 => (-1, 8)
  | 2, 6 => (-1, 9) | 2, 7 => (-1, 10)
  | 3, 1 => (1, 1) | 3, 2 => (1, 6) | 3, 4 => (-1, 11) | 3, 5 => (-1, 12)
  | 3, 6 => (-1, 13) | 3, 7 => (-1, 14)
  | 4, 1 => (1, 2) | 4, 2 => (1, 7) | 4, 3 => (1, 11) | 4, 5 => (-1, 15)
  | 4, 6 => (-1, 16) | 4, 7 => (-1, 17)
  | 5, 1 => (1, 3) | 5, 2 => (1, 8) | 5, 3 => (1, 12) | 5, 4 => (1, 15)
  | 5, 6 => (-1, 18) | 5, 7 => (-1, 19)
  | 6, 1 => (1, 4) | 6, 2 => (1, 9) | 6, 3 => (1, 13) | 6, 4 => (1, 16)
  | 6, 5 => (1, 18) | 6, 7 => (-1, 20)
  | 7, 1 => (1, 5) | 7, 2 => (1, 10) | 7, 3 => (1, 14) | 7, 4 => (1, 17)
  | 7, 5 => (1, 19) | 7, 6 => (1, 20)
  | _, _ => (0, 0)

private def ternaryMalcevDerEntry (α : Fin 21 → R) (r s : Fin 8) : R :=
  if r = 0 then
    if s = 0 then 0 else -ternaryMalcevDerGamma α ⟨s.val - 1, by omega⟩
  else if s = 0 then
    ternaryMalcevDerGamma α ⟨r.val - 1, by omega⟩
  else
    let p := ternaryMalcevDerPair r s
    (p.1 : R) * α p.2

private theorem ternaryMalcevDerMatrix_apply (α : Fin 21 → R) (r s : Fin 8) :
    ternaryMalcevDerMatrix α r s = ternaryMalcevDerEntry α r s := by
  fin_cases r <;> fin_cases s <;> simp [ternaryMalcevDerMatrix, ternaryMalcevDerEntry,
    ternaryMalcevDerPair]

/-- Every matrix `ternaryMalcevDerMatrix α` is skew-symmetric (`Mᵀ = -M`). -/
theorem ternaryMalcevDerMatrix_transpose (α : Fin 21 → R) :
    (ternaryMalcevDerMatrix α)ᵀ = -ternaryMalcevDerMatrix α := by
  ext r s
  rw [Matrix.transpose_apply, Matrix.neg_apply, ternaryMalcevDerMatrix_apply,
    ternaryMalcevDerMatrix_apply]
  have hpair (i j : Fin 8) (hi : i ≠ 0) (hj : j ≠ 0) :
      ((ternaryMalcevDerPair i j).1 : R) * α (ternaryMalcevDerPair i j).2 =
        -(((ternaryMalcevDerPair j i).1 : R) * α (ternaryMalcevDerPair j i).2) := by
    have hp : (ternaryMalcevDerPair i j).2 = (ternaryMalcevDerPair j i).2 ∧
        (ternaryMalcevDerPair i j).1 = -(ternaryMalcevDerPair j i).1 := by
      revert i j; decide
    rw [hp.1, hp.2, Int.cast_neg, neg_mul]
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
    simp only [ternaryMalcevDerEntry, hr, hs, ↓reduceIte, neg_zero, neg_neg]
  exact hpair s r hs hr

/-- Linear map sending `α : Fin 21 → R` to the endomorphism of `TauCeti.CayleyDickson ℍ[R]` with
matrix `ternaryMalcevDerMatrix α` in `octonionBasis R`. -/
noncomputable def ternaryMalcevDerEnd (α : Fin 21 → R) :
    Module.End R (TauCeti.CayleyDickson ℍ[R]) :=
  Matrix.toLin (octonionBasis R) (octonionBasis R) (ternaryMalcevDerMatrix α)

@[simp] theorem toMatrix_ternaryMalcevDerEnd (α : Fin 21 → R) :
    LinearMap.toMatrix (octonionBasis R) (octonionBasis R) (ternaryMalcevDerEnd α) =
      ternaryMalcevDerMatrix α := by
  simp [ternaryMalcevDerEnd]

/-- Signed basis lookup `(coeff, index)` for `octonionBasisVec R i * octonionBasisVec R j`. -/
private def octMulPair : Fin 8 → Fin 8 → ℤ × Fin 8
  | 0, 0 => (1, 0) | 0, 1 => (1, 1) | 0, 2 => (1, 2) | 0, 3 => (1, 3)
  | 0, 4 => (1, 4) | 0, 5 => (1, 5) | 0, 6 => (1, 6) | 0, 7 => (1, 7)
  | 1, 0 => (1, 1) | 1, 1 => (-1, 0) | 1, 2 => (1, 3) | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5) | 1, 5 => (-1, 4) | 1, 6 => (-1, 7) | 1, 7 => (1, 6)
  | 2, 0 => (1, 2) | 2, 1 => (-1, 3) | 2, 2 => (-1, 0) | 2, 3 => (1, 1)
  | 2, 4 => (1, 6) | 2, 5 => (1, 7) | 2, 6 => (-1, 4) | 2, 7 => (-1, 5)
  | 3, 0 => (1, 3) | 3, 1 => (1, 2) | 3, 2 => (-1, 1) | 3, 3 => (-1, 0)
  | 3, 4 => (1, 7) | 3, 5 => (-1, 6) | 3, 6 => (1, 5) | 3, 7 => (-1, 4)
  | 4, 0 => (1, 4) | 4, 1 => (-1, 5) | 4, 2 => (-1, 6) | 4, 3 => (-1, 7)
  | 4, 4 => (-1, 0) | 4, 5 => (1, 1) | 4, 6 => (1, 2) | 4, 7 => (1, 3)
  | 5, 0 => (1, 5) | 5, 1 => (1, 4) | 5, 2 => (-1, 7) | 5, 3 => (1, 6)
  | 5, 4 => (-1, 1) | 5, 5 => (-1, 0) | 5, 6 => (-1, 3) | 5, 7 => (1, 2)
  | 6, 0 => (1, 6) | 6, 1 => (1, 7) | 6, 2 => (1, 4) | 6, 3 => (-1, 5)
  | 6, 4 => (-1, 2) | 6, 5 => (1, 3) | 6, 6 => (-1, 0) | 6, 7 => (-1, 1)
  | 7, 0 => (1, 7) | 7, 1 => (-1, 6) | 7, 2 => (1, 5) | 7, 3 => (1, 4)
  | 7, 4 => (-1, 3) | 7, 5 => (-1, 2) | 7, 6 => (1, 1) | 7, 7 => (-1, 0)

private def basisCoord : Fin 8 → TauCeti.CayleyDickson ℍ[R]
  | 0 => ⟨1, 0⟩
  | 1 => ⟨⟨0, 1, 0, 0⟩, 0⟩
  | 2 => ⟨⟨0, 0, 1, 0⟩, 0⟩
  | 3 => ⟨⟨0, 0, 0, 1⟩, 0⟩
  | 4 => ⟨0, 1⟩
  | 5 => ⟨0, ⟨0, 1, 0, 0⟩⟩
  | 6 => ⟨0, ⟨0, 0, 1, 0⟩⟩
  | 7 => ⟨0, ⟨0, 0, 0, 1⟩⟩

private theorem octonionBasisVec_eq_basisCoord (i : Fin 8) :
    octonionBasisVec R i = basisCoord i := by
  fin_cases i <;> rfl

private theorem octMul_01 (i : Fin 2) (j : Fin 8) :
    octonionBasisVec R (Fin.castAdd 6 i) * octonionBasisVec R j =
      ((octMulPair (Fin.castAdd 6 i) j).1 : R) •
        octonionBasisVec R (octMulPair (Fin.castAdd 6 i) j).2 := by
  simp only [octonionBasisVec_eq_basisCoord]
  fin_cases i <;> fin_cases j <;> ext <;> simp [basisCoord, octMulPair]

private theorem octMul_23 (i : Fin 2) (j : Fin 8) :
    octonionBasisVec R ⟨i.val + 2, by omega⟩ * octonionBasisVec R j =
      ((octMulPair ⟨i.val + 2, by omega⟩ j).1 : R) •
        octonionBasisVec R (octMulPair ⟨i.val + 2, by omega⟩ j).2 := by
  simp only [octonionBasisVec_eq_basisCoord]
  fin_cases i <;> fin_cases j <;> ext <;> simp [basisCoord, octMulPair]

private theorem octMul_45 (i : Fin 2) (j : Fin 8) :
    octonionBasisVec R ⟨i.val + 4, by omega⟩ * octonionBasisVec R j =
      ((octMulPair ⟨i.val + 4, by omega⟩ j).1 : R) •
        octonionBasisVec R (octMulPair ⟨i.val + 4, by omega⟩ j).2 := by
  simp only [octonionBasisVec_eq_basisCoord]
  fin_cases i <;> fin_cases j <;> ext <;> simp [basisCoord, octMulPair]

private theorem octMul_67 (i : Fin 2) (j : Fin 8) :
    octonionBasisVec R ⟨i.val + 6, by omega⟩ * octonionBasisVec R j =
      ((octMulPair ⟨i.val + 6, by omega⟩ j).1 : R) •
        octonionBasisVec R (octMulPair ⟨i.val + 6, by omega⟩ j).2 := by
  simp only [octonionBasisVec_eq_basisCoord]
  fin_cases i <;> fin_cases j <;> ext <;> simp [basisCoord, octMulPair]

private theorem octonionBasisVec_mul_eq (i j : Fin 8) :
    octonionBasisVec R i * octonionBasisVec R j =
      ((octMulPair i j).1 : R) • octonionBasisVec R (octMulPair i j).2 := by
  by_cases h2 : i.val < 2
  · have hi : i = Fin.castAdd 6 ⟨i.val, h2⟩ := by ext; rfl
    rw [hi]; exact octMul_01 ⟨i.val, h2⟩ j
  · by_cases h4 : i.val < 4
    · have hi : i = ⟨(i.val - 2) + 2, by omega⟩ := by ext; dsimp; omega
      rw [hi]; exact octMul_23 ⟨i.val - 2, by omega⟩ j
    · by_cases h6 : i.val < 6
      · have hi : i = ⟨(i.val - 4) + 4, by omega⟩ := by ext; dsimp; omega
        rw [hi]; exact octMul_45 ⟨i.val - 4, by omega⟩ j
      · have hi : i = ⟨(i.val - 6) + 6, by omega⟩ := by ext; dsimp; omega
        rw [hi]; exact octMul_67 ⟨i.val - 6, by omega⟩ j

private theorem star_octonionBasisVec (j : Fin 8) :
    star (octonionBasisVec R j) =
      ((if j = 0 then (1 : ℤ) else -1 : ℤ) : R) • octonionBasisVec R j := by
  by_cases hj : j = 0
  · subst hj
    have h0 : octonionBasisVec R 0 = (1 : TauCeti.CayleyDickson ℍ[R]) := rfl
    simp [h0]
  · have h1 : octonionBasisVec R 0 = (1 : TauCeti.CayleyDickson ℍ[R]) := rfl
    have horth : octonionBilin R 1 (octonionBasisVec R j) = 0 := by
      rw [← h1, octonionBilin_octonionBasisVec]
      simp [Ne.symm hj]
    rw [star_eq_neg_of_octonionBilin_one horth]
    simp [hj]

private def tmalOrderedPair : Fin 8 → Fin 8 → Fin 8 → ℤ × Fin 8
  | 0, 1, 2 => (-1, 3) | 0, 1, 3 => (1, 2) | 0, 1, 4 => (-1, 5) | 0, 1, 5 => (1, 4)
  | 0, 1, 6 => (1, 7) | 0, 1, 7 => (-1, 6) | 0, 2, 3 => (-1, 1) | 0, 2, 4 => (-1, 6)
  | 0, 2, 5 => (-1, 7) | 0, 2, 6 => (1, 4) | 0, 2, 7 => (1, 5) | 0, 3, 4 => (-1, 7)
  | 0, 3, 5 => (1, 6) | 0, 3, 6 => (-1, 5) | 0, 3, 7 => (1, 4) | 0, 4, 5 => (-1, 1)
  | 0, 4, 6 => (-1, 2) | 0, 4, 7 => (-1, 3) | 0, 5, 6 => (1, 3) | 0, 5, 7 => (-1, 2)
  | 0, 6, 7 => (1, 1) | 1, 2, 3 => (1, 0) | 1, 2, 4 => (-1, 7) | 1, 2, 5 => (1, 6)
  | 1, 2, 6 => (-1, 5) | 1, 2, 7 => (1, 4) | 1, 3, 4 => (1, 6) | 1, 3, 5 => (1, 7)
  | 1, 3, 6 => (-1, 4) | 1, 3, 7 => (-1, 5) | 1, 4, 5 => (1, 0) | 1, 4, 6 => (1, 3)
  | 1, 4, 7 => (-1, 2) | 1, 5, 6 => (1, 2) | 1, 5, 7 => (1, 3) | 1, 6, 7 => (-1, 0)
  | 2, 3, 4 => (-1, 5) | 2, 3, 5 => (1, 4) | 2, 3, 6 => (1, 7) | 2, 3, 7 => (-1, 6)
  | 2, 4, 5 => (-1, 3) | 2, 4, 6 => (1, 0) | 2, 4, 7 => (1, 1) | 2, 5, 6 => (-1, 1)
  | 2, 5, 7 => (1, 0) | 2, 6, 7 => (1, 3) | 3, 4, 5 => (1, 2) | 3, 4, 6 => (-1, 1)
  | 3, 4, 7 => (1, 0) | 3, 5, 6 => (-1, 0) | 3, 5, 7 => (-1, 1) | 3, 6, 7 => (-1, 2)
  | 4, 5, 6 => (1, 7) | 4, 5, 7 => (-1, 6) | 4, 6, 7 => (1, 5) | 5, 6, 7 => (-1, 4)
  | _, _, _ => (0, 0)

private def tmalPair (i j k : Fin 8) : ℤ × Fin 8 :=
  if i = j ∨ j = k ∨ i = k then (0, 0)
  else
    let (i₁, j₁, s₁) := if j < i then (j, i, (-1 : ℤ)) else (i, j, (1 : ℤ))
    let (j₂, k₂, s₂) := if k < j₁ then (k, j₁, -s₁) else (j₁, k, s₁)
    let (i₃, j₃, s₃) := if j₂ < i₁ then (j₂, i₁, -s₂) else (i₁, j₂, s₂)
    let p := tmalOrderedPair i₃ j₃ k₂
    (s₃ * p.1, p.2)

private theorem tmal_ordered_pair_check :
    ∀ p : {p : Fin 8 × Fin 8 × Fin 8 // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
      let (i, j, k) := p.1
      let s := if j = 0 then (1 : ℤ) else -1
      let m1 := octMulPair i j
      let m2 := octMulPair m1.2 k
      (s * m1.1 * m2.1, m2.2) = tmalOrderedPair i j k := by
  decide

private theorem tmal_ordered_eq (i j k : Fin 8) (hij : i < j) (hjk : j < k) :
    ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] =
      ((tmalOrderedPair i j k).1 : R) • octonionBasisVec R (tmalOrderedPair i j k).2 := by
  simp only [ternaryMalcevMul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    octonionBilin_octonionBasisVec, ne_of_lt hij, ne_of_lt hjk,
    ne_of_lt (lt_trans hij hjk), ↓reduceIte, zero_smul, sub_zero, add_zero]
  rw [star_octonionBasisVec j, mul_smul_comm, smul_mul_assoc,
    octonionBasisVec_mul_eq i j, smul_mul_assoc,
    octonionBasisVec_mul_eq (octMulPair i j).2 k, smul_smul, smul_smul]
  have hchk := tmal_ordered_pair_check ⟨(i, j, k), hij, hjk⟩
  dsimp only at hchk
  have h1 : (((if j = 0 then (1 : ℤ) else -1 : ℤ) : R) *
      ((octMulPair i j).1 : R) * ((octMulPair (octMulPair i j).2 k).1 : R)) =
      ((tmalOrderedPair i j k).1 : R) := by
    simpa [mul_assoc] using congrArg (fun z : ℤ × Fin 8 ↦ (z.1 : R)) hchk
  rw [h1, congrArg Prod.snd hchk]

private theorem tmal_pair_eq (i j k : Fin 8) :
    ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] =
      ((tmalPair i j k).1 : R) • octonionBasisVec R (tmalPair i j k).2 := by
  have halt := isAlternatingMul_iff.mp (isAlternatingMul_ternaryMalcevMul R)
  have hanti := isAnticommutativeMul_ternaryMalcevMul R
  by_cases hdup : i = j ∨ j = k ∨ i = k
  · simp only [tmalPair, hdup, ↓reduceIte, Int.cast_zero, zero_smul]
    rcases hdup with rfl | rfl | rfl
    · exact halt _ 0 1 (by decide) rfl
    · exact halt _ 1 2 (by decide) rfl
    · exact halt _ 0 2 (by decide) rfl
  · push Not at hdup
    rcases hdup with ⟨hij_ne, hjk_ne, hik_ne⟩
    have hsw01 (a b c : Fin 8) :
        ternaryMalcevMul R ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          (-1 : ℤ) • ternaryMalcevMul R
            ![octonionBasisVec R b, octonionBasisVec R a, octonionBasisVec R c] := by
      have hs : ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          ![octonionBasisVec R b, octonionBasisVec R a, octonionBasisVec R c] ∘
            Equiv.swap 0 1 := by funext m; fin_cases m <;> rfl
      rw [hs, hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1)]
      rw [← Int.cast_smul_eq_zsmul R]; simp
    have hsw12 (a b c : Fin 8) :
        ternaryMalcevMul R ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          (-1 : ℤ) • ternaryMalcevMul R
            ![octonionBasisVec R a, octonionBasisVec R c, octonionBasisVec R b] := by
      have hs : ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          ![octonionBasisVec R a, octonionBasisVec R c, octonionBasisVec R b] ∘
            Equiv.swap 1 2 := by funext m; fin_cases m <;> rfl
      rw [hs, hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2)]
      rw [← Int.cast_smul_eq_zsmul R]; simp
    have hlt_ord (a b c : Fin 8) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
        ternaryMalcevMul R ![octonionBasisVec R a, octonionBasisVec R b, octonionBasisVec R c] =
          ((tmalPair a b c).1 : R) • octonionBasisVec R (tmalPair a b c).2 := by
      rcases lt_or_gt_of_ne hab with hab_lt | hba_lt
      · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
        · have hk_not : ¬ (c < b) := not_lt.mpr (le_of_lt hbc_lt)
          have hj_not : ¬ (b < a) := not_lt.mpr (le_of_lt hab_lt)
          have hp : tmalPair a b c = tmalOrderedPair a b c := by
            simp [tmalPair, hab, hbc, hac, hk_not, hj_not]
          rw [hp]
          exact tmal_ordered_eq a b c hab_lt hbc_lt
        · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
          · have hp : tmalPair a b c = (-(tmalOrderedPair a c b).1, (tmalOrderedPair a c b).2) := by
              simp [tmalPair, hab, hbc, hac, not_lt.mpr (le_of_lt hab_lt), hcb_lt,
                not_lt.mpr (le_of_lt hac_lt)]
            rw [hp, hsw12 a b c, tmal_ordered_eq a c b hac_lt hcb_lt,
              ← Int.cast_smul_eq_zsmul R, smul_smul]
            simp
          · have hp : tmalPair a b c = ((tmalOrderedPair c a b).1, (tmalOrderedPair c a b).2) := by
              simp [tmalPair, hab, hbc, hac, not_lt.mpr (le_of_lt hab_lt), hcb_lt, hca_lt]
            rw [hp, hsw12 a b c, hsw01 a c b, tmal_ordered_eq c a b hca_lt hab_lt,
              ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul]
            simp
      · rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
        · have hp : tmalPair a b c = (-(tmalOrderedPair b a c).1, (tmalOrderedPair b a c).2) := by
            simp [tmalPair, hab, hbc, hac, hba_lt, not_lt.mpr (le_of_lt hac_lt),
              not_lt.mpr (le_of_lt hba_lt)]
          rw [hp, hsw01 a b c, tmal_ordered_eq b a c hba_lt hac_lt,
            ← Int.cast_smul_eq_zsmul R, smul_smul]
          simp
        · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
          · have hp : tmalPair a b c = ((tmalOrderedPair b c a).1, (tmalOrderedPair b c a).2) := by
              simp [tmalPair, hab, hbc, hac, hba_lt, hca_lt, not_lt.mpr (le_of_lt hbc_lt)]
            rw [hp, hsw01 a b c, hsw12 b a c, tmal_ordered_eq b c a hbc_lt hca_lt,
              ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul, smul_smul]
            simp
          · have hp : tmalPair a b c = (-(tmalOrderedPair c b a).1, (tmalOrderedPair c b a).2) := by
              simp [tmalPair, hab, hbc, hac, hba_lt, hca_lt, hcb_lt]
            rw [hp, hsw01 a b c, hsw12 b a c, hsw01 b c a, tmal_ordered_eq c b a hcb_lt hba_lt,
              ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
              smul_smul, smul_smul]
            simp
    exact hlt_ord i j k hij_ne hjk_ne hik_ne

/-- Sparse `(coeff, row)` description of column `s` of the basic derivation
`ternaryMalcevDerEnd (Pi.single t 1)`. -/
private def derSinglePair (t : Fin 21) (s : Fin 8) : ℤ × Fin 8 :=
  match t, s with
  | 0, 0 => (-1, 3) | 0, 1 => (1, 2) | 0, 2 => (-1, 1) | 0, 3 => (1, 0)
  | 1, 0 => (1, 2) | 1, 1 => (1, 3) | 1, 2 => (-1, 0) | 1, 3 => (-1, 1)
  | 2, 0 => (-1, 5) | 2, 1 => (1, 4) | 2, 4 => (-1, 1) | 2, 5 => (1, 0)
  | 3, 0 => (1, 4) | 3, 1 => (1, 5) | 3, 4 => (-1, 0) | 3, 5 => (-1, 1)
  | 4, 0 => (1, 7) | 4, 1 => (1, 6) | 4, 6 => (-1, 1) | 4, 7 => (-1, 0)
  | 5, 0 => (-1, 6) | 5, 1 => (1, 7) | 5, 6 => (1, 0) | 5, 7 => (-1, 1)
  | 6, 0 => (-1, 1) | 6, 1 => (1, 0) | 6, 2 => (1, 3) | 6, 3 => (-1, 2)
  | 7, 0 => (-1, 6) | 7, 2 => (1, 4) | 7, 4 => (-1, 2) | 7, 6 => (1, 0)
  | 8, 0 => (-1, 7) | 8, 2 => (1, 5) | 8, 5 => (-1, 2) | 8, 7 => (1, 0)
  | 9, 0 => (1, 4) | 9, 2 => (1, 6) | 9, 4 => (-1, 0) | 9, 6 => (-1, 2)
  | 10, 0 => (1, 5) | 10, 2 => (1, 7) | 10, 5 => (-1, 0) | 10, 7 => (-1, 2)
  | 11, 0 => (-1, 7) | 11, 3 => (1, 4) | 11, 4 => (-1, 3) | 11, 7 => (1, 0)
  | 12, 0 => (1, 6) | 12, 3 => (1, 5) | 12, 5 => (-1, 3) | 12, 6 => (-1, 0)
  | 13, 0 => (-1, 5) | 13, 3 => (1, 6) | 13, 5 => (1, 0) | 13, 6 => (-1, 3)
  | 14, 0 => (1, 4) | 14, 3 => (1, 7) | 14, 4 => (-1, 0) | 14, 7 => (-1, 3)
  | 15, 0 => (-1, 1) | 15, 1 => (1, 0) | 15, 4 => (1, 5) | 15, 5 => (-1, 4)
  | 16, 0 => (-1, 2) | 16, 2 => (1, 0) | 16, 4 => (1, 6) | 16, 6 => (-1, 4)
  | 17, 0 => (-1, 3) | 17, 3 => (1, 0) | 17, 4 => (1, 7) | 17, 7 => (-1, 4)
  | 18, 0 => (1, 3) | 18, 3 => (-1, 0) | 18, 5 => (1, 6) | 18, 6 => (-1, 5)
  | 19, 0 => (-1, 2) | 19, 2 => (1, 0) | 19, 5 => (1, 7) | 19, 7 => (-1, 5)
  | 20, 0 => (1, 1) | 20, 1 => (-1, 0) | 20, 6 => (1, 7) | 20, 7 => (-1, 6)
  | _, _ => (0, 0)

private theorem der_matrix_single_int_check :
    ∀ t : Fin 21, ∀ s r : Fin 8,
      ternaryMalcevDerMatrix (Pi.single t (1 : ℤ)) r s =
        if (derSinglePair t s).2 = r then (derSinglePair t s).1 else 0 := by
  decide

private theorem ternaryMalcevDerMatrix_map_intCast (α : Fin 21 → ℤ) (r s : Fin 8) :
    ((ternaryMalcevDerMatrix α r s : ℤ) : R) =
      ternaryMalcevDerMatrix (fun k ↦ ((α k : ℤ) : R)) r s := by
  fin_cases r <;> fin_cases s <;>
    simp [ternaryMalcevDerMatrix, ternaryMalcevDerGamma]

private theorem ternaryMalcevDerEnd_single_basisVec (t : Fin 21) (s : Fin 8) :
    ternaryMalcevDerEnd (Pi.single t (1 : R)) (octonionBasisVec R s) =
      ((derSinglePair t s).1 : R) • octonionBasisVec R (derSinglePair t s).2 := by
  apply (octonionBasis R).repr.injective
  rw [map_smul, ← octonionBasis_apply, ← octonionBasis_apply, Module.Basis.repr_self]
  ext r
  have h1 := congrFun (LinearMap.toMatrix_mulVec_repr (octonionBasis R) (octonionBasis R)
    (ternaryMalcevDerEnd (Pi.single t (1 : R))) (octonionBasis R s)) r
  have hmat : LinearMap.toMatrix (octonionBasis R) (octonionBasis R)
      (ternaryMalcevDerEnd (Pi.single t (1 : R))) =
      ternaryMalcevDerMatrix (Pi.single t (1 : R)) := by
    simp [ternaryMalcevDerEnd]
  rw [hmat] at h1
  simp only [Matrix.mulVec, dotProduct, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at h1
  rw [← h1]
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  have hsingle : (Pi.single t (1 : R) : Fin 21 → R) =
      fun k ↦ (((Pi.single t (1 : ℤ) : Fin 21 → ℤ) k : ℤ) : R) := by
    ext k; simp [Pi.single_apply]
  rw [hsingle, ← ternaryMalcevDerMatrix_map_intCast (Pi.single t (1 : ℤ)) r s,
    der_matrix_single_int_check t s r]
  split_ifs <;> simp

private theorem der_single_ordered_triple_ok (t : Fin 21) :
    ∀ p : {p : Fin 8 × Fin 8 × Fin 8 // p.1 < p.2.1 ∧ p.2.1 < p.2.2},
      let (i, j, k) := p.1
      let lhs := tmalOrderedPair i j k
      let dl := derSinglePair t lhs.2
      let di := derSinglePair t i
      let dj := derSinglePair t j
      let dk := derSinglePair t k
      let ti := tmalPair di.2 j k
      let tj := tmalPair i dj.2 k
      let tk := tmalPair i j dk.2
      ∀ r : Fin 8,
        (if dl.2 = r then lhs.1 * dl.1 else 0) =
          (if ti.2 = r then di.1 * ti.1 else 0) +
          (if tj.2 = r then dj.1 * tj.1 else 0) +
          (if tk.2 = r then dk.1 * tk.1 else 0) := by
  fin_cases t <;> decide

/-- Trilinear expansion of a `3`-ary `_root_.MultilinearMap` over `Fin 8` sums. -/
private theorem ternary_map_sum_three {M : Type*} [AddCommGroup M] [Module R M]
    (μ : _root_.MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ M) M) (c₀ c₁ c₂ : Fin 8 → R)
    (v₀ v₁ v₂ : Fin 8 → M) :
    μ ![∑ i : Fin 8, c₀ i • v₀ i, ∑ j : Fin 8, c₁ j • v₁ j, ∑ k : Fin 8, c₂ k • v₂ k] =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (c₀ i * c₁ j * c₂ k) • μ ![v₀ i, v₁ j, v₂ k] := by
  have h0 : ![∑ i : Fin 8, c₀ i • v₀ i, ∑ j : Fin 8, c₁ j • v₁ j, ∑ k : Fin 8, c₂ k • v₂ k] =
      Function.update ![0, ∑ j : Fin 8, c₁ j • v₁ j, ∑ k : Fin 8, c₂ k • v₂ k] 0
        (∑ i : Fin 8, c₀ i • v₀ i) := by
    funext m; fin_cases m <;> rfl
  rw [h0, μ.map_update_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : Function.update ![0, ∑ j : Fin 8, c₁ j • v₁ j, ∑ k : Fin 8, c₂ k • v₂ k] 0
        (c₀ i • v₀ i) =
      Function.update ![c₀ i • v₀ i, 0, ∑ k : Fin 8, c₂ k • v₂ k] 1
        (∑ j : Fin 8, c₁ j • v₁ j) := by
    funext m; fin_cases m <;> rfl
  rw [h1, μ.map_update_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : Function.update ![c₀ i • v₀ i, 0, ∑ k : Fin 8, c₂ k • v₂ k] 1 (c₁ j • v₁ j) =
      Function.update ![c₀ i • v₀ i, c₁ j • v₁ j, 0] 2 (∑ k : Fin 8, c₂ k • v₂ k) := by
    funext m; fin_cases m <;> rfl
  rw [h2, μ.map_update_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h3 : Function.update ![c₀ i • v₀ i, c₁ j • v₁ j, 0] 2 (c₂ k • v₂ k) =
      fun m : Fin 3 ↦ (![c₀ i, c₁ j, c₂ k] m) • (![v₀ i, v₁ j, v₂ k] m) := by
    funext m; fin_cases m <;> rfl
  rw [h3, μ.map_smul_univ, Fin.prod_univ_three]
  simp [mul_assoc]

private theorem ternaryMalcevDerGamma_add (α β : Fin 21 → R) (i : Fin 7) :
    ternaryMalcevDerGamma (α + β) i = ternaryMalcevDerGamma α i + ternaryMalcevDerGamma β i := by
  fin_cases i <;> simp [ternaryMalcevDerGamma] <;> ring

private theorem ternaryMalcevDerGamma_smul (c : R) (α : Fin 21 → R) (i : Fin 7) :
    ternaryMalcevDerGamma (c • α) i = c * ternaryMalcevDerGamma α i := by
  fin_cases i <;> simp [ternaryMalcevDerGamma] <;> ring

theorem ternaryMalcevDerMatrix_add (α β : Fin 21 → R) :
    ternaryMalcevDerMatrix (α + β) = ternaryMalcevDerMatrix α + ternaryMalcevDerMatrix β := by
  ext r s
  simp only [Matrix.add_apply, ternaryMalcevDerMatrix_apply, ternaryMalcevDerEntry, Pi.add_apply]
  split_ifs
  · simp
  · rw [ternaryMalcevDerGamma_add]; ring
  · rw [ternaryMalcevDerGamma_add]
  · ring

theorem ternaryMalcevDerMatrix_smul (c : R) (α : Fin 21 → R) :
    ternaryMalcevDerMatrix (c • α) = c • ternaryMalcevDerMatrix α := by
  ext r s
  simp only [Matrix.smul_apply, smul_eq_mul, ternaryMalcevDerMatrix_apply, ternaryMalcevDerEntry,
    Pi.smul_apply]
  split_ifs
  · simp
  · rw [ternaryMalcevDerGamma_smul]; ring
  · rw [ternaryMalcevDerGamma_smul]
  · ring

private def ternaryMalcevDerMatrixLin : (Fin 21 → R) →ₗ[R] Matrix (Fin 8) (Fin 8) R where
  toFun := ternaryMalcevDerMatrix
  map_add' := ternaryMalcevDerMatrix_add
  map_smul' := ternaryMalcevDerMatrix_smul

private theorem ternaryMalcevDerEnd_eq_sum_single (α : Fin 21 → R) :
    ternaryMalcevDerEnd α = ∑ t : Fin 21, α t • ternaryMalcevDerEnd (Pi.single t 1) := by
  have hα : α = ∑ t : Fin 21, α t • Pi.single t (1 : R) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hmat : ternaryMalcevDerMatrix α =
      ∑ t : Fin 21, α t • ternaryMalcevDerMatrix (Pi.single t (1 : R)) := by
    let L : (Fin 21 → R) →ₗ[R] Matrix (Fin 8) (Fin 8) R := ternaryMalcevDerMatrixLin
    have hL : L α = ∑ t : Fin 21, α t • L (Pi.single t (1 : R)) := by
      conv_lhs => rw [hα]
      rw [_root_.map_sum]
      simp only [map_smul]
    exact hL
  simp only [ternaryMalcevDerEnd, hmat, _root_.map_sum, map_smul]

private theorem isDerivation_ternaryMalcevDerEnd_single (t : Fin 21) :
    IsDerivation (ternaryMalcevMul R) (ternaryMalcevDerEnd (Pi.single t (1 : R))) := by
  have halt := isAlternatingMul_iff.mp (isAlternatingMul_ternaryMalcevMul R)
  have hanti := isAnticommutativeMul_ternaryMalcevMul R
  let D := ternaryMalcevDerEnd (Pi.single t (1 : R))
  let P : Fin 8 → Fin 8 → Fin 8 → Prop := fun i j k ↦
    D (ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k]) =
    ternaryMalcevMul R ![D (octonionBasisVec R i), octonionBasisVec R j, octonionBasisVec R k] +
    ternaryMalcevMul R ![octonionBasisVec R i, D (octonionBasisVec R j), octonionBasisVec R k] +
    ternaryMalcevMul R ![octonionBasisVec R i, octonionBasisVec R j, D (octonionBasisVec R k)]
  have hswap01 : ∀ i j k : Fin 8, P i j k → P j i k := by
    intro i j k hij; dsimp only [P] at hij ⊢
    have hs (u v w : TauCeti.CayleyDickson ℍ[R]) : ![v, u, w] = ![u, v, w] ∘ Equiv.swap 0 1 := by
      funext m; fin_cases m <;> rfl
    rw [hs, hs (D _), hs _ (D _), hs _ _ (D _),
      hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1),
      hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1),
      hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1),
      hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1), map_neg, hij]
    abel
  have hswap12 : ∀ i j k : Fin 8, P i j k → P i k j := by
    intro i j k hjk; dsimp only [P] at hjk ⊢
    have hs (u v w : TauCeti.CayleyDickson ℍ[R]) : ![u, w, v] = ![u, v, w] ∘ Equiv.swap 1 2 := by
      funext m; fin_cases m <;> rfl
    rw [hs, hs (D _), hs _ (D _), hs _ _ (D _),
      hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2),
      hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2),
      hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2),
      hanti.map_swap _ (by decide : (1 : Fin 3) ≠ 2), map_neg, hjk]
    abel
  have hdiag01 : ∀ i k : Fin 8, P i i k := by
    intro i k; dsimp only [P]
    have h0 : ternaryMalcevMul R
        ![octonionBasisVec R i, octonionBasisVec R i, octonionBasisVec R k] = 0 :=
      halt _ 0 1 (by decide) rfl
    have h3 : ternaryMalcevMul R
        ![octonionBasisVec R i, octonionBasisVec R i, D (octonionBasisVec R k)] = 0 :=
      halt _ 0 1 (by decide) rfl
    have hs : ![D (octonionBasisVec R i), octonionBasisVec R i, octonionBasisVec R k] =
        ![octonionBasisVec R i, D (octonionBasisVec R i), octonionBasisVec R k] ∘
          Equiv.swap 0 1 := by funext m; fin_cases m <;> rfl
    rw [h0, _root_.map_zero, h3, hs, hanti.map_swap _ (by decide : (0 : Fin 3) ≠ 1)]
    abel
  have hordered : ∀ i j k : Fin 8, i < j → j < k → P i j k := by
    intro i j k hij hjk; dsimp only [P, D]
    have hup0 (a b c : TauCeti.CayleyDickson ℍ[R]) (s : R) :
        ternaryMalcevMul R ![s • a, b, c] = s • ternaryMalcevMul R ![a, b, c] := by
      have hf : ![s • a, b, c] = Function.update ![a, b, c] 0 (s • a) := by
        funext m; fin_cases m <;> rfl
      have hf0 : Function.update ![a, b, c] 0 a = ![a, b, c] := by funext m; fin_cases m <;> rfl
      rw [hf, (ternaryMalcevMul R).map_update_smul, hf0, RingHom.id_apply]
    have hup1 (a b c : TauCeti.CayleyDickson ℍ[R]) (s : R) :
        ternaryMalcevMul R ![a, s • b, c] = s • ternaryMalcevMul R ![a, b, c] := by
      have hf : ![a, s • b, c] = Function.update ![a, b, c] 1 (s • b) := by
        funext m; fin_cases m <;> rfl
      have hf0 : Function.update ![a, b, c] 1 b = ![a, b, c] := by funext m; fin_cases m <;> rfl
      rw [hf, (ternaryMalcevMul R).map_update_smul, hf0, RingHom.id_apply]
    have hup2 (a b c : TauCeti.CayleyDickson ℍ[R]) (s : R) :
        ternaryMalcevMul R ![a, b, s • c] = s • ternaryMalcevMul R ![a, b, c] := by
      have hf : ![a, b, s • c] = Function.update ![a, b, c] 2 (s • c) := by
        funext m; fin_cases m <;> rfl
      have hf0 : Function.update ![a, b, c] 2 c = ![a, b, c] := by funext m; fin_cases m <;> rfl
      rw [hf, (ternaryMalcevMul R).map_update_smul, hf0, RingHom.id_apply]
    rw [tmal_ordered_eq i j k hij hjk, map_smul,
      ternaryMalcevDerEnd_single_basisVec t (tmalOrderedPair i j k).2,
      ternaryMalcevDerEnd_single_basisVec t i,
      ternaryMalcevDerEnd_single_basisVec t j,
      ternaryMalcevDerEnd_single_basisVec t k,
      hup0, hup1, hup2,
      tmal_pair_eq (derSinglePair t i).2 j k,
      tmal_pair_eq i (derSinglePair t j).2 k,
      tmal_pair_eq i j (derSinglePair t k).2]
    apply (octonionBasis R).repr.injective
    ext r
    have hchk := der_single_ordered_triple_ok t ⟨(i, j, k), hij, hjk⟩ r
    simp only [map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ← octonionBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    have hcast := congrArg (Int.cast : ℤ → R) hchk
    simpa [mul_ite, mul_one, mul_zero, apply_ite (Int.cast : ℤ → R)] using hcast
  have htriple : ∀ i j k : Fin 8, P i j k := by
    have hlt2 : ∀ i j k : Fin 8, i < j → P i j k := by
      intro i j k hij
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · exact hordered i j k hij hjk
      · exact hswap01 j i j (hswap12 j j i (hdiag01 j i))
      · rcases lt_trichotomy i k with hik | rfl | hki
        · exact hswap12 i k j (hordered i k j hik hkj)
        · exact hswap12 i i j (hdiag01 i j)
        · exact hswap12 i k j (hswap01 k i j (hordered k i j hki hij))
    intro i j k
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt2 i j k hij
    · exact hdiag01 i k
    · exact hswap01 j i k (hlt2 j i k hji)
  rw [isDerivation_iff]
  intro x
  let c (m : Fin 3) (i : Fin 8) : R := (octonionBasis R).repr (x m) i
  have hxm (m : Fin 3) : x m = ∑ i : Fin 8, c m i • octonionBasisVec R i := by
    simpa [c, octonionBasis_apply] using ((octonionBasis R).sum_repr (x m)).symm
  have hvec : x = ![x 0, x 1, x 2] := by funext m; fin_cases m <;> rfl
  rw [hvec, hxm 0, hxm 1, hxm 2, Fin.sum_univ_three, ternary_map_sum_three, _root_.map_sum]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, _root_.map_sum, map_smul]
  have hu0 : Function.update
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] 0
      (∑ i : Fin 8, c 0 i • D (octonionBasisVec R i)) =
      ![∑ i : Fin 8, c 0 i • D (octonionBasisVec R i),
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] := by funext m; fin_cases m <;> rfl
  have hu1 : Function.update
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] 1
      (∑ j : Fin 8, c 1 j • D (octonionBasisVec R j)) =
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • D (octonionBasisVec R j),
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] := by funext m; fin_cases m <;> rfl
  have hu2 : Function.update
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] 2
      (∑ k : Fin 8, c 2 k • D (octonionBasisVec R k)) =
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • D (octonionBasisVec R k)] := by funext m; fin_cases m <;> rfl
  have hsum0 : ternaryMalcevMul R
      ![∑ i : Fin 8, c 0 i • D (octonionBasisVec R i),
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (c 0 i * c 1 j * c 2 k) •
          ternaryMalcevMul R
            ![D (octonionBasisVec R i), octonionBasisVec R j, octonionBasisVec R k] := by
    rw [ternary_map_sum_three]
  have hsum1 : ternaryMalcevMul R
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • D (octonionBasisVec R j),
        ∑ k : Fin 8, c 2 k • octonionBasisVec R k] =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (c 0 i * c 1 j * c 2 k) •
          ternaryMalcevMul R
            ![octonionBasisVec R i, D (octonionBasisVec R j), octonionBasisVec R k] := by
    rw [ternary_map_sum_three]
  have hsum2 : ternaryMalcevMul R
      ![∑ i : Fin 8, c 0 i • octonionBasisVec R i,
        ∑ j : Fin 8, c 1 j • octonionBasisVec R j,
        ∑ k : Fin 8, c 2 k • D (octonionBasisVec R k)] =
      ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        (c 0 i * c 1 j * c 2 k) •
          ternaryMalcevMul R
            ![octonionBasisVec R i, octonionBasisVec R j, D (octonionBasisVec R k)] := by
    rw [ternary_map_sum_three]
  rw [hu0, hu1, hu2, hsum0, hsum1, hsum2]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [htriple i j k, smul_add, smul_add]

/-- Every endomorphism `ternaryMalcevDerEnd α` is a derivation of `ternaryMalcevMul R`. -/
theorem isDerivation_ternaryMalcevDerEnd (α : Fin 21 → R) :
    IsDerivation (ternaryMalcevMul R) (ternaryMalcevDerEnd α) := by
  have hmem : ternaryMalcevDerEnd α ∈ derivationLieAlgebra (ternaryMalcevMul R) := by
    rw [ternaryMalcevDerEnd_eq_sum_single α]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _
        (mem_derivationLieAlgebra.mpr (isDerivation_ternaryMalcevDerEnd_single t))
  exact mem_derivationLieAlgebra.mp hmem

private theorem end_octonionBasisVec_eq_sum (D : Module.End R (TauCeti.CayleyDickson ℍ[R]))
    (s : Fin 8) :
    D (octonionBasisVec R s) =
      ∑ p : Fin 8,
        LinearMap.toMatrix (octonionBasis R) (octonionBasis R) D p s • octonionBasisVec R p := by
  have h := LinearMap.toMatrix_mulVec_repr (octonionBasis R) (octonionBasis R) D
    (octonionBasisVec R s)
  rw [← (octonionBasis R).sum_repr (D (octonionBasisVec R s))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp := congrFun h p
  simp only [Matrix.mulVec, dotProduct, ← octonionBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte] at hp
  have hps : (octonionBasis R).repr (D (octonionBasisVec R s)) p =
      LinearMap.toMatrix (octonionBasis R) (octonionBasis R) D p s := by
    simpa [octonionBasis_apply] using hp.symm
  rw [hps, octonionBasis_apply]

private theorem basisVec_eq_sum_single (i : Fin 8) :
    octonionBasisVec R i =
      ∑ q : Fin 8, (Pi.single i (1 : R) : Fin 8 → R) q • octonionBasisVec R q := by simp

private theorem tmal_sum_first (c : Fin 8 → R) (j k : Fin 8) :
    ternaryMalcevMul R
        ![∑ p : Fin 8, c p • octonionBasisVec R p, octonionBasisVec R j, octonionBasisVec R k] =
      ∑ p : Fin 8,
        (c p * ((tmalPair p j k).1 : R)) • octonionBasisVec R (tmalPair p j k).2 := by
  conv_lhs => rw [basisVec_eq_sum_single j, basisVec_eq_sum_single k]
  rw [ternary_map_sum_three]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, tmal_pair_eq p j k, smul_smul]

private theorem tmal_sum_second (i : Fin 8) (c : Fin 8 → R) (k : Fin 8) :
    ternaryMalcevMul R
        ![octonionBasisVec R i, ∑ p : Fin 8, c p • octonionBasisVec R p, octonionBasisVec R k] =
      ∑ p : Fin 8,
        (c p * ((tmalPair i p k).1 : R)) • octonionBasisVec R (tmalPair i p k).2 := by
  conv_lhs => rw [basisVec_eq_sum_single i, basisVec_eq_sum_single k]
  rw [ternary_map_sum_three]
  simp [Pi.single_apply, Finset.mem_univ, tmal_pair_eq, smul_smul]

private theorem tmal_sum_third (i j : Fin 8) (c : Fin 8 → R) :
    ternaryMalcevMul R
        ![octonionBasisVec R i, octonionBasisVec R j, ∑ p : Fin 8, c p • octonionBasisVec R p] =
      ∑ p : Fin 8,
        (c p * ((tmalPair i j p).1 : R)) • octonionBasisVec R (tmalPair i j p).2 := by
  conv_lhs => rw [basisVec_eq_sum_single i, basisVec_eq_sum_single j]
  rw [ternary_map_sum_three]
  simp [Pi.single_apply, Finset.mem_univ, tmal_pair_eq, smul_smul]

private def relCoeff (i j k r : Fin 8) :
    (ℤ × Fin 8) × (Fin 8 → ℤ) × (Fin 8 → ℤ) × (Fin 8 → ℤ) :=
  (tmalPair i j k,
   fun p ↦ if (tmalPair p j k).2 = r then (tmalPair p j k).1 else 0,
   fun p ↦ if (tmalPair i p k).2 = r then (tmalPair i p k).1 else 0,
   fun p ↦ if (tmalPair i j p).2 = r then (tmalPair i j p).1 else 0)

private theorem derivation_basis_triple_eq_zero {D : Module.End R (TauCeti.CayleyDickson ℍ[R])}
    (hD : IsDerivation (ternaryMalcevMul R) D) (i j k r : Fin 8) :
    let M := LinearMap.toMatrix (octonionBasis R) (octonionBasis R) D
    let c := relCoeff i j k r
    (c.1.1 : R) * M r c.1.2 -
      (∑ p : Fin 8, M p i * (c.2.1 p : R)) -
      (∑ p : Fin 8, M p j * (c.2.2.1 p : R)) -
      (∑ p : Fin 8, M p k * (c.2.2.2 p : R)) =
      0 := by
  intro M c
  have h := (isDerivation_iff.mp hD)
    ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k]
  have hu0 : Function.update ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] 0
      (D (octonionBasisVec R i)) =
      ![D (octonionBasisVec R i), octonionBasisVec R j, octonionBasisVec R k] := by
    funext m; fin_cases m <;> rfl
  have hu1 : Function.update ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] 1
      (D (octonionBasisVec R j)) =
      ![octonionBasisVec R i, D (octonionBasisVec R j), octonionBasisVec R k] := by
    funext m; fin_cases m <;> rfl
  have hu2 : Function.update ![octonionBasisVec R i, octonionBasisVec R j, octonionBasisVec R k] 2
      (D (octonionBasisVec R k)) =
      ![octonionBasisVec R i, octonionBasisVec R j, D (octonionBasisVec R k)] := by
    funext m; fin_cases m <;> rfl
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2] at h
  rw [tmal_pair_eq i j k, map_smul, end_octonionBasisVec_eq_sum D (tmalPair i j k).2] at h
  rw [end_octonionBasisVec_eq_sum D i, end_octonionBasisVec_eq_sum D j,
    end_octonionBasisVec_eq_sum D k, tmal_sum_first, tmal_sum_second, tmal_sum_third] at h
  let φ : TauCeti.CayleyDickson ℍ[R] →ₗ[R] R :=
    (Finsupp.lapply r).comp (octonionBasis R).repr.toLinearMap
  have hr := congrArg φ h
  simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
    _root_.map_sum, map_add, map_smul, smul_eq_mul,
    ← octonionBasis_apply, Module.Basis.repr_self, Finsupp.single_apply,
    mul_ite, mul_one, mul_zero] at hr
  have hr' : (c.1.1 : R) * M r c.1.2 =
      (∑ p : Fin 8, M p i * (c.2.1 p : R)) +
      (∑ p : Fin 8, M p j * (c.2.2.1 p : R)) +
      (∑ p : Fin 8, M p k * (c.2.2.2 p : R)) := by
    dsimp only [c, relCoeff, M]
    simp only [mul_ite, mul_zero, Int.cast_ite, Int.cast_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hr ⊢
    exact hr
  linear_combination hr'

private theorem matrix_eq_ternaryMalcevDerMatrix
    (M : Matrix (Fin 8) (Fin 8) R) (α : Fin 21 → R)
    (hd : M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 2 2 = 0 ∧ M 3 3 = 0 ∧
          M 4 4 = 0 ∧ M 5 5 = 0 ∧ M 6 6 = 0 ∧ M 7 7 = 0)
    (hg : M 1 0 = ternaryMalcevDerGamma α 0 ∧ M 2 0 = ternaryMalcevDerGamma α 1 ∧
          M 3 0 = ternaryMalcevDerGamma α 2 ∧ M 4 0 = ternaryMalcevDerGamma α 3 ∧
          M 5 0 = ternaryMalcevDerGamma α 4 ∧ M 6 0 = ternaryMalcevDerGamma α 5 ∧
          M 7 0 = ternaryMalcevDerGamma α 6)
    (ha : M 2 1 = α 0 ∧ M 3 1 = α 1 ∧ M 4 1 = α 2 ∧ M 5 1 = α 3 ∧ M 6 1 = α 4 ∧ M 7 1 = α 5 ∧
          M 3 2 = α 6 ∧ M 4 2 = α 7 ∧ M 5 2 = α 8 ∧ M 6 2 = α 9 ∧ M 7 2 = α 10 ∧
          M 4 3 = α 11 ∧ M 5 3 = α 12 ∧ M 6 3 = α 13 ∧ M 7 3 = α 14 ∧
          M 5 4 = α 15 ∧ M 6 4 = α 16 ∧ M 7 4 = α 17 ∧
          M 6 5 = α 18 ∧ M 7 5 = α 19 ∧ M 7 6 = α 20)
    (hu0 : M 0 1 = -ternaryMalcevDerGamma α 0 ∧ M 0 2 = -ternaryMalcevDerGamma α 1 ∧
           M 0 3 = -ternaryMalcevDerGamma α 2 ∧ M 0 4 = -ternaryMalcevDerGamma α 3 ∧
           M 0 5 = -ternaryMalcevDerGamma α 4 ∧ M 0 6 = -ternaryMalcevDerGamma α 5 ∧
           M 0 7 = -ternaryMalcevDerGamma α 6)
    (hu1 : M 1 2 = -α 0 ∧ M 1 3 = -α 1 ∧ M 1 4 = -α 2 ∧ M 1 5 = -α 3 ∧ M 1 6 = -α 4 ∧ M 1 7 = -α 5 ∧
           M 2 3 = -α 6 ∧ M 2 4 = -α 7 ∧ M 2 5 = -α 8 ∧ M 2 6 = -α 9 ∧ M 2 7 = -α 10 ∧
           M 3 4 = -α 11 ∧ M 3 5 = -α 12 ∧ M 3 6 = -α 13 ∧ M 3 7 = -α 14 ∧
           M 4 5 = -α 15 ∧ M 4 6 = -α 16 ∧ M 4 7 = -α 17 ∧
           M 5 6 = -α 18 ∧ M 5 7 = -α 19 ∧ M 6 7 = -α 20) :
    M = ternaryMalcevDerMatrix α := by
  rcases hd with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩
  rcases hg with ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6⟩
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
    ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20⟩
  rcases hu0 with ⟨u01, u02, u03, u04, u05, u06, u07⟩
  rcases hu1 with ⟨u12, u13, u14, u15, u16, u17, u23, u24, u25, u26, u27,
    u34, u35, u36, u37, u45, u46, u47, u56, u57, u67⟩
  rw [ternaryMalcevDerMatrix_def]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7,
      hg0, hg1, hg2, hg3, hg4, hg5, hg6, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
      ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, u01, u02, u03, u04, u05, u06, u07,
      u12, u13, u14, u15, u16, u17, u23, u24, u25, u26, u27, u34, u35, u36, u37, u45, u46, u47,
      u56, u57, u67]

/-- **Pozhidaev–Saraiva derivation characterization (`Proposition 2.1`, `\label{derm8}`)**:
over any characteristic-zero field `K`, an endomorphism `D` of $M_8(K)$ belongs to
`derivationLieAlgebra (ternaryMalcevMul K)` if and only if its matrix in `octonionBasis K` has the
form `ternaryMalcevDerMatrix α` for some `α : Fin 21 → K`. -/
theorem mem_derivationLieAlgebra_ternaryMalcevMul_iff {K : Type*} [Field K] [CharZero K]
    (D : Module.End K (TauCeti.CayleyDickson ℍ[K])) :
    D ∈ derivationLieAlgebra (ternaryMalcevMul K) ↔
      ∃ α : Fin 21 → K,
        LinearMap.toMatrix (octonionBasis K) (octonionBasis K) D = ternaryMalcevDerMatrix α := by
  constructor
  · intro hmem
    have hD : IsDerivation (ternaryMalcevMul K) D := mem_derivationLieAlgebra.mp hmem
    set M := LinearMap.toMatrix (octonionBasis K) (octonionBasis K) D
    have hrel := derivation_basis_triple_eq_zero hD
    have h4 (i j k r : Fin 8) (s₀ : ℤ) (u₀ : Fin 8)
        (p₁ : Fin 8) (s₁ : ℤ) (p₂ : Fin 8) (s₂ : ℤ) (p₃ : Fin 8) (s₃ : ℤ)
        (hc : (relCoeff i j k r).1 = (s₀, u₀) ∧
              (∀ p, (relCoeff i j k r).2.1 p = if p = p₁ then s₁ else 0) ∧
              (∀ p, (relCoeff i j k r).2.2.1 p = if p = p₂ then s₂ else 0) ∧
              (∀ p, (relCoeff i j k r).2.2.2 p = if p = p₃ then s₃ else 0)) :
        (s₀ : K) * M r u₀ - M p₁ i * (s₁ : K) - M p₂ j * (s₂ : K) - M p₃ k * (s₃ : K) = 0 := by
      have h := hrel i j k r
      dsimp only at h
      rcases hc with ⟨hc0, hc1, hc2, hc3⟩
      rw [hc0] at h
      simp only [hc1, hc2, hc3, Int.cast_ite, Int.cast_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
    have e012_3 := h4 0 1 2 3 (-1) 3 0 (-1) 1 (-1) 2 (-1) (by decide)
    have e013_2 := h4 0 1 3 2 1 2 0 1 1 1 3 1 (by decide)
    have e023_1 := h4 0 2 3 1 (-1) 1 0 (-1) 2 (-1) 3 (-1) (by decide)
    have e123_0 := h4 1 2 3 0 1 0 1 1 2 1 3 1 (by decide)
    have e014_5 := h4 0 1 4 5 (-1) 5 0 (-1) 1 (-1) 4 (-1) (by decide)
    have e024_6 := h4 0 2 4 6 (-1) 6 0 (-1) 2 (-1) 4 (-1) (by decide)
    have e034_7 := h4 0 3 4 7 (-1) 7 0 (-1) 3 (-1) 4 (-1) (by decide)
    have e145_0 := h4 1 4 5 0 1 0 1 1 4 1 5 1 (by decide)
    have e012_4 := h4 0 1 2 4 (-1) 3 7 1 6 (-1) 5 1 (by decide)
    have e012_5 := h4 0 1 2 5 (-1) 3 6 (-1) 7 (-1) 4 (-1) (by decide)
    have e012_6 := h4 0 1 2 6 (-1) 3 5 1 4 1 7 (-1) (by decide)
    have e012_7 := h4 0 1 2 7 (-1) 3 4 (-1) 5 1 6 1 (by decide)
    have e014_6 := h4 0 1 4 6 (-1) 5 3 (-1) 2 (-1) 7 (-1) (by decide)
    have e014_7 := h4 0 1 4 7 (-1) 5 2 1 3 (-1) 6 1 (by decide)
    have e024_7 := h4 0 2 4 7 (-1) 6 1 (-1) 3 (-1) 5 (-1) (by decide)
    have s01 := h4 0 2 3 0 (-1) 1 1 1 0 0 0 0 (by decide)
    have s02 := h4 0 1 3 0 1 2 2 (-1) 0 0 0 0 (by decide)
    have s03 := h4 0 1 2 0 (-1) 3 3 1 0 0 0 0 (by decide)
    have s04 := h4 0 1 5 0 1 4 4 (-1) 0 0 0 0 (by decide)
    have s05 := h4 0 1 4 0 (-1) 5 5 1 0 0 0 0 (by decide)
    have s06 := h4 0 1 7 0 (-1) 6 6 1 0 0 0 0 (by decide)
    have s07 := h4 0 1 6 0 1 7 7 (-1) 0 0 0 0 (by decide)
    have s12 := h4 0 1 3 1 1 2 0 0 2 (-1) 0 0 (by decide)
    have s13 := h4 0 1 2 1 (-1) 3 0 0 3 1 0 0 (by decide)
    have s14 := h4 0 1 5 1 1 4 0 0 4 (-1) 0 0 (by decide)
    have s15 := h4 0 1 4 1 (-1) 5 0 0 5 1 0 0 (by decide)
    have s16 := h4 0 1 7 1 (-1) 6 0 0 6 1 0 0 (by decide)
    have s17 := h4 0 1 6 1 1 7 0 0 7 (-1) 0 0 (by decide)
    have s23 := h4 0 1 2 2 (-1) 3 0 0 0 0 3 1 (by decide)
    have s24 := h4 0 2 6 2 1 4 0 0 4 (-1) 0 0 (by decide)
    have s25 := h4 3 4 5 5 1 2 0 0 0 0 2 (-1) (by decide)
    have s26 := h4 0 2 4 2 (-1) 6 0 0 6 1 0 0 (by decide)
    have s27 := h4 1 4 7 7 (-1) 2 0 0 0 0 2 1 (by decide)
    have s34 := h4 0 3 7 3 1 4 0 0 4 (-1) 0 0 (by decide)
    have s35 := h4 0 3 6 3 (-1) 5 0 0 5 1 0 0 (by decide)
    have s36 := h4 0 3 5 3 1 6 0 0 6 (-1) 0 0 (by decide)
    have s37 := h4 0 3 4 3 (-1) 7 0 0 7 1 0 0 (by decide)
    have s45 := h4 0 1 4 4 (-1) 5 0 0 0 0 5 1 (by decide)
    have s46 := h4 0 2 4 4 (-1) 6 0 0 0 0 6 1 (by decide)
    have s47 := h4 0 3 4 4 (-1) 7 0 0 0 0 7 1 (by decide)
    have s56 := h4 0 3 5 5 1 6 0 0 0 0 6 (-1) (by decide)
    have s57 := h4 0 2 5 5 (-1) 7 0 0 0 0 7 1 (by decide)
    have s67 := h4 0 1 6 6 1 7 0 0 0 0 7 (-1) (by decide)
    norm_num
      at e012_3 e013_2 e023_1 e123_0 e014_5 e024_6 e034_7 e145_0
        e012_4 e012_5 e012_6 e012_7 e014_6 e014_7 e024_7
        s01 s02 s03 s04 s05 s06 s07 s12 s13 s14 s15 s16 s17 s23
        s24 s25 s26 s27 s34 s35 s36 s37 s45 s46 s47 s56 s57 s67
    have hd0 : M 0 0 = 0 := by linear_combination (1 / 4 : K) * (e012_3 - e013_2 + e023_1 + e123_0)
    have hd1 : M 1 1 = 0 := by linear_combination (1 / 4 : K) * (e012_3 - e013_2 - e023_1 - e123_0)
    have hd2 : M 2 2 = 0 := by linear_combination (1 / 2 : K) * (e012_3 + e023_1 - 2 * hd0)
    have hd3 : M 3 3 = 0 := by linear_combination (1 / 2 : K) * (e023_1 - e123_0 - 2 * hd2)
    have hd4 : M 4 4 = 0 := by linear_combination (1 / 2 : K) * (e014_5 - e145_0 - 2 * hd1)
    have hd5 : M 5 5 = 0 := by linear_combination (1 / 2 : K) * (-e014_5 - e145_0 + 2 * hd0)
    have hd6 : M 6 6 = 0 := by linear_combination hd4 - e024_6 + hd0 + hd2
    have hd7 : M 7 7 = 0 := by linear_combination hd4 - e034_7 + hd0 + hd3
    obtain ⟨α, hα_eq⟩ : ∃ α : Fin 21 → K,
        α = ![M 2 1, M 3 1, M 4 1, M 5 1, M 6 1, M 7 1,
          M 3 2, M 4 2, M 5 2, M 6 2, M 7 2, M 4 3, M 5 3, M 6 3, M 7 3,
          M 5 4, M 6 4, M 7 4, M 6 5, M 7 5, M 7 6] := ⟨_, rfl⟩
    have ha0 : M 2 1 = α 0 := by rw [hα_eq]; rfl
    have ha1 : M 3 1 = α 1 := by rw [hα_eq]; rfl
    have ha2 : M 4 1 = α 2 := by rw [hα_eq]; rfl
    have ha3 : M 5 1 = α 3 := by rw [hα_eq]; rfl
    have ha4 : M 6 1 = α 4 := by rw [hα_eq]; rfl
    have ha5 : M 7 1 = α 5 := by rw [hα_eq]; rfl
    have ha6 : M 3 2 = α 6 := by rw [hα_eq]; rfl
    have ha7 : M 4 2 = α 7 := by rw [hα_eq]; rfl
    have ha8 : M 5 2 = α 8 := by rw [hα_eq]; rfl
    have ha9 : M 6 2 = α 9 := by rw [hα_eq]; rfl
    have ha10 : M 7 2 = α 10 := by rw [hα_eq]; rfl
    have ha11 : M 4 3 = α 11 := by rw [hα_eq]; rfl
    have ha12 : M 5 3 = α 12 := by rw [hα_eq]; rfl
    have ha13 : M 6 3 = α 13 := by rw [hα_eq]; rfl
    have ha14 : M 7 3 = α 14 := by rw [hα_eq]; rfl
    have ha15 : M 5 4 = α 15 := by rw [hα_eq]; rfl
    have ha16 : M 6 4 = α 16 := by rw [hα_eq]; rfl
    have ha17 : M 7 4 = α 17 := by rw [hα_eq]; rfl
    have ha18 : M 6 5 = α 18 := by rw [hα_eq]; rfl
    have ha19 : M 7 5 = α 19 := by rw [hα_eq]; rfl
    have ha20 : M 7 6 = α 20 := by rw [hα_eq]; rfl
    have hg0 : M 1 0 = ternaryMalcevDerGamma α 0 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha6, ← ha15, ← ha20]; linear_combination e024_7
    have hg1 : M 2 0 = ternaryMalcevDerGamma α 1 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha1, ← ha16, ← ha19]; linear_combination -e014_7
    have hg2 : M 3 0 = ternaryMalcevDerGamma α 2 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha0, ← ha17, ← ha18]; linear_combination e014_6
    have hg3 : M 4 0 = ternaryMalcevDerGamma α 3 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha3, ← ha9, ← ha14]; linear_combination e012_7
    have hg4 : M 5 0 = ternaryMalcevDerGamma α 4 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha2, ← ha10, ← ha13]; linear_combination -e012_6
    have hg5 : M 6 0 = ternaryMalcevDerGamma α 5 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha5, ← ha7, ← ha12]; linear_combination e012_5
    have hg6 : M 7 0 = ternaryMalcevDerGamma α 6 := by
      dsimp only [ternaryMalcevDerGamma]; rw [← ha4, ← ha8, ← ha11]; linear_combination -e012_4
    have u01 : M 0 1 = -ternaryMalcevDerGamma α 0 := by linear_combination -s01 - hg0
    have u02 : M 0 2 = -ternaryMalcevDerGamma α 1 := by linear_combination s02 - hg1
    have u03 : M 0 3 = -ternaryMalcevDerGamma α 2 := by linear_combination -s03 - hg2
    have u04 : M 0 4 = -ternaryMalcevDerGamma α 3 := by linear_combination s04 - hg3
    have u05 : M 0 5 = -ternaryMalcevDerGamma α 4 := by linear_combination -s05 - hg4
    have u06 : M 0 6 = -ternaryMalcevDerGamma α 5 := by linear_combination -s06 - hg5
    have u07 : M 0 7 = -ternaryMalcevDerGamma α 6 := by linear_combination s07 - hg6
    have u12 : M 1 2 = -α 0 := by linear_combination s12 - ha0
    have u13 : M 1 3 = -α 1 := by linear_combination -s13 - ha1
    have u14 : M 1 4 = -α 2 := by linear_combination s14 - ha2
    have u15 : M 1 5 = -α 3 := by linear_combination -s15 - ha3
    have u16 : M 1 6 = -α 4 := by linear_combination -s16 - ha4
    have u17 : M 1 7 = -α 5 := by linear_combination s17 - ha5
    have u23 : M 2 3 = -α 6 := by linear_combination -s23 - ha6
    have u24 : M 2 4 = -α 7 := by linear_combination s24 - ha7
    have u25 : M 2 5 = -α 8 := by linear_combination s25 - ha8
    have u26 : M 2 6 = -α 9 := by linear_combination -s26 - ha9
    have u27 : M 2 7 = -α 10 := by linear_combination -s27 - ha10
    have u34 : M 3 4 = -α 11 := by linear_combination s34 - ha11
    have u35 : M 3 5 = -α 12 := by linear_combination -s35 - ha12
    have u36 : M 3 6 = -α 13 := by linear_combination s36 - ha13
    have u37 : M 3 7 = -α 14 := by linear_combination -s37 - ha14
    have u45 : M 4 5 = -α 15 := by linear_combination -s45 - ha15
    have u46 : M 4 6 = -α 16 := by linear_combination -s46 - ha16
    have u47 : M 4 7 = -α 17 := by linear_combination -s47 - ha17
    have u56 : M 5 6 = -α 18 := by linear_combination s56 - ha18
    have u57 : M 5 7 = -α 19 := by linear_combination -s57 - ha19
    have u67 : M 6 7 = -α 20 := by linear_combination s67 - ha20
    exact ⟨α, matrix_eq_ternaryMalcevDerMatrix M α
      ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7⟩
      ⟨hg0, hg1, hg2, hg3, hg4, hg5, hg6⟩
      ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
       ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20⟩
      ⟨u01, u02, u03, u04, u05, u06, u07⟩
      ⟨u12, u13, u14, u15, u16, u17, u23, u24, u25, u26, u27,
       u34, u35, u36, u37, u45, u46, u47, u56, u57, u67⟩⟩
  · rintro ⟨α, hM⟩
    have hD_eq : D = ternaryMalcevDerEnd α := by
      apply (LinearMap.toMatrix (octonionBasis K) (octonionBasis K)).injective
      rw [hM]; simp [ternaryMalcevDerEnd]
    rw [mem_derivationLieAlgebra, hD_eq]
    exact isDerivation_ternaryMalcevDerEnd α

/-- Every derivation `D ∈ derivationLieAlgebra (ternaryMalcevMul K)` over a characteristic-zero
field `K` has zero-diagonal skew-symmetric matrix in `octonionBasis K`. -/
theorem isSkewSymmetric_toMatrix_of_mem_derivationLieAlgebra_ternaryMalcevMul
    {K : Type*} [Field K] [CharZero K]
    {D : Module.End K (TauCeti.CayleyDickson ℍ[K])}
    (hD : D ∈ derivationLieAlgebra (ternaryMalcevMul K)) :
    (∀ i : Fin 8,
      LinearMap.toMatrix (octonionBasis K) (octonionBasis K) D i i = 0) ∧
    (LinearMap.toMatrix (octonionBasis K) (octonionBasis K) D)ᵀ =
      -LinearMap.toMatrix (octonionBasis K) (octonionBasis K) D := by
  obtain ⟨α, hM⟩ := (mem_derivationLieAlgebra_ternaryMalcevMul_iff D).mp hD
  rw [hM]
  exact ⟨ternaryMalcevDerMatrix_diag α, ternaryMalcevDerMatrix_transpose α⟩

/-- Linear equivalence `derivationLieAlgebra (ternaryMalcevMul K) ≃ₗ[K] (Fin 21 → K)` over any
characteristic-zero field `K`. -/
noncomputable def derivationLieAlgebraTernaryMalcevEquiv (K : Type*) [Field K] [CharZero K] :
    derivationLieAlgebra (ternaryMalcevMul K) ≃ₗ[K] (Fin 21 → K) where
  toFun D :=
    let M := LinearMap.toMatrix (octonionBasis K) (octonionBasis K) (D : Module.End K _)
    ![M 2 1, M 3 1, M 4 1, M 5 1, M 6 1, M 7 1,
      M 3 2, M 4 2, M 5 2, M 6 2, M 7 2,
      M 4 3, M 5 3, M 6 3, M 7 3,
      M 5 4, M 6 4, M 7 4,
      M 6 5, M 7 5,
      M 7 6]
  invFun α :=
    ⟨ternaryMalcevDerEnd α, mem_derivationLieAlgebra.mpr (isDerivation_ternaryMalcevDerEnd α)⟩
  left_inv D := by
    obtain ⟨α, hM⟩ := (mem_derivationLieAlgebra_ternaryMalcevMul_iff (D : Module.End K _)).mp D.2
    apply Subtype.ext
    apply (LinearMap.toMatrix (octonionBasis K) (octonionBasis K)).injective
    set M := LinearMap.toMatrix (octonionBasis K) (octonionBasis K) (D : Module.End K _)
    have hα : ![M 2 1, M 3 1, M 4 1, M 5 1, M 6 1, M 7 1,
        M 3 2, M 4 2, M 5 2, M 6 2, M 7 2, M 4 3, M 5 3, M 6 3, M 7 3,
        M 5 4, M 6 4, M 7 4, M 6 5, M 7 5, M 7 6] = α := by
      rw [hM]; ext k; fin_cases k <;> rfl
    dsimp only
    rw [toMatrix_ternaryMalcevDerEnd, hα, ← hM]
  right_inv α := by
    dsimp only
    rw [toMatrix_ternaryMalcevDerEnd]
    ext k
    fin_cases k <;> rfl
  map_add' D₁ D₂ := by
    have hM : LinearMap.toMatrix (octonionBasis K) (octonionBasis K)
        ((D₁ + D₂ : derivationLieAlgebra (ternaryMalcevMul K)) : Module.End K _) =
        LinearMap.toMatrix (octonionBasis K) (octonionBasis K) (D₁ : Module.End K _) +
        LinearMap.toMatrix (octonionBasis K) (octonionBasis K) (D₂ : Module.End K _) := by
      rw [Submodule.coe_add, map_add]
    ext k
    simp only [Pi.add_apply]
    fin_cases k <;> exact congrFun (congrFun hM _) _
  map_smul' r D := by
    have hM : LinearMap.toMatrix (octonionBasis K) (octonionBasis K)
        ((r • D : derivationLieAlgebra (ternaryMalcevMul K)) : Module.End K _) =
        r • LinearMap.toMatrix (octonionBasis K) (octonionBasis K) (D : Module.End K _) := by
      rw [SetLike.val_smul, map_smul]
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    fin_cases k <;> exact congrFun (congrFun hM _) _

/-- Over any characteristic-zero field `K`, $\dim_K \mathrm{Der}(M_8(K)) = 21$. -/
theorem finrank_derivationLieAlgebra_ternaryMalcevMul (K : Type*) [Field K] [CharZero K] :
    Module.finrank K (derivationLieAlgebra (ternaryMalcevMul K)) = 21 := by
  rw [(derivationLieAlgebraTernaryMalcevEquiv K).finrank_eq]
  simp

end DerivationCharacterizationM8

end PaperLib.MultilinearMap
