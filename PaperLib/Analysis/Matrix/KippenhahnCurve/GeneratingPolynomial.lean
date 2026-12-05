module

public import PaperLib.Analysis.Matrix.KippenhahnCurve.SupportLine
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.MvPolynomial.Deriv
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Kippenhahn Generating Polynomial, Support Uniqueness, and Partial Derivatives

For a complex square matrix $A \in M_n(\mathbb{C})$, this module defines the homogeneous
Kippenhahn generating polynomial
$$F_A(u, v, w) = \det(u\,\Re(A) + v\,\Im(A) + w I_n) \in \mathbb{R}[u, v, w]$$
of degree $n$, proves real-valuedness on $\mathbb{R}^3$, unitary similarity invariance,
degree-$n$ homogeneity, polar and rotation invariance, support-function uniqueness and symmetry
criteria for $W(A)$, and first/second partial derivative calculus (Euler's identity, rotation
chain rules, and gradient vanishing at maximal-eigenvalue flat-portion witnesses).

## Main definitions

- `PaperLib.Matrix.kippenhahnPoly`: homogeneous Kippenhahn generating polynomial in `ℝ[u, v, w]`.
- `PaperLib.Matrix.kippenhahnPolyEval`: real-valued evaluation of `PaperLib.Matrix.kippenhahnPoly`.

## Main results

- **Polynomial and invariances**: `PaperLib.Matrix.isHomogeneous_kippenhahnPoly`,
  `PaperLib.Matrix.eval_kippenhahnPoly`,
  `PaperLib.Matrix.det_kippenhahnPencil_im_eq_zero`, `PaperLib.Matrix.ofReal_kippenhahnPolyEval`,
  `PaperLib.Matrix.kippenhahnPolyEval_smul`, unitary similarity invariance,
  `PaperLib.Matrix.kippenhahnPolyEval_conjTranspose`,
  `PaperLib.Matrix.kippenhahnPolyEval_exp_I_smul`,
  `PaperLib.Matrix.kippenhahnPolyEval_exp_neg_I_smul`, and the rotated eigenvalue product.
- **Support uniqueness and symmetry**:
  `PaperLib.Matrix.isGreatest_re_exp_neg_I_mul_numericalRange`,
  `PaperLib.Matrix.numericalRange_eq_of_kippenhahnPolyEval_eq`,
  `PaperLib.Matrix.numericalRange_star_image_eq_of_kippenhahnPolyEval_neg_v`,
  `PaperLib.Matrix.numericalRange_symm_line_of_rotated`.
- **Partial derivatives and gradient vanishing**:
  `PaperLib.Matrix.hasDerivAt_kippenhahnPolyEval_{u,v,w}`,
  `PaperLib.Matrix.deriv_kippenhahnPolyEval_{u,v,w}`,
  `PaperLib.Matrix.euler_kippenhahnPolyEval`, rotation chain rules, and
  `PaperLib.Matrix.gradient_kippenhahnPolyEval_eq_zero_of_hasMaxEigenFlatWitness`.

## References

- Rudolf Kippenhahn, *Über den Wertevorrat einer Matrix*, Mathematische Nachrichten 6 (1951),
  193--228. DOI `10.1002/mana.19510060306`.
- Dennis S. Keeler, Leiba Rodman, and Ilya M. Spitkovsky, *The numerical range of $3 \times 3$
  matrices*, Linear Algebra and its Applications 252 (1997), 115--139.
  DOI `10.1016/0024-3795(95)00674-5`.
- Ethan S. Brown and Ilya M. Spitkovsky, *On flat portions on the boundary of the numerical range*,
  Linear Algebra and its Applications 391 (2004), 31--51. DOI `10.1016/j.laa.2004.04.009`.
- Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991. DOI `10.1017/cbo9780511840371`.
-/

public section

noncomputable section

open _root_.Matrix
open PaperLib.Complex
open scoped InnerProductSpace ComplexStarModule

namespace PaperLib.Matrix

section GeneratingPolynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev kippenhahnComplexPencil (A : Matrix n n ℂ) :
    Matrix n n (MvPolynomial (Fin 3) ℂ) :=
  (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) • (ℜ A : Matrix n n ℂ).map MvPolynomial.C +
    (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (ℑ A : Matrix n n ℂ).map MvPolynomial.C +
    (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) • 1

omit [Fintype n] in
private lemma isHomogeneous_kippenhahnComplexPencil_entry (A : Matrix n n ℂ) (i j : n) :
    (kippenhahnComplexPencil A i j).IsHomogeneous 1 := by
  have hC (c : ℂ) := MvPolynomial.isHomogeneous_C (R := ℂ) (σ := Fin 3) c
  have hone : ((1 : Matrix n n (MvPolynomial (Fin 3) ℂ)) i j).IsHomogeneous 0 := by
    by_cases hij : i = j
    · subst hij; simpa using hC 1
    · simp [hij, MvPolynomial.isHomogeneous_zero]
  simp only [kippenhahnComplexPencil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul]
  exact (((MvPolynomial.isHomogeneous_X ℂ 0).mul (hC _)).add
    ((MvPolynomial.isHomogeneous_X ℂ 1).mul (hC _))).add
    ((MvPolynomial.isHomogeneous_X ℂ 2).mul hone)

private lemma isHomogeneous_kippenhahnComplexPencil_det (A : Matrix n n ℂ) :
    (kippenhahnComplexPencil A).det.IsHomogeneous (Fintype.card n) := by
  rw [Matrix.det_apply]; refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun σ _ ↦ ?_
  have hprod : (∏ i : n, kippenhahnComplexPencil A (σ i) i).IsHomogeneous (Fintype.card n) := by
    simpa [Finset.sum_const, Finset.card_univ] using MvPolynomial.IsHomogeneous.prod Finset.univ
      _ _ fun i _ ↦ isHomogeneous_kippenhahnComplexPencil_entry A (σ i) i
  rw [Units.smul_def, zsmul_eq_mul, show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) ℂ) =
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp]
  simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (R := ℂ) (σ := Fin 3) _).mul hprod

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_realPart_gp (A : Matrix n n ℂ) : (ℜ A : Matrix n n ℂ).IsHermitian := by
  simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℜ A).property.star_eq

omit [Fintype n] [DecidableEq n] in
private lemma isHermitian_imaginaryPart_gp (A : Matrix n n ℂ) :
    (ℑ A : Matrix n n ℂ).IsHermitian := by
  simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℑ A).property.star_eq

private lemma realPart_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (_hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (ℜ (Uᴴ * A * U) : Matrix n n ℂ) = Uᴴ * (ℜ A : Matrix n n ℂ) * U := by
  ext i j; simp [realPart_apply_coe, star_eq_conjTranspose, conjTranspose_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc]

private lemma imaginaryPart_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (_hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    (ℑ (Uᴴ * A * U) : Matrix n n ℂ) = Uᴴ * (ℑ A : Matrix n n ℂ) * U := by
  ext i j; simp [imaginaryPart_apply_coe, star_eq_conjTranspose, conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]

/-- The homogeneous Kippenhahn generating polynomial
`F_A(u, v, w) = det(u * ℜ A + v * ℑ A + w * 1) ∈ ℝ[u, v, w]` of a complex square matrix `A`. -/
def kippenhahnPoly (A : Matrix n n ℂ) : MvPolynomial (Fin 3) ℝ :=
  let Q := ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) • (ℜ A : Matrix n n ℂ).map
      MvPolynomial.C + (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
      (ℑ A : Matrix n n ℂ).map MvPolynomial.C + (MvPolynomial.X (2 : Fin 3) :
      MvPolynomial (Fin 3) ℂ) • (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))).det
  ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re

/-- Definitional expansion of `PaperLib.Matrix.kippenhahnPoly`. -/
theorem kippenhahnPoly_def (A : Matrix n n ℂ) :
    kippenhahnPoly A =
      let Q := ((MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) • (ℜ A : Matrix n n ℂ).map
          MvPolynomial.C + (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) •
          (ℑ A : Matrix n n ℂ).map MvPolynomial.C + (MvPolynomial.X (2 : Fin 3) :
          MvPolynomial (Fin 3) ℂ) • (1 : Matrix n n (MvPolynomial (Fin 3) ℂ))).det
      ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re := by rfl

private lemma coeff_kippenhahnPoly (A : Matrix n n ℂ) (m : Fin 3 →₀ ℕ) :
    (kippenhahnPoly A).coeff m = ((kippenhahnComplexPencil A).det.coeff m).re := by
  rw [kippenhahnPoly_def]; dsimp only
  rw [MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ (kippenhahnComplexPencil A).det.support
  · simp [hm]
  · rw [Finset.sum_eq_zero (fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd (by subst h; exact hb)
      hm), MvPolynomial.notMem_support_iff.mp hm, Complex.zero_re]

/-- The Kippenhahn generating polynomial `A.kippenhahnPoly` is homogeneous of degree
`Fintype.card n`. -/
theorem isHomogeneous_kippenhahnPoly (A : Matrix n n ℂ) :
    (kippenhahnPoly A).IsHomogeneous (Fintype.card n) := by
  intro m hm; refine isHomogeneous_kippenhahnComplexPencil_det A fun h0 ↦ ?_
  have hm' : (kippenhahnPoly A).coeff m ≠ 0 := hm
  rw [coeff_kippenhahnPoly, h0, Complex.zero_re] at hm'; exact hm' rfl

/-- Real-valued evaluation `det((u : ℂ) • ℜ A + (v : ℂ) • ℑ A + (w : ℂ) • 1).re` of the
Kippenhahn generating polynomial at `(u, v, w) ∈ ℝ³`. -/
def kippenhahnPolyEval (A : Matrix n n ℂ) (u v w : ℝ) : ℝ :=
  (((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
    (w : ℂ) • (1 : Matrix n n ℂ)).det).re

/-- Definitional expansion of `PaperLib.Matrix.kippenhahnPolyEval`. -/
theorem kippenhahnPolyEval_def (A : Matrix n n ℂ) (u v w : ℝ) :
    kippenhahnPolyEval A u v w =
      (((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
        (w : ℂ) • (1 : Matrix n n ℂ)).det).re := by rfl

/-- Evaluating `A.kippenhahnPoly` at `![u, v, w]` coincides with `A.kippenhahnPolyEval u v w`. -/
@[simp, grind =]
theorem eval_kippenhahnPoly (A : Matrix n n ℂ) (u v w : ℝ) :
    MvPolynomial.eval ![u, v, w] (kippenhahnPoly A) = kippenhahnPolyEval A u v w := by
  set Q := (kippenhahnComplexPencil A).det
  have hQ : MvPolynomial.eval (fun k : Fin 3 ↦ ((![u, v, w] k : ℝ) : ℂ)) Q =
      ((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
        (w : ℂ) • (1 : Matrix n n ℂ)).det := by
    let φ : MvPolynomial (Fin 3) ℂ →+* ℂ :=
      (MvPolynomial.aeval (fun k : Fin 3 ↦ ((![u, v, w] k : ℝ) : ℂ))).toRingHom
    change φ Q = _; dsimp only [Q]; rw [RingHom.map_det]; congr 1; ext i j
    by_cases hij : i = j <;> simp [φ, kippenhahnComplexPencil, hij]
  have hterm : ∀ m ∈ Q.support, MvPolynomial.eval ![u, v, w] (MvPolynomial.monomial m
      (Q.coeff m).re) = (Q.coeff m * ∏ k : Fin 3, ((![u, v, w] k : ℝ) : ℂ) ^ m k).re :=
    fun m _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        show (∏ k : Fin 3, ((![u, v, w] k : ℝ) : ℂ) ^ m k) = ((∏ k : Fin 3, ![u, v, w] k ^
          m k : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
  rw [kippenhahnPoly_def]; dsimp only; rw [map_sum, Finset.sum_congr rfl hterm, ← Complex.re_sum,
    ← MvPolynomial.eval_eq', hQ, kippenhahnPolyEval_def]

/-- For real `(u, v, w) ∈ ℝ³`, the matrix `(u : ℂ) • ℜ A + (v : ℂ) • ℑ A + (w : ℂ) • 1` is
Hermitian, so its determinant has zero imaginary part. -/
theorem det_kippenhahnPencil_im_eq_zero (A : Matrix n n ℂ) (u v w : ℝ) :
    (((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
      (w : ℂ) • (1 : Matrix n n ℂ)).det).im = 0 := by
  set P := (u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
    (w : ℂ) • (1 : Matrix n n ℂ)
  have hP : P.IsHermitian := by
    simp only [P, IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, (isHermitian_realPart_gp A).eq,
      (isHermitian_imaginaryPart_gp A).eq]
  have him := congrArg Complex.im (by rw [← Matrix.det_conjTranspose, hP.eq] : star P.det = P.det)
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- Embedding `A.kippenhahnPolyEval u v w` into `ℂ` recovers the full determinant
`((u : ℂ) • ℜ A + (v : ℂ) • ℑ A + (w : ℂ) • 1).det`. -/
theorem ofReal_kippenhahnPolyEval (A : Matrix n n ℂ) (u v w : ℝ) :
    ((kippenhahnPolyEval A u v w : ℝ) : ℂ) =
      ((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
        (w : ℂ) • (1 : Matrix n n ℂ)).det :=
  Complex.ext (by simp [kippenhahnPolyEval_def]) (det_kippenhahnPencil_im_eq_zero A u v w).symm

/-- Degree-`Fintype.card n` homogeneity of `A.kippenhahnPolyEval`. -/
theorem kippenhahnPolyEval_smul (A : Matrix n n ℂ) (t u v w : ℝ) :
    kippenhahnPolyEval A (t * u) (t * v) (t * w) =
      t ^ Fintype.card n * kippenhahnPolyEval A u v w := by
  rw [kippenhahnPolyEval_def, kippenhahnPolyEval_def,
    show ((t * u : ℝ) : ℂ) • (ℜ A : Matrix n n ℂ) + ((t * v : ℝ) : ℂ) • (ℑ A : Matrix n n ℂ) +
        ((t * w : ℝ) : ℂ) • (1 : Matrix n n ℂ) =
      (t : ℂ) • ((u : ℂ) • (ℜ A : Matrix n n ℂ) + (v : ℂ) • (ℑ A : Matrix n n ℂ) +
        (w : ℂ) • (1 : Matrix n n ℂ)) by push_cast; simp only [smul_add, mul_smul],
    Matrix.det_smul, ← ofReal_kippenhahnPolyEval]; norm_cast

/-- Unitary similarity `Uᴴ * A * U` preserves `PaperLib.Matrix.kippenhahnPoly`. -/
theorem kippenhahnPoly_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    kippenhahnPoly (Uᴴ * A * U) = kippenhahnPoly A := by
  have hdet : (kippenhahnComplexPencil (Uᴴ * A * U)).det = (kippenhahnComplexPencil A).det := by
    let U' : Matrix n n (MvPolynomial (Fin 3) ℂ) := U.map MvPolynomial.C
    let U'_adj : Matrix n n (MvPolynomial (Fin 3) ℂ) := Uᴴ.map MvPolynomial.C
    have hU'1 : U'_adj * U' = 1 := by
      rw [← Matrix.map_mul, show Uᴴ * U = 1 by
          simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self ⟨U, hU⟩,
        Matrix.map_one MvPolynomial.C (map_zero _) (map_one _)]
    have hpen : kippenhahnComplexPencil (Uᴴ * A * U) = U'_adj * kippenhahnComplexPencil A * U' := by
      dsimp only [kippenhahnComplexPencil]
      rw [realPart_conjTranspose_mul_mul_unitary hU, imaginaryPart_conjTranspose_mul_mul_unitary hU]
      simp only [U'_adj, U', ← Matrix.map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      congr 1; rw [Matrix.mul_one]; exact hU'1.symm.rec rfl
    rw [hpen, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU'1,
      Matrix.det_one, one_mul]
  rw [kippenhahnPoly_def, kippenhahnPoly_def]; dsimp only; rw [hdet]

/-- Unitary similarity `U * A * Uᴴ` preserves `PaperLib.Matrix.kippenhahnPoly`. -/
theorem kippenhahnPoly_mul_mul_conjTranspose_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    kippenhahnPoly (U * A * Uᴴ) = kippenhahnPoly A := by
  have hU' : Uᴴ ∈ unitaryGroup n ℂ := by simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  simpa [conjTranspose_conjTranspose] using kippenhahnPoly_conjTranspose_mul_mul_unitary hU' A

/-- Unitary similarity `Uᴴ * A * U` preserves `PaperLib.Matrix.kippenhahnPolyEval`. -/
theorem kippenhahnPolyEval_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) (u v w : ℝ) :
    kippenhahnPolyEval (Uᴴ * A * U) u v w = kippenhahnPolyEval A u v w := by
  rw [← eval_kippenhahnPoly, kippenhahnPoly_conjTranspose_mul_mul_unitary hU, eval_kippenhahnPoly]

/-- Unitary similarity `U * A * Uᴴ` preserves `PaperLib.Matrix.kippenhahnPolyEval`. -/
theorem kippenhahnPolyEval_mul_mul_conjTranspose_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) (u v w : ℝ) :
    kippenhahnPolyEval (U * A * Uᴴ) u v w = kippenhahnPolyEval A u v w := by
  rw [← eval_kippenhahnPoly, kippenhahnPoly_mul_mul_conjTranspose_unitary hU, eval_kippenhahnPoly]

/-- Conjugate transpose negates the `v`-coordinate of `PaperLib.Matrix.kippenhahnPolyEval`. -/
theorem kippenhahnPolyEval_conjTranspose (A : Matrix n n ℂ) (u v w : ℝ) :
    kippenhahnPolyEval Aᴴ u v w = kippenhahnPolyEval A u (-v) w := by
  have hre : (ℜ Aᴴ : Matrix n n ℂ) = (ℜ A : Matrix n n ℂ) := by
    ext i j; simp [realPart_apply_coe, star_eq_conjTranspose, add_comm]
  have him : (ℑ Aᴴ : Matrix n n ℂ) = -(ℑ A : Matrix n n ℂ) := by
    ext i j; simp [imaginaryPart_apply_coe, star_eq_conjTranspose]; ring
  simp [kippenhahnPolyEval_def, hre, him, neg_smul, smul_neg]

/-! ### 2. Polar Rotation and Rotated Hermitian Eigenvalue Factorization -/

private lemma exp_I_mul_ofReal_eq_and_star (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) ∧
      star (Complex.exp (Complex.I * (t : ℂ))) =
        (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
  refine ⟨by rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I]; ring, ?_⟩
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring

omit [Fintype n] [DecidableEq n] in
private lemma realPart_exp_neg_I_smul (A : Matrix n n ℂ) (φ : ℝ) :
    (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ) =
      (Real.cos φ : ℂ) • (ℜ A : Matrix n n ℂ) + (Real.sin φ : ℂ) • (ℑ A : Matrix n n ℂ) := by
  obtain ⟨h1, h2⟩ := exp_I_mul_ofReal_eq_and_star (-φ); ext i j
  simp only [realPart_apply_coe, imaginaryPart_apply_coe, star_eq_conjTranspose, conjTranspose_smul,
    show -Complex.I * (φ : ℂ) = Complex.I * ((-φ : ℝ) : ℂ) by push_cast; ring, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, conjTranspose_apply, Complex.real_smul, smul_eq_mul]
  rw [h2, h1, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- Polar rotation identity for `PaperLib.Matrix.kippenhahnPolyEval`: evaluating at
`(-r * cos φ, -r * sin φ, w)` equals the real determinant of the Hermitian pencil
`(w : ℂ) • 1 - (r : ℂ) • ℜ (exp (-I * φ) • A)`. -/
theorem kippenhahnPolyEval_neg_mul_cos_neg_mul_sin (A : Matrix n n ℂ) (r φ w : ℝ) :
    kippenhahnPolyEval A (-r * Real.cos φ) (-r * Real.sin φ) w =
      (((w : ℂ) • (1 : Matrix n n ℂ) -
        (r : ℂ) • (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ)).det).re := by
  rw [kippenhahnPolyEval_def]; congr 2; rw [realPart_exp_neg_I_smul, smul_add, smul_smul, smul_smul]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Rotated Hermitian eigenvalue product factorization: at `(u, v) = (-r * cos φ, -r * sin φ)`,
`A.kippenhahnPolyEval (-r * cos φ) (-r * sin φ) w` factors over the real eigenvalues of
`ℜ (exp (-I * φ) • A)` as `∏ i, (w - r * hH.eigenvalues i)`. -/
theorem kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues
    (A : Matrix n n ℂ) (r φ w : ℝ)
    (hH : (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ).IsHermitian := by
      simpa only [_root_.Matrix.IsHermitian, ← _root_.Matrix.star_eq_conjTranspose] using
        (_root_.realPart _).property.star_eq) :
    kippenhahnPolyEval A (-r * Real.cos φ) (-r * Real.sin φ) w =
      ∏ i : n, (w - r * hH.eigenvalues i) := by
  let H : Matrix n n ℂ := (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ)
  rw [kippenhahnPolyEval_neg_mul_cos_neg_mul_sin]
  change (((w : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • H).det).re = ∏ i : n, (w - r * hH.eigenvalues i)
  by_cases hr : r = 0
  · subst hr; simp only [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.det_smul,
      Matrix.det_one, mul_one, zero_mul, Finset.prod_const, Finset.card_univ]; norm_cast
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; let x : ℂ := ((w / r : ℝ) : ℂ)
    have heval : (x • (1 : Matrix n n ℂ) - H).det = Polynomial.eval x H.charpoly := by
      let ev := Polynomial.evalRingHom x; change _ = ev H.charpoly
      rw [Matrix.charpoly, RingHom.map_det]; congr 1; ext i j
      by_cases hij : i = j <;> simp [ev, Matrix.charmatrix, hij]
    rw [show (w : ℂ) • (1 : Matrix n n ℂ) - (r : ℂ) • H = (r : ℂ) • (x • 1 - H) by
        rw [smul_sub, smul_smul, show (r : ℂ) * x = w from by
          dsimp only [x]; push_cast; exact mul_div_cancel₀ (w : ℂ) hrC],
      Matrix.det_smul, heval, hH.charpoly_eq, Polynomial.eval_prod,
      show (r : ℂ) ^ Fintype.card n = ∏ _i : n, (r : ℂ) by rw [Finset.prod_const, Finset.card_univ],
      ← Finset.prod_mul_distrib, ← Complex.ofReal_re (∏ i : n, (w - r * hH.eigenvalues i))]
    refine congrArg Complex.re (by
      rw [Complex.ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, x]; push_cast
      field_simp [hr]; rfl)

/-! ### 3. Rotation Invariance of `PaperLib.Matrix.kippenhahnPolyEval` -/

/-- Rotation invariance of `PaperLib.Matrix.kippenhahnPolyEval` under `exp (I * t) • A`. -/
theorem kippenhahnPolyEval_exp_I_smul (A : Matrix n n ℂ) (t u v w : ℝ) :
    kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u v w =
      kippenhahnPolyEval A (u * Real.cos t + v * Real.sin t)
        (-u * Real.sin t + v * Real.cos t) w := by
  obtain ⟨h1, h2⟩ := exp_I_mul_ofReal_eq_and_star t
  rw [kippenhahnPolyEval_def, kippenhahnPolyEval_def]; congr 2; ext i j
  simp only [realPart_apply_coe, imaginaryPart_apply_coe, star_eq_conjTranspose,
    conjTranspose_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    conjTranspose_apply, Complex.real_smul, smul_eq_mul]
  rw [h2, h1]; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Rotation invariance of `PaperLib.Matrix.kippenhahnPolyEval` under `exp (-I * t) • A`. -/
theorem kippenhahnPolyEval_exp_neg_I_smul (A : Matrix n n ℂ) (t u v w : ℝ) :
    kippenhahnPolyEval (Complex.exp (-Complex.I * t) • A) u v w =
      kippenhahnPolyEval A (u * Real.cos t - v * Real.sin t)
        (u * Real.sin t + v * Real.cos t) w := by
  rw [show -Complex.I * (t : ℂ) = Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring,
    kippenhahnPolyEval_exp_I_smul, Real.cos_neg, Real.sin_neg]; ring_nf

/-! ### 4. Support-Function Uniqueness and Numerical Range Symmetry -/

private lemma re_inner_realPart_gp (B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (⟪x, (ℜ B : Matrix n n ℂ).toEuclideanLin x⟫_ℂ).re = (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
  have hlin : (ℜ B : Matrix n n ℂ) = (1 / 2 : ℂ) • (B + Bᴴ) := by
    ext i j; simp [realPart_apply_coe, star_eq_conjTranspose, one_div]; ring
  simpa only [hlin, RCLike.re_to_complex] using (B.re_inner_hermitianPart x).symm

private lemma repr_toEuclideanLin_gp {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) (i : n) :
    hH.eigenvectorBasis.repr (H.toEuclideanLin x) i =
      (hH.eigenvalues i : ℂ) * hH.eigenvectorBasis.repr x i := by
  set b := hH.eigenvectorBasis
  have hbi : H.toEuclideanLin (b i) = (hH.eigenvalues i : ℂ) • b i :=
    WithLp.ofLp_injective 2 (by simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis i)
  have hadj : ⟪b i, H.toEuclideanLin x⟫_ℂ = ⟪H.toEuclideanLin (b i), x⟫_ℂ := by
    conv_lhs => rw [← hH.eq, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, hadj, hbi,
    inner_smul_left, Complex.conj_ofReal]

private lemma re_inner_eq_sum_eigenvalues_gp {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    (⟪x, H.toEuclideanLin x⟫_ℂ).re =
      ∑ i : n, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr x i‖ ^ 2 := by
  rw [← hH.eigenvectorBasis.repr.inner_map_map x (H.toEuclideanLin x), PiLp.inner_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, repr_toEuclideanLin_gp hH x i]
  set c := hH.eigenvectorBasis.repr x i
  have hsq : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]; linear_combination hH.eigenvalues i * hsq

private lemma isGreatest_eigenvalues_gp [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    IsGreatest (Set.range hH.eigenvalues) (sSup (Set.range hH.eigenvalues)) :=
  (Set.finite_range hH.eigenvalues).isClosed.isGreatest_csSup
    (Set.range_nonempty _) (Set.finite_range hH.eigenvalues).bddAbove

/-- For a nonempty index type `n`, the maximum of `(exp (-I * φ) * z).re` over `z ∈ W(A)` equals
the largest eigenvalue `sSup (Set.range hH.eigenvalues)` of `ℜ (exp (-I * φ) • A)`. -/
theorem isGreatest_re_exp_neg_I_mul_numericalRange [Nonempty n] (A : Matrix n n ℂ) (φ : ℝ)
    (hH : (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ).IsHermitian := by
      simpa only [_root_.Matrix.IsHermitian, ← _root_.Matrix.star_eq_conjTranspose] using
        (_root_.realPart _).property.star_eq) :
    IsGreatest ((fun z : ℂ ↦ (Complex.exp (-Complex.I * φ) * z).re) '' A.numericalRange)
      (sSup (Set.range hH.eigenvalues)) := by
  let H : Matrix n n ℂ := (ℜ (Complex.exp (-Complex.I * φ) • A) : Matrix n n ℂ)
  have hB_eq (x : EuclideanSpace ℂ n) :
      (Complex.exp (-Complex.I * φ) * ⟪x, A.toEuclideanLin x⟫_ℂ).re =
        (⟪x, H.toEuclideanLin x⟫_ℂ).re := by
    rw [re_inner_realPart_gp]; simp [map_smul, inner_smul_right]
  have hmax := isGreatest_eigenvalues_gp hH; obtain ⟨i₀, hi₀⟩ := hmax.1
  constructor
  · let v₀ := hH.eigenvectorBasis i₀; have hv₀ : ‖v₀‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
    refine ⟨⟪v₀, A.toEuclideanLin v₀⟫_ℂ, mem_numericalRange_iff.mpr ⟨v₀, hv₀, rfl⟩, ?_⟩
    have hv₀_eig : H.toEuclideanLin v₀ = (hH.eigenvalues i₀ : ℂ) • v₀ :=
      WithLp.ofLp_injective 2 (by simpa only [H, v₀, toEuclideanLin, toLpLin_apply,
        Complex.coe_smul, WithLp.ofLp_smul] using hH.mulVec_eigenvectorBasis i₀)
    dsimp only; rw [hB_eq v₀, hv₀_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀,
      RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re, hi₀]
  · rintro _ ⟨z, hz, rfl⟩; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    dsimp only; rw [hB_eq x, re_inner_eq_sum_eigenvalues_gp hH x]
    have hsum_sq : ∑ i : n, ‖hH.eigenvectorBasis.repr x i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hH.eigenvectorBasis.repr.norm_map, hx, one_pow]
    refine le_trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hmax.2 ⟨i, rfl⟩) (sq_nonneg _)) ?_
    rw [← Finset.mul_sum, hsum_sq, mul_one]

omit [DecidableEq n] in
private lemma sSup_eigenvalues_le_of_prod_eq [Nonempty n] {α β : n → ℝ}
    (hprod : ∀ w : ℝ, ∏ i : n, (w - α i) = ∏ i : n, (w - β i)) :
    sSup (Set.range α) ≤ sSup (Set.range β) := by
  obtain ⟨i₀, hi₀⟩ := ((Set.finite_range α).isClosed.isGreatest_csSup (Set.range_nonempty _)
    (Set.finite_range α).bddAbove).1
  obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp (show ∏ i : n, (sSup (Set.range α) - β i) = 0
    by rw [← hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, sub_self]))
  rw [sub_eq_zero.mp hj₀]; exact ((Set.finite_range β).isClosed.isGreatest_csSup
    (Set.range_nonempty _) (Set.finite_range β).bddAbove).2 ⟨j₀, rfl⟩

private lemma numericalRange_subset_of_kippenhahnPolyEval_eq [Nonempty n] (A B : Matrix n n ℂ)
    (h : ∀ u v w : ℝ, kippenhahnPolyEval A u v w = kippenhahnPolyEval B u v w) :
    A.numericalRange ⊆ B.numericalRange := by
  intro z₀ hz₀; by_contra hz₀_notMem
  obtain ⟨f, u, hfB, hfz₀⟩ := geometric_hahn_banach_closed_point B.convex_numericalRange
    B.isCompact_numericalRange.isClosed hz₀_notMem
  have hf_apply (z : ℂ) : f z = z.re * f 1 + z.im * f Complex.I := by
    conv_lhs =>
      rw [show z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I by apply Complex.ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
  let ζ : ℂ := ⟨f 1, f Complex.I⟩
  have hζ : ζ ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw⟩ := B.numericalRange_nonempty_iff.mpr inferInstance
    have hf0 (z : ℂ) : f z = 0 := by
      rw [hf_apply, show f 1 = 0 from congrArg Complex.re h0,
        show f Complex.I = 0 from congrArg Complex.im h0]; ring
    linarith [hfB w hw, hf0 w, hf0 z₀]
  let r : ℝ := ‖ζ‖; have hr : 0 < r := norm_pos_iff.mpr hζ; let φ : ℝ := Complex.arg ζ
  have hf_rot (z : ℂ) : f z = r * (Complex.exp (-Complex.I * φ) * z).re := by
    rw [hf_apply, show f 1 = r * Real.cos φ from by
        rw [Complex.cos_arg hζ, mul_div_cancel₀ _ hr.ne'],
      show f Complex.I = r * Real.sin φ from by rw [Complex.sin_arg, mul_div_cancel₀ _ hr.ne'],
      Complex.re_exp_neg_I_mul]; ring
  let hHA := isHermitian_realPart_gp (Complex.exp (-Complex.I * φ) • A)
  let hHB := isHermitian_realPart_gp (Complex.exp (-Complex.I * φ) • B)
  have hprod_eq (w : ℝ) : ∏ i : n, (w - hHA.eigenvalues i) = ∏ i : n, (w - hHB.eigenvalues i) := by
    have h1 := kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues A 1 φ w hHA
    have h2 := kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues B 1 φ w hHB
    rw [show -(1 : ℝ) * Real.cos φ = -Real.cos φ by ring,
      show -(1 : ℝ) * Real.sin φ = -Real.sin φ by ring] at h1 h2
    simp_rw [one_mul] at h1 h2; rw [← h1, ← h2, h (-Real.cos φ) (-Real.sin φ) w]
  obtain ⟨w₀, hw₀B, hw₀_eq⟩ := (isGreatest_re_exp_neg_I_mul_numericalRange B φ hHB).1
  have hz₀_le : (Complex.exp (-Complex.I * φ) * z₀).re ≤
      (Complex.exp (-Complex.I * φ) * w₀).re := by
    rw [show (Complex.exp (-Complex.I * φ) * w₀).re = sSup (Set.range hHB.eigenvalues) from hw₀_eq,
      ← le_antisymm (sSup_eigenvalues_le_of_prod_eq hprod_eq)
        (sSup_eigenvalues_le_of_prod_eq fun w ↦ (hprod_eq w).symm)]
    exact (isGreatest_re_exp_neg_I_mul_numericalRange A φ hHA).2 ⟨z₀, hz₀, rfl⟩
  linarith [hfB w₀ hw₀B, show f z₀ ≤ f w₀ by
    rw [hf_rot z₀, hf_rot w₀]; exact mul_le_mul_of_nonneg_left hz₀_le hr.le]

/-- **Support-function uniqueness of the numerical range**: two matrices with identical
Kippenhahn generating polynomials `kippenhahnPolyEval` have the same numerical range. -/
theorem numericalRange_eq_of_kippenhahnPolyEval_eq (A B : Matrix n n ℂ)
    (h : ∀ u v w : ℝ, kippenhahnPolyEval A u v w = kippenhahnPolyEval B u v w) :
    A.numericalRange = B.numericalRange := by
  by_cases hn : Nonempty n
  · exact Set.Subset.antisymm (numericalRange_subset_of_kippenhahnPolyEval_eq A B h)
      (numericalRange_subset_of_kippenhahnPolyEval_eq B A fun u v w ↦ (h u v w).symm)
  · have : IsEmpty n := not_nonempty_iff.mp hn
    rw [numericalRange_eq_empty_of_isEmpty, numericalRange_eq_empty_of_isEmpty]

/-- If `A.kippenhahnPolyEval u (-v) w = A.kippenhahnPolyEval u v w` for all `u, v, w : ℝ`,
then `A.numericalRange` is symmetric under complex conjugation. -/
theorem numericalRange_star_image_eq_of_kippenhahnPolyEval_neg_v (A : Matrix n n ℂ)
    (h : ∀ u v w : ℝ, kippenhahnPolyEval A u (-v) w = kippenhahnPolyEval A u v w) :
    star '' A.numericalRange = A.numericalRange := by
  rw [← numericalRange_conjTranspose]; exact numericalRange_eq_of_kippenhahnPolyEval_eq Aᴴ A
    fun u v w ↦ by rw [kippenhahnPolyEval_conjTranspose, h]

/-- If `(exp (I * (π - τ)) • A).kippenhahnPolyEval` is even in `v`, then `A.numericalRange`
is symmetric under reflection `z ↦ exp (2 * I * τ) * star z` across angle `τ`. -/
theorem numericalRange_symm_line_of_rotated (A : Matrix n n ℂ) (τ : ℝ)
    (h : ∀ u v w : ℝ,
      kippenhahnPolyEval (Complex.exp (Complex.I * (Real.pi - τ)) • A) u (-v) w =
        kippenhahnPolyEval (Complex.exp (Complex.I * (Real.pi - τ)) • A) u v w) :
    ∀ z ∈ A.numericalRange, Complex.exp (2 * Complex.I * τ) * star z ∈ A.numericalRange := by
  let α : ℂ := Complex.exp (Complex.I * (Real.pi - τ))
  have hsym := numericalRange_star_image_eq_of_kippenhahnPolyEval_neg_v (α • A) h
  intro z hz
  have hstar_in : star (α * z) ∈ (α • A).numericalRange := by
    rw [← hsym]; exact ⟨α * z, by rw [numericalRange_smul]; exact ⟨z, hz, rfl⟩, rfl⟩
  rw [numericalRange_smul] at hstar_in; obtain ⟨w, hw, hw_eq⟩ := hstar_in
  rwa [← show w = Complex.exp (2 * Complex.I * τ) * star z by
    rw [← inv_mul_cancel_left₀ (Complex.exp_ne_zero _) w, show α * w = star (α * z) from hw_eq,
      star_mul', ← mul_assoc, show α⁻¹ * star α = Complex.exp (2 * Complex.I * τ) by
        rw [show α⁻¹ = Complex.exp (-Complex.I * (Real.pi - τ)) by rw [← Complex.exp_neg]; ring_nf,
          show star α = Complex.exp (-Complex.I * (Real.pi - τ)) by simp [α, ← Complex.exp_conj],
          ← Complex.exp_add, show -Complex.I * ((Real.pi : ℂ) - τ) +
            -Complex.I * ((Real.pi : ℂ) - τ) =
            2 * Complex.I * τ + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]]]

/-! ### 5. Partial Derivatives, Rotation Chain Rule, and Gradient Vanishing -/

private lemma hasDerivAt_eval_line (P : MvPolynomial (Fin 3) ℝ) (a b c d w r : ℝ) :
    HasDerivAt (fun s ↦ MvPolynomial.eval ![a * s + b, c * s + d, w] P)
      (a * MvPolynomial.eval ![a * r + b, c * r + d, w] (MvPolynomial.pderiv 0 P) +
       c * MvPolynomial.eval ![a * r + b, c * r + d, w] (MvPolynomial.pderiv 1 P)) r := by
  have hg : HasDerivAt (fun s ↦ ![a * s + b, c * s + d, w]) ![a, c, 0] r :=
    hasDerivAt_pi.mpr fun k ↦ by
      fin_cases k <;> [exact (((hasDerivAt_id' r).const_mul a).add_const b).congr_deriv (mul_one a);
        exact (((hasDerivAt_id' r).const_mul c).add_const d).congr_deriv (mul_one c);
        exact hasDerivAt_const r w]
  refine ((P.hasFDerivAt_eval _).comp_hasDerivAt r hg).congr_deriv ?_
  simp [smul_apply, Fin.sum_univ_three]; ring

private lemma deriv_eval_line_eq (P : MvPolynomial (Fin 3) ℝ) (a b c d w r : ℝ) {f : ℝ → ℝ}
    (hf : ∀ s, f s = MvPolynomial.eval ![a * s + b, c * s + d, w] P) :
    deriv f r = a * MvPolynomial.eval ![a * r + b, c * r + d, w] (MvPolynomial.pderiv 0 P) +
      c * MvPolynomial.eval ![a * r + b, c * r + d, w] (MvPolynomial.pderiv 1 P) :=
  (show f = _ from funext hf) ▸ (hasDerivAt_eval_line P a b c d w r).deriv

private lemma deriv_rot_lincomb (A : Matrix n n ℂ) (α β a b c d w r : ℝ) {f : ℝ → ℝ}
    (hf : ∀ s, f s = α * MvPolynomial.eval ![a * s + b, c * s + d, w]
        (MvPolynomial.pderiv 0 (kippenhahnPoly A)) +
      β * MvPolynomial.eval ![a * s + b, c * s + d, w]
        (MvPolynomial.pderiv 1 (kippenhahnPoly A))) :
    deriv f r = α * (a * MvPolynomial.eval ![a * r + b, c * r + d, w]
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (kippenhahnPoly A))) +
      c * MvPolynomial.eval ![a * r + b, c * r + d, w]
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (kippenhahnPoly A)))) +
      β * (a * MvPolynomial.eval ![a * r + b, c * r + d, w]
        (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (kippenhahnPoly A))) +
      c * MvPolynomial.eval ![a * r + b, c * r + d, w]
        (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (kippenhahnPoly A)))) := by
  have hd :=
    (((hasDerivAt_eval_line (MvPolynomial.pderiv 0 (kippenhahnPoly A)) a b c d w r).const_mul α).add
      ((hasDerivAt_eval_line (MvPolynomial.pderiv 1 (kippenhahnPoly A)) a b c d w r).const_mul
        β)).deriv
  change deriv (fun y ↦ α * _ + β * _) r = _ at hd
  rw [show f = _ from funext hf, hd, MvPolynomial.pderiv_comm 1 0]

private lemma hasDerivAt_eval_w (P : MvPolynomial (Fin 3) ℝ) (u v w : ℝ) :
    HasDerivAt (fun w' ↦ MvPolynomial.eval ![u, v, w'] P)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 P)) w := by
  simpa only [show ∀ w' : ℝ, Function.update ![u, v, w] 2 w' = ![u, v, w'] from fun w' ↦ by
    ext k; fin_cases k <;> rfl] using MvPolynomial.hasDerivAt_eval_update P ![u, v, w] 2 w

private lemma hasDerivAt_eval_u (P : MvPolynomial (Fin 3) ℝ) (u v w : ℝ) :
    HasDerivAt (fun u' ↦ MvPolynomial.eval ![u', v, w] P)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 P)) u := by
  simpa using hasDerivAt_eval_line P 1 0 0 v w u

private lemma hasDerivAt_eval_v (P : MvPolynomial (Fin 3) ℝ) (u v w : ℝ) :
    HasDerivAt (fun v' ↦ MvPolynomial.eval ![u, v', w] P)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 P)) v := by
  simpa using hasDerivAt_eval_line P 0 u 1 0 w v

/-- `HasDerivAt` for `A.kippenhahnPolyEval` in the `u`-coordinate. -/
theorem hasDerivAt_kippenhahnPolyEval_u (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun u' ↦ kippenhahnPolyEval A u' v w)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (kippenhahnPoly A))) u := by
  simpa only [eval_kippenhahnPoly] using hasDerivAt_eval_u (kippenhahnPoly A) u v w

/-- `HasDerivAt` for `A.kippenhahnPolyEval` in the `v`-coordinate. -/
theorem hasDerivAt_kippenhahnPolyEval_v (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun v' ↦ kippenhahnPolyEval A u v' w)
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (kippenhahnPoly A))) v := by
  simpa only [eval_kippenhahnPoly] using hasDerivAt_eval_v (kippenhahnPoly A) u v w

/-- `HasDerivAt` for `A.kippenhahnPolyEval` in the `w`-coordinate. -/
theorem hasDerivAt_kippenhahnPolyEval_w (A : Matrix n n ℂ) (u v w : ℝ) :
    HasDerivAt (fun w' ↦ kippenhahnPolyEval A u v w')
      (MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (kippenhahnPoly A))) w := by
  simpa only [eval_kippenhahnPoly] using hasDerivAt_eval_w (kippenhahnPoly A) u v w

/-- Formula for the `u`-partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_kippenhahnPolyEval_u (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun u' ↦ kippenhahnPolyEval A u' v w) u =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 0 (kippenhahnPoly A)) :=
  (hasDerivAt_kippenhahnPolyEval_u A u v w).deriv

/-- Formula for the `v`-partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_kippenhahnPolyEval_v (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun v' ↦ kippenhahnPolyEval A u v' w) v =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 1 (kippenhahnPoly A)) :=
  (hasDerivAt_kippenhahnPolyEval_v A u v w).deriv

/-- Formula for the `w`-partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_kippenhahnPolyEval_w (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun w' ↦ kippenhahnPolyEval A u v w') w =
      MvPolynomial.eval ![u, v, w] (MvPolynomial.pderiv 2 (kippenhahnPoly A)) :=
  (hasDerivAt_kippenhahnPolyEval_w A u v w).deriv

/-- **Euler's homogeneous identity** for `PaperLib.Matrix.kippenhahnPolyEval`. -/
theorem euler_kippenhahnPolyEval (A : Matrix n n ℂ) (u v w : ℝ) :
    u * deriv (fun u' ↦ kippenhahnPolyEval A u' v w) u +
      v * deriv (fun v' ↦ kippenhahnPolyEval A u v' w) v +
      w * deriv (fun w' ↦ kippenhahnPolyEval A u v w') w =
      (Fintype.card n : ℝ) * kippenhahnPolyEval A u v w := by
  have hev := congrArg (MvPolynomial.eval ![u, v, w])
    (isHomogeneous_kippenhahnPoly A).sum_X_mul_pderiv
  simp only [map_mul, Fin.sum_univ_three, nsmul_eq_mul, eval_kippenhahnPoly] at hev
  rw [deriv_kippenhahnPolyEval_u, deriv_kippenhahnPolyEval_v, deriv_kippenhahnPolyEval_w]
  simpa using hev

/-- Chain-rule transformation of the `u`-partial derivative under rotation by `exp (I * t)`. -/
theorem deriv_kippenhahnPolyEval_exp_I_smul_u (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) s v w) u =
      Real.cos t * deriv (fun s ↦ kippenhahnPolyEval A s (-u * Real.sin t + v * Real.cos t) w)
          (u * Real.cos t + v * Real.sin t) -
        Real.sin t * deriv (fun s ↦ kippenhahnPolyEval A (u * Real.cos t + v * Real.sin t) s w)
          (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_eval_line_eq (kippenhahnPoly A) (Real.cos t) (v * Real.sin t) (-Real.sin t)
      (v * Real.cos t) w u fun s ↦ by
    rw [kippenhahnPolyEval_exp_I_smul, eval_kippenhahnPoly]; ring_nf,
    deriv_kippenhahnPolyEval_u, deriv_kippenhahnPolyEval_v]; ring_nf

/-- Chain-rule transformation of the `v`-partial derivative under rotation by `exp (I * t)`. -/
theorem deriv_kippenhahnPolyEval_exp_I_smul_v (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u s w) v =
      Real.sin t * deriv (fun s ↦ kippenhahnPolyEval A s (-u * Real.sin t + v * Real.cos t) w)
          (u * Real.cos t + v * Real.sin t) +
        Real.cos t * deriv (fun s ↦ kippenhahnPolyEval A (u * Real.cos t + v * Real.sin t) s w)
          (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_eval_line_eq (kippenhahnPoly A) (Real.sin t) (u * Real.cos t) (Real.cos t)
      (-u * Real.sin t) w v fun s ↦ by
    rw [kippenhahnPolyEval_exp_I_smul, eval_kippenhahnPoly]; ring_nf,
    deriv_kippenhahnPolyEval_u, deriv_kippenhahnPolyEval_v]; ring_nf

/-- Chain-rule transformation of the `w`-partial derivative under rotation by `exp (I * t)`. -/
theorem deriv_kippenhahnPolyEval_exp_I_smul_w (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u v s) w =
      deriv (fun s ↦ kippenhahnPolyEval A
        (u * Real.cos t + v * Real.sin t) (-u * Real.sin t + v * Real.cos t) s) w := by
  congr 1; ext s; exact kippenhahnPolyEval_exp_I_smul A t u v s

private lemma dd_uu (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s v w) r) u = MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (kippenhahnPoly A))) := by
  simp_rw [deriv_kippenhahnPolyEval_u]; exact (hasDerivAt_eval_u _ u v w).deriv

private lemma dd_uv (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r s w) v) u = MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 (kippenhahnPoly A))) := by
  simp_rw [deriv_kippenhahnPolyEval_v]; exact (hasDerivAt_eval_u _ u v w).deriv

private lemma dd_vv (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A u s w) r) v = MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (kippenhahnPoly A))) := by
  simp_rw [deriv_kippenhahnPolyEval_v]; exact (hasDerivAt_eval_v _ u v w).deriv

private lemma dd_uw (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r v s) w) u = MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 2 (kippenhahnPoly A))) := by
  simp_rw [deriv_kippenhahnPolyEval_w]; exact (hasDerivAt_eval_u _ u v w).deriv

private lemma dd_vw (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A u r s) w) v = MvPolynomial.eval ![u, v, w]
      (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 2 (kippenhahnPoly A))) := by
  simp_rw [deriv_kippenhahnPolyEval_w]; exact (hasDerivAt_eval_v _ u v w).deriv

/-- Symmetry of the mixed `(u, v)` second partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_vu_eq_uv (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s r w) u) v =
      deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r s w) v) u := by
  simp_rw [deriv_kippenhahnPolyEval_u]
  rw [(hasDerivAt_eval_v _ u v w).deriv, dd_uv, MvPolynomial.pderiv_comm]

/-- Symmetry of the mixed `(u, w)` second partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_wu_eq_uw (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s v r) u) w =
      deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r v s) w) u := by
  simp_rw [deriv_kippenhahnPolyEval_u]
  rw [(hasDerivAt_eval_w _ u v w).deriv, dd_uw, MvPolynomial.pderiv_comm]

/-- Symmetry of the mixed `(v, w)` second partial derivative of `A.kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_wv_eq_vw (A : Matrix n n ℂ) (u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A u s r) v) w =
      deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A u r s) w) v := by
  simp_rw [deriv_kippenhahnPolyEval_v]
  rw [(hasDerivAt_eval_w _ u v w).deriv, dd_vw, MvPolynomial.pderiv_comm]

/-- Second partial derivative `∂²_{uu}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_uu (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) s v w)
        r) u =
      Real.cos t ^ 2 * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s
            (-u * Real.sin t + v * Real.cos t) w) r) (u * Real.cos t + v * Real.sin t) -
        2 * Real.cos t * Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r s w)
            (-u * Real.sin t + v * Real.cos t)) (u * Real.cos t + v * Real.sin t) +
        Real.sin t ^ 2 * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
            (u * Real.cos t + v * Real.sin t) s w) r) (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_rot_lincomb A (Real.cos t) (-Real.sin t) (Real.cos t) (v * Real.sin t)
      (-Real.sin t) (v * Real.cos t) w u fun s ↦ by
    rw [deriv_kippenhahnPolyEval_exp_I_smul_u, deriv_kippenhahnPolyEval_u,
      deriv_kippenhahnPolyEval_v]; ring_nf, dd_uu, dd_uv, dd_vv]; ring_nf

/-- Mixed second partial derivative `∂²_{uv}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_uv (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) r s w)
        v) u =
      Real.cos t * Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s
            (-u * Real.sin t + v * Real.cos t) w) r) (u * Real.cos t + v * Real.sin t) +
        (Real.cos t ^ 2 - Real.sin t ^ 2) * deriv (fun r ↦ deriv (fun s ↦
            kippenhahnPolyEval A r s w) (-u * Real.sin t + v * Real.cos t))
            (u * Real.cos t + v * Real.sin t) -
        Real.cos t * Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
            (u * Real.cos t + v * Real.sin t) s w) r) (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_rot_lincomb A (Real.sin t) (Real.cos t) (Real.cos t) (v * Real.sin t)
      (-Real.sin t) (v * Real.cos t) w u fun s ↦ by
    rw [deriv_kippenhahnPolyEval_exp_I_smul_v, deriv_kippenhahnPolyEval_u,
      deriv_kippenhahnPolyEval_v]; ring_nf, dd_uu, dd_uv, dd_vv]; ring_nf

/-- Second partial derivative `∂²_{vv}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_vv (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u s w)
        r) v =
      Real.sin t ^ 2 * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A s
            (-u * Real.sin t + v * Real.cos t) w) r) (u * Real.cos t + v * Real.sin t) +
        2 * Real.cos t * Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r s w)
            (-u * Real.sin t + v * Real.cos t)) (u * Real.cos t + v * Real.sin t) +
        Real.cos t ^ 2 * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
            (u * Real.cos t + v * Real.sin t) s w) r) (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_rot_lincomb A (Real.sin t) (Real.cos t) (Real.sin t) (u * Real.cos t)
      (Real.cos t) (-u * Real.sin t) w v fun s ↦ by
    rw [deriv_kippenhahnPolyEval_exp_I_smul_v, deriv_kippenhahnPolyEval_u,
      deriv_kippenhahnPolyEval_v]; ring_nf, dd_uu, dd_uv, dd_vv]; ring_nf

/-- Mixed second partial derivative `∂²_{uw}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_uw (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) r v s)
        w) u =
      Real.cos t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r
            (-u * Real.sin t + v * Real.cos t) s) w) (u * Real.cos t + v * Real.sin t) -
        Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
            (u * Real.cos t + v * Real.sin t) r s) w) (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_eval_line_eq (MvPolynomial.pderiv 2 (kippenhahnPoly A)) (Real.cos t) (v * Real.sin t)
      (-Real.sin t) (v * Real.cos t) w u fun s ↦ by
    rw [deriv_kippenhahnPolyEval_exp_I_smul_w, deriv_kippenhahnPolyEval_w]; ring_nf,
    dd_uw, dd_vw]; ring_nf

/-- Mixed second partial derivative `∂²_{vw}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_vw (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u r s)
        w) v =
      Real.sin t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A r
            (-u * Real.sin t + v * Real.cos t) s) w) (u * Real.cos t + v * Real.sin t) +
        Real.cos t * deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
            (u * Real.cos t + v * Real.sin t) r s) w) (-u * Real.sin t + v * Real.cos t) := by
  rw [deriv_eval_line_eq (MvPolynomial.pderiv 2 (kippenhahnPoly A)) (Real.sin t) (u * Real.cos t)
      (Real.cos t) (-u * Real.sin t) w v fun s ↦ by
    rw [deriv_kippenhahnPolyEval_exp_I_smul_w, deriv_kippenhahnPolyEval_w]; ring_nf,
    dd_uw, dd_vw]; ring_nf

/-- Second partial derivative `∂²_{ww}` of `(exp (I * t) • A).kippenhahnPolyEval`. -/
theorem deriv_deriv_kippenhahnPolyEval_exp_I_smul_ww (A : Matrix n n ℂ) (t u v w : ℝ) :
    deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval (Complex.exp (Complex.I * t) • A) u v s)
        r) w =
      deriv (fun r ↦ deriv (fun s ↦ kippenhahnPolyEval A
        (u * Real.cos t + v * Real.sin t) (-u * Real.sin t + v * Real.cos t) s) r) w := by
  simp_rw [deriv_kippenhahnPolyEval_exp_I_smul_w]

/-- At a `HasMaxEigenFlatWitness φ d` with `d ≠ 0`, `M.kippenhahnPolyEval` vanishes at
`(-(1 / d) * cos φ, -(1 / d) * sin φ, 1)`. -/
theorem kippenhahnPolyEval_eq_zero_of_hasMaxEigenFlatWitness {M : Matrix n n ℂ} {φ d : ℝ}
    (h : HasMaxEigenFlatWitness M φ d) (hd : d ≠ 0) :
    kippenhahnPolyEval M (-(1 / d) * Real.cos φ) (-(1 / d) * Real.sin φ) 1 = 0 := by
  let hH : (ℜ (Complex.exp (-Complex.I * φ) • M) : Matrix n n ℂ).IsHermitian := by
    simpa only [IsHermitian, ← star_eq_conjTranspose] using (ℜ _).property.star_eq
  obtain ⟨_, ⟨⟨i₀, hi₀⟩, _⟩, _⟩ := (hasMaxEigenFlatWitness_iff_isGreatest_eigenvalues hH).mp h
  rw [kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues M (1 / d) φ 1 hH]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀]; field_simp [hd]; ring)

private lemma exists_ne_eigenvalues_eq_of_witness_zero {B : Matrix n n ℂ} {d : ℝ}
    (hB : HasMaxEigenFlatWitness B 0 d) (hH : (ℜ B : Matrix n n ℂ).IsHermitian) :
    ∃ i₁ i₂ : n, i₁ ≠ i₂ ∧ hH.eigenvalues i₁ = d ∧ hH.eigenvalues i₂ = d := by
  obtain ⟨_, ⟨⟨i₁, hi₁⟩, _⟩, _⟩ := (hasMaxEigenFlatWitness_iff_isGreatest_eigenvalues
    (by simpa using hH : (ℜ (Complex.exp (-Complex.I * (0 : ℝ)) • B) :
      Matrix n n ℂ).IsHermitian)).mp hB
  obtain ⟨ξ₁, ξ₂, hξ₁, _, hli, he₁, he₂, _⟩ := hB.exists_linearIndependent
  let b := hH.eigenvectorBasis
  have hrepr0 {ξ : EuclideanSpace ℂ n}
      (hξ : (ℜ B : Matrix n n ℂ).toEuclideanLin ξ = (d : ℂ) • ξ)
      {i : n} (hne : hH.eigenvalues i ≠ d) : b.repr ξ i = 0 := by
    have h1 := repr_toEuclideanLin_gp hH ξ i
    have h2 := congrArg (fun v ↦ b.repr v i) hξ; rw [map_smul, PiLp.smul_apply, smul_eq_mul] at h2
    exact (mul_eq_zero.mp (show ((hH.eigenvalues i - d : ℝ) : ℂ) * b.repr ξ i = 0 by
      push_cast; rw [sub_mul, ← h1, h2, sub_self])).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  by_contra hnot; push Not at hnot
  have hspan {ξ : EuclideanSpace ℂ n}
      (hξ : (ℜ B : Matrix n n ℂ).toEuclideanLin ξ = (d : ℂ) • ξ) : ξ = b.repr ξ i₁ • b i₁ := by
    apply b.repr.injective; apply PiLp.ext; intro i
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hi : i = i₁
    · subst hi; simp
    · simp [hi, hrepr0 hξ (fun heq ↦ hnot i₁ i (Ne.symm hi) (by simpa using hi₁) heq)]
  obtain ⟨c₁, hs₁⟩ : ∃ c₁ : ℂ, ξ₁ = c₁ • b i₁ := ⟨b.repr ξ₁ i₁, hspan (by simpa using he₁)⟩
  obtain ⟨c₂, hs₂⟩ : ∃ c₂ : ℂ, ξ₂ = c₂ • b i₁ := ⟨b.repr ξ₂ i₁, hspan (by simpa using he₂)⟩
  have hc0 : c₁ = 0 := by
    have := Fintype.linearIndependent_iff.mp hli ![c₂, -c₁]
      (by simpa [Fin.sum_univ_two] using (by rw [hs₁, hs₂]; module : c₂ • ξ₁ + (-c₁) • ξ₂ = 0)) 1
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero] using this
  simp [show ξ₁ = 0 by rw [hs₁, hc0, zero_smul]] at hξ₁

private lemma hasDerivAt_sq_sub_mul {g : ℝ → ℝ} (a : ℝ) (hg : DifferentiableAt ℝ g a) :
    HasDerivAt (fun x ↦ (x - a) ^ 2 * g x) 0 a := by
  simpa using (((hasDerivAt_id' a).sub_const a).fun_pow 2).fun_mul hg.hasDerivAt

private lemma gradient_kippenhahnPolyEval_eq_zero_of_witness_zero
    {B : Matrix n n ℂ} {d : ℝ} (hB : HasMaxEigenFlatWitness B 0 d) (hd : d ≠ 0) :
    deriv (fun u' ↦ kippenhahnPolyEval B u' 0 1) (-(1 / d)) = 0 ∧
      deriv (fun v' ↦ kippenhahnPolyEval B (-(1 / d)) v' 1) 0 = 0 ∧
      deriv (fun w' ↦ kippenhahnPolyEval B (-(1 / d)) 0 w') 1 = 0 := by
  have hH : (ℜ B : Matrix n n ℂ).IsHermitian := isHermitian_realPart_gp B
  obtain ⟨i₁, i₂, hi_ne, hi₁, hi₂⟩ := exists_ne_eigenvalues_eq_of_witness_zero hB hH
  have hdw : deriv (fun w' ↦ kippenhahnPolyEval B (-(1 / d)) 0 w') 1 = 0 := by
    let g := fun w' ↦ ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (w' - (1 / d) * hH.eigenvalues i)
    rw [show (fun w' ↦ kippenhahnPolyEval B (-(1 / d)) 0 w') = fun w' ↦ (w' - 1) ^ 2 * g w' by
      ext w'
      have hH0 := isHermitian_realPart_gp (Complex.exp (-Complex.I * (0 : ℝ)) • B)
      have hprod := kippenhahnPolyEval_neg_mul_cos_neg_mul_sin_eq_prod_eigenvalues B (1 / d)
        0 w' hH0
      simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero] at hprod; rw [hprod]
      simp_rw [show ∀ i : n, hH0.eigenvalues i = hH.eigenvalues i from fun i ↦ by congr 2; simp]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩),
        hi₁, hi₂, one_div_mul_cancel hd]; dsimp only [g]; ring,
      (hasDerivAt_sq_sub_mul 1 (by dsimp only [g]; fun_prop)).deriv]
  have hdu : deriv (fun u' ↦ kippenhahnPolyEval B u' 0 1) (-(1 / d)) = 0 := by
    have heul := euler_kippenhahnPolyEval B (-(1 / d)) 0 1
    rw [hdw, show kippenhahnPolyEval B (-(1 / d)) 0 1 = 0 by
      simpa using kippenhahnPolyEval_eq_zero_of_hasMaxEigenFlatWitness hB hd] at heul
    exact (mul_eq_zero.mp (by simpa using heul)).resolve_left (by simp [hd])
  have hdv : deriv (fun v' ↦ kippenhahnPolyEval B (-(1 / d)) v' 1) 0 = 0 := by
    let U : Matrix n n ℂ := hH.eigenvectorUnitary; let B' := Uᴴ * B * U
    have hReB' : (ℜ B' : Matrix n n ℂ) = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      rw [realPart_conjTranspose_mul_mul_unitary hH.eigenvectorUnitary.prop B]
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_conjTranspose, U] using hH.conjStarAlgAut_star_eigenvectorUnitary
    let P : ℝ → Matrix n n ℂ := fun v' ↦ ((-(1 / d) : ℝ) : ℂ) • (ℜ B' : Matrix n n ℂ) +
      (v' : ℂ) • (ℑ B' : Matrix n n ℂ) + ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ)
    have hP_col {k : n} (hk : hH.eigenvalues k = d) (r : n) (v' : ℝ) :
        P v' r k = (v' : ℂ) * (ℑ B' : Matrix n n ℂ) r k := by
      by_cases hrk : r = k <;> simp [P, hReB', hrk, hk]; field_simp [hd]; ring
    let Q : ℝ → ℂ := fun v' ↦ ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) *
      ((ℑ B' : Matrix n n ℂ) (σ i₁) i₁ * (ℑ B' : Matrix n n ℂ) (σ i₂) i₂ *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, P v' (σ i) i)
    rw [show (fun v' : ℝ ↦ kippenhahnPolyEval B (-(1 / d)) v' 1) =
        fun v' : ℝ ↦ (v' - 0) ^ 2 * (Q v').re by
      ext v'
      have hdet_eq : (P v').det = (v' : ℂ) ^ 2 * Q v' := by
        rw [Matrix.det_apply]; dsimp only [Q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [Units.smul_def, zsmul_eq_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩),
          hP_col hi₁ (σ i₁) v', hP_col hi₂ (σ i₂) v']; ring
      rw [← kippenhahnPolyEval_conjTranspose_mul_mul_unitary hH.eigenvectorUnitary.prop B,
        kippenhahnPolyEval_def]
      change ((P v').det).re = _
      rw [hdet_eq, sub_zero, ← Complex.ofReal_pow, Complex.re_ofReal_mul],
      (hasDerivAt_sq_sub_mul (g := fun v' ↦ (Q v').re) 0
        (Complex.differentiable_re.differentiableAt.comp 0 (by
          dsimp only [Q, P]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop))).deriv]
  exact ⟨hdu, hdv, hdw⟩

/-- **Gradient vanishing at a flat-portion witness**: if `M.HasMaxEigenFlatWitness φ d` with
`d ≠ 0`, then all three partial derivatives of `M.kippenhahnPolyEval` vanish at
`(u₀, v₀, 1) = (-(1 / d) * cos φ, -(1 / d) * sin φ, 1)`. -/
theorem gradient_kippenhahnPolyEval_eq_zero_of_hasMaxEigenFlatWitness {M : Matrix n n ℂ}
    {φ d : ℝ} (h : HasMaxEigenFlatWitness M φ d) (hd : d ≠ 0) :
    deriv (fun u' ↦ kippenhahnPolyEval M u' (-(1 / d) * Real.sin φ) 1)
        (-(1 / d) * Real.cos φ) = 0 ∧
      deriv (fun v' ↦ kippenhahnPolyEval M (-(1 / d) * Real.cos φ) v' 1)
        (-(1 / d) * Real.sin φ) = 0 ∧
      deriv (fun w' ↦ kippenhahnPolyEval M (-(1 / d) * Real.cos φ)
        (-(1 / d) * Real.sin φ) w') 1 = 0 := by
  let B : Matrix n n ℂ := Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) • M
  have hB : HasMaxEigenFlatWitness B 0 d := by
    simpa only [hasMaxEigenFlatWitness_iff, Complex.ofReal_zero, mul_zero, neg_zero,
      Complex.exp_zero, one_smul, show B = Complex.exp (-Complex.I * φ) • M by
        dsimp only [B]; congr 2; push_cast; ring] using h
  obtain ⟨hBu, hBv, hBw⟩ := gradient_kippenhahnPolyEval_eq_zero_of_witness_zero hB hd
  have hru := deriv_kippenhahnPolyEval_exp_I_smul_u M (-φ) (-(1 / d)) 0 1
  have hrv := deriv_kippenhahnPolyEval_exp_I_smul_v M (-φ) (-(1 / d)) 0 1
  have hrw := deriv_kippenhahnPolyEval_exp_I_smul_w M (-φ) (-(1 / d)) 0 1
  simp only [Real.cos_neg, Real.sin_neg, zero_mul, add_zero, neg_neg,
    show 1 / d * -Real.sin φ = -(1 / d) * Real.sin φ by ring] at hru hrv hrw
  set du := deriv (fun s ↦ kippenhahnPolyEval M s (-(1 / d) * Real.sin φ) 1) (-(1 / d) * Real.cos φ)
  set dv := deriv (fun s ↦ kippenhahnPolyEval M (-(1 / d) * Real.cos φ) s 1) (-(1 / d) * Real.sin φ)
  have h1 : Real.cos φ * du + Real.sin φ * dv = 0 := by
    nlinarith [hru.symm.trans (by simpa [B] using hBu)]
  have h2 : -Real.sin φ * du + Real.cos φ * dv = 0 := by
    nlinarith [hrv.symm.trans (by simpa [B] using hBv)]
  refine ⟨?_, ?_, hrw.symm.trans (by simpa [B] using hBw)⟩
  · linear_combination Real.cos φ * h1 - Real.sin φ * h2 - du * Real.cos_sq_add_sin_sq φ
  · linear_combination Real.sin φ * h1 + Real.cos φ * h2 - dv * Real.cos_sq_add_sin_sq φ

end GeneratingPolynomial

end PaperLib.Matrix
