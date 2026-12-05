module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import PaperLib.AlgebraicGeometry.ShimuraVariety.HigherTheta.HermitianSiegel
public import PaperLib.Geometry.BoundedSymmetricDomain.RectangularMatrixBall
/-!
# Type $\mathrm{I}_{n,n}$ Hermitian Upper Half-Space, Cayley Transform, and $\mathrm{U}(n,n)$ Action

For a finite index type `I`, this module develops the unbounded Siegel-type realization
`Matrix.HermitianUpperHalfSpace I` of the Type $\mathrm{I}_{n,n}$ bounded symmetric domain,
consisting of complex `I × I` matrices `W` whose Hermitian imaginary part
`W.hermitianIm = (2i)⁻¹ • (W - Wᴴ)` is positive definite.

## Main declarations
- `Matrix.hermitianRe`, `Matrix.hermitianIm`, `Matrix.isHermitian_hermitianRe`,
  `Matrix.isHermitian_hermitianIm`, `Matrix.hermitianRe_add_I_smul_hermitianIm`,
  `Matrix.eq_hermitianRe_and_eq_hermitianIm_of_isHermitian`,
  `Matrix.im_trace_conjTranspose_mul_mul_mul`: Cartesian Hermitian decomposition
  `W = W.hermitianRe + i • W.hermitianIm`, Hermitian congruence covariance, and quadratic trace
  identity `Im Tr(Xᴴ W X P) = Re Tr(Xᴴ Im_H(W) X P)` for Hermitian `P`.
- `Matrix.IsHermitianUpperHalf`, `Matrix.hermitianUpperHalfSpace`,
  `Matrix.HermitianUpperHalfSpace`, `Matrix.HermitianUpperHalfSpace.imagOne`: predicate, carrier
  set, bundled carrier, and basepoint `i • 1`.
- `Matrix.IsHermitianUpperHalf.pos_real_smul`, `Matrix.IsHermitianUpperHalf.smul_add_smul`,
  `Matrix.IsHermitianUpperHalf.add`, `Matrix.IsHermitianUpperHalf.add_of_isHermitian`,
  `Matrix.IsHermitianUpperHalf.conj_generalLinearGroup`, `Matrix.IsHermitianUpperHalf.isUnit`,
  `Matrix.IsHermitianUpperHalf.neg_inv`, `Matrix.HermitianUpperHalfSpace.weylInvEquiv`: conic
  combinations, Hermitian translations, `GL I ℂ` congruence, invertibility, and involutive Weyl
  inversion `W ↦ -W⁻¹`.
- `Matrix.IsSymm.hermitianIm_eq_map_im`, `Matrix.IsSiegelUpperHalf.isHermitianUpperHalf`,
  `Matrix.SiegelUpperHalfSpace.toHermitianUpperHalfSpace`,
  `Matrix.nonSymmHermitianUpperHalfWitness`: inclusion of `Matrix.SiegelUpperHalfSpace I` into
  `Matrix.HermitianUpperHalfSpace I` and strictness for `|I| ≥ 2`.
- `Matrix.cayleyToBall`, `Matrix.cayleyFromBall`, `Matrix.HermitianUpperHalfSpace.cayleyEquiv`,
  `Matrix.HermitianUpperHalfSpace.matrixBallEquiv`: Cayley bijection between
  `Matrix.HermitianUpperHalfSpace I` and `{Z : Matrix I I ℂ // (1 - Zᴴ * Z).PosDef}` (bridged for
  `I = Fin n` to `Complex.matrixBall n n`).
- `Matrix.splitUnitaryAct`, `Matrix.IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂`,
  `Matrix.IsSplitSkewUnitary.hermitianIm_splitUnitaryAct`,
  `Matrix.IsSplitSkewUnitary.isHermitianUpperHalf_splitUnitaryAct`,
  `Matrix.splitUnitaryAct_one`, `Matrix.IsSplitSkewUnitary.splitUnitaryAct_mul`: fractional linear
  action `(A W + B)(C W + D)⁻¹` of split skew-unitary matrices `g ∈ U(I, I)` on
  `Matrix.HermitianUpperHalfSpace I`.
-/
public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### Part 1: Hermitian Cartesian Decomposition -/

section HermitianDecomposition
variable {I : Type*}

/-- The Hermitian real part `(2 : ℂ)⁻¹ • (W + Wᴴ)` of a square complex matrix `W`. -/
noncomputable def hermitianRe (W : Matrix I I ℂ) : Matrix I I ℂ := (2 : ℂ)⁻¹ • (W + Wᴴ)

/-- Unfolding identity for `Matrix.hermitianRe`. -/
theorem hermitianRe_def (W : Matrix I I ℂ) : W.hermitianRe = (2 : ℂ)⁻¹ • (W + Wᴴ) := (rfl)

@[simp, grind =] theorem hermitianRe_apply (W : Matrix I I ℂ) (i j : I) :
    W.hermitianRe i j = (2 : ℂ)⁻¹ * (W i j + star (W j i)) := (rfl)

/-- The Hermitian imaginary part `(2 * Complex.I)⁻¹ • (W - Wᴴ)` of a square complex matrix `W`. -/
noncomputable def hermitianIm (W : Matrix I I ℂ) : Matrix I I ℂ :=
  (2 * Complex.I)⁻¹ • (W - Wᴴ)

/-- Unfolding identity for `Matrix.hermitianIm`. -/
theorem hermitianIm_def (W : Matrix I I ℂ) :
    W.hermitianIm = (2 * Complex.I)⁻¹ • (W - Wᴴ) := (rfl)

@[simp, grind =] theorem hermitianIm_apply (W : Matrix I I ℂ) (i j : I) :
    W.hermitianIm i j = (2 * Complex.I)⁻¹ * (W i j - star (W j i)) := (rfl)

private lemma two_mul_I_ne_zero : (2 * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero Complex.I_ne_zero

private lemma inv_two_mul_I : (2 * Complex.I : ℂ)⁻¹ = -(2 : ℂ)⁻¹ * Complex.I := by
  rw [mul_inv, Complex.inv_I, mul_neg, neg_mul]

/-- For every `W : Matrix I I ℂ`, `W.hermitianRe` is Hermitian. -/
theorem isHermitian_hermitianRe (W : Matrix I I ℂ) : W.hermitianRe.IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, hermitianRe_apply, Complex.star_def, map_mul, map_inv₀,
    map_ofNat, map_add, Complex.conj_conj]
  ring

/-- For every `W : Matrix I I ℂ`, `W.hermitianIm` is Hermitian. -/
theorem isHermitian_hermitianIm (W : Matrix I I ℂ) : W.hermitianIm.IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, hermitianIm_apply, inv_two_mul_I, Complex.star_def, map_mul,
    map_neg, map_inv₀, map_ofNat, Complex.conj_I, map_sub, Complex.conj_conj]
  ring

@[simp] theorem conjTranspose_hermitianRe (W : Matrix I I ℂ) : W.hermitianReᴴ = W.hermitianRe :=
  W.isHermitian_hermitianRe.eq

@[simp] theorem conjTranspose_hermitianIm (W : Matrix I I ℂ) : W.hermitianImᴴ = W.hermitianIm :=
  W.isHermitian_hermitianIm.eq

/-- Cartesian Hermitian decomposition `W.hermitianRe + Complex.I • W.hermitianIm = W`. -/
theorem hermitianRe_add_I_smul_hermitianIm (W : Matrix I I ℂ) :
    W.hermitianRe + Complex.I • W.hermitianIm = W := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, hermitianRe_apply, hermitianIm_apply,
    inv_two_mul_I, smul_eq_mul]
  linear_combination -((2 : ℂ)⁻¹ * (W i j - star (W j i))) * Complex.I_sq

/-- Conjugate Cartesian decomposition `W.hermitianRe - Complex.I • W.hermitianIm = Wᴴ`. -/
theorem hermitianRe_sub_I_smul_hermitianIm (W : Matrix I I ℂ) :
    W.hermitianRe - Complex.I • W.hermitianIm = Wᴴ := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, hermitianRe_apply, hermitianIm_apply,
    inv_two_mul_I, conjTranspose_apply, smul_eq_mul]
  linear_combination ((2 : ℂ)⁻¹ * (W i j - star (W j i))) * Complex.I_sq

/-- Uniqueness of the Cartesian Hermitian decomposition: if `A` and `B` are Hermitian and
`A + Complex.I • B = W`, then `A = W.hermitianRe` and `B = W.hermitianIm`. -/
theorem eq_hermitianRe_and_eq_hermitianIm_of_isHermitian {W A B : Matrix I I ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hW : A + Complex.I • B = W) :
    A = W.hermitianRe ∧ B = W.hermitianIm := by
  subst hW
  have hconj : (A + Complex.I • B)ᴴ = A - Complex.I • B := by
    rw [conjTranspose_add, conjTranspose_smul, hA.eq, hB.eq, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [hermitianRe_def, hconj]; ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  · rw [hermitianIm_def, hconj, inv_two_mul_I]; ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination B i j * Complex.I_sq

@[simp] theorem hermitianRe_zero : (0 : Matrix I I ℂ).hermitianRe = 0 := by ext i j; simp

@[simp] theorem hermitianIm_zero : (0 : Matrix I I ℂ).hermitianIm = 0 := by ext i j; simp

@[simp] theorem hermitianRe_add (W₁ W₂ : Matrix I I ℂ) :
    (W₁ + W₂).hermitianRe = W₁.hermitianRe + W₂.hermitianRe := by ext i j; simp; ring

@[simp] theorem hermitianIm_add (W₁ W₂ : Matrix I I ℂ) :
    (W₁ + W₂).hermitianIm = W₁.hermitianIm + W₂.hermitianIm := by ext i j; simp; ring

@[simp] theorem hermitianRe_neg (W : Matrix I I ℂ) : (-W).hermitianRe = -W.hermitianRe := by
  ext i j; simp; ring

@[simp] theorem hermitianIm_neg (W : Matrix I I ℂ) : (-W).hermitianIm = -W.hermitianIm := by
  ext i j; simp; ring

@[simp] theorem hermitianRe_sub (W₁ W₂ : Matrix I I ℂ) :
    (W₁ - W₂).hermitianRe = W₁.hermitianRe - W₂.hermitianRe := by
  rw [sub_eq_add_neg, hermitianRe_add, hermitianRe_neg, sub_eq_add_neg]

@[simp] theorem hermitianIm_sub (W₁ W₂ : Matrix I I ℂ) :
    (W₁ - W₂).hermitianIm = W₁.hermitianIm - W₂.hermitianIm := by
  rw [sub_eq_add_neg, hermitianIm_add, hermitianIm_neg, sub_eq_add_neg]

@[simp] theorem hermitianRe_real_smul (r : ℝ) (W : Matrix I I ℂ) :
    (r • W).hermitianRe = r • W.hermitianRe := by
  ext i j
  simp only [hermitianRe_apply, Matrix.smul_apply, Complex.real_smul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  ring

@[simp] theorem hermitianIm_real_smul (r : ℝ) (W : Matrix I I ℂ) :
    (r • W).hermitianIm = r • W.hermitianIm := by
  ext i j
  simp only [hermitianIm_apply, Matrix.smul_apply, Complex.real_smul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  ring

/-- Complex-coerced real scalar multiplication commutes with `Matrix.hermitianRe`. -/
theorem hermitianRe_ofReal_smul (r : ℝ) (W : Matrix I I ℂ) :
    ((r : ℂ) • W).hermitianRe = (r : ℂ) • W.hermitianRe := by
  simpa only [Complex.coe_smul] using hermitianRe_real_smul r W

/-- Complex-coerced real scalar multiplication commutes with `Matrix.hermitianIm`. -/
theorem hermitianIm_ofReal_smul (r : ℝ) (W : Matrix I I ℂ) :
    ((r : ℂ) • W).hermitianIm = (r : ℂ) • W.hermitianIm := by
  simpa only [Complex.coe_smul] using hermitianIm_real_smul r W

@[simp] theorem hermitianRe_conjTranspose (W : Matrix I I ℂ) : Wᴴ.hermitianRe = W.hermitianRe := by
  ext i j; simp [add_comm]

@[simp] theorem hermitianIm_conjTranspose (W : Matrix I I ℂ) :
    Wᴴ.hermitianIm = -W.hermitianIm := by ext i j; simp; ring

@[simp] theorem hermitianRe_I_smul (W : Matrix I I ℂ) :
    (Complex.I • W).hermitianRe = -W.hermitianIm := by
  ext i j
  simp only [hermitianRe_apply, hermitianIm_apply, inv_two_mul_I, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Complex.conj_I, Matrix.neg_apply]
  ring

@[simp] theorem hermitianIm_I_smul (W : Matrix I I ℂ) :
    (Complex.I • W).hermitianIm = W.hermitianRe := by
  ext i j
  simp only [hermitianIm_apply, hermitianRe_apply, inv_two_mul_I, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, map_mul, Complex.conj_I]
  linear_combination -((2 : ℂ)⁻¹ * (W i j + (starRingEnd ℂ) (W j i))) * Complex.I_sq

/-- If `H` is Hermitian, its Hermitian real part is `H`. -/
theorem IsHermitian.hermitianRe {H : Matrix I I ℂ} (hH : H.IsHermitian) : H.hermitianRe = H :=
  (eq_hermitianRe_and_eq_hermitianIm_of_isHermitian hH isHermitian_zero (by simp)).1.symm

/-- If `H` is Hermitian, its Hermitian imaginary part is `0`. -/
theorem IsHermitian.hermitianIm {H : Matrix I I ℂ} (hH : H.IsHermitian) : H.hermitianIm = 0 :=
  (eq_hermitianRe_and_eq_hermitianIm_of_isHermitian hH isHermitian_zero (by simp)).2.symm

@[simp] theorem hermitianRe_one [DecidableEq I] : (1 : Matrix I I ℂ).hermitianRe = 1 :=
  isHermitian_one.hermitianRe

@[simp] theorem hermitianIm_one [DecidableEq I] : (1 : Matrix I I ℂ).hermitianIm = 0 :=
  isHermitian_one.hermitianIm

/-- The Hermitian real part of `i • 1` vanishes. -/
theorem hermitianRe_I_smul_one [DecidableEq I] :
    (Complex.I • (1 : Matrix I I ℂ)).hermitianRe = 0 := by
  rw [hermitianRe_I_smul, hermitianIm_one, neg_zero]

/-- The Hermitian imaginary part of `i • 1` is `1`. -/
theorem hermitianIm_I_smul_one [DecidableEq I] :
    (Complex.I • (1 : Matrix I I ℂ)).hermitianIm = 1 := by
  rw [hermitianIm_I_smul, hermitianRe_one]

/-- Subtracting `Wᴴ` from `W` recovers `(2 * Complex.I) • W.hermitianIm`. -/
theorem sub_conjTranspose_eq_two_I_smul_hermitianIm (W : Matrix I I ℂ) :
    W - Wᴴ = (2 * Complex.I) • W.hermitianIm := by
  rw [hermitianIm_def, smul_smul, mul_inv_cancel₀ two_mul_I_ne_zero, one_smul]

end HermitianDecomposition

section HermitianCongruenceAndTrace
variable {I J : Type*} [Fintype I]

/-- Hermitian congruence covariance `(gᴴ * W * g).hermitianRe = gᴴ * W.hermitianRe * g`. -/
@[simp] theorem hermitianRe_conjTranspose_mul_mul (g : Matrix I J ℂ) (W : Matrix I I ℂ) :
    (gᴴ * W * g).hermitianRe = gᴴ * W.hermitianRe * g := by
  rw [hermitianRe_def, hermitianRe_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc gᴴ Wᴴ g, ← Matrix.add_mul, ← Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Hermitian congruence covariance `(gᴴ * W * g).hermitianIm = gᴴ * W.hermitianIm * g`. -/
@[simp] theorem hermitianIm_conjTranspose_mul_mul (g : Matrix I J ℂ) (W : Matrix I I ℂ) :
    (gᴴ * W * g).hermitianIm = gᴴ * W.hermitianIm * g := by
  rw [hermitianIm_def, hermitianIm_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc gᴴ Wᴴ g, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Matrix.mul_smul, Matrix.smul_mul]

private lemma im_star_dotProduct_mulVec_eq_zero_of_isHermitian {A : Matrix I I ℂ}
    (hA : A.IsHermitian) (z : I → ℂ) : (star z ⬝ᵥ (A *ᵥ z)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hA.star_dotProduct_mulVec_comm z z)

private lemma re_star_dotProduct_pos_of_posDef {M : Matrix I I ℂ} (hM : M.PosDef)
    {z : I → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ (M *ᵥ z)).re :=
  (RCLike.pos_iff.mp (hM.dotProduct_mulVec_pos hz)).1

private lemma smul_mulVec_eq (c : ℂ) (M : Matrix I I ℂ) (z : I → ℂ) :
    (c • M) *ᵥ z = c • (M *ᵥ z) := by
  ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- For any `W : Matrix I I ℂ` and `z : I → ℂ`, `(star z ⬝ᵥ (W *ᵥ z)).im` equals
`(star z ⬝ᵥ (W.hermitianIm *ᵥ z)).re`. -/
theorem im_star_dotProduct_mulVec (W : Matrix I I ℂ) (z : I → ℂ) :
    (star z ⬝ᵥ (W *ᵥ z)).im = (star z ⬝ᵥ (W.hermitianIm *ᵥ z)).re := by
  conv_lhs => rw [← W.hermitianRe_add_I_smul_hermitianIm]
  rw [add_mulVec, smul_mulVec_eq, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_im, im_star_dotProduct_mulVec_eq_zero_of_isHermitian W.isHermitian_hermitianRe z,
    zero_add, Complex.I_mul_im]

/-- For any `W : Matrix I I ℂ` and `z : I → ℂ`, `(star z ⬝ᵥ (W *ᵥ z)).re` equals
`(star z ⬝ᵥ (W.hermitianRe *ᵥ z)).re`. -/
theorem re_star_dotProduct_mulVec_eq_hermitianRe (W : Matrix I I ℂ) (z : I → ℂ) :
    (star z ⬝ᵥ (W *ᵥ z)).re = (star z ⬝ᵥ (W.hermitianRe *ᵥ z)).re := by
  conv_lhs => rw [← W.hermitianRe_add_I_smul_hermitianIm]
  rw [add_mulVec, smul_mulVec_eq, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.I_mul_re,
    im_star_dotProduct_mulVec_eq_zero_of_isHermitian W.isHermitian_hermitianIm z, neg_zero,
    add_zero]

private lemma im_trace_mul_eq_zero_of_isHermitian [Fintype J] {A B : Matrix J J ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (Matrix.trace (A * B)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]

/-- Quadratic trace identity for `Matrix.hermitianIm`: for any rectangular matrix
`X : Matrix I J ℂ` and Hermitian matrix `P : Matrix J J ℂ`,
`(Matrix.trace (Xᴴ * W * X * P)).im = (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re`. -/
theorem im_trace_conjTranspose_mul_mul_mul [Fintype J] (W : Matrix I I ℂ) (X : Matrix I J ℂ)
    {P : Matrix J J ℂ} (hP : P.IsHermitian) :
    (Matrix.trace (Xᴴ * W * X * P)).im = (Matrix.trace (Xᴴ * W.hermitianIm * X * P)).re := by
  conv_lhs => rw [← W.hermitianRe_add_I_smul_hermitianIm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
    trace_smul, smul_eq_mul, Complex.add_im, Complex.I_mul_im]
  rw [im_trace_mul_eq_zero_of_isHermitian
    (isHermitian_conjTranspose_mul_mul X W.isHermitian_hermitianRe) hP, zero_add]

/-- Companion real-part quadratic trace identity: for any rectangular matrix `X : Matrix I J ℂ`
and Hermitian matrix `P : Matrix J J ℂ`,
`(Matrix.trace (Xᴴ * W * X * P)).re = (Matrix.trace (Xᴴ * W.hermitianRe * X * P)).re`. -/
theorem re_trace_conjTranspose_mul_mul_mul [Fintype J] (W : Matrix I I ℂ) (X : Matrix I J ℂ)
    {P : Matrix J J ℂ} (hP : P.IsHermitian) :
    (Matrix.trace (Xᴴ * W * X * P)).re = (Matrix.trace (Xᴴ * W.hermitianRe * X * P)).re := by
  conv_lhs => rw [← W.hermitianRe_add_I_smul_hermitianIm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
    trace_smul, smul_eq_mul, Complex.add_re, Complex.I_mul_re]
  rw [im_trace_mul_eq_zero_of_isHermitian
    (isHermitian_conjTranspose_mul_mul X W.isHermitian_hermitianIm) hP, neg_zero, add_zero]

end HermitianCongruenceAndTrace

/-! ### Part 2: Type I Hermitian Upper Half-Space Predicate, Set, and Bundled Carrier -/

section DefsUnconstrained
variable {I : Type*}

/-- A square complex matrix `W : Matrix I I ℂ` belongs to the Type $\mathrm{I}$ Hermitian upper
half-space if its Hermitian imaginary part `W.hermitianIm` is positive definite. -/
def IsHermitianUpperHalf (W : Matrix I I ℂ) : Prop := W.hermitianIm.PosDef

/-- Unfolding identity for `Matrix.IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf_def (W : Matrix I I ℂ) :
    W.IsHermitianUpperHalf = W.hermitianIm.PosDef := (rfl)

@[simp, grind =] theorem isHermitianUpperHalf_iff {W : Matrix I I ℂ} :
    W.IsHermitianUpperHalf ↔ W.hermitianIm.PosDef := Iff.rfl

/-- Positive definiteness of `W.hermitianIm` for `W` in the Hermitian upper half-space. -/
theorem IsHermitianUpperHalf.posDef_hermitianIm {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : W.hermitianIm.PosDef := hW

variable (I) in
/-- The Type $\mathrm{I}$ Hermitian upper half-space `{W : Matrix I I ℂ | W.IsHermitianUpperHalf}`
as a subset of `Matrix I I ℂ`. -/
def hermitianUpperHalfSpace : Set (Matrix I I ℂ) := {W | W.IsHermitianUpperHalf}

/-- Unfolding identity for `Matrix.hermitianUpperHalfSpace I`. -/
theorem hermitianUpperHalfSpace_def :
    hermitianUpperHalfSpace I = {W : Matrix I I ℂ | W.IsHermitianUpperHalf} := (rfl)

@[simp, grind =] theorem mem_hermitianUpperHalfSpace_iff {W : Matrix I I ℂ} :
    W ∈ hermitianUpperHalfSpace I ↔ W.IsHermitianUpperHalf := Iff.rfl

end DefsUnconstrained

/-- The bundled Type $\mathrm{I}$ Hermitian upper half-space $\mathbb{H}_{\mathrm{I}}^{(I)}$ of
square complex `I × I` matrices with positive-definite Hermitian imaginary part. -/
@[ext]
structure HermitianUpperHalfSpace (I : Type*) [Fintype I] where
  /-- The underlying complex `I × I` matrix. -/
  val : Matrix I I ℂ
  /-- Positive definiteness of the Hermitian imaginary part `val.hermitianIm`. -/
  posDef_im : val.hermitianIm.PosDef

section BundledBasic
variable {I : Type*} [Fintype I]
namespace HermitianUpperHalfSpace

attribute [coe] HermitianUpperHalfSpace.val

/-- Coercion from `Matrix.HermitianUpperHalfSpace I` to `Matrix I I ℂ`. -/
instance instCoeOut : CoeOut (HermitianUpperHalfSpace I) (Matrix I I ℂ) :=
  ⟨HermitianUpperHalfSpace.val⟩

@[simp, norm_cast] theorem coe_inj {W₁ W₂ : HermitianUpperHalfSpace I} :
    (W₁ : Matrix I I ℂ) = (W₂ : Matrix I I ℂ) ↔ W₁ = W₂ :=
  HermitianUpperHalfSpace.ext_iff.symm

/-- The coercion `HermitianUpperHalfSpace.val` to `Matrix I I ℂ` is injective. -/
theorem coe_injective :
    Function.Injective (HermitianUpperHalfSpace.val : HermitianUpperHalfSpace I → Matrix I I ℂ) :=
  fun _ _ ↦ HermitianUpperHalfSpace.ext

@[simp] theorem coe_mk (W : Matrix I I ℂ) (hp : W.hermitianIm.PosDef) :
    ((⟨W, hp⟩ : HermitianUpperHalfSpace I) : Matrix I I ℂ) = W := (rfl)

/-- Construct an element of `Matrix.HermitianUpperHalfSpace I` from
`Matrix.IsHermitianUpperHalf`. -/
def ofIsHermitianUpperHalf {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    HermitianUpperHalfSpace I := ⟨W, hW.posDef_hermitianIm⟩

/-- Unfolding identity for `HermitianUpperHalfSpace.ofIsHermitianUpperHalf`. -/
theorem ofIsHermitianUpperHalf_def {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    ofIsHermitianUpperHalf hW = ⟨W, hW.posDef_hermitianIm⟩ := (rfl)

@[simp, grind =] theorem val_ofIsHermitianUpperHalf {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : (ofIsHermitianUpperHalf hW).val = W := (rfl)

/-- Every `W : Matrix.HermitianUpperHalfSpace I` satisfies `Matrix.IsHermitianUpperHalf`. -/
theorem isHermitianUpperHalf (W : HermitianUpperHalfSpace I) :
    (W : Matrix I I ℂ).IsHermitianUpperHalf :=
  isHermitianUpperHalf_iff.mpr W.posDef_im

@[simp] theorem posDef_hermitianIm_val (W : HermitianUpperHalfSpace I) :
    (W : Matrix I I ℂ).hermitianIm.PosDef := W.posDef_im

/-- The underlying matrix of `W : HermitianUpperHalfSpace I` lies in `hermitianUpperHalfSpace I`. -/
theorem mem_hermitianUpperHalfSpace (W : HermitianUpperHalfSpace I) :
    (W : Matrix I I ℂ) ∈ hermitianUpperHalfSpace I :=
  mem_hermitianUpperHalfSpace_iff.mpr W.isHermitianUpperHalf

end HermitianUpperHalfSpace
end BundledBasic

/-! ### Part 3: Convex-Cone Operations, Congruence, Weyl Inversion, and Siegel Locus -/

section OperationsUnconstrained
variable {I : Type*}

/-- Conic combination closure in `ℝ`-scalar form (`0 < a`, `0 ≤ b`). -/
theorem IsHermitianUpperHalf.smul_add_smul {W₁ W₂ : Matrix I I ℂ}
    (hW₁ : W₁.IsHermitianUpperHalf) (hW₂ : W₂.IsHermitianUpperHalf)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a • W₁ + b • W₂).IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_add, hermitianIm_real_smul, hermitianIm_real_smul]
  exact (hW₁.posDef_hermitianIm.smul ha).add_posSemidef
    (hW₂.posDef_hermitianIm.posSemidef.smul hb)

/-- Conic combination closure in `ℂ`-coerced real scalar form (`0 < a`, `0 ≤ b`). -/
theorem IsHermitianUpperHalf.ofReal_smul_add_smul {W₁ W₂ : Matrix I I ℂ}
    (hW₁ : W₁.IsHermitianUpperHalf) (hW₂ : W₂.IsHermitianUpperHalf)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ((a : ℂ) • W₁ + (b : ℂ) • W₂).IsHermitianUpperHalf := by
  simpa only [Complex.coe_smul] using hW₁.smul_add_smul hW₂ ha hb

/-- Scaling closure by positive real numbers (`r • W`). -/
theorem IsHermitianUpperHalf.smul {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf)
    {r : ℝ} (hr : 0 < r) : (r • W).IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_real_smul]
  exact hW.posDef_hermitianIm.smul hr

/-- Scaling closure by positive real scalars coerced to `ℂ` (`(r : ℂ) • W`). -/
theorem IsHermitianUpperHalf.pos_real_smul {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf)
    {r : ℝ} (hr : 0 < r) : ((r : ℂ) • W).IsHermitianUpperHalf := by
  simpa only [Complex.coe_smul] using hW.smul hr

/-- The Hermitian upper half-space is closed under matrix addition. -/
theorem IsHermitianUpperHalf.add {W₁ W₂ : Matrix I I ℂ}
    (hW₁ : W₁.IsHermitianUpperHalf) (hW₂ : W₂.IsHermitianUpperHalf) :
    (W₁ + W₂).IsHermitianUpperHalf := by
  simpa using hW₁.smul_add_smul hW₂ zero_lt_one zero_le_one

/-- Right Hermitian translation invariance `W + H` (`H.IsHermitian`). -/
theorem IsHermitianUpperHalf.add_of_isHermitian {W H : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) (hH : H.IsHermitian) : (W + H).IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_add, hH.hermitianIm, add_zero]
  exact hW.posDef_hermitianIm

/-- Left Hermitian translation invariance `H + W` (`H.IsHermitian`). -/
theorem IsHermitianUpperHalf.of_isHermitian_add {H W : Matrix I I ℂ}
    (hH : H.IsHermitian) (hW : W.IsHermitianUpperHalf) : (H + W).IsHermitianUpperHalf := by
  rw [add_comm]; exact hW.add_of_isHermitian hH

/-- On any nonempty index set `I`, the zero matrix does not belong to the Hermitian upper
half-space. -/
theorem not_isHermitianUpperHalf_zero [Nonempty I] :
    ¬ (0 : Matrix I I ℂ).IsHermitianUpperHalf := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h; have hd := h.posDef_hermitianIm.diag_pos (i := i); simp at hd

/-- The imaginary identity matrix `Complex.I • 1` belongs to the Hermitian upper half-space. -/
theorem IsHermitianUpperHalf.I_smul_one [DecidableEq I] :
    (Complex.I • (1 : Matrix I I ℂ)).IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_I_smul_one]; exact PosDef.one

/-- If `W` belongs to the Hermitian upper half-space, so does `W + Complex.I • 1`. -/
theorem IsHermitianUpperHalf.add_I_smul_one [DecidableEq I] {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : (W + Complex.I • 1).IsHermitianUpperHalf :=
  hW.add IsHermitianUpperHalf.I_smul_one

end OperationsUnconstrained

section OperationsFintype
variable {I : Type*} [Fintype I]

/-- For `W` in the Hermitian upper half-space and nonzero `z : I → ℂ`,
`0 < (star z ⬝ᵥ (W *ᵥ z)).im`. -/
theorem IsHermitianUpperHalf.im_star_dotProduct_mulVec_pos {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) {z : I → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ (W *ᵥ z)).im := by
  rw [im_star_dotProduct_mulVec]
  exact re_star_dotProduct_pos_of_posDef hW.posDef_hermitianIm hz

/-- Left matrix-vector multiplication by any `W` in the Hermitian upper half-space is injective. -/
theorem IsHermitianUpperHalf.mulVec_injective {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : Function.Injective W.mulVec := by
  intro z₁ z₂ h
  by_contra hne
  have hsub : W *ᵥ (z₁ - z₂) = 0 := by rw [mulVec_sub, h, sub_self]
  have hpos := hW.im_star_dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  rw [hsub, dotProduct_zero, Complex.zero_im] at hpos
  exact lt_irrefl 0 hpos

/-- Rectangular Hermitian congruence closure `gᴴ * W * g` when `g.mulVec` is injective. -/
theorem IsHermitianUpperHalf.conjTranspose_mul_mul {J : Type*} [Fintype J] {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) {g : Matrix I J ℂ} (hg : Function.Injective g.mulVec) :
    (gᴴ * W * g).IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_conjTranspose_mul_mul]
  exact hW.posDef_hermitianIm.conjTranspose_mul_mul_same hg

namespace HermitianUpperHalfSpace

/-- Bundled scaling `(r : ℂ) • W` (`0 < r`) on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def posRealSMul (W : HermitianUpperHalfSpace I) {r : ℝ} (hr : 0 < r) :
    HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf (W.isHermitianUpperHalf.pos_real_smul hr)

/-- Unfolding identity for `HermitianUpperHalfSpace.posRealSMul`. -/
theorem posRealSMul_def (W : HermitianUpperHalfSpace I) {r : ℝ} (hr : 0 < r) :
    posRealSMul W hr = ofIsHermitianUpperHalf (W.isHermitianUpperHalf.pos_real_smul hr) := (rfl)

@[simp, grind =] theorem val_posRealSMul (W : HermitianUpperHalfSpace I) {r : ℝ} (hr : 0 < r) :
    (posRealSMul W hr).val = (r : ℂ) • W.val := (rfl)

/-- Bundled conic combination `a • W₁ + b • W₂` (`0 < a`, `0 ≤ b`) on
`Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def conicComb (W₁ W₂ : HermitianUpperHalfSpace I) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) : HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf (W₁.isHermitianUpperHalf.smul_add_smul W₂.isHermitianUpperHalf ha hb)

/-- Unfolding identity for `HermitianUpperHalfSpace.conicComb`. -/
theorem conicComb_def (W₁ W₂ : HermitianUpperHalfSpace I) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    conicComb W₁ W₂ ha hb =
      ofIsHermitianUpperHalf
        (W₁.isHermitianUpperHalf.smul_add_smul W₂.isHermitianUpperHalf ha hb) := (rfl)

@[simp, grind =] theorem val_conicComb (W₁ W₂ : HermitianUpperHalfSpace I) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) : (conicComb W₁ W₂ ha hb).val = a • W₁.val + b • W₂.val := (rfl)

/-- Bundled Hermitian translation `W + H` (`H.IsHermitian`) on
`Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def vaddHermitian (W : HermitianUpperHalfSpace I) (H : Matrix I I ℂ)
    (hH : H.IsHermitian) : HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf (W.isHermitianUpperHalf.add_of_isHermitian hH)

/-- Unfolding identity for `HermitianUpperHalfSpace.vaddHermitian`. -/
theorem vaddHermitian_def (W : HermitianUpperHalfSpace I) (H : Matrix I I ℂ)
    (hH : H.IsHermitian) :
    vaddHermitian W H hH = ofIsHermitianUpperHalf (W.isHermitianUpperHalf.add_of_isHermitian hH) :=
  (rfl)

@[simp, grind =] theorem val_vaddHermitian (W : HermitianUpperHalfSpace I) (H : Matrix I I ℂ)
    (hH : H.IsHermitian) : (vaddHermitian W H hH).val = W.val + H := (rfl)

end HermitianUpperHalfSpace
end OperationsFintype

section OperationsDecidableFintype
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- General linear Hermitian congruence closure `g.valᴴ * W * g.val` for `g : GL I ℂ`. -/
theorem IsHermitianUpperHalf.conj_generalLinearGroup {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) (g : GL I ℂ) :
    (g.valᴴ * W * g.val).IsHermitianUpperHalf :=
  hW.conjTranspose_mul_mul (mulVec_injective_iff_isUnit.mpr g.isUnit)

/-- Every matrix `W` in the Hermitian upper half-space is invertible in `Matrix I I ℂ`. -/
theorem IsHermitianUpperHalf.isUnit {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    IsUnit W :=
  mulVec_injective_iff_isUnit.mp hW.mulVec_injective

/-- Every matrix `W` in the Hermitian upper half-space has invertible determinant. -/
theorem IsHermitianUpperHalf.isUnit_det {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    IsUnit W.det :=
  (isUnit_iff_isUnit_det W).mp hW.isUnit

/-- Every matrix `W` in the Hermitian upper half-space has nonzero determinant. -/
theorem IsHermitianUpperHalf.det_ne_zero {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    W.det ≠ 0 :=
  hW.isUnit_det.ne_zero

/-- For any invertible matrix `W : Matrix I I ℂ`,
`(-W⁻¹).hermitianIm = (W⁻¹)ᴴ * W.hermitianIm * W⁻¹`. -/
theorem hermitianIm_neg_inv_of_isUnit {W : Matrix I I ℂ} (hW : IsUnit W) :
    (-W⁻¹).hermitianIm = (W⁻¹)ᴴ * W.hermitianIm * W⁻¹ := by
  have hdet : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW
  have hW_mul : W * W⁻¹ = 1 := mul_nonsing_inv W hdet
  have hconj : (W⁻¹)ᴴ * Wᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hW_mul
  have hsub : (-W⁻¹) - (-W⁻¹)ᴴ = (W⁻¹)ᴴ * (W - Wᴴ) * W⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_neg, sub_neg_eq_add,
      Matrix.mul_assoc (W⁻¹)ᴴ W W⁻¹, hW_mul, Matrix.mul_one, hconj, Matrix.one_mul, sub_eq_neg_add]
  rw [hermitianIm_def, hsub, hermitianIm_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Weyl inversion: if `W` belongs to the Hermitian upper half-space, so does `-W⁻¹`. -/
theorem IsHermitianUpperHalf.neg_inv {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    (-W⁻¹).IsHermitianUpperHalf := by
  have hinv_unit : IsUnit W⁻¹ := isUnit_nonsing_inv_iff.mpr hW.isUnit
  rw [isHermitianUpperHalf_iff, hermitianIm_neg_inv_of_isUnit hW.isUnit]
  exact hW.posDef_hermitianIm.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hinv_unit)

namespace HermitianUpperHalfSpace

/-- The basepoint `Complex.I • 1` in `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def imagOne : HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf IsHermitianUpperHalf.I_smul_one

/-- Unfolding identity for `HermitianUpperHalfSpace.imagOne`. -/
theorem imagOne_def :
    (imagOne : HermitianUpperHalfSpace I) =
      ofIsHermitianUpperHalf IsHermitianUpperHalf.I_smul_one := (rfl)

@[simp, grind =] theorem val_imagOne :
    (imagOne : HermitianUpperHalfSpace I).val = Complex.I • (1 : Matrix I I ℂ) := (rfl)

/-- `Matrix.HermitianUpperHalfSpace I` is inhabited by `Complex.I • 1`. -/
noncomputable instance instInhabited : Inhabited (HermitianUpperHalfSpace I) := ⟨imagOne⟩

/-- Bundled `GL I ℂ` Hermitian congruence `g.valᴴ * W * g.val` on
`Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def conjGL (g : GL I ℂ) (W : HermitianUpperHalfSpace I) :
    HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf (W.isHermitianUpperHalf.conj_generalLinearGroup g)

/-- Unfolding identity for `HermitianUpperHalfSpace.conjGL`. -/
theorem conjGL_def (g : GL I ℂ) (W : HermitianUpperHalfSpace I) :
    conjGL g W = ofIsHermitianUpperHalf (W.isHermitianUpperHalf.conj_generalLinearGroup g) := (rfl)

@[simp, grind =] theorem val_conjGL (g : GL I ℂ) (W : HermitianUpperHalfSpace I) :
    (conjGL g W).val = g.valᴴ * W.val * g.val := (rfl)

/-- Bundled Weyl inversion `W ↦ -W⁻¹` on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def weylInv (W : HermitianUpperHalfSpace I) : HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf W.isHermitianUpperHalf.neg_inv

/-- Unfolding identity for `HermitianUpperHalfSpace.weylInv`. -/
theorem weylInv_def (W : HermitianUpperHalfSpace I) :
    weylInv W = ofIsHermitianUpperHalf W.isHermitianUpperHalf.neg_inv := (rfl)

@[simp, grind =] theorem val_weylInv (W : HermitianUpperHalfSpace I) :
    (weylInv W).val = -W.val⁻¹ := (rfl)

@[simp] theorem weylInv_weylInv (W : HermitianUpperHalfSpace I) : weylInv (weylInv W) = W := by
  ext1; simp only [val_weylInv]
  have hdet : IsUnit W.val.det := W.isHermitianUpperHalf.isUnit_det
  have hdet_neg : IsUnit (-W.val⁻¹).det := W.isHermitianUpperHalf.neg_inv.isUnit_det
  have hmul : (-W.val⁻¹) * (-W.val) = 1 := by rw [neg_mul_neg, nonsing_inv_mul W.val hdet]
  have hinv := congrArg ((-W.val⁻¹)⁻¹ * ·) hmul
  rw [← Matrix.mul_assoc, nonsing_inv_mul _ hdet_neg, Matrix.one_mul, Matrix.mul_one] at hinv
  rw [← hinv, neg_neg]

variable (I) in
/-- Weyl inversion packaged as an involutive self-equivalence of
`Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def weylInvEquiv : HermitianUpperHalfSpace I ≃ HermitianUpperHalfSpace I where
  toFun := weylInv
  invFun := weylInv
  left_inv := weylInv_weylInv
  right_inv := weylInv_weylInv

@[simp] theorem weylInvEquiv_apply (W : HermitianUpperHalfSpace I) :
    weylInvEquiv I W = weylInv W := (rfl)

variable (I) in
@[simp] theorem weylInvEquiv_symm : (weylInvEquiv I).symm = weylInvEquiv I := (rfl)

end HermitianUpperHalfSpace
end OperationsDecidableFintype

section NontrivialFintype
variable {I : Type*} [Fintype I]
namespace HermitianUpperHalfSpace

/-- On any nonempty finite index set `I`, `Matrix.HermitianUpperHalfSpace I` is nontrivial. -/
instance instNontrivial [Nonempty I] : Nontrivial (HermitianUpperHalfSpace I) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨imagOne, posRealSMul imagOne (r := 2) zero_lt_two, fun h ↦ ?_⟩
  have hii := congrArg (fun W : HermitianUpperHalfSpace I ↦ (W.val i i).im) h
  simp at hii

end HermitianUpperHalfSpace
end NontrivialFintype

section SiegelInclusion
variable {I : Type*}

/-- For symmetric `W` (`Wᵀ = W`), `W.hermitianRe` equals `(W.map Complex.re).map Complex.ofReal`. -/
theorem IsSymm.hermitianRe_eq_map_re {W : Matrix I I ℂ} (hW : W.IsSymm) :
    W.hermitianRe = (W.map Complex.re).map Complex.ofReal := by
  ext i j
  rw [hermitianRe_apply, hW.apply i j]
  apply Complex.ext <;> simp; ring

/-- For symmetric `W` (`Wᵀ = W`), `W.hermitianIm` equals `(W.map Complex.im).map Complex.ofReal`. -/
theorem IsSymm.hermitianIm_eq_map_im {W : Matrix I I ℂ} (hW : W.IsSymm) :
    W.hermitianIm = (W.map Complex.im).map Complex.ofReal := by
  ext i j
  rw [hermitianIm_apply, inv_two_mul_I, hW.apply i j]
  apply Complex.ext <;> simp; ring

section Finite
variable [Finite I]

private lemma posDef_map_ofReal_of_posDef {Y : Matrix I I ℝ} (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  cases nonempty_fintype I
  have hH : (Y.map Complex.ofReal).IsHermitian := by
    ext i j; simp [hY.isHermitian.isSymm.apply i j]
  refine PosDef.of_dotProduct_mulVec_pos hH fun z hz ↦ ?_
  let u : I → ℝ := fun i ↦ (z i).re
  let v : I → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! h
    exact hz (funext fun i ↦ Complex.ext (congrFun h.1 i) (congrFun h.2 i))
  have him : (star z ⬝ᵥ ((Y.map Complex.ofReal) *ᵥ z)).im = 0 :=
    im_star_dotProduct_mulVec_eq_zero_of_isHermitian hH z
  have hre : (star z ⬝ᵥ ((Y.map Complex.ofReal) *ᵥ z)).re = u ⬝ᵥ (Y *ᵥ u) + v ⬝ᵥ (Y *ᵥ v) := by
    simp only [u, v, dotProduct, mulVec, map_apply, Pi.star_apply, Complex.star_def,
      Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpos : 0 < (star z ⬝ᵥ ((Y.map Complex.ofReal) *ᵥ z)).re := by
    rw [hre]
    rcases huv with hu | hv
    · exact add_pos_of_pos_of_nonneg (hY.dotProduct_mulVec_pos hu)
        (hY.posSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos (hY.posSemidef.dotProduct_mulVec_nonneg u)
        (hY.dotProduct_mulVec_pos hv)
  exact RCLike.pos_iff.mpr ⟨hpos, him⟩

/-- Every matrix in the Siegel upper half-space belongs to the Type $\mathrm{I}$ Hermitian upper
half-space. -/
theorem IsSiegelUpperHalf.isHermitianUpperHalf {W : Matrix I I ℂ} (hW : W.IsSiegelUpperHalf) :
    W.IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hW.isSymm.hermitianIm_eq_map_im]
  exact posDef_map_ofReal_of_posDef hW.posDef_im

variable (I) in
/-- Set-level inclusion `siegelUpperHalfSpace I ⊆ hermitianUpperHalfSpace I`. -/
theorem siegelUpperHalfSpace_subset_hermitianUpperHalfSpace :
    siegelUpperHalfSpace I ⊆ hermitianUpperHalfSpace I :=
  fun _ hW ↦
    mem_hermitianUpperHalfSpace_iff.mpr (mem_siegelUpperHalfSpace_iff.mp hW).isHermitianUpperHalf

end Finite

section Fintype
variable [Fintype I]

/-- Bundled inclusion of `Matrix.SiegelUpperHalfSpace I` into `Matrix.HermitianUpperHalfSpace I`. -/
def SiegelUpperHalfSpace.toHermitianUpperHalfSpace (τ : SiegelUpperHalfSpace I) :
    HermitianUpperHalfSpace I :=
  HermitianUpperHalfSpace.ofIsHermitianUpperHalf τ.isSiegelUpperHalf.isHermitianUpperHalf

/-- Unfolding identity for `SiegelUpperHalfSpace.toHermitianUpperHalfSpace`. -/
theorem SiegelUpperHalfSpace.toHermitianUpperHalfSpace_def (τ : SiegelUpperHalfSpace I) :
    τ.toHermitianUpperHalfSpace =
      HermitianUpperHalfSpace.ofIsHermitianUpperHalf τ.isSiegelUpperHalf.isHermitianUpperHalf :=
  (rfl)

@[simp, grind =] theorem SiegelUpperHalfSpace.val_toHermitianUpperHalfSpace
    (τ : SiegelUpperHalfSpace I) : τ.toHermitianUpperHalfSpace.val = τ.val := (rfl)

/-- The bundled inclusion `SiegelUpperHalfSpace.toHermitianUpperHalfSpace` is injective. -/
theorem SiegelUpperHalfSpace.toHermitianUpperHalfSpace_injective :
    Function.Injective (SiegelUpperHalfSpace.toHermitianUpperHalfSpace (I := I)) :=
  fun _ _ h ↦ SiegelUpperHalfSpace.ext (congrArg HermitianUpperHalfSpace.val h)

end Fintype
end SiegelInclusion

section StrictSiegelWitness

/-- Explicit `2 × 2` matrix $\begin{psmallmatrix} i & i \\ -i & i \end{psmallmatrix}$ belonging to
the Type $\mathrm{I}$ Hermitian upper half-space (`hermitianIm = 1`) while failing symmetry. -/
def nonSymmHermitianUpperHalfWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then Complex.I else if i = 0 then Complex.I else -Complex.I

/-- Unfolding identity for `Matrix.nonSymmHermitianUpperHalfWitness`. -/
theorem nonSymmHermitianUpperHalfWitness_def :
    nonSymmHermitianUpperHalfWitness =
      Matrix.of fun i j ↦ if i = j then Complex.I else if i = 0 then Complex.I else -Complex.I :=
  (rfl)

@[simp] theorem hermitianIm_nonSymmHermitianUpperHalfWitness :
    nonSymmHermitianUpperHalfWitness.hermitianIm = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [nonSymmHermitianUpperHalfWitness, hermitianIm_apply]
  · linear_combination -Complex.I_sq
  · linear_combination -Complex.I_sq

/-- `nonSymmHermitianUpperHalfWitness` belongs to the Type $\mathrm{I}$ Hermitian upper
half-space. -/
theorem isHermitianUpperHalf_nonSymmHermitianUpperHalfWitness :
    nonSymmHermitianUpperHalfWitness.IsHermitianUpperHalf := by
  rw [isHermitianUpperHalf_iff, hermitianIm_nonSymmHermitianUpperHalfWitness]; exact PosDef.one

/-- `nonSymmHermitianUpperHalfWitness` is not symmetric (`Wᵀ ≠ W`). -/
theorem not_isSymm_nonSymmHermitianUpperHalfWitness :
    ¬ nonSymmHermitianUpperHalfWitness.IsSymm := by
  intro h; have h01 := congrArg Complex.im (h.apply 0 1)
  simp [nonSymmHermitianUpperHalfWitness] at h01
  norm_num at h01

/-- `nonSymmHermitianUpperHalfWitness` does not belong to `siegelUpperHalfSpace (Fin 2)`. -/
theorem not_isSiegelUpperHalf_nonSymmHermitianUpperHalfWitness :
    ¬ nonSymmHermitianUpperHalfWitness.IsSiegelUpperHalf :=
  fun h ↦ not_isSymm_nonSymmHermitianUpperHalfWitness h.isSymm

/-- For every finite index type `I` with at least two distinct elements (`[Nontrivial I]`), the
inclusion `siegelUpperHalfSpace I ⊂ hermitianUpperHalfSpace I` is strict. -/
theorem siegelUpperHalfSpace_ssubset_hermitianUpperHalfSpace (I : Type*) [Finite I]
    [Nontrivial I] : siegelUpperHalfSpace I ⊂ hermitianUpperHalfSpace I := by
  classical
  cases nonempty_fintype I
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨siegelUpperHalfSpace_subset_hermitianUpperHalfSpace I, fun heq ↦ ?_⟩
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne I
  let H : Matrix I I ℂ := Matrix.of fun i j ↦
    if i = i₀ ∧ j = i₁ then Complex.I else if i = i₁ ∧ j = i₀ then -Complex.I else 0
  have hH : H.IsHermitian := by
    ext i j
    by_cases h1 : i = i₀ ∧ j = i₁
    · rcases h1 with ⟨rfl, rfl⟩; simp [H, hne.symm]
    · by_cases h2 : i = i₁ ∧ j = i₀
      · rcases h2 with ⟨rfl, rfl⟩; simp [H, hne]
      · have h1' : ¬ (j = i₀ ∧ i = i₁) := fun ⟨hj, hi⟩ ↦ h2 ⟨hi, hj⟩
        have h2' : ¬ (j = i₁ ∧ i = i₀) := fun ⟨hj, hi⟩ ↦ h1 ⟨hi, hj⟩
        simp [H, h1, h2, h1', h2']
  let W : Matrix I I ℂ := Complex.I • 1 + H
  have hW_mem : W ∈ hermitianUpperHalfSpace I :=
    mem_hermitianUpperHalfSpace_iff.mpr (IsHermitianUpperHalf.I_smul_one.add_of_isHermitian hH)
  rw [← heq, mem_siegelUpperHalfSpace_iff] at hW_mem
  have hsym := congrArg Complex.im (hW_mem.isSymm.apply i₀ i₁)
  simp [W, H, hne, hne.symm] at hsym
  norm_num at hsym

end StrictSiegelWitness

/-! ### Part 4: Cayley Equivalence and Split Skew-Unitary `U(I, I)` Action -/

section CayleyTransform
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For every `W` in the Hermitian upper half-space, `W + Complex.I • 1` is invertible. -/
theorem IsHermitianUpperHalf.isUnit_add_I_smul_one {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : IsUnit (W + Complex.I • 1) :=
  hW.add_I_smul_one.isUnit

/-- Forward Cayley transform `W ↦ (W - Complex.I • 1) * (W + Complex.I • 1)⁻¹`. -/
noncomputable def cayleyToBall (W : Matrix I I ℂ) : Matrix I I ℂ :=
  (W - Complex.I • 1) * (W + Complex.I • 1)⁻¹

/-- Unfolding identity for `Matrix.cayleyToBall`. -/
theorem cayleyToBall_def (W : Matrix I I ℂ) :
    cayleyToBall W = (W - Complex.I • 1) * (W + Complex.I • 1)⁻¹ := (rfl)

@[simp] theorem cayleyToBall_I_smul_one :
    cayleyToBall (Complex.I • (1 : Matrix I I ℂ)) = 0 := by simp [cayleyToBall_def]

/-- Inverse Cayley transform `Z ↦ Complex.I • ((1 + Z) * (1 - Z)⁻¹)`. -/
noncomputable def cayleyFromBall (Z : Matrix I I ℂ) : Matrix I I ℂ :=
  Complex.I • ((1 + Z) * (1 - Z)⁻¹)

/-- Unfolding identity for `Matrix.cayleyFromBall`. -/
theorem cayleyFromBall_def (Z : Matrix I I ℂ) :
    cayleyFromBall Z = Complex.I • ((1 + Z) * (1 - Z)⁻¹) := (rfl)

@[simp] theorem cayleyFromBall_zero : cayleyFromBall (0 : Matrix I I ℂ) = Complex.I • 1 := by
  simp [cayleyFromBall_def]

/-- Cayley defect identity when `W + Complex.I • 1` is invertible:
`1 - (cayleyToBall W)ᴴ * cayleyToBall W` equals
`4 • (((W + i • 1)⁻¹)ᴴ * W.hermitianIm * (W + i • 1)⁻¹)`. -/
theorem one_sub_conjTranspose_cayleyToBall_mul {W : Matrix I I ℂ}
    (hU : IsUnit (W + Complex.I • 1)) :
    1 - (cayleyToBall W)ᴴ * cayleyToBall W =
      (4 : ℂ) • (((W + Complex.I • 1)⁻¹)ᴴ * W.hermitianIm * (W + Complex.I • 1)⁻¹) := by
  let P : Matrix I I ℂ := W + Complex.I • 1
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hU
  have h1 : (1 : Matrix I I ℂ) = (P⁻¹)ᴴ * Pᴴ * P * P⁻¹ := by
    have hP1 : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
    calc (1 : Matrix I I ℂ) = (P * P⁻¹)ᴴ * (P * P⁻¹) := by
            rw [hP1, conjTranspose_one, Matrix.mul_one]
      _ = (P⁻¹)ᴴ * Pᴴ * P * P⁻¹ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hZ : (cayleyToBall W)ᴴ * cayleyToBall W =
      (P⁻¹)ᴴ * (W - Complex.I • 1)ᴴ * (W - Complex.I • 1) * P⁻¹ := by
    simp only [cayleyToBall_def, P, conjTranspose_mul, Matrix.mul_assoc]
  have hmid : Pᴴ * P - (W - Complex.I • 1)ᴴ * (W - Complex.I • 1) = (4 : ℂ) • W.hermitianIm := by
    have hexp : Pᴴ * P - (W - Complex.I • 1)ᴴ * (W - Complex.I • 1) =
        (-2 * Complex.I) • (W - Wᴴ) := by
      simp only [P, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_sub, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    rw [hexp, sub_conjTranspose_eq_two_I_smul_hermitianIm, smul_smul]
    congr 1
    linear_combination -4 * Complex.I_sq
  calc
    1 - (cayleyToBall W)ᴴ * cayleyToBall W
      = (P⁻¹)ᴴ * Pᴴ * P * P⁻¹ -
          (P⁻¹)ᴴ * (W - Complex.I • 1)ᴴ * (W - Complex.I • 1) * P⁻¹ := by
          nth_rw 1 [h1]; rw [hZ]
    _ = (P⁻¹)ᴴ * (Pᴴ * P - (W - Complex.I • 1)ᴴ * (W - Complex.I • 1)) * P⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (4 : ℂ) • (((W + Complex.I • 1)⁻¹)ᴴ * W.hermitianIm * (W + Complex.I • 1)⁻¹) := by
          rw [hmid, Matrix.mul_smul, Matrix.smul_mul]

/-- For every `W` in the Hermitian upper half-space, `cayleyToBall W` lies in the contractive
square matrix ball `{Z | (1 - Zᴴ * Z).PosDef}`. -/
theorem IsHermitianUpperHalf.posDef_one_sub_conjTranspose_cayleyToBall_mul {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) :
    (1 - (cayleyToBall W)ᴴ * cayleyToBall W).PosDef := by
  have hU : IsUnit (W + Complex.I • 1) := hW.isUnit_add_I_smul_one
  have hU_inv : IsUnit (W + Complex.I • 1)⁻¹ := isUnit_nonsing_inv_iff.mpr hU
  rw [one_sub_conjTranspose_cayleyToBall_mul hU, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    Complex.coe_smul]
  exact (hW.posDef_hermitianIm.conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hU_inv)).smul (by positivity)

/-- Every contractive matrix `Z` satisfying `(1 - Zᴴ * Z).PosDef` has invertible `1 - Z`. -/
theorem isUnit_one_sub_of_posDef_one_sub_conjTranspose_mul {Z : Matrix I I ℂ}
    (hZ : (1 - Zᴴ * Z).PosDef) : IsUnit (1 - Z) := by
  refine mulVec_injective_iff_isUnit.mp fun v₁ v₂ hv ↦ ?_
  by_contra hne
  let v : I → ℂ := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hZv : Z *ᵥ v = v := by
    have h0 : (1 - Z) *ᵥ v = 0 := by rw [mulVec_sub, hv, sub_self]
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
    exact h0.symm
  have hquad : star v ⬝ᵥ ((1 - Zᴴ * Z) *ᵥ v) = 0 := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hZv, dotProduct_sub]
    have hstar : star v ⬝ᵥ (Zᴴ *ᵥ v) = star (Z *ᵥ v) ⬝ᵥ v := by
      rw [star_mulVec, dotProduct_mulVec]
    rw [hstar, hZv, sub_self]
  have hpos := re_star_dotProduct_pos_of_posDef hZ hv_ne
  rw [hquad, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Hermitian imaginary part of `cayleyFromBall Z` whenever `1 - Z` is invertible:
`(cayleyFromBall Z).hermitianIm = ((1 - Z)⁻¹)ᴴ * (1 - Zᴴ * Z) * (1 - Z)⁻¹`. -/
theorem hermitianIm_cayleyFromBall {Z : Matrix I I ℂ} (hU : IsUnit (1 - Z)) :
    (cayleyFromBall Z).hermitianIm = ((1 - Z)⁻¹)ᴴ * (1 - Zᴴ * Z) * (1 - Z)⁻¹ := by
  let Q : Matrix I I ℂ := 1 - Z
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hU
  have hQ_mul_inv : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdet
  have hQ_inv_conj : (Q⁻¹)ᴴ * Qᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hQ_mul_inv
  have hdiff : cayleyFromBall Z - (cayleyFromBall Z)ᴴ =
      (2 * Complex.I) • ((Q⁻¹)ᴴ * (1 - Zᴴ * Z) * Q⁻¹) := by
    have hL : (1 + Z) * Q⁻¹ = (Q⁻¹)ᴴ * (Qᴴ * (1 + Z)) * Q⁻¹ := by
      rw [← Matrix.mul_assoc (Q⁻¹)ᴴ, hQ_inv_conj, Matrix.one_mul]
    have hR : (Q⁻¹)ᴴ * (1 + Z)ᴴ = (Q⁻¹)ᴴ * ((1 + Z)ᴴ * Q) * Q⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (1 + Z)ᴴ, hQ_mul_inv, Matrix.mul_one]
    have hsum : Qᴴ * (1 + Z) + (1 + Z)ᴴ * Q = (2 : ℂ) • (1 - Zᴴ * Z) := by
      simp only [Q, conjTranspose_sub, conjTranspose_add, conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [cayleyFromBall_def, conjTranspose_smul, conjTranspose_mul, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add, ← smul_add, hL, hR, ← Matrix.add_mul,
      ← Matrix.mul_add, hsum, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm Complex.I 2]
  rw [hermitianIm_def, hdiff, smul_smul, inv_mul_cancel₀ two_mul_I_ne_zero, one_smul]

/-- For every `Z` satisfying `(1 - Zᴴ * Z).PosDef`, `cayleyFromBall Z` belongs to the Type
$\mathrm{I}$ Hermitian upper half-space. -/
theorem isHermitianUpperHalf_cayleyFromBall {Z : Matrix I I ℂ} (hZ : (1 - Zᴴ * Z).PosDef) :
    (cayleyFromBall Z).IsHermitianUpperHalf := by
  have hU : IsUnit (1 - Z) := isUnit_one_sub_of_posDef_one_sub_conjTranspose_mul hZ
  have hU_inv : IsUnit (1 - Z)⁻¹ := isUnit_nonsing_inv_iff.mpr hU
  rw [isHermitianUpperHalf_iff, hermitianIm_cayleyFromBall hU]
  exact hZ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hU_inv)

/-- Left-inverse Cayley identity whenever `W + Complex.I • 1` is invertible. -/
theorem cayleyFromBall_cayleyToBall_of_isUnit {W : Matrix I I ℂ}
    (hU : IsUnit (W + Complex.I • 1)) : cayleyFromBall (cayleyToBall W) = W := by
  let P : Matrix I I ℂ := W + Complex.I • 1
  have hdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hU
  have hP1 : P * P⁻¹ = 1 := mul_nonsing_inv P hdet
  have hP2 : P⁻¹ * P = 1 := nonsing_inv_mul P hdet
  have h1sub : 1 - cayleyToBall W = (2 * Complex.I) • P⁻¹ := by
    have hdiff : P - (W - Complex.I • 1) = (2 * Complex.I) • (1 : Matrix I I ℂ) := by
      ext i j
      simp only [P, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc 1 - cayleyToBall W = P * P⁻¹ - (W - Complex.I • 1) * P⁻¹ := by rw [hP1, cayleyToBall_def]
      _ = (P - (W - Complex.I • 1)) * P⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 * Complex.I) • P⁻¹ := by rw [hdiff, Matrix.smul_mul, Matrix.one_mul]
  have h1add : 1 + cayleyToBall W = (2 : ℂ) • (W * P⁻¹) := by
    have hsum : P + (W - Complex.I • 1) = (2 : ℂ) • W := by
      ext i j
      simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc 1 + cayleyToBall W = P * P⁻¹ + (W - Complex.I • 1) * P⁻¹ := by rw [hP1, cayleyToBall_def]
      _ = (P + (W - Complex.I • 1)) * P⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = (2 : ℂ) • (W * P⁻¹) := by rw [hsum, Matrix.smul_mul]
  have hinv : ((2 * Complex.I) • P⁻¹)⁻¹ = (2 * Complex.I)⁻¹ • P := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_mul_I_ne_zero, one_smul,
      hP1]
  rw [cayleyFromBall_def, h1add, h1sub, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    smul_smul, Matrix.mul_assoc, hP2, Matrix.mul_one]
  have hscalar : Complex.I * 2 * (2 * Complex.I)⁻¹ = 1 := by
    calc Complex.I * 2 * (2 * Complex.I)⁻¹ = (2 * Complex.I) * (2 * Complex.I)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ two_mul_I_ne_zero
  rw [hscalar, one_smul]

/-- Left-inverse Cayley identity on the Hermitian upper half-space. -/
theorem IsHermitianUpperHalf.cayleyFromBall_cayleyToBall {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : cayleyFromBall (cayleyToBall W) = W :=
  cayleyFromBall_cayleyToBall_of_isUnit hW.isUnit_add_I_smul_one

/-- Right-inverse Cayley identity whenever `1 - Z` is invertible. -/
theorem cayleyToBall_cayleyFromBall_of_isUnit {Z : Matrix I I ℂ} (hU : IsUnit (1 - Z)) :
    cayleyToBall (cayleyFromBall Z) = Z := by
  let Q : Matrix I I ℂ := 1 - Z
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hU
  have hQ1 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdet
  have hQ2 : Q⁻¹ * Q = 1 := nonsing_inv_mul Q hdet
  have hadd : cayleyFromBall Z + Complex.I • 1 = (2 * Complex.I) • Q⁻¹ := by
    have hsum : (1 + Z) + Q = (2 : ℂ) • (1 : Matrix I I ℂ) := by
      ext i j
      simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc cayleyFromBall Z + Complex.I • 1
        = Complex.I • ((1 + Z) * Q⁻¹) + Complex.I • (Q * Q⁻¹) := by rw [cayleyFromBall_def, hQ1]
      _ = Complex.I • (((1 + Z) + Q) * Q⁻¹) := by rw [← smul_add, ← Matrix.add_mul]
      _ = (2 * Complex.I) • Q⁻¹ := by
          rw [hsum, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm Complex.I 2]
  have hsub : cayleyFromBall Z - Complex.I • 1 = (2 * Complex.I) • (Z * Q⁻¹) := by
    have hdiff : (1 + Z) - Q = (2 : ℂ) • Z := by
      ext i j
      simp only [Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    calc cayleyFromBall Z - Complex.I • 1
        = Complex.I • ((1 + Z) * Q⁻¹) - Complex.I • (Q * Q⁻¹) := by rw [cayleyFromBall_def, hQ1]
      _ = Complex.I • (((1 + Z) - Q) * Q⁻¹) := by rw [← smul_sub, ← Matrix.sub_mul]
      _ = (2 * Complex.I) • (Z * Q⁻¹) := by
          rw [hdiff, Matrix.smul_mul, smul_smul, mul_comm Complex.I 2]
  have hinv : ((2 * Complex.I) • Q⁻¹)⁻¹ = (2 * Complex.I)⁻¹ • Q := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_mul_I_ne_zero, one_smul,
      hQ1]
  rw [cayleyToBall_def, hsub, hadd, hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ two_mul_I_ne_zero, one_smul, Matrix.mul_assoc, hQ2, Matrix.mul_one]

/-- Right-inverse Cayley identity on `{Z | (1 - Zᴴ * Z).PosDef}`. -/
theorem cayleyToBall_cayleyFromBall {Z : Matrix I I ℂ} (hZ : (1 - Zᴴ * Z).PosDef) :
    cayleyToBall (cayleyFromBall Z) = Z :=
  cayleyToBall_cayleyFromBall_of_isUnit (isUnit_one_sub_of_posDef_one_sub_conjTranspose_mul hZ)

namespace HermitianUpperHalfSpace

variable (I) in
/-- Bundled Cayley equivalence between `Matrix.HermitianUpperHalfSpace I` and the contractive
square matrix ball `{Z : Matrix I I ℂ // (1 - Zᴴ * Z).PosDef}`. -/
noncomputable def cayleyEquiv :
    HermitianUpperHalfSpace I ≃ {Z : Matrix I I ℂ // (1 - Zᴴ * Z).PosDef} where
  toFun W :=
    ⟨cayleyToBall W.val, W.isHermitianUpperHalf.posDef_one_sub_conjTranspose_cayleyToBall_mul⟩
  invFun Z := ofIsHermitianUpperHalf (isHermitianUpperHalf_cayleyFromBall Z.2)
  left_inv W := HermitianUpperHalfSpace.ext W.isHermitianUpperHalf.cayleyFromBall_cayleyToBall
  right_inv Z := Subtype.ext (cayleyToBall_cayleyFromBall Z.2)

@[simp, grind =] theorem val_cayleyEquiv_apply (W : HermitianUpperHalfSpace I) :
    (cayleyEquiv I W).1 = cayleyToBall W.val := (rfl)

@[simp, grind =] theorem val_cayleyEquiv_symm_apply
    (Z : {Z : Matrix I I ℂ // (1 - Zᴴ * Z).PosDef}) :
    ((cayleyEquiv I).symm Z).val = cayleyFromBall Z.1 := (rfl)

end HermitianUpperHalfSpace
end CayleyTransform

section CayleyMatrixBallBridge

/-- Bridge to `Complex.matrixBall n n`: for `W : Matrix (Fin n) (Fin n) ℂ` in the Hermitian upper
half-space, `(Complex.toMatrix n n).symm (cayleyToBall W)` belongs to `Complex.matrixBall n n`. -/
theorem IsHermitianUpperHalf.toMatrix_symm_cayleyToBall_mem_matrixBall {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitianUpperHalf) :
    (Complex.toMatrix n n).symm (cayleyToBall W) ∈ Complex.matrixBall n n := by
  rw [Complex.mem_matrixBall_iff_posDef_conjTranspose_mul, Complex.toMatrix_toMatrix_symm]
  exact hW.posDef_one_sub_conjTranspose_cayleyToBall_mul

/-- Bridge from `Complex.matrixBall n n`: for `Z ∈ Complex.matrixBall n n`,
`cayleyFromBall (Complex.toMatrix n n Z)` belongs to the Hermitian upper half-space. -/
theorem isHermitianUpperHalf_cayleyFromBall_toMatrix {n : ℕ}
    {Z : EuclideanSpace ℂ (Fin n × Fin n)} (hZ : Z ∈ Complex.matrixBall n n) :
    (cayleyFromBall (Complex.toMatrix n n Z)).IsHermitianUpperHalf :=
  isHermitianUpperHalf_cayleyFromBall (Complex.mem_matrixBall_iff_posDef_conjTranspose_mul.mp hZ)

/-- Sharp characterization of `IsHermitianUpperHalf` on `Fin n` via `Complex.matrixBall n n`. -/
theorem isHermitianUpperHalf_iff_isUnit_and_mem_matrixBall {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} :
    W.IsHermitianUpperHalf ↔
      IsUnit (W + Complex.I • 1) ∧
        (Complex.toMatrix n n).symm (cayleyToBall W) ∈ Complex.matrixBall n n := by
  refine ⟨fun hW ↦ ⟨hW.isUnit_add_I_smul_one, hW.toMatrix_symm_cayleyToBall_mem_matrixBall⟩,
    fun ⟨hU, hmem⟩ ↦ ?_⟩
  rw [Complex.mem_matrixBall_iff_posDef_conjTranspose_mul, Complex.toMatrix_toMatrix_symm] at hmem
  rw [← cayleyFromBall_cayleyToBall_of_isUnit hU]
  exact isHermitianUpperHalf_cayleyFromBall hmem

/-- Bundled Cayley equivalence between `Matrix.HermitianUpperHalfSpace (Fin n)` and
`Complex.matrixBall n n`. -/
noncomputable def HermitianUpperHalfSpace.matrixBallEquiv (n : ℕ) :
    HermitianUpperHalfSpace (Fin n) ≃ Complex.matrixBall n n where
  toFun W := ⟨(Complex.toMatrix n n).symm (cayleyToBall W.val),
    W.isHermitianUpperHalf.toMatrix_symm_cayleyToBall_mem_matrixBall⟩
  invFun Z := HermitianUpperHalfSpace.ofIsHermitianUpperHalf
    (isHermitianUpperHalf_cayleyFromBall_toMatrix Z.2)
  left_inv W := HermitianUpperHalfSpace.ext <| by
    dsimp only
    rw [HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf, Complex.toMatrix_toMatrix_symm,
      W.isHermitianUpperHalf.cayleyFromBall_cayleyToBall]
  right_inv Z := Subtype.ext <| by
    have hZ : (1 - (Complex.toMatrix n n Z.1)ᴴ * Complex.toMatrix n n Z.1).PosDef :=
      Complex.mem_matrixBall_iff_posDef_conjTranspose_mul.mp Z.2
    dsimp only
    rw [HermitianUpperHalfSpace.val_ofIsHermitianUpperHalf, cayleyToBall_cayleyFromBall hZ,
      Complex.toMatrix_symm_toMatrix]

@[simp, grind =] theorem HermitianUpperHalfSpace.val_matrixBallEquiv_apply (n : ℕ)
    (W : HermitianUpperHalfSpace (Fin n)) :
    (HermitianUpperHalfSpace.matrixBallEquiv n W).1 =
      (Complex.toMatrix n n).symm (cayleyToBall W.val) := (rfl)

@[simp, grind =] theorem HermitianUpperHalfSpace.val_matrixBallEquiv_symm_apply (n : ℕ)
    (Z : Complex.matrixBall n n) :
    ((HermitianUpperHalfSpace.matrixBallEquiv n).symm Z).val =
      cayleyFromBall (Complex.toMatrix n n Z.1) := (rfl)

end CayleyMatrixBallBridge

section SplitSkewUnitaryAction
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Fractional linear action `(A * W + B) * (C * W + D)⁻¹` of `g : Matrix (I ⊕ I) (I ⊕ I) ℂ` on
`W : Matrix I I ℂ`. -/
noncomputable def splitUnitaryAct (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (W : Matrix I I ℂ) :
    Matrix I I ℂ :=
  (g.toBlocks₁₁ * W + g.toBlocks₁₂) * (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹

/-- Unfolding identity for `Matrix.splitUnitaryAct`. -/
theorem splitUnitaryAct_def (g : Matrix (I ⊕ I) (I ⊕ I) ℂ) (W : Matrix I I ℂ) :
    splitUnitaryAct g W =
      (g.toBlocks₁₁ * W + g.toBlocks₁₂) * (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹ := (rfl)

@[simp, grind =] theorem splitUnitaryAct_fromBlocks (A B C D W : Matrix I I ℂ) :
    splitUnitaryAct (Matrix.fromBlocks A B C D) W = (A * W + B) * (C * W + D)⁻¹ := (rfl)

/-- Sesquilinear block relation for split skew-unitary matrices `g ∈ U(I, I)`:
`(C W + D)ᴴ * (A W + B) - (A W + B)ᴴ * (C W + D) = (2 * Complex.I) • W.hermitianIm`. -/
theorem IsSplitSkewUnitary.conjTranspose_mul_sub_mul_eq_two_I_hermitianIm
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g)
    (W : Matrix I I ℂ) :
    (g.toBlocks₂₁ * W + g.toBlocks₂₂)ᴴ * (g.toBlocks₁₁ * W + g.toBlocks₁₂) -
        (g.toBlocks₁₁ * W + g.toBlocks₁₂)ᴴ * (g.toBlocks₂₁ * W + g.toBlocks₂₂) =
      (2 * Complex.I) • W.hermitianIm := by
  let A := g.toBlocks₁₁; let B := g.toBlocks₁₂; let C := g.toBlocks₂₁; let D := g.toBlocks₂₂
  have hblocks : PaperLib.Matrix.IsSplitSkewUnitary (Matrix.fromBlocks A B C D) := by
    simpa [A, B, C, D, fromBlocks_toBlocks] using hg
  obtain ⟨hCA, hDB, hAD⟩ := PaperLib.Matrix.isSplitSkewUnitary_fromBlocks_iff.mp hblocks
  have hDA : Dᴴ * A - Bᴴ * C = 1 := by
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose hAD
  have hCB : Cᴴ * B - Aᴴ * D = -1 := by rw [← neg_sub, hAD]
  calc
    (C * W + D)ᴴ * (A * W + B) - (A * W + B)ᴴ * (C * W + D)
      = Wᴴ * (Cᴴ * A - Aᴴ * C) * W + Wᴴ * (Cᴴ * B - Aᴴ * D) +
          (Dᴴ * A - Bᴴ * C) * W + (Dᴴ * B - Bᴴ * D) := by
            simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
              Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = W - Wᴴ := by
          rw [sub_eq_zero.mpr hCA, sub_eq_zero.mpr hDB, hCB, hDA]
          simp [sub_eq_add_neg, add_comm]
    _ = (2 * Complex.I) • W.hermitianIm := sub_conjTranspose_eq_two_I_smul_hermitianIm W

/-- For `g ∈ U(I, I)` and `W` in the Hermitian upper half-space, left multiplication by
`g.toBlocks₂₁ * W + g.toBlocks₂₂` is injective on `I → ℂ`. -/
theorem IsSplitSkewUnitary.mulVec_injective_toBlocks₂₁_mul_add_toBlocks₂₂
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g) {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) :
    Function.Injective (g.toBlocks₂₁ * W + g.toBlocks₂₂).mulVec := by
  let P := g.toBlocks₁₁ * W + g.toBlocks₁₂; let Q := g.toBlocks₂₁ * W + g.toBlocks₂₂
  intro v₁ v₂ hv; by_contra hne
  let v := v₁ - v₂
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hQv : Q *ᵥ v = 0 := by rw [mulVec_sub, hv, sub_self]
  have hid := congrArg (fun M ↦ star v ⬝ᵥ (M *ᵥ v))
    (IsSplitSkewUnitary.conjTranspose_mul_sub_mul_eq_two_I_hermitianIm hg W)
  have hLHS : star v ⬝ᵥ ((Qᴴ * P - Pᴴ * Q) *ᵥ v) = 0 := by
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hQv, mulVec_zero, sub_zero]
    have hadj : star v ⬝ᵥ (Qᴴ *ᵥ (P *ᵥ v)) = star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
      rw [star_mulVec, dotProduct_mulVec]
    rw [hadj, hQv, star_zero, zero_dotProduct]
  rw [hLHS, smul_mulVec_eq, dotProduct_smul, smul_eq_mul,
    eq_comm, mul_eq_zero_iff_left two_mul_I_ne_zero] at hid
  have hpos := re_star_dotProduct_pos_of_posDef hW.posDef_hermitianIm hv_ne
  rw [hid, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For `g ∈ U(I, I)` and `W` in the Hermitian upper half-space, `g.toBlocks₂₁ * W + g.toBlocks₂₂`
is invertible (`IsUnit`). -/
theorem IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g) {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : IsUnit (g.toBlocks₂₁ * W + g.toBlocks₂₂) :=
  mulVec_injective_iff_isUnit.mp
    (IsSplitSkewUnitary.mulVec_injective_toBlocks₂₁_mul_add_toBlocks₂₂ hg hW)

/-- Imaginary-part transformation law for `splitUnitaryAct g W` whenever `g ∈ U(I, I)` and
`g.toBlocks₂₁ * W + g.toBlocks₂₂` is invertible. -/
theorem IsSplitSkewUnitary.hermitianIm_splitUnitaryAct_of_isUnit
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g) {W : Matrix I I ℂ}
    (hU : IsUnit (g.toBlocks₂₁ * W + g.toBlocks₂₂)) :
    (splitUnitaryAct g W).hermitianIm =
      ((g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹)ᴴ * W.hermitianIm *
        (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹ := by
  let P := g.toBlocks₁₁ * W + g.toBlocks₁₂; let Q := g.toBlocks₂₁ * W + g.toBlocks₂₂
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hU
  have hQ1 : Q * Q⁻¹ = 1 := mul_nonsing_inv Q hdet
  have hQ2 : (Q⁻¹)ᴴ * Qᴴ = 1 := by
    simpa only [conjTranspose_mul, conjTranspose_one] using congrArg conjTranspose hQ1
  have hdiff : P * Q⁻¹ - (P * Q⁻¹)ᴴ = (2 * Complex.I) • ((Q⁻¹)ᴴ * W.hermitianIm * Q⁻¹) := by
    calc P * Q⁻¹ - (P * Q⁻¹)ᴴ
        = ((Q⁻¹)ᴴ * Qᴴ) * P * Q⁻¹ - (Q⁻¹)ᴴ * Pᴴ * (Q * Q⁻¹) := by
            rw [hQ2, hQ1, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul]
      _ = (Q⁻¹)ᴴ * (Qᴴ * P - Pᴴ * Q) * Q⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (2 * Complex.I) • ((Q⁻¹)ᴴ * W.hermitianIm * Q⁻¹) := by
            rw [IsSplitSkewUnitary.conjTranspose_mul_sub_mul_eq_two_I_hermitianIm hg W,
              Matrix.mul_smul, Matrix.smul_mul]
  rw [splitUnitaryAct_def, show (g.toBlocks₁₁ * W + g.toBlocks₁₂) *
      (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹ = P * Q⁻¹ from rfl,
    hermitianIm_def, hdiff, smul_smul, inv_mul_cancel₀ two_mul_I_ne_zero, one_smul]

/-- Imaginary-part transformation law for `splitUnitaryAct g W` on the Hermitian upper
half-space. -/
theorem IsSplitSkewUnitary.hermitianIm_splitUnitaryAct
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g) {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) :
    (splitUnitaryAct g W).hermitianIm =
      ((g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹)ᴴ * W.hermitianIm *
        (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹ :=
  IsSplitSkewUnitary.hermitianIm_splitUnitaryAct_of_isUnit hg
    (IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂ hg hW)

/-- Every split skew-unitary matrix `g ∈ U(I, I)` preserves the Type $\mathrm{I}$ Hermitian upper
half-space under `splitUnitaryAct`. -/
theorem IsSplitSkewUnitary.isHermitianUpperHalf_splitUnitaryAct
    {g : Matrix (I ⊕ I) (I ⊕ I) ℂ} (hg : PaperLib.Matrix.IsSplitSkewUnitary g) {W : Matrix I I ℂ}
    (hW : W.IsHermitianUpperHalf) : (splitUnitaryAct g W).IsHermitianUpperHalf := by
  have hU : IsUnit (g.toBlocks₂₁ * W + g.toBlocks₂₂) :=
    IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂ hg hW
  have hU_inv : IsUnit (g.toBlocks₂₁ * W + g.toBlocks₂₂)⁻¹ := isUnit_nonsing_inv_iff.mpr hU
  rw [isHermitianUpperHalf_iff, IsSplitSkewUnitary.hermitianIm_splitUnitaryAct hg hW]
  exact hW.posDef_hermitianIm.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hU_inv)

/-- Identity action law `splitUnitaryAct 1 W = W`. -/
@[simp] theorem splitUnitaryAct_one (W : Matrix I I ℂ) :
    splitUnitaryAct (1 : Matrix (I ⊕ I) (I ⊕ I) ℂ) W = W := by
  rw [← fromBlocks_one, splitUnitaryAct_fromBlocks]; simp

/-- Automorphy factor cocycle identity for `g₁ * g₂` whenever `g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂`
is invertible. -/
theorem toBlocks₂₁_mul_add_toBlocks₂₂_eq {g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {W : Matrix I I ℂ} (hU₂ : IsUnit (g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂)) :
    (g₁ * g₂).toBlocks₂₁ * W + (g₁ * g₂).toBlocks₂₂ =
      (g₁.toBlocks₂₁ * splitUnitaryAct g₂ W + g₁.toBlocks₂₂) *
        (g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂) := by
  let Q₂ := g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂
  have hdet₂ : IsUnit Q₂.det := (isUnit_iff_isUnit_det Q₂).mp hU₂
  have hinv₂ : Q₂⁻¹ * Q₂ = 1 := nonsing_inv_mul Q₂ hdet₂
  have hmul : g₁ * g₂ =
      Matrix.fromBlocks g₁.toBlocks₁₁ g₁.toBlocks₁₂ g₁.toBlocks₂₁ g₁.toBlocks₂₂ *
        Matrix.fromBlocks g₂.toBlocks₁₁ g₂.toBlocks₁₂ g₂.toBlocks₂₁ g₂.toBlocks₂₂ := by
    rw [fromBlocks_toBlocks, fromBlocks_toBlocks]
  calc (g₁ * g₂).toBlocks₂₁ * W + (g₁ * g₂).toBlocks₂₂
      = (g₁.toBlocks₂₁ * g₂.toBlocks₁₁ + g₁.toBlocks₂₂ * g₂.toBlocks₂₁) * W +
          (g₁.toBlocks₂₁ * g₂.toBlocks₁₂ + g₁.toBlocks₂₂ * g₂.toBlocks₂₂) := by
          rw [hmul, fromBlocks_multiply, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    _ = g₁.toBlocks₂₁ * (g₂.toBlocks₁₁ * W + g₂.toBlocks₁₂) + g₁.toBlocks₂₂ * Q₂ := by
          simp only [Q₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
    _ = g₁.toBlocks₂₁ * (splitUnitaryAct g₂ W * Q₂) + g₁.toBlocks₂₂ * Q₂ := by
          rw [splitUnitaryAct_def, show g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂ = Q₂ from rfl,
            Matrix.mul_assoc _ Q₂⁻¹ Q₂, hinv₂, Matrix.mul_one]
    _ = (g₁.toBlocks₂₁ * splitUnitaryAct g₂ W + g₁.toBlocks₂₂) * Q₂ := by
          rw [Matrix.add_mul, Matrix.mul_assoc]

/-- Composition law `splitUnitaryAct (g₁ * g₂) W = splitUnitaryAct g₁ (splitUnitaryAct g₂ W)`
whenever both automorphy denominators are invertible. -/
theorem splitUnitaryAct_mul_of_isUnit {g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    {W : Matrix I I ℂ} (hU₂ : IsUnit (g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂))
    (hU₁ : IsUnit (g₁.toBlocks₂₁ * splitUnitaryAct g₂ W + g₁.toBlocks₂₂)) :
    splitUnitaryAct (g₁ * g₂) W = splitUnitaryAct g₁ (splitUnitaryAct g₂ W) := by
  let Q₂ := g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂
  let Q₁ := g₁.toBlocks₂₁ * splitUnitaryAct g₂ W + g₁.toBlocks₂₂
  have hdet₂ : IsUnit Q₂.det := (isUnit_iff_isUnit_det Q₂).mp hU₂
  have hdet₁ : IsUnit Q₁.det := (isUnit_iff_isUnit_det Q₁).mp hU₁
  have hinv₂ : Q₂⁻¹ * Q₂ = 1 := nonsing_inv_mul Q₂ hdet₂
  have hnum : (g₁ * g₂).toBlocks₁₁ * W + (g₁ * g₂).toBlocks₁₂ =
      (g₁.toBlocks₁₁ * splitUnitaryAct g₂ W + g₁.toBlocks₁₂) * Q₂ := by
    have hmul : g₁ * g₂ =
        Matrix.fromBlocks g₁.toBlocks₁₁ g₁.toBlocks₁₂ g₁.toBlocks₂₁ g₁.toBlocks₂₂ *
          Matrix.fromBlocks g₂.toBlocks₁₁ g₂.toBlocks₁₂ g₂.toBlocks₂₁ g₂.toBlocks₂₂ := by
      rw [fromBlocks_toBlocks, fromBlocks_toBlocks]
    calc (g₁ * g₂).toBlocks₁₁ * W + (g₁ * g₂).toBlocks₁₂
        = (g₁.toBlocks₁₁ * g₂.toBlocks₁₁ + g₁.toBlocks₁₂ * g₂.toBlocks₂₁) * W +
            (g₁.toBlocks₁₁ * g₂.toBlocks₁₂ + g₁.toBlocks₁₂ * g₂.toBlocks₂₂) := by
            rw [hmul, fromBlocks_multiply, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂]
      _ = g₁.toBlocks₁₁ * (g₂.toBlocks₁₁ * W + g₂.toBlocks₁₂) + g₁.toBlocks₁₂ * Q₂ := by
            simp only [Q₂, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = g₁.toBlocks₁₁ * (splitUnitaryAct g₂ W * Q₂) + g₁.toBlocks₁₂ * Q₂ := by
            rw [splitUnitaryAct_def, show g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂ = Q₂ from rfl,
              Matrix.mul_assoc _ Q₂⁻¹ Q₂, hinv₂, Matrix.mul_one]
      _ = (g₁.toBlocks₁₁ * splitUnitaryAct g₂ W + g₁.toBlocks₁₂) * Q₂ := by
            rw [Matrix.add_mul, Matrix.mul_assoc]
  have hinv_prod : (Q₁ * Q₂)⁻¹ = Q₂⁻¹ * Q₁⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₁⁻¹, nonsing_inv_mul Q₁ hdet₁, Matrix.one_mul, hinv₂]
  rw [splitUnitaryAct_def, hnum, toBlocks₂₁_mul_add_toBlocks₂₂_eq hU₂,
    show (g₁.toBlocks₂₁ * splitUnitaryAct g₂ W + g₁.toBlocks₂₂) *
      (g₂.toBlocks₂₁ * W + g₂.toBlocks₂₂) = Q₁ * Q₂ from rfl,
    hinv_prod, Matrix.mul_assoc, ← Matrix.mul_assoc Q₂, mul_nonsing_inv Q₂ hdet₂, Matrix.one_mul,
    ← splitUnitaryAct_def]

/-- Covariant group action law
`splitUnitaryAct (g₁ * g₂) W = splitUnitaryAct g₁ (splitUnitaryAct g₂ W)`
for `g₁, g₂ ∈ U(I, I)` and `W` in the Hermitian upper half-space. -/
theorem IsSplitSkewUnitary.splitUnitaryAct_mul {g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hg₁ : PaperLib.Matrix.IsSplitSkewUnitary g₁) (hg₂ : PaperLib.Matrix.IsSplitSkewUnitary g₂)
    {W : Matrix I I ℂ} (hW : W.IsHermitianUpperHalf) :
    splitUnitaryAct (g₁ * g₂) W = splitUnitaryAct g₁ (splitUnitaryAct g₂ W) :=
  splitUnitaryAct_mul_of_isUnit
    (IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂ hg₂ hW)
    (IsSplitSkewUnitary.isUnit_toBlocks₂₁_mul_add_toBlocks₂₂ hg₁
      (IsSplitSkewUnitary.isHermitianUpperHalf_splitUnitaryAct hg₂ hW))

@[simp] theorem splitUnitaryAct_siegelUnipotent (B W : Matrix I I ℂ) :
    splitUnitaryAct (PaperLib.Matrix.siegelUnipotent B) W = W + B := by
  simp [PaperLib.Matrix.siegelUnipotent_def]

@[simp] theorem splitUnitaryAct_siegelLevi (a : GL I ℂ) (W : Matrix I I ℂ) :
    splitUnitaryAct (PaperLib.Matrix.siegelLevi a) W = a.val * W * a.valᴴ := by
  have hinv : ((a.val)⁻¹ᴴ)⁻¹ = a.valᴴ := by
    refine inv_eq_left_inv ?_
    rw [← conjTranspose_mul, nonsing_inv_mul a.val ((isUnit_iff_isUnit_det _).mp a.isUnit),
      conjTranspose_one]
  simp [PaperLib.Matrix.siegelLevi_def, hinv, Matrix.mul_assoc]

@[simp] theorem splitUnitaryAct_J (W : Matrix I I ℂ) :
    splitUnitaryAct (Matrix.J I ℂ) W = -W⁻¹ := by simp [Matrix.J]

namespace HermitianUpperHalfSpace

/-- Bundled fractional linear action of `g : Matrix (I ⊕ I) (I ⊕ I) ℂ`
(`hg : PaperLib.Matrix.IsSplitSkewUnitary g`) on `Matrix.HermitianUpperHalfSpace I`. -/
noncomputable def splitUnitaryAct {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hg : PaperLib.Matrix.IsSplitSkewUnitary g)
    (W : HermitianUpperHalfSpace I) : HermitianUpperHalfSpace I :=
  ofIsHermitianUpperHalf
    (IsSplitSkewUnitary.isHermitianUpperHalf_splitUnitaryAct hg W.isHermitianUpperHalf)

/-- Unfolding identity for `HermitianUpperHalfSpace.splitUnitaryAct`. -/
theorem splitUnitaryAct_def {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hg : PaperLib.Matrix.IsSplitSkewUnitary g)
    (W : HermitianUpperHalfSpace I) :
    splitUnitaryAct hg W =
      ofIsHermitianUpperHalf
        (IsSplitSkewUnitary.isHermitianUpperHalf_splitUnitaryAct hg W.isHermitianUpperHalf) :=
  (rfl)

@[simp, grind =] theorem val_splitUnitaryAct {g : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hg : PaperLib.Matrix.IsSplitSkewUnitary g) (W : HermitianUpperHalfSpace I) :
    (splitUnitaryAct hg W).val = Matrix.splitUnitaryAct g W.val := (rfl)

@[simp] theorem splitUnitaryAct_one (W : HermitianUpperHalfSpace I) :
    splitUnitaryAct PaperLib.Matrix.IsSplitSkewUnitary.one W = W :=
  HermitianUpperHalfSpace.ext (Matrix.splitUnitaryAct_one W.val)

/-- Covariant group action law on `Matrix.HermitianUpperHalfSpace I`. -/
theorem splitUnitaryAct_mul {g₁ g₂ : Matrix (I ⊕ I) (I ⊕ I) ℂ}
    (hg₁ : PaperLib.Matrix.IsSplitSkewUnitary g₁) (hg₂ : PaperLib.Matrix.IsSplitSkewUnitary g₂)
    (W : HermitianUpperHalfSpace I) :
    splitUnitaryAct (hg₁.mul hg₂) W = splitUnitaryAct hg₁ (splitUnitaryAct hg₂ W) :=
  HermitianUpperHalfSpace.ext
    (IsSplitSkewUnitary.splitUnitaryAct_mul hg₁ hg₂ W.isHermitianUpperHalf)

end HermitianUpperHalfSpace
end SplitSkewUnitaryAction

end Matrix
