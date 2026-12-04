module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regular Matrix Pencils and Generalized Sylvester Equations

This module develops regular matrix pencils, left-pseudoinverse full-rank inference, affine and
projective generalized eigenvalue spectra, and Chu's spectral solvability theorem (K.-W. E. Chu,
*Linear Algebra Appl.* **93** (1987), 93–105) for `X ↦ A * X * B - C * X * D`:

* **Regular pencils & `pinv` full rank**: `Matrix.IsAffineRegularPencil`, `Matrix.addPencilDetPoly`,
  `Matrix.isAffineRegularPencil_iff_addPencilDetPoly_ne_zero`, `Matrix.IsAffineRegularPencil.symm`,
  `Matrix.isAffineRegularPencil_comm`, `Matrix.isAffineRegularPencil_transpose`,
  `Matrix.isAffineRegularPencil_map_ofReal_iff`,
  `Matrix.rank_eq_card_of_isAffineRegularPencil_pinv_mul`,
  `Matrix.pinv_mul_self_of_isAffineRegularPencil_pinv_mul`,
  `Matrix.rank_eq_card_and_pinv_mul_self_of_isAffineRegularPencil`.
* **Generalized spectra**: `Matrix.pencilSpectrum`, `Matrix.mem_pencilSpectrum_one_left_iff`,
  `Matrix.complexPencilSpectrum`, `Matrix.ofReal_mem_complexPencilSpectrum_iff`,
  `Matrix.DisjointPencilSpectrum`,
  `Matrix.disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit`,
  `Matrix.disjointPencilSpectrum_iff_disjoint_pencilSpectrum_of_isUnit_left`,
  `Matrix.disjointPencilSpectrum_iff_disjoint_pencilSpectrum_of_isUnit_right`.
* **Generalized Sylvester operator & Chu's theorem**: `Matrix.genSylvesterMap`,
  `Matrix.vec_genSylvesterMap`, `Matrix.bijective_genSylvesterMap_iff_isUnit_kronecker`,
  `Matrix.bijective_genSylvesterMap_map_ofReal_iff`,
  `Matrix.bijective_genSylvesterMap_of_isAffineRegularPencil`,
  `Matrix.existsUnique_genSylvester_of_isAffineRegularPencil`,
  `Matrix.bijective_genSylvesterMap_iff`,
  `Matrix.bijective_real_genSylvesterMap_of_complexPencilSpectrum`,
  `Matrix.existsUnique_real_genSylvester_of_complexPencilSpectrum`,
  `Matrix.bijective_real_genSylvesterMap_iff`.
* **Witnesses**: `Matrix.exists_nonScalar_real_genSylvester_fin_two_witness`,
  `Matrix.real_pencilSpectrum_sharpness_fin_two`,
  `Matrix.exists_real_pencilSpectrum_disjoint_not_injective_fin_two`.

## Main declarations

* `Matrix.IsAffineRegularPencil`, `Matrix.addPencilDetPoly`, `Matrix.pencilSpectrum`,
  `Matrix.complexPencilSpectrum`, `Matrix.DisjointPencilSpectrum`, `Matrix.genSylvesterMap`.
* `Matrix.rank_eq_card_and_pinv_mul_self_of_isAffineRegularPencil`,
  `Matrix.bijective_genSylvesterMap_of_isAffineRegularPencil`,
  `Matrix.bijective_genSylvesterMap_iff`,
  `Matrix.existsUnique_real_genSylvester_of_complexPencilSpectrum`.
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Regular matrix pencils, affine pencil determinant polynomials, and `pinv` full rank -/

section RegularPencilCommRing

variable {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- Over a commutative ring `R`, a pair `(A, B)` of `m × m` matrices is a *regular matrix pencil*
if `A + μ • B` is a unit in `Matrix m m R` for some scalar `μ : R`. -/
def IsAffineRegularPencil (A B : Matrix m m R) : Prop :=
  ∃ μ : R, IsUnit (A + μ • B)

/-- Definitional expansion of `Matrix.IsAffineRegularPencil`. -/
theorem isAffineRegularPencil_def (A B : Matrix m m R) :
    IsAffineRegularPencil A B = ∃ μ : R, IsUnit (A + μ • B) := rfl

@[simp, grind =]
theorem isAffineRegularPencil_iff {A B : Matrix m m R} :
    IsAffineRegularPencil A B ↔ ∃ μ : R, IsUnit (A + μ • B) := Iff.rfl

/-- Sign equivalence for `Matrix.IsAffineRegularPencil`: `∃ μ, IsUnit (A + μ • B)` is equivalent to
`∃ μ, IsUnit (A - μ • B)`. -/
theorem isAffineRegularPencil_iff_exists_sub {A B : Matrix m m R} :
    IsAffineRegularPencil A B ↔ ∃ μ : R, IsUnit (A - μ • B) :=
  ⟨fun ⟨μ, hμ⟩ ↦ ⟨-μ, by rwa [neg_smul, sub_neg_eq_add]⟩,
    fun ⟨μ, hμ⟩ ↦ ⟨-μ, by rwa [neg_smul, ← sub_eq_add_neg]⟩⟩

/-- Negating the second matrix preserves `Matrix.IsAffineRegularPencil`. -/
theorem isAffineRegularPencil_neg_right {A B : Matrix m m R} :
    IsAffineRegularPencil A (-B) ↔ IsAffineRegularPencil A B := by
  rw [isAffineRegularPencil_iff, isAffineRegularPencil_iff_exists_sub]
  exact exists_congr fun μ ↦ by rw [smul_neg, sub_eq_add_neg]

/-- If `A` is invertible in `Matrix m m R`, then `(A, B)` is a regular matrix pencil (`μ = 0`). -/
theorem isAffineRegularPencil_of_isUnit_left {A B : Matrix m m R} (hA : IsUnit A) :
    IsAffineRegularPencil A B := ⟨0, by simpa using hA⟩

/-- Transposing both matrices preserves `Matrix.IsAffineRegularPencil`. -/
theorem isAffineRegularPencil_transpose {A B : Matrix m m R} :
    IsAffineRegularPencil Aᵀ Bᵀ ↔ IsAffineRegularPencil A B := by
  simp only [isAffineRegularPencil_iff, isUnit_iff_isUnit_det]
  exact exists_congr fun μ ↦ by rw [← transpose_smul, ← transpose_add, det_transpose]

/-- The univariate affine pencil determinant polynomial
`(A.map Polynomial.C + Polynomial.X • B.map Polynomial.C).det` in `Polynomial R`. -/
noncomputable def addPencilDetPoly (A B : Matrix m m R) : Polynomial R :=
  (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).det

/-- Definitional expansion of `Matrix.addPencilDetPoly`. -/
theorem addPencilDetPoly_def (A B : Matrix m m R) :
    addPencilDetPoly A B =
      (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).det := rfl

/-- Evaluating `Matrix.addPencilDetPoly A B` at `μ : R` yields `(A + μ • B).det`. -/
@[simp, grind =]
theorem eval_addPencilDetPoly (A B : Matrix m m R) (μ : R) :
    (addPencilDetPoly A B).eval μ = (A + μ • B).det := by
  rw [addPencilDetPoly_def, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]
  ring

/-- The constant coefficient of `Matrix.addPencilDetPoly A B` is `A.det`. -/
@[simp, grind =]
theorem coeff_zero_addPencilDetPoly (A B : Matrix m m R) :
    (addPencilDetPoly A B).coeff 0 = A.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_addPencilDetPoly, zero_smul, add_zero]

/-- Transposing both `A` and `B` leaves `Matrix.addPencilDetPoly` invariant. -/
@[simp, grind =]
theorem addPencilDetPoly_transpose (A B : Matrix m m R) :
    addPencilDetPoly Aᵀ Bᵀ = addPencilDetPoly A B := by
  have htr : Aᵀ.map Polynomial.C + (Polynomial.X : Polynomial R) • Bᵀ.map Polynomial.C =
      (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C)ᵀ := by
    ext i j; simp
  rw [addPencilDetPoly_def, htr, det_transpose, ← addPencilDetPoly_def]

/-- Coefficientwise application of a ring homomorphism `φ : R →+* S` commutes with
`Matrix.addPencilDetPoly`. -/
theorem map_addPencilDetPoly {S : Type*} [CommRing S] (φ : R →+* S) (A B : Matrix m m R) :
    (addPencilDetPoly A B).map φ = addPencilDetPoly (A.map φ) (B.map φ) := by
  rw [addPencilDetPoly_def, addPencilDetPoly_def, ← Polynomial.coe_mapRingHom,
    RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

end RegularPencilCommRing

section RegularPencilField

variable {m K : Type*} [Field K] [Fintype m] [DecidableEq m]

/-- Over a field `K`, `(A, B)` is a regular matrix pencil if and only if `(A + μ • B).det ≠ 0`
for some `μ : K`. -/
theorem isAffineRegularPencil_iff_exists_det_ne_zero {A B : Matrix m m K} :
    IsAffineRegularPencil A B ↔ ∃ μ : K, (A + μ • B).det ≠ 0 := by
  simp only [isAffineRegularPencil_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

end RegularPencilField

section RegularPencilInfiniteField

variable {m K : Type*} [Field K] [Infinite K] [Fintype m] [DecidableEq m]

/-- Over an infinite field `K`, `(A, B)` is a regular matrix pencil if and only if its affine
pencil determinant polynomial `addPencilDetPoly A B` is nonzero in `Polynomial K`. -/
theorem isAffineRegularPencil_iff_addPencilDetPoly_ne_zero {A B : Matrix m m K} :
    IsAffineRegularPencil A B ↔ addPencilDetPoly A B ≠ 0 := by
  classical
  rw [isAffineRegularPencil_iff_exists_det_ne_zero]
  refine ⟨fun ⟨μ, hμ⟩ h0 ↦ hμ (by rw [← eval_addPencilDetPoly, h0, Polynomial.eval_zero]),
    fun hp ↦ ?_⟩
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset (addPencilDetPoly A B).roots.toFinset
  refine ⟨μ, ?_⟩
  rw [← eval_addPencilDetPoly]
  intro heval
  exact hμ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr heval))

/-- Over an infinite field `K`, regularity of matrix pencils is symmetric: if `(A, B)` is regular,
then `(B, A)` is regular. -/
theorem IsAffineRegularPencil.symm {A B : Matrix m m K} (h : IsAffineRegularPencil A B) :
    IsAffineRegularPencil B A := by
  classical
  have hp : addPencilDetPoly A B ≠ 0 := isAffineRegularPencil_iff_addPencilDetPoly_ne_zero.mp h
  obtain ⟨μ, hμ⟩ := Infinite.exists_notMem_finset
    ((addPencilDetPoly A B).roots.toFinset ∪ {0})
  rw [Finset.mem_union, Multiset.mem_toFinset, Finset.mem_singleton, not_or] at hμ
  have heval : (A + μ • B).det ≠ 0 := by
    rw [← eval_addPencilDetPoly]
    exact fun hr ↦ hμ.1 ((Polynomial.mem_roots hp).mpr hr)
  refine isAffineRegularPencil_iff_exists_det_ne_zero.mpr ⟨μ⁻¹, ?_⟩
  have hscale : B + μ⁻¹ • A = μ⁻¹ • (A + μ • B) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hμ.2, one_smul, add_comm]
  rw [hscale, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hμ.2)) heval

/-- Over an infinite field `K`, `(A, B)` is regular if and only if `(B, A)` is regular. -/
theorem isAffineRegularPencil_comm {A B : Matrix m m K} :
    IsAffineRegularPencil A B ↔ IsAffineRegularPencil B A :=
  ⟨IsAffineRegularPencil.symm, IsAffineRegularPencil.symm⟩

/-- Over an infinite field `K`, if `B` is invertible in `Matrix m m K`, then `(A, B)` is a regular
matrix pencil. -/
theorem isAffineRegularPencil_of_isUnit_right {A B : Matrix m m K} (hB : IsUnit B) :
    IsAffineRegularPencil A B :=
  (isAffineRegularPencil_of_isUnit_left hB).symm

end RegularPencilInfiniteField

section RegularPencilRealComplex

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For real matrices `A, B : Matrix m m ℝ`, the complexified pencil
`(A.map Complex.ofRealHom, B.map Complex.ofRealHom)` is regular over `ℂ` if and only if `(A, B)`
is regular over `ℝ`. -/
theorem isAffineRegularPencil_map_ofReal_iff {A B : Matrix m m ℝ} :
    IsAffineRegularPencil (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) ↔
      IsAffineRegularPencil A B := by
  rw [isAffineRegularPencil_iff_addPencilDetPoly_ne_zero,
    isAffineRegularPencil_iff_addPencilDetPoly_ne_zero,
    ← map_addPencilDetPoly Complex.ofRealHom A B, ne_eq, ne_eq,
    Polynomial.map_eq_zero_iff Complex.ofRealHom.injective]

end RegularPencilRealComplex

section PinvPencilFullRank

variable {R N n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype N] [Fintype n] [DecidableEq n]

/-- **Left-pseudoinverse pencil full-rank theorem.** Over a star-ordered field `R` (such as `ℚ`,
`ℝ`, or `ℂ`), if `IsAffineRegularPencil (X.pinv * M) (X.pinv * X)` holds for some
`M : Matrix N n R`, then `X` has full column rank `X.rank = Fintype.card n`. -/
theorem rank_eq_card_of_isAffineRegularPencil_pinv_mul {X M : Matrix N n R}
    (h : IsAffineRegularPencil (X.pinv * M) (X.pinv * X)) :
    X.rank = Fintype.card n := by
  obtain ⟨μ, hU⟩ := h
  let W : Matrix n n R := X.pinv * M + μ • (X.pinv * X)
  have hW_eq : W = X.pinv * (M + μ • X) := by
    rw [Matrix.mul_add, Matrix.mul_smul]
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hU
  have hright : X.pinv * ((M + μ • X) * W⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, ← hW_eq, W.mul_nonsing_inv hW_det]
  refine le_antisymm X.rank_le_card_width ?_
  calc
    Fintype.card n = (1 : Matrix n n R).rank := Matrix.rank_one.symm
    _ = (X.pinv * ((M + μ • X) * W⁻¹)).rank := congrArg Matrix.rank hright.symm
    _ ≤ X.pinv.rank := rank_mul_le_left X.pinv ((M + μ • X) * W⁻¹)
    _ = X.rank := rank_pinv X

/-- Under `IsAffineRegularPencil (X.pinv * M) (X.pinv * X)` over a star-ordered field `R`,
`X.mulVec` is injective. -/
theorem mulVec_injective_of_isAffineRegularPencil_pinv_mul {X M : Matrix N n R}
    (h : IsAffineRegularPencil (X.pinv * M) (X.pinv * X)) :
    Function.Injective X.mulVec :=
  (X.rank_eq_card_iff_mulVec_injective).mp (rank_eq_card_of_isAffineRegularPencil_pinv_mul h)

/-- Under `IsAffineRegularPencil (X.pinv * M) (X.pinv * X)` over a star-ordered field `R`, the left
pseudoinverse product satisfies `X.pinv * X = 1`. -/
theorem pinv_mul_self_of_isAffineRegularPencil_pinv_mul {X M : Matrix N n R}
    (h : IsAffineRegularPencil (X.pinv * M) (X.pinv * X)) :
    X.pinv * X = 1 := by
  have hX : Function.Injective X.mulVec := mulVec_injective_of_isAffineRegularPencil_pinv_mul h
  have hunit : IsUnit (Xᴴ * X) :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective X).mpr hX
  have hdet : IsUnit (Xᴴ * X).det := (isUnit_iff_isUnit_det _).mp hunit
  rw [pinv_eq_of_mulVec_injective hX, Matrix.mul_assoc, (Xᴴ * X).nonsing_inv_mul hdet]

/-- Combined full-column-rank and left-inverse conclusion from
`IsAffineRegularPencil (X.pinv * M) (X.pinv * X)` over a star-ordered field `R`. -/
theorem rank_eq_card_and_pinv_mul_self_of_isAffineRegularPencil {X M : Matrix N n R}
    (h : IsAffineRegularPencil (X.pinv * M) (X.pinv * X)) :
    X.rank = Fintype.card n ∧ X.pinv * X = 1 :=
  ⟨rank_eq_card_of_isAffineRegularPencil_pinv_mul h,
    pinv_mul_self_of_isAffineRegularPencil_pinv_mul h⟩

end PinvPencilFullRank

/-! ### 2. Affine, complexified, and projective generalized eigenvalue spectra -/

section PencilSpectrumCommRing

variable {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]

/-- The affine generalized eigenvalue spectrum `{μ : R | ¬ IsUnit (A - μ • B)}` of a square matrix
pencil `(A, B)` over a commutative ring `R`. -/
def pencilSpectrum (A B : Matrix m m R) : Set R := {μ : R | ¬ IsUnit (A - μ • B)}

/-- Definitional expansion of `Matrix.pencilSpectrum`. -/
theorem pencilSpectrum_def (A B : Matrix m m R) :
    pencilSpectrum A B = {μ : R | ¬ IsUnit (A - μ • B)} := rfl

@[simp, grind =]
theorem mem_pencilSpectrum_iff {A B : Matrix m m R} {μ : R} :
    μ ∈ pencilSpectrum A B ↔ ¬ IsUnit (A - μ • B) := Iff.rfl

/-- Transposing both matrices leaves `Matrix.pencilSpectrum` unchanged. -/
@[simp, grind =]
theorem pencilSpectrum_transpose (A B : Matrix m m R) :
    pencilSpectrum Aᵀ Bᵀ = pencilSpectrum A B := by
  ext μ; simp only [mem_pencilSpectrum_iff, isUnit_iff_isUnit_det]
  rw [← transpose_smul, ← transpose_sub, det_transpose]

/-- For `B = 1`, `Matrix.pencilSpectrum A 1` coincides with the standard algebra spectrum
`spectrum R A`. -/
@[simp, grind =]
theorem pencilSpectrum_one_right (A : Matrix m m R) : pencilSpectrum A 1 = spectrum R A := by
  ext μ; rw [mem_pencilSpectrum_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  exact not_congr ⟨fun h ↦ by simpa only [neg_sub] using h.neg,
    fun h ↦ by simpa only [neg_sub] using h.neg⟩

end PencilSpectrumCommRing

private lemma isUnit_smul_matrix_iff_of_ne_zero {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {c : K} (hc : c ≠ 0) (M : Matrix ι ι K) :
    IsUnit (c • M) ↔ IsUnit M := by
  simp only [isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero]
  exact ⟨fun h ↦ right_ne_zero_of_mul h, fun h ↦ mul_ne_zero (pow_ne_zero _ hc) h⟩

section PencilSpectrumFieldAPI

variable {m n K : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Over a field `K`, `μ` belongs to `Matrix.pencilSpectrum A B` if and only if
`(A - μ • B).det = 0`. -/
theorem mem_pencilSpectrum_iff_det_eq_zero {A B : Matrix m m K} {μ : K} :
    μ ∈ pencilSpectrum A B ↔ (A - μ • B).det = 0 := by
  simp only [mem_pencilSpectrum_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]

/-- Reciprocity between `Matrix.pencilSpectrum 1 A` and `spectrum K A` over a field `K`:
`μ ∈ pencilSpectrum 1 A ↔ μ ≠ 0 ∧ μ⁻¹ ∈ spectrum K A`. -/
theorem mem_pencilSpectrum_one_left_iff {A : Matrix m m K} {μ : K} :
    μ ∈ pencilSpectrum 1 A ↔ μ ≠ 0 ∧ μ⁻¹ ∈ spectrum K A := by
  by_cases hμ : μ = 0
  · subst hμ
    simp [isUnit_one]
  · rw [mem_pencilSpectrum_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have hEq : (1 : Matrix m m K) - μ • A = μ • (μ⁻¹ • (1 : Matrix m m K) - A) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]
    have hunit : IsUnit ((1 : Matrix m m K) - μ • A) ↔
        IsUnit (μ⁻¹ • (1 : Matrix m m K) - A) := by
      rw [hEq, isUnit_smul_matrix_iff_of_ne_zero hμ]
    exact ⟨fun h ↦ ⟨hμ, mt hunit.mpr h⟩, fun ⟨_, h⟩ ↦ mt hunit.mp h⟩

/-- Projective generalized eigenvalue spectrum disjointness of two square matrix pencils `(A, C)`
and `(D, B)` over a field `K`: for every homogeneous pair `(α, β) ≠ (0, 0)`, either
`β • A - α • C` is invertible or `β • D - α • B` is invertible. -/
def DisjointPencilSpectrum (A C : Matrix m m K) (D B : Matrix n n K) : Prop :=
  ∀ α β : K, (α ≠ 0 ∨ β ≠ 0) → IsUnit (β • A - α • C) ∨ IsUnit (β • D - α • B)

/-- Definitional expansion of `Matrix.DisjointPencilSpectrum`. -/
theorem disjointPencilSpectrum_def (A C : Matrix m m K) (D B : Matrix n n K) :
    DisjointPencilSpectrum A C D B =
      (∀ α β : K, (α ≠ 0 ∨ β ≠ 0) → IsUnit (β • A - α • C) ∨ IsUnit (β • D - α • B)) :=
  rfl

@[simp, grind =]
theorem disjointPencilSpectrum_iff {A C : Matrix m m K} {D B : Matrix n n K} :
    DisjointPencilSpectrum A C D B ↔
      ∀ α β : K, (α ≠ 0 ∨ β ≠ 0) → IsUnit (β • A - α • C) ∨ IsUnit (β • D - α • B) :=
  Iff.rfl

/-- Projective generalized spectrum disjointness decomposes into disjointness of the affine
generalized spectra `pencilSpectrum A C` and `pencilSpectrum D B` together with non-sharing of the
projective point at infinity (`IsUnit C ∨ IsUnit B`). -/
theorem disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit
    {A C : Matrix m m K} {D B : Matrix n n K} :
    DisjointPencilSpectrum A C D B ↔
      Disjoint (pencilSpectrum A C) (pencilSpectrum D B) ∧ (IsUnit C ∨ IsUnit B) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hdisj, hinf⟩ α β hαβ ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro μ hμAC hμDB
    rcases h μ 1 (Or.inr one_ne_zero) with h1 | h2
    · exact hμAC (by simpa using h1)
    · exact hμDB (by simpa using h2)
  · rcases h 1 0 (Or.inl one_ne_zero) with h1 | h2
    · exact Or.inl (by simpa only [zero_smul, one_smul, zero_sub, neg_neg] using h1.neg)
    · exact Or.inr (by simpa only [zero_smul, one_smul, zero_sub, neg_neg] using h2.neg)
  · by_cases hβ : β = 0
    · subst hβ
      have hα : α ≠ 0 := hαβ.resolve_right (by simp)
      have hnegα : -α ≠ 0 := neg_ne_zero.mpr hα
      rw [zero_smul, zero_sub, ← neg_smul, zero_smul, zero_sub, ← neg_smul,
        isUnit_smul_matrix_iff_of_ne_zero hnegα C, isUnit_smul_matrix_iff_of_ne_zero hnegα B]
      exact hinf
    · have hEq₁ : β • A - α • C = β • (A - (α / β) • C) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ α hβ]
      have hEq₂ : β • D - α • B = β • (D - (α / β) • B) := by
        rw [smul_sub, smul_smul, mul_div_cancel₀ α hβ]
      rw [hEq₁, hEq₂, isUnit_smul_matrix_iff_of_ne_zero hβ (A - (α / β) • C),
        isUnit_smul_matrix_iff_of_ne_zero hβ (D - (α / β) • B)]
      by_contra hnot
      push Not at hnot
      exact Set.disjoint_left.mp hdisj hnot.1 hnot.2

/-- When `C` is invertible, projective spectrum disjointness `DisjointPencilSpectrum A C D B` is
equivalent to affine disjointness `Disjoint (pencilSpectrum A C) (pencilSpectrum D B)`. -/
theorem disjointPencilSpectrum_iff_disjoint_pencilSpectrum_of_isUnit_left
    {A C : Matrix m m K} {D B : Matrix n n K} (hC : IsUnit C) :
    DisjointPencilSpectrum A C D B ↔ Disjoint (pencilSpectrum A C) (pencilSpectrum D B) := by
  rw [disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit, and_iff_left (Or.inl hC)]

/-- When `B` is invertible, projective spectrum disjointness `DisjointPencilSpectrum A C D B` is
equivalent to affine disjointness `Disjoint (pencilSpectrum A C) (pencilSpectrum D B)`. -/
theorem disjointPencilSpectrum_iff_disjoint_pencilSpectrum_of_isUnit_right
    {A C : Matrix m m K} {D B : Matrix n n K} (hB : IsUnit B) :
    DisjointPencilSpectrum A C D B ↔ Disjoint (pencilSpectrum A C) (pencilSpectrum D B) := by
  rw [disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit, and_iff_left (Or.inr hB)]

end PencilSpectrumFieldAPI

section ComplexPencilSpectrum

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The complexified affine generalized eigenvalue spectrum
`pencilSpectrum (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) : Set ℂ` of a real matrix
pencil `(A, B)`. -/
def complexPencilSpectrum (A B : Matrix m m ℝ) : Set ℂ :=
  pencilSpectrum (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)

/-- Definitional expansion of `Matrix.complexPencilSpectrum`. -/
theorem complexPencilSpectrum_def (A B : Matrix m m ℝ) :
    complexPencilSpectrum A B =
      pencilSpectrum (A.map Complex.ofRealHom) (B.map Complex.ofRealHom) :=
  rfl

@[simp, grind =]
theorem mem_complexPencilSpectrum_iff {A B : Matrix m m ℝ} {z : ℂ} :
    z ∈ complexPencilSpectrum A B ↔
      ¬ IsUnit (A.map Complex.ofRealHom - z • B.map Complex.ofRealHom) :=
  Iff.rfl

/-- Determinant vanishing criterion for membership in `Matrix.complexPencilSpectrum`. -/
theorem mem_complexPencilSpectrum_iff_det_eq_zero {A B : Matrix m m ℝ} {z : ℂ} :
    z ∈ complexPencilSpectrum A B ↔
      (A.map Complex.ofRealHom - z • B.map Complex.ofRealHom).det = 0 :=
  mem_pencilSpectrum_iff_det_eq_zero

/-- A real scalar `μ : ℝ` belongs to `Matrix.complexPencilSpectrum A B` if and only if it belongs
to the real affine spectrum `Matrix.pencilSpectrum A B`. -/
theorem ofReal_mem_complexPencilSpectrum_iff {A B : Matrix m m ℝ} {μ : ℝ} :
    (μ : ℂ) ∈ complexPencilSpectrum A B ↔ μ ∈ pencilSpectrum A B := by
  rw [mem_complexPencilSpectrum_iff_det_eq_zero, mem_pencilSpectrum_iff_det_eq_zero]
  have hmap : A.map Complex.ofRealHom - (μ : ℂ) • B.map Complex.ofRealHom =
      (A - μ • B).map Complex.ofRealHom := by
    ext i j; simp
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    map_eq_zero_iff Complex.ofRealHom Complex.ofRealHom.injective]

/-- Transposing both `A` and `B` leaves `Matrix.complexPencilSpectrum` unchanged. -/
@[simp, grind =]
theorem complexPencilSpectrum_transpose (A B : Matrix m m ℝ) :
    complexPencilSpectrum Aᵀ Bᵀ = complexPencilSpectrum A B := by
  rw [complexPencilSpectrum_def, complexPencilSpectrum_def]
  exact pencilSpectrum_transpose (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)

end ComplexPencilSpectrum

/-! ### 3. Generalized Sylvester operator and Chu's theorem (1987, Theorem 1) -/

section GenSylvesterOperator

variable {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]

/-- The two-sided generalized Sylvester `R`-linear operator `X ↦ A * X * B - C * X * D` on
`Matrix m n R` over a commutative ring `R`. -/
def genSylvesterMap (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) : Matrix m n R →ₗ[R] Matrix m n R where
  toFun X := A * X * B - C * X * D
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- Definitional expansion of `Matrix.genSylvesterMap`. -/
theorem genSylvesterMap_def (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) :
    genSylvesterMap A B C D =
      { toFun := fun X ↦ A * X * B - C * X * D
        map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
        map_smul' := fun r X ↦ by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] } :=
  rfl

@[simp, grind =]
theorem genSylvesterMap_apply (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) (X : Matrix m n R) :
    genSylvesterMap A B C D X = A * X * B - C * X * D :=
  rfl

/-- Specializing `B = 1` and `C = 1` recovers the standard Sylvester operator
`Matrix.sylvesterMap A D`. -/
@[simp, grind =]
theorem genSylvesterMap_one_one [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (D : Matrix n n R) :
    genSylvesterMap A 1 1 D = sylvesterMap A D := by
  ext X i j
  simp [genSylvesterMap_apply, sylvesterMap_apply]

/-- **Kronecker vectorization formula** for `Matrix.genSylvesterMap`:
`(genSylvesterMap A B C D X).vec = (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) *ᵥ X.vec`. -/
theorem vec_genSylvesterMap (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) (X : Matrix m n R) :
    (genSylvesterMap A B C D X).vec = (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) *ᵥ X.vec := by
  rw [sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose,
    transpose_transpose, ← vec_sub, genSylvesterMap_apply]

/-- Conjugating `Matrix.genSylvesterMap A B C D` by `Matrix.vecLinearEquiv R m n` yields
`mulVecLin (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C)`. -/
theorem conj_vecLinearEquiv_genSylvesterMap (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) :
    (vecLinearEquiv R m n).conj (genSylvesterMap A B C D) =
      (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C).mulVecLin := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.conj_apply_apply, coe_vecLinearEquiv, vec_genSylvesterMap, mulVecLin_apply]
  have hv : ((vecLinearEquiv R m n).symm v).vec = v := by
    rw [← coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]
  rw [hv]

/-- Over any commutative ring `R`, `Matrix.genSylvesterMap A B C D` is bijective if and only if
the Kronecker operator matrix `Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C` is a unit in `Matrix (n × m) (n × m) R`. -/
theorem bijective_genSylvesterMap_iff_isUnit_kronecker [DecidableEq m] [DecidableEq n]
    {A C : Matrix m m R} {B D : Matrix n n R} :
    Function.Bijective (genSylvesterMap A B C D) ↔ IsUnit (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C) := by
  let e := vecLinearEquiv R m n
  have hconj : Function.Bijective (genSylvesterMap A B C D) ↔
      Function.Bijective (e.conj (genSylvesterMap A B C D)) :=
    ⟨fun h ↦ e.bijective.comp (h.comp e.symm.bijective), fun h ↦ by
      have h' := e.symm.bijective.comp (h.comp e.bijective)
      refine ⟨fun X Y hXY ↦ ?_, fun Y ↦ ?_⟩
      · exact h'.1 (by simpa [LinearEquiv.conj_apply_apply] using congrArg e.symm (congrArg e hXY))
      · obtain ⟨X, hX⟩ := h'.2 Y
        exact ⟨X, by simpa [LinearEquiv.conj_apply_apply] using hX⟩⟩
  rw [hconj, conj_vecLinearEquiv_genSylvesterMap]
  set M := Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C
  refine ⟨fun hbij ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let f := LinearEquiv.ofBijective M.mulVecLin hbij
    let N : Matrix (n × m) (n × m) R := toLin'.symm f.symm.toLinearMap
    have hN : N.mulVecLin = f.symm.toLinearMap := toLin'.apply_symm_apply _
    refine ⟨⟨M, N, toLin'.injective ?_, toLin'.injective ?_⟩, rfl⟩
    · change (M * N).mulVecLin = (1 : Matrix (n × m) (n × m) R).mulVecLin
      rw [mulVecLin_mul, hN, mulVecLin_one]
      exact LinearMap.ext f.apply_symm_apply
    · change (N * M).mulVecLin = (1 : Matrix (n × m) (n × m) R).mulVecLin
      rw [mulVecLin_mul, hN, mulVecLin_one]
      exact LinearMap.ext f.symm_apply_apply
  · rw [← hu]
    refine ⟨fun v w hvw ↦ ?_, fun v ↦ ⟨(↑u⁻¹ : Matrix (n × m) (n × m) R) *ᵥ v, ?_⟩⟩
    · calc
        v = (↑u⁻¹ * (u : Matrix (n × m) (n × m) R)) *ᵥ v := by rw [Units.inv_mul, one_mulVec]
        _ = ↑u⁻¹ *ᵥ ((u : Matrix (n × m) (n × m) R) *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = ↑u⁻¹ *ᵥ ((u : Matrix (n × m) (n × m) R) *ᵥ w) := congrArg _ hvw
        _ = (↑u⁻¹ * (u : Matrix (n × m) (n × m) R)) *ᵥ w := mulVec_mulVec _ _ _
        _ = w := by rw [Units.inv_mul, one_mulVec]
    · simp only [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- Transposition duality for `Matrix.genSylvesterMap`:
`(genSylvesterMap A B C D X)ᵀ = genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ Xᵀ`. -/
theorem transpose_genSylvesterMap_apply (A : Matrix m m R) (B : Matrix n n R)
    (C : Matrix m m R) (D : Matrix n n R) (X : Matrix m n R) :
    (genSylvesterMap A B C D X)ᵀ = genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ Xᵀ := by
  simp only [genSylvesterMap_apply, transpose_sub, transpose_mul, Matrix.mul_assoc]

private lemma bijective_genSylvesterMap_of_bijective_transpose
    {A C : Matrix m m R} {B D : Matrix n n R}
    (h : Function.Bijective (genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ)) :
    Function.Bijective (genSylvesterMap A B C D) := by
  obtain ⟨hinj, hsurj⟩ := h
  refine ⟨fun X Y hXY ↦ ?_, fun Y ↦ ?_⟩
  · have htr : genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ Xᵀ = genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ Yᵀ := by
      rw [← transpose_genSylvesterMap_apply, ← transpose_genSylvesterMap_apply, hXY]
    simpa using congrArg transpose (hinj htr)
  · obtain ⟨Z, hZ⟩ := hsurj Yᵀ
    refine ⟨Zᵀ, transpose_injective ?_⟩
    rw [transpose_genSylvesterMap_apply, transpose_transpose, hZ]

/-- Transposition duality equivalence for bijectivity of `Matrix.genSylvesterMap`. -/
theorem bijective_genSylvesterMap_transpose_iff {A C : Matrix m m R} {B D : Matrix n n R} :
    Function.Bijective (genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ) ↔
      Function.Bijective (genSylvesterMap A B C D) :=
  ⟨bijective_genSylvesterMap_of_bijective_transpose,
    fun h ↦ bijective_genSylvesterMap_of_bijective_transpose
      (by simpa only [transpose_transpose] using h)⟩

end GenSylvesterOperator

section RealComplexDescent

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Real-to-complex descent for `Matrix.genSylvesterMap`.** For real coefficient matrices
`A, C : Matrix m m ℝ` and `B, D : Matrix n n ℝ`, the complexified generalized Sylvester operator is
bijective on `Matrix m n ℂ` if and only if `genSylvesterMap A B C D` is bijective on
`Matrix m n ℝ`. -/
theorem bijective_genSylvesterMap_map_ofReal_iff {A C : Matrix m m ℝ} {B D : Matrix n n ℝ} :
    Function.Bijective
      (genSylvesterMap (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
        (C.map Complex.ofRealHom) (D.map Complex.ofRealHom)) ↔
      Function.Bijective (genSylvesterMap A B C D) := by
  classical
  rw [bijective_genSylvesterMap_iff_isUnit_kronecker,
    bijective_genSylvesterMap_iff_isUnit_kronecker]
  have hmap : (B.map Complex.ofRealHom)ᵀ ⊗ₖ A.map Complex.ofRealHom -
      (D.map Complex.ofRealHom)ᵀ ⊗ₖ C.map Complex.ofRealHom =
      (Bᵀ ⊗ₖ A - Dᵀ ⊗ₖ C).map Complex.ofRealHom := by
    ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp
  rw [hmap, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, ne_eq,
    map_eq_zero_iff Complex.ofRealHom Complex.ofRealHom.injective]

end RealComplexDescent

section ChuTheorem

private lemma mul_vecMulVec_mul {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (M : Matrix m m R) (N : Matrix n n R) (u : m → R) (v : n → R) :
    M * vecMulVec u v * N = vecMulVec (M *ᵥ u) (Nᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma eval_charpoly_eq_det {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    (M : Matrix m m R) (μ : R) :
    M.charpoly.eval μ = (μ • (1 : Matrix m m R) - M).det := by
  rw [charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [charmatrix, Matrix.scalar_apply, RingHom.mapMatrix_apply, hij]

/-- **Chu's theorem (sufficiency, unconditional on `m` and `n`).** Over any algebraically closed
field `K`, if `IsAffineRegularPencil A C`, `IsAffineRegularPencil D B`, and
`DisjointPencilSpectrum A C D B`, then `Matrix.genSylvesterMap A B C D` is bijective on
`Matrix m n K`. -/
theorem bijective_genSylvesterMap_of_isAffineRegularPencil
    {m n K : Type*} [Field K] [IsAlgClosed K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A C : Matrix m m K} {B D : Matrix n n K}
    (hAC : IsAffineRegularPencil A C) (hDB : IsAffineRegularPencil D B)
    (hdisj : DisjointPencilSpectrum A C D B) :
    Function.Bijective (genSylvesterMap A B C D) := by
  classical
  have hp₁ : addPencilDetPoly A (-C) ≠ 0 :=
    isAffineRegularPencil_iff_addPencilDetPoly_ne_zero.mp (isAffineRegularPencil_neg_right.mpr hAC)
  have hp₂ : addPencilDetPoly D (-B) ≠ 0 :=
    isAffineRegularPencil_iff_addPencilDetPoly_ne_zero.mp (isAffineRegularPencil_neg_right.mpr hDB)
  have hp₁₂ : addPencilDetPoly A (-C) * addPencilDetPoly D (-B) ≠ 0 := mul_ne_zero hp₁ hp₂
  obtain ⟨γ, hγ⟩ := Infinite.exists_notMem_finset
    (addPencilDetPoly A (-C) * addPencilDetPoly D (-B)).roots.toFinset
  have heval_ne : ((addPencilDetPoly A (-C) * addPencilDetPoly D (-B)).eval γ) ≠ 0 :=
    fun hr ↦ hγ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp₁₂).mpr hr))
  rw [Polynomial.eval_mul, eval_addPencilDetPoly, eval_addPencilDetPoly,
    smul_neg, ← sub_eq_add_neg, smul_neg, ← sub_eq_add_neg] at heval_ne
  let C₁ : Matrix m m K := A - γ • C
  let D₁ : Matrix n n K := D - γ • B
  have hC₁_det : IsUnit C₁.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul heval_ne)
  have hD₁_det : IsUnit D₁.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul heval_ne)
  have hcancel_inv : ∀ S : Matrix m n K, C₁⁻¹ * (C₁ * S * D₁) * D₁⁻¹ = S := fun S ↦ by
    calc C₁⁻¹ * (C₁ * S * D₁) * D₁⁻¹ = (C₁⁻¹ * C₁) * S * (D₁ * D₁⁻¹) := by simp [Matrix.mul_assoc]
      _ = S := by rw [C₁.nonsing_inv_mul hC₁_det, Matrix.one_mul, D₁.mul_nonsing_inv hD₁_det,
        Matrix.mul_one]
  have hcancel_mul : ∀ S : Matrix m n K, C₁ * (C₁⁻¹ * S * D₁⁻¹) * D₁ = S := fun S ↦ by
    calc C₁ * (C₁⁻¹ * S * D₁⁻¹) * D₁ = (C₁ * C₁⁻¹) * S * (D₁⁻¹ * D₁) := by simp [Matrix.mul_assoc]
      _ = S := by rw [C₁.mul_nonsing_inv hC₁_det, Matrix.one_mul, D₁.nonsing_inv_mul hD₁_det,
        Matrix.mul_one]
  have hshift : ∀ X : Matrix m n K,
      genSylvesterMap A B C D X = -(C₁ * sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) X * D₁) := by
    intro X
    have hA : A = C₁ + γ • C := (sub_add_cancel A (γ • C)).symm
    have hD : D = D₁ + γ • B := (sub_add_cancel D (γ • B)).symm
    have hlin : genSylvesterMap A B C D X = C₁ * X * B - C * X * D₁ := by
      rw [genSylvesterMap_apply, hA, hD, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]; abel
    have h₁ : C₁ * (X * (B * D₁⁻¹)) * D₁ = C₁ * X * B := by
      calc C₁ * (X * (B * D₁⁻¹)) * D₁ = C₁ * X * B * (D₁⁻¹ * D₁) := by simp [Matrix.mul_assoc]
        _ = C₁ * X * B := by rw [D₁.nonsing_inv_mul hD₁_det, Matrix.mul_one]
    have h₂ : C₁ * (C₁⁻¹ * C * X) * D₁ = C * X * D₁ := by
      calc C₁ * (C₁⁻¹ * C * X) * D₁ = (C₁ * C₁⁻¹) * C * X * D₁ := by simp [Matrix.mul_assoc]
        _ = C * X * D₁ := by rw [C₁.mul_nonsing_inv hC₁_det, Matrix.one_mul]
    calc genSylvesterMap A B C D X = C₁ * X * B - C * X * D₁ := hlin
      _ = C₁ * (X * (B * D₁⁻¹)) * D₁ - C₁ * (C₁⁻¹ * C * X) * D₁ := by rw [h₁, h₂]
      _ = -(C₁ * sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) X * D₁) := by
            rw [sylvesterMap_apply, Matrix.mul_sub C₁, Matrix.sub_mul _ _ D₁, neg_sub]
  have hcop : IsCoprime (C₁⁻¹ * C).charpoly (B * D₁⁻¹).charpoly := by
    refine EuclideanDomain.isCoprime_of_dvd
      (fun ⟨h0, _⟩ ↦ (C₁⁻¹ * C).charpoly_monic.ne_zero h0) fun z hz_nu _ hz₁ hz₂ ↦ ?_
    have hz_deg : z.degree ≠ 0 := mt Polynomial.isUnit_iff_degree_eq_zero.mpr hz_nu
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root z hz_deg
    have hr₁ : (μ • (1 : Matrix m m K) - C₁⁻¹ * C).det = 0 := by
      rw [← eval_charpoly_eq_det]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hz₁ hμ
    have hr₂ : (μ • (1 : Matrix n n K) - B * D₁⁻¹).det = 0 := by
      rw [← eval_charpoly_eq_det]
      exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hz₂ hμ
    have hnu₁ : ¬ IsUnit (μ • A - (μ * γ + 1) • C) := by
      have hfac : C₁ * (μ • (1 : Matrix m m K) - C₁⁻¹ * C) = μ • A - (μ * γ + 1) • C := by
        calc
          C₁ * (μ • (1 : Matrix m m K) - C₁⁻¹ * C)
              = μ • C₁ - (C₁ * C₁⁻¹) * C := by
                rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
          _ = μ • (A - γ • C) - C := by rw [C₁.mul_nonsing_inv hC₁_det, Matrix.one_mul]
          _ = μ • A - (μ * γ + 1) • C := by
                rw [smul_sub, smul_smul, add_smul, one_smul, sub_sub]
      rw [← hfac, isUnit_iff_isUnit_det, det_mul, hr₁, mul_zero]
      exact not_isUnit_zero
    have hnu₂ : ¬ IsUnit (μ • D - (μ * γ + 1) • B) := by
      have hfac : (μ • (1 : Matrix n n K) - B * D₁⁻¹) * D₁ = μ • D - (μ * γ + 1) • B := by
        calc
          (μ • (1 : Matrix n n K) - B * D₁⁻¹) * D₁
              = μ • D₁ - B * (D₁⁻¹ * D₁) := by
                rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
          _ = μ • (D - γ • B) - B := by rw [D₁.nonsing_inv_mul hD₁_det, Matrix.mul_one]
          _ = μ • D - (μ * γ + 1) • B := by
                rw [smul_sub, smul_smul, add_smul, one_smul, sub_sub]
      rw [← hfac, isUnit_iff_isUnit_det, det_mul, hr₂, zero_mul]
      exact not_isUnit_zero
    have hne : μ * γ + 1 ≠ 0 ∨ μ ≠ 0 := by
      by_cases hμ0 : μ = 0
      · exact Or.inl (by simp [hμ0])
      · exact Or.inr hμ0
    rcases hdisj (μ * γ + 1) μ hne with hu₁ | hu₂
    · exact hnu₁ hu₁
    · exact hnu₂ hu₂
  have hsylv := bijective_sylvesterMap_of_isCoprime_charpoly (C₁⁻¹ * C) (B * D₁⁻¹) hcop
  refine ⟨fun X Y hXY ↦ ?_, fun E ↦ ?_⟩
  · rw [hshift X, hshift Y, neg_inj] at hXY
    have hmid : sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) X =
        sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) Y := by
      rw [← hcancel_inv (sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) X), hXY,
        hcancel_inv (sylvesterMap (C₁⁻¹ * C) (B * D₁⁻¹) Y)]
    exact hsylv.1 hmid
  · obtain ⟨X, hX⟩ := hsylv.2 (-(C₁⁻¹ * E * D₁⁻¹))
    refine ⟨X, ?_⟩
    rw [hshift X, hX, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hcancel_mul E]

/-- **Chu's unique solvability theorem** over an algebraically closed field `K`: if
`IsAffineRegularPencil A C`, `IsAffineRegularPencil D B`, and `DisjointPencilSpectrum A C D B`,
then for every `E : Matrix m n K` there exists a unique `X : Matrix m n K` such that
`A * X * B - C * X * D = E`. -/
theorem existsUnique_genSylvester_of_isAffineRegularPencil
    {m n K : Type*} [Field K] [IsAlgClosed K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A C : Matrix m m K} {B D : Matrix n n K}
    (hAC : IsAffineRegularPencil A C) (hDB : IsAffineRegularPencil D B)
    (hdisj : DisjointPencilSpectrum A C D B) (E : Matrix m n K) :
    ∃! X : Matrix m n K, A * X * B - C * X * D = E := by
  simpa only [← genSylvesterMap_apply] using
    (bijective_genSylvesterMap_of_isAffineRegularPencil hAC hDB hdisj).existsUnique E

section ChuNecessityHelpers

private lemma disjointPencilSpectrum_of_injective_genSylvesterMap
    {m n K : Type*} [Field K] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A C : Matrix m m K} {B D : Matrix n n K}
    (hinj : Function.Injective (genSylvesterMap A B C D)) :
    DisjointPencilSpectrum A C D B := by
  intro α β hαβ
  by_contra hnot
  push Not at hnot
  obtain ⟨hnu₁, hnu₂⟩ := hnot
  have hdet₁ : (β • A - α • C).det = 0 := by
    rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu₁
  have hdet₂ : (β • Dᵀ - α • Bᵀ).det = 0 := by
    have htr : β • Dᵀ - α • Bᵀ = (β • D - α • B)ᵀ := by ext i j; simp
    rw [htr, det_transpose]
    rwa [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnu₂
  obtain ⟨u, hu_ne, hu⟩ := (exists_mulVec_eq_zero_iff (M := β • A - α • C)).mpr hdet₁
  obtain ⟨v, hv_ne, hv⟩ := (exists_mulVec_eq_zero_iff (M := β • Dᵀ - α • Bᵀ)).mpr hdet₂
  rw [sub_mulVec, smul_mulVec, smul_mulVec, sub_eq_zero] at hu hv
  have hker : genSylvesterMap A B C D (vecMulVec u v) = 0 := by
    rw [genSylvesterMap_apply, mul_vecMulVec_mul, mul_vecMulVec_mul]
    rcases hαβ with hα | hβ
    · have hu' : C *ᵥ u = (β / α) • (A *ᵥ u) := by
        rw [div_eq_inv_mul, mul_smul, hu, inv_smul_smul₀ hα]
      have hv' : Bᵀ *ᵥ v = (β / α) • (Dᵀ *ᵥ v) := by
        rw [div_eq_inv_mul, mul_smul, hv, inv_smul_smul₀ hα]
      rw [hu', hv']
      ext i j
      simp only [Matrix.sub_apply, Matrix.zero_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · have hu' : A *ᵥ u = (α / β) • (C *ᵥ u) := by
        rw [div_eq_inv_mul, mul_smul, ← hu, inv_smul_smul₀ hβ]
      have hv' : Dᵀ *ᵥ v = (α / β) • (Bᵀ *ᵥ v) := by
        rw [div_eq_inv_mul, mul_smul, ← hv, inv_smul_smul₀ hβ]
      rw [hu', hv']
      ext i j
      simp only [Matrix.sub_apply, Matrix.zero_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hX0 : vecMulVec u v = 0 := hinj (by rw [hker, map_zero])
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
  exact mul_ne_zero hi hj (by simpa [vecMulVec_apply] using congr_fun₂ hX0 i j)

private def HasPencilKerChain {m K : Type*} [Field K] [Fintype m]
    (A C : Matrix m m K) (d : ℕ) : Prop :=
  ∃ u : Fin (d + 1) → (m → K),
    u (Fin.last d) ≠ 0 ∧
      A *ᵥ u 0 = 0 ∧
      C *ᵥ u (Fin.last d) = 0 ∧
      ∀ k : Fin d, A *ᵥ u k.succ + C *ᵥ u k.castSucc = 0

private lemma exists_hasPencilKerChain_of_addPencilDetPoly_eq_zero
    {m K : Type*} [Field K] [Fintype m] [DecidableEq m]
    {A C : Matrix m m K} (hdet : addPencilDetPoly A C = 0) :
    ∃ d : ℕ, HasPencilKerChain A C d := by
  classical
  let P : Matrix m m (Polynomial K) :=
    A.map Polynomial.C + (Polynomial.X : Polynomial K) • C.map Polynomial.C
  obtain ⟨p, hp_ne, hp0⟩ := (exists_mulVec_eq_zero_iff (M := P)).mpr hdet
  let N : ℕ := ∑ i : m, (p i).natDegree
  let S : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ (fun i ↦ (p i).coeff k) ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp_ne
    have hcoeff_ne : (p i₀).coeff (p i₀).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
    refine ⟨(p i₀).natDegree, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · have hle : (p i₀).natDegree ≤ N :=
        Finset.single_le_sum (f := fun i : m ↦ (p i).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    · exact fun h ↦ hcoeff_ne (congr_fun h i₀)
  let d : ℕ := S.max' hS_ne
  have hd_mem : d ∈ S := S.max'_mem hS_ne
  have hd_ne : (fun i ↦ (p i).coeff d) ≠ 0 := (Finset.mem_filter.mp hd_mem).2
  have hgt_zero : ∀ k : ℕ, d < k → (fun i ↦ (p i).coeff k) = 0 := by
    intro k hk
    by_contra hk_ne
    by_cases hkN : k ≤ N
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk_ne⟩
      exact absurd (S.le_max' k hkS) (by omega)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk_ne
      have hle : k ≤ (p i).natDegree := Polynomial.le_natDegree_of_ne_zero hi
      have hiN : (p i).natDegree ≤ N :=
        Finset.single_le_sum (f := fun j : m ↦ (p j).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
  have hcoeff_zero : ∀ i : m, (A *ᵥ fun j ↦ (p j).coeff 0) i = 0 := by
    intro i
    have hi := congrArg (Polynomial.lcoeff K 0) (congr_fun hp0 i)
    simp only [P, Pi.zero_apply, map_zero, mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, add_mul, smul_eq_mul, mul_assoc,
      Finset.sum_add_distrib, map_add, map_sum, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, Finset.sum_const_zero, add_zero] at hi
    exact hi
  have hcoeff_succ : ∀ (k : ℕ) (i : m),
      (A *ᵥ fun j ↦ (p j).coeff (k + 1)) i + (C *ᵥ fun j ↦ (p j).coeff k) i = 0 := by
    intro k i
    have hi := congrArg (Polynomial.lcoeff K (k + 1)) (congr_fun hp0 i)
    simp only [P, Pi.zero_apply, map_zero, mulVec, dotProduct, Matrix.add_apply,
      Matrix.smul_apply, Matrix.map_apply, add_mul, smul_eq_mul, mul_assoc,
      Finset.sum_add_distrib, map_add, map_sum, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at hi
    exact hi
  refine ⟨d, fun k i ↦ (p i).coeff k.1, hd_ne, ?_, ?_, ?_⟩
  · ext i
    exact hcoeff_zero i
  · ext i
    have hi := hcoeff_succ d i
    have h1 : (fun j ↦ (p j).coeff (d + 1)) = 0 := hgt_zero (d + 1) (by omega)
    rw [h1, mulVec_zero, Pi.zero_apply, zero_add] at hi
    exact hi
  · intro k
    ext i
    exact hcoeff_succ k.1 i

private lemma linearIndependent_of_min_hasPencilKerChain
    {m K : Type*} [Field K] [Fintype m]
    {A C : Matrix m m K} {d : ℕ}
    {u : Fin (d + 1) → (m → K)}
    (hu_last : u (Fin.last d) ≠ 0)
    (hu_top : C *ᵥ u (Fin.last d) = 0)
    (hu_step : ∀ k : Fin d, A *ᵥ u k.succ + C *ᵥ u k.castSucc = 0)
    (hmin : ∀ d' < d, ¬ HasPencilKerChain A C d') :
    LinearIndependent K u := by
  classical
  by_contra hnot
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnot
  let S_ne : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hSne : S_ne.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let r : Fin (d + 1) := S_ne.min' hSne
  have hr_mem : r ∈ S_ne := S_ne.min'_mem hSne
  have hcr : c r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hc_lt : ∀ j : Fin (d + 1), j < r → c j = 0 := by
    intro j hj
    by_contra hj_ne
    have hj_mem : j ∈ S_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    exact not_le_of_gt hj (S_ne.min'_le j hj_mem)
  have hr_lt : r.1 < d := by
    by_contra hr_ge
    have hr_eq : r = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
    have hsum_single : ∑ j : Fin (d + 1), c j • u j = c (Fin.last d) • u (Fin.last d) :=
      Finset.sum_eq_single (Fin.last d)
        (fun j _ hj ↦ by
          have hj_lt : j < r := by
            rw [hr_eq, Fin.lt_def, Fin.val_last]
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hj)
          rw [hc_lt j hj_lt, zero_smul])
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [hsum_single] at hc_sum
    rw [hr_eq] at hcr
    exact smul_ne_zero hcr hu_last hc_sum
  let d₁ : ℕ := d - 1 - r.1
  have hd₁_lt : d₁ < d := by omega
  let w : Fin (d₁ + 1) → (m → K) := fun t ↦
    ∑ j : Fin (d + 1), if h : t.1 + 1 + j.1 ≤ d then c j • u ⟨t.1 + 1 + j.1, by omega⟩ else 0
  have hw_last_eq : w (Fin.last d₁) = c r • u (Fin.last d) := by
    simp only [w, Fin.val_last]
    rw [Finset.sum_eq_single r]
    · have hidx : d₁ + 1 + r.1 = d := by omega
      simp only [hidx, le_refl, ↓reduceDIte]
      rfl
    · intro j _ hjr
      rcases lt_trichotomy j r with hj_lt | rfl | hj_gt
      · simp [hc_lt j hj_lt]
      · exact absurd rfl hjr
      · have hj_gt' : r.1 < j.1 := hj_gt
        have hgt : ¬ (d₁ + 1 + j.1 ≤ d) := by omega
        simp [hgt]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  refine hmin d₁ hd₁_lt ⟨w, ?_, ?_, ?_, ?_⟩
  · rw [hw_last_eq]
    exact smul_ne_zero hcr hu_last
  · simp only [w, Fin.val_zero, zero_add, mulVec_sum]
    have hterm : ∀ j : Fin (d + 1),
        (A *ᵥ if h : 1 + j.1 ≤ d then c j • u ⟨1 + j.1, by omega⟩ else 0) =
          -(c j • (C *ᵥ u j)) := by
      intro j
      by_cases hj : 1 + j.1 ≤ d
      · simp only [hj, ↓reduceDIte, mulVec_smul]
        let idx : Fin d := ⟨j.1, by omega⟩
        have hstep := eq_neg_of_add_eq_zero_left (hu_step idx)
        have hsucc : (⟨1 + j.1, by omega⟩ : Fin (d + 1)) = idx.succ :=
          Fin.ext (Nat.add_comm 1 j.1)
        have hcast : idx.castSucc = j := Fin.ext rfl
        rw [hsucc, hstep, hcast, smul_neg]
      · simp only [hj, ↓reduceDIte, mulVec_zero]
        have hj_last : j = Fin.last d := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hj_last, hu_top, smul_zero, neg_zero]
    simp_rw [hterm, Finset.sum_neg_distrib, ← mulVec_smul, ← mulVec_sum, hc_sum, mulVec_zero,
      neg_zero]
  · rw [hw_last_eq, mulVec_smul, hu_top, smul_zero]
  · intro k
    simp only [w, Fin.val_succ, Fin.val_castSucc, mulVec_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h1 : k.1 + 1 + 1 + j.1 ≤ d
    · have h2 : k.1 + 1 + j.1 ≤ d := by omega
      simp only [h1, h2, ↓reduceDIte, mulVec_smul]
      let idx : Fin d := ⟨k.1 + 1 + j.1, by omega⟩
      have hs : (⟨k.1 + 1 + 1 + j.1, by omega⟩ : Fin (d + 1)) = idx.succ :=
        Fin.ext (by simp only [idx, Fin.val_succ]; omega)
      have hc : (⟨k.1 + 1 + j.1, by omega⟩ : Fin (d + 1)) = idx.castSucc := Fin.ext rfl
      rw [hs, hc, ← smul_add, hu_step idx, smul_zero]
    · by_cases h2 : k.1 + 1 + j.1 ≤ d
      · have heq : k.1 + 1 + j.1 = d := by omega
        simp only [h1, h2, ↓reduceDIte, mulVec_zero, zero_add, mulVec_smul]
        have hlast : (⟨k.1 + 1 + j.1, by omega⟩ : Fin (d + 1)) = Fin.last d :=
          Fin.ext (by simp only [Fin.val_last, heq])
        rw [hlast, hu_top, smul_zero]
      · simp [h1, h2]

private lemma isAffineRegularPencil_left_of_injective_genSylvesterMap
    {m n K : Type*} [Field K] [Infinite K] [Fintype m] [DecidableEq m] [Fintype n] [Nonempty n]
    {A C : Matrix m m K} {B D : Matrix n n K}
    (hinj : Function.Injective (genSylvesterMap A B C D)) :
    IsAffineRegularPencil A C := by
  classical
  rw [isAffineRegularPencil_iff_addPencilDetPoly_ne_zero]
  intro hdet0
  have hex := exists_hasPencilKerChain_of_addPencilDetPoly_eq_zero hdet0
  let d : ℕ := Nat.find hex
  obtain ⟨u, hu_last, hu_zero, hu_top, hu_step⟩ := Nat.find_spec hex
  have hmin : ∀ d' < d, ¬ HasPencilKerChain A C d' := fun d' hd' ↦ Nat.find_min hex hd'
  have hu_li : LinearIndependent K u :=
    linearIndependent_of_min_hasPencilKerChain hu_last hu_top hu_step hmin
  let U : Submodule K (m → K) := Submodule.span K (Set.range u)
  let W_fin : Finset (m → K) := Finset.univ.image fun k : Fin d ↦ C *ᵥ u k.castSucc
  let W : Submodule K (m → K) := Submodule.span K (W_fin : Set (m → K))
  have hW_mem : ∀ k : Fin d, C *ᵥ u k.castSucc ∈ W := fun k ↦
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hAU : ∀ x ∈ U, A *ᵥ x ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [mulVec_add]; exact W.add_mem hy hz)
      (fun c y _ hy ↦ by rw [mulVec_smul]; exact W.smul_mem c hy) hx
    rintro _ ⟨k, rfl⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [hu_zero]
      exact W.zero_mem
    · rw [eq_neg_of_add_eq_zero_left (hu_step j)]
      exact W.neg_mem (hW_mem j)
  have hCU : ∀ x ∈ U, C *ᵥ x ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun y z _ _ hy hz ↦ by rw [mulVec_add]; exact W.add_mem hy hz)
      (fun c y _ hy ↦ by rw [mulVec_smul]; exact W.smul_mem c hy) hx
    rintro _ ⟨k, rfl⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [hu_top]
      exact W.zero_mem
    · exact hW_mem j
  let ιU : (n → U) →ₗ[K] Matrix m n K :=
    { toFun := fun f ↦ Matrix.of fun i j ↦ (f j).1 i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hιU_inj : Function.Injective ιU := fun f g hfg ↦ by
    ext j i
    exact congr_fun₂ hfg i j
  have hcol_mem : ∀ (f : n → U) (j : n),
      (fun i ↦ genSylvesterMap A B C D (ιU f) i j) ∈ W := by
    intro f j
    have hιU_apply : ∀ (i : m) (l : n), ιU f i l = (f l).1 i := fun _ _ ↦ rfl
    have hcol : (fun i ↦ genSylvesterMap A B C D (ιU f) i j) =
        ∑ l : n, B l j • (A *ᵥ (f l).1) - ∑ l : n, D l j • (C *ᵥ (f l).1) := by
      ext i
      simp only [genSylvesterMap_apply, Matrix.sub_apply, Matrix.mul_apply, hιU_apply,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum]
      exact congrArg₂ Sub.sub
        (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
        (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    rw [hcol]
    exact W.sub_mem
      (W.sum_mem fun l _ ↦ W.smul_mem _ (hAU (f l).1 (f l).2))
      (W.sum_mem fun l _ ↦ W.smul_mem _ (hCU (f l).1 (f l).2))
  let ψ : (n → U) →ₗ[K] (n → W) :=
    { toFun := fun f j ↦ ⟨fun i ↦ genSylvesterMap A B C D (ιU f) i j, hcol_mem f j⟩
      map_add' := fun f g ↦ by
        ext j i
        simp [map_add]
      map_smul' := fun c f ↦ by
        ext j i
        simp [map_smul] }
  have hψ_inj : Function.Injective ψ := fun f g hfg ↦ by
    apply hιU_inj
    apply hinj
    ext i j
    exact congr_fun (congrArg Subtype.val (congr_fun hfg j)) i
  have hdim_le : Module.finrank K (n → U) ≤ Module.finrank K (n → W) :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hdimU : Module.finrank K U = d + 1 := by
    rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hdimW : Module.finrank K W ≤ d :=
    (finrank_span_finset_le_card W_fin).trans
      (Finset.card_image_le.trans (by simp))
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hdim_le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hdimU] at hdim_le
  have hn_pos : 0 < Fintype.card n := Fintype.card_pos
  have hW_bound : Fintype.card n * Module.finrank K W ≤ Fintype.card n * d :=
    Nat.mul_le_mul_left _ hdimW
  have hlt : Fintype.card n * d < Fintype.card n * (d + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self d) hn_pos
  exact not_lt_of_ge (hdim_le.trans hW_bound) hlt

end ChuNecessityHelpers

/-- **Chu's theorem (1987, Theorem 1 — exact characterization).** Over an algebraically closed
field `K`, for nonempty finite index types `m` and `n`, `Matrix.genSylvesterMap A B C D` is
bijective on `Matrix m n K` if and only if `(A, C)` is a regular pencil, `(D, B)` is a regular
pencil, and `(A, C)` and `(D, B)` have disjoint projective generalized spectra. -/
theorem bijective_genSylvesterMap_iff
    {m n K : Type*} [Field K] [IsAlgClosed K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty m] [Nonempty n]
    {A C : Matrix m m K} {B D : Matrix n n K} :
    Function.Bijective (genSylvesterMap A B C D) ↔
      IsAffineRegularPencil A C ∧ IsAffineRegularPencil D B ∧ DisjointPencilSpectrum A C D B := by
  refine ⟨fun hbij ↦ ⟨?_, ?_, disjointPencilSpectrum_of_injective_genSylvesterMap hbij.1⟩,
    fun ⟨hAC, hDB, hdisj⟩ ↦ bijective_genSylvesterMap_of_isAffineRegularPencil hAC hDB hdisj⟩
  · exact isAffineRegularPencil_left_of_injective_genSylvesterMap hbij.1
  · have hbij_tr : Function.Bijective (genSylvesterMap Bᵀ Aᵀ Dᵀ Cᵀ) :=
      bijective_genSylvesterMap_transpose_iff.mpr hbij
    exact (isAffineRegularPencil_transpose.mp
      (isAffineRegularPencil_left_of_injective_genSylvesterMap hbij_tr.1)).symm

end ChuTheorem

section RealChuCorollaries

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma isUnit_map_ofRealHom_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    IsUnit (M.map Complex.ofRealHom) ↔ IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, ne_eq, ne_eq,
    map_eq_zero_iff Complex.ofRealHom Complex.ofRealHom.injective]

/-- **Real generalized Sylvester bijectivity via complexified pencil spectra.** For real matrices
`A, C : Matrix m m ℝ` and `B, D : Matrix n n ℝ`, if `IsAffineRegularPencil A C`,
`IsAffineRegularPencil D B`, `Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B)`,
and `IsUnit C ∨ IsUnit B`, then `Matrix.genSylvesterMap A B C D` is bijective on
`Matrix m n ℝ`. -/
theorem bijective_real_genSylvesterMap_of_complexPencilSpectrum
    {A C : Matrix m m ℝ} {B D : Matrix n n ℝ}
    (hAC : IsAffineRegularPencil A C) (hDB : IsAffineRegularPencil D B)
    (hdisj : Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B))
    (hunit : IsUnit C ∨ IsUnit B) :
    Function.Bijective (genSylvesterMap A B C D) := by
  rw [← bijective_genSylvesterMap_map_ofReal_iff]
  refine bijective_genSylvesterMap_of_isAffineRegularPencil
    (isAffineRegularPencil_map_ofReal_iff.mpr hAC)
    (isAffineRegularPencil_map_ofReal_iff.mpr hDB) ?_
  rw [disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit,
    ← complexPencilSpectrum_def, ← complexPencilSpectrum_def,
    isUnit_map_ofRealHom_iff, isUnit_map_ofRealHom_iff]
  exact ⟨hdisj, hunit⟩

/-- **Real generalized Sylvester unique solvability via complexified pencil spectra.** For real
matrices `A, C : Matrix m m ℝ` and `B, D : Matrix n n ℝ`, if `IsAffineRegularPencil A C`,
`IsAffineRegularPencil D B`, `Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B)`, and
`IsUnit C ∨ IsUnit B`, then for every `E : Matrix m n ℝ` there exists a unique `X : Matrix m n ℝ`
solving `A * X * B - C * X * D = E`. -/
theorem existsUnique_real_genSylvester_of_complexPencilSpectrum
    {A C : Matrix m m ℝ} {B D : Matrix n n ℝ}
    (hAC : IsAffineRegularPencil A C) (hDB : IsAffineRegularPencil D B)
    (hdisj : Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B))
    (hunit : IsUnit C ∨ IsUnit B) (E : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, A * X * B - C * X * D = E := by
  simpa only [← genSylvesterMap_apply] using
    (bijective_real_genSylvesterMap_of_complexPencilSpectrum hAC hDB hdisj hunit).existsUnique E

/-- Exact real generalized Sylvester bijectivity characterization when `m` and `n` are nonempty. -/
theorem bijective_real_genSylvesterMap_iff [Nonempty m] [Nonempty n]
    {A C : Matrix m m ℝ} {B D : Matrix n n ℝ} :
    Function.Bijective (genSylvesterMap A B C D) ↔
      IsAffineRegularPencil A C ∧ IsAffineRegularPencil D B ∧
        Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B) ∧
        (IsUnit C ∨ IsUnit B) := by
  rw [← bijective_genSylvesterMap_map_ofReal_iff, bijective_genSylvesterMap_iff,
    isAffineRegularPencil_map_ofReal_iff, isAffineRegularPencil_map_ofReal_iff,
    disjointPencilSpectrum_iff_disjoint_pencilSpectrum_and_isUnit,
    ← complexPencilSpectrum_def, ← complexPencilSpectrum_def,
    isUnit_map_ofRealHom_iff, isUnit_map_ofRealHom_iff]

end RealChuCorollaries

/-! ### 4. Concrete `Fin 2` positive and real-versus-complex sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` positive witness over `ℝ`: non-scalar regular pencils `(A, C)` and `(D, B)`
with disjoint complexified generalized spectra `{2, 3 / 2}` and `{-1}` for which
`Matrix.genSylvesterMap A B C D` is bijective and uniquely solves `A * X * B - C * X * D = E`. -/
theorem exists_nonScalar_real_genSylvester_fin_two_witness :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      A 0 1 ≠ 0 ∧ D 1 0 ≠ 0 ∧ C 0 0 ≠ C 1 1 ∧
        IsAffineRegularPencil A C ∧ IsAffineRegularPencil D B ∧
        Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D B) ∧
        Function.Bijective (genSylvesterMap A B C D) ∧
        ∀ E : Matrix (Fin 2) (Fin 2) ℝ, ∃! X : Matrix (Fin 2) (Fin 2) ℝ,
          A * X * B - C * X * D = E := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 3 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -2 else 0
  have hC_unit : IsUnit C := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    simp [C]
  have hAC : IsAffineRegularPencil A C := isAffineRegularPencil_of_isUnit_right hC_unit
  have hDC : IsAffineRegularPencil D C := isAffineRegularPencil_of_isUnit_right hC_unit
  have hdisj : Disjoint (complexPencilSpectrum A C) (complexPencilSpectrum D C) := by
    rw [Set.disjoint_left]
    intro z hzAC hzDC
    rw [mem_complexPencilSpectrum_iff_det_eq_zero, det_fin_two] at hzAC hzDC
    simp only [A, C, D, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, of_apply,
      Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, and_false,
      false_and, one_ne_zero, map_ofNat, map_one, map_zero, map_neg, smul_eq_mul, mul_zero,
      sub_zero, mul_one] at hzAC hzDC
    have hzD' : (1 + z) * (1 + z) = 0 := by linear_combination hzDC / 2
    have hz_neg1 : z = -1 := by
      rcases mul_eq_zero.mp hzD' with h1 | h1 <;> linear_combination h1
    rw [hz_neg1] at hzAC
    norm_num at hzAC
  have hbij : Function.Bijective (genSylvesterMap A C C D) :=
    bijective_real_genSylvesterMap_of_complexPencilSpectrum hAC hDC hdisj (Or.inl hC_unit)
  refine ⟨A, C, C, D, ?_, ?_, ?_, hAC, hDC, hdisj, hbij, fun E ↦
    existsUnique_real_genSylvester_of_complexPencilSpectrum hAC hDC hdisj (Or.inl hC_unit) E⟩
  · simp [A]
  · simp [D]
  · simp [C]

/-- **Real-versus-complex generalized spectrum sharpness on `Fin 2`.** With skew-symmetric real
matrices `A = [[0, -2], [2, 0]]` and `B = [[0, 1/2], [-1/2, 0]]` and `C = D = 1`, both `(A, 1)` and
`(1, B)` are regular real pencils whose real generalized spectra `pencilSpectrum A 1` and
`pencilSpectrum 1 B` are empty (hence disjoint), yet `2 * Complex.I` lies in
`complexPencilSpectrum A 1 ∩ complexPencilSpectrum 1 B` and `genSylvesterMap A B 1 1 1 = 0`, so
`genSylvesterMap A B 1 1` is not injective. -/
theorem real_pencilSpectrum_sharpness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 0 then 2 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 / 2 else if i = 1 ∧ j = 0 then -(1 / 2) else 0
    IsAffineRegularPencil A 1 ∧
      IsAffineRegularPencil 1 B ∧
      pencilSpectrum A 1 = ∅ ∧
      pencilSpectrum 1 B = ∅ ∧
      Disjoint (pencilSpectrum A 1) (pencilSpectrum 1 B) ∧
      2 * Complex.I ∈ complexPencilSpectrum A 1 ∩ complexPencilSpectrum 1 B ∧
      genSylvesterMap A B 1 1 1 = 0 ∧
      ¬ Function.Injective (genSylvesterMap A B 1 1) := by
  intro A B
  have hAC : IsAffineRegularPencil A 1 := isAffineRegularPencil_of_isUnit_right isUnit_one
  have hDB : IsAffineRegularPencil 1 B := isAffineRegularPencil_of_isUnit_left isUnit_one
  have hspecA : pencilSpectrum A 1 = ∅ := by
    ext μ
    rw [mem_pencilSpectrum_iff_det_eq_zero, det_fin_two]
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply, Fin.isValue,
      and_false, ↓reduceIte, and_self, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, one_ne_zero,
      false_and, smul_eq_mul, mul_one, mul_zero, sub_zero, Set.mem_empty_iff_false, iff_false]
    intro h
    nlinarith [sq_nonneg μ]
  have hspecB : pencilSpectrum 1 B = ∅ := by
    ext μ
    rw [mem_pencilSpectrum_iff_det_eq_zero, det_fin_two]
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, of_apply, Fin.isValue,
      and_false, ↓reduceIte, and_self, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, one_ne_zero,
      false_and, smul_eq_mul, mul_zero, sub_zero, Set.mem_empty_iff_false, iff_false]
    intro h
    nlinarith [sq_nonneg μ]
  have hdisj : Disjoint (pencilSpectrum A 1) (pencilSpectrum 1 B) := by
    rw [hspecA, hspecB]
    exact Set.disjoint_empty ∅
  have h2I_A : 2 * Complex.I ∈ complexPencilSpectrum A 1 := by
    rw [mem_complexPencilSpectrum_iff_det_eq_zero, det_fin_two]
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      of_apply, Fin.isValue, and_false, ↓reduceIte, and_self, Fin.zero_eq_one_iff,
      Nat.succ_succ_ne_one, one_ne_zero, false_and, map_zero, map_one, map_neg, map_ofNat,
      smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub]
    linear_combination 4 * Complex.I_sq
  have h2I_B : 2 * Complex.I ∈ complexPencilSpectrum 1 B := by
    rw [mem_complexPencilSpectrum_iff_det_eq_zero, det_fin_two]
    simp only [B, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
      of_apply, Fin.isValue, and_false, ↓reduceIte, and_self, Fin.zero_eq_one_iff,
      Nat.succ_succ_ne_one, one_ne_zero, false_and, map_zero, map_one, map_neg, map_div₀,
      map_ofNat, smul_eq_mul, mul_zero, sub_zero, zero_sub]
    linear_combination Complex.I_sq
  have hker : genSylvesterMap A B 1 1 1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, genSylvesterMap_apply, Matrix.mul_apply]
  have hnot_inj : ¬ Function.Injective (genSylvesterMap A B 1 1) := by
    intro hinj
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := hinj (by rw [hker, map_zero])
    have hval : (1 : ℝ) = 0 := by simpa using congr_fun₂ h10 (0 : Fin 2) (0 : Fin 2)
    exact one_ne_zero hval
  exact ⟨hAC, hDB, hspecA, hspecB, hdisj, ⟨h2I_A, h2I_B⟩, hker, hnot_inj⟩

/-- Existential packaging of `Matrix.real_pencilSpectrum_sharpness_fin_two`: disjointness of real
generalized spectra `pencilSpectrum A C` and `pencilSpectrum D B` (even with `IsUnit C` and
`IsUnit D`) does not suffice for injectivity of `Matrix.genSylvesterMap A B C D` over `ℝ`. -/
theorem exists_real_pencilSpectrum_disjoint_not_injective_fin_two :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      IsAffineRegularPencil A C ∧ IsAffineRegularPencil D B ∧ IsUnit C ∧ IsUnit D ∧
        Disjoint (pencilSpectrum A C) (pencilSpectrum D B) ∧
        ¬ Function.Injective (genSylvesterMap A B C D) := by
  obtain ⟨hAC, hDB, _, _, hdisj, _, _, hnot_inj⟩ := real_pencilSpectrum_sharpness_fin_two
  exact ⟨_, _, 1, 1, hAC, hDB, isUnit_one, isUnit_one, hdisj, hnot_inj⟩

end Witnesses

end Matrix
