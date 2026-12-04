module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Drazin
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import PaperLib.RingTheory.CoreInverse.DrazinMoorePenrose
public import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Matrix, Ring, and Endomorphism Interoperability for Drazin, Group, and Moore–Penrose Inverses

This module establishes the interoperability bridge between matrix-theoretic, ring-theoretic, and
endomorphism-theoretic formulations of the Drazin inverse, the group inverse, and the
Moore–Penrose pseudoinverse, together with a complete characterization of EP, normal, and
Hermitian matrices over any star-ordered field.

## Main declarations

1. **Matrix ↔ Ring ↔ Endomorphism Bridge**:
   - `Matrix.PseudoinverseInterop.drazin_iff_ringDrazin` transfers `IsDrazinInverseOf` between
     `Matrix n n R` and `Module.End R (n → R)` via `Matrix.mulVecLin`, with companion transfer
     lemmas for `IsDrazinInvertible`, `IsGroupInvertible`, `drazinIndex`, `drazinInverse`, and
     `drazinSpectralIdempotent`.
   - Exact characterizations of `drazinIndex A ≤ 1` in terms of group invertibility,
     inner/reflexive inverse properties of `drazinInverse A`, and rank stabilization
     `A.rank = (A ^ 2).rank`.
2. **Hermitian, Normal, and EP Matrices over Star-Ordered Fields**:
   - Range and kernel identities for the orthogonal projectors `A * A.pinv` and `A.pinv * A`,
     and uniqueness of Hermitian idempotents with a given range or kernel.
   - Full equivalence chain for EP matrices (`groupInverse_eq_pinv_iff_range_eq_conjTranspose`,
     `drazinInverse_eq_pinv_iff_range_eq_conjTranspose`, `drazinInverse_eq_pinv_iff_commute_pinv`,
     `drazinInverse_eq_pinv_iff_ker_eq_ker_conjTranspose`, and
     `drazinInverse_eq_pinv_iff_isDrazinInverseOf_pinv_one`).
   - Direct consequences for normal (`IsStarNormal`) and Hermitian (`Matrix.IsHermitian`)
     matrices via `ker_conjTranspose_mul_self` and `ker_mul_conjTranspose`, including
     `drazin_eq_pinv_of_isHermitian`, without analytic prerequisites.
   - Bridge from `StarRing.DrazinMoorePenrose` identities to `Matrix.pinv`.
3. **Spectral and Polynomial Transfer**:
   - Polynomial representations of `drazinInverse A`, `drazinSpectralIdempotent A`, and `A.pinv`
     for EP, normal, and Hermitian matrices.
   - Spectrum, Drazin spectrum, eigenvector, generalized nullspace, and spectral idempotent
     range/kernel characterizations.
4. **Concrete Hierarchy Witnesses over `ℚ`**:
   - Five explicit rational singular matrices strictly separating the five-level hierarchy
     Hermitian ⊊ Normal ⊊ EP ⊊ Group-invertible ⊊ Drazin-invertible.

All results are proved under standard Lean axioms.
-/

public section

namespace Matrix.PseudoinverseInterop

open scoped Matrix Polynomial

/-! ### Section 1: Matrix ↔ Ring ↔ Endomorphism Drazin and Group Bridge -/

section EndomorphismBridge

variable {R : Type*} {n : Type*} [Fintype n] [DecidableEq n]

private lemma toLinAlgEquiv'_eq_mulVecLin [CommSemiring R] (A : Matrix n n R) :
    Matrix.toLinAlgEquiv' A = A.mulVecLin :=
  rfl

/-- Matrix-ring characterization of `IsDrazinInverseOf` via the three defining matrix equations. -/
theorem isDrazinInverseOf_matrix_iff_equations [Semiring R] {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf A X k ↔ A * X = X * A ∧ X * A * X = X ∧ A ^ (k + 1) * X = A ^ k := by
  rw [isDrazinInverseOf_iff_pow_succ_mul, Commute, SemiconjBy]

/-- Exact equivalence between the endomorphism Drazin inverse on `n → R` (via `Matrix.mulVecLin`)
and the ring-theoretic Drazin inverse in `Matrix n n R`. -/
theorem drazin_iff_ringDrazin [CommSemiring R] {A X : Matrix n n R} {k : ℕ} :
    IsDrazinInverseOf A.mulVecLin X.mulVecLin k ↔ IsDrazinInverseOf A X k := by
  simpa [toLinAlgEquiv'_eq_mulVecLin] using
    (isDrazinInverseOf_map_iff_of_injective
      (f := (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)))
      Matrix.toLinAlgEquiv'.injective (a := A) (x := X) (k := k))

/-- `A.mulVecLin` is Drazin invertible as an endomorphism if and only if `A` is Drazin invertible
in `Matrix n n R`. -/
theorem isDrazinInvertible_mulVecLin_iff [CommSemiring R] (A : Matrix n n R) :
    IsDrazinInvertible A.mulVecLin ↔ IsDrazinInvertible A := by
  simpa [toLinAlgEquiv'_eq_mulVecLin] using
    (isDrazinInvertible_map_iff_of_bijective
      (f := (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)))
      Matrix.toLinAlgEquiv'.bijective (a := A))

/-- `A.mulVecLin` is group invertible as an endomorphism if and only if `A` is group invertible
in `Matrix n n R`. -/
theorem isGroupInvertible_mulVecLin_iff [CommSemiring R] (A : Matrix n n R) :
    IsGroupInvertible A.mulVecLin ↔ IsGroupInvertible A := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨Matrix.toLinAlgEquiv'.symm T, ?_⟩
    rw [← drazin_iff_ringDrazin]
    have hT' : (Matrix.toLinAlgEquiv'.symm T).mulVecLin = T :=
      Matrix.toLinAlgEquiv'.apply_symm_apply T
    rw [hT']
    exact hT
  · rintro ⟨X, hX⟩
    exact ⟨X.mulVecLin, drazin_iff_ringDrazin.mpr hX⟩

/-- The Drazin index of `A.mulVecLin` agrees with the Drazin index of `A`. -/
theorem drazinIndex_mulVecLin [CommSemiring R] (A : Matrix n n R) :
    drazinIndex A.mulVecLin = drazinIndex A := by
  simpa [toLinAlgEquiv'_eq_mulVecLin] using
    (drazinIndex_map_of_bijective
      (f := (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)))
      Matrix.toLinAlgEquiv'.bijective A)

/-- The Drazin inverse of `A.mulVecLin` is `(drazinInverse A).mulVecLin`. -/
theorem drazinInverse_mulVecLin [CommSemiring R] (A : Matrix n n R) :
    drazinInverse A.mulVecLin = (drazinInverse A).mulVecLin :=
  (AlgEquiv.map_drazinInverse
    (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)) A).symm

/-- The Drazin spectral idempotent of `A.mulVecLin` is `(drazinSpectralIdempotent A).mulVecLin`. -/
theorem drazinSpectralIdempotent_mulVecLin [CommRing R] (A : Matrix n n R) :
    drazinSpectralIdempotent A.mulVecLin = (drazinSpectralIdempotent A).mulVecLin :=
  (AlgEquiv.map_drazinSpectralIdempotent
    (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)) A).symm

end EndomorphismBridge

section IndexLeOne

variable {R K : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Drazin-invertible matrix over a semiring, group invertibility is equivalent to having
Drazin index at most `1`. -/
theorem isGroupInvertible_iff_drazinIndex_le_one_of_isDrazinInvertible [Semiring R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 := by
  constructor
  · rintro ⟨X, hX⟩
    exact hX.drazinIndex_le
  · intro hk
    exact ⟨drazinInverse A, (hA.isDrazinInverseOf_iff_drazinIndex_le).mpr hk⟩

/-- For a Drazin-invertible matrix over a semiring, `drazinInverse A` is a Drazin inverse of
index `1` if and only if `drazinIndex A ≤ 1`. -/
theorem isDrazinInverseOf_one_iff_drazinIndex_le_one_of_isDrazinInvertible [Semiring R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    IsDrazinInverseOf A (drazinInverse A) 1 ↔ drazinIndex A ≤ 1 :=
  hA.isDrazinInverseOf_iff_drazinIndex_le

/-- For a Drazin-invertible matrix over a semiring, `A * drazinInverse A * A = A` holds if and
only if `drazinIndex A ≤ 1`. -/
theorem mul_drazinInverse_mul_eq_self_iff_drazinIndex_le_one_of_isDrazinInvertible [Semiring R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    A * drazinInverse A * A = A ↔ drazinIndex A ≤ 1 := by
  rw [← isDrazinInverseOf_one_iff_drazinIndex_le_one_of_isDrazinInvertible hA,
    Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
  constructor
  · intro h
    exact ⟨h, drazinInverse_mul_self A, (commute_drazinInverse A).eq⟩
  · exact fun h ↦ h.1

/-- For a Drazin-invertible matrix over a semiring, `drazinInverse A` is an inner inverse of `A`
if and only if `drazinIndex A ≤ 1`. -/
theorem isInnerInverse_drazinInverse_iff_drazinIndex_le_one_of_isDrazinInvertible [Semiring R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    Matrix.IsInnerInverse A (drazinInverse A) ↔ drazinIndex A ≤ 1 := by
  rw [Matrix.isInnerInverse_iff,
    mul_drazinInverse_mul_eq_self_iff_drazinIndex_le_one_of_isDrazinInvertible hA]

/-- For a Drazin-invertible matrix over a semiring, `drazinInverse A` is a reflexive inverse of
`A` if and only if `drazinIndex A ≤ 1`. -/
theorem isReflexiveInverse_drazinInverse_iff_drazinIndex_le_one_of_isDrazinInvertible [Semiring R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    Matrix.IsReflexiveInverse A (drazinInverse A) ↔ drazinIndex A ≤ 1 := by
  rw [Matrix.isReflexiveInverse_iff,
    ← mul_drazinInverse_mul_eq_self_iff_drazinIndex_le_one_of_isDrazinInvertible hA]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, drazinInverse_mul_self A⟩⟩

/-- Over a field, a square matrix is group invertible if and only if `drazinIndex A ≤ 1`. -/
theorem isGroupInvertible_iff_drazinIndex_le_one [Field K] (A : Matrix n n K) :
    IsGroupInvertible A ↔ drazinIndex A ≤ 1 :=
  Matrix.isGroupInvertible_iff_drazinIndex_le_one_of_field A

/-- Over a field, `IsDrazinInverseOf A (drazinInverse A) 1` holds if and only if
`drazinIndex A ≤ 1`. -/
theorem isDrazinInverseOf_one_iff_drazinIndex_le_one [Field K] (A : Matrix n n K) :
    IsDrazinInverseOf A (drazinInverse A) 1 ↔ drazinIndex A ≤ 1 :=
  isDrazinInverseOf_one_iff_drazinIndex_le_one_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, `A * drazinInverse A * A = A` holds if and only if `drazinIndex A ≤ 1`. -/
theorem mul_drazinInverse_mul_eq_self_iff_drazinIndex_le_one [Field K] (A : Matrix n n K) :
    A * drazinInverse A * A = A ↔ drazinIndex A ≤ 1 :=
  mul_drazinInverse_mul_eq_self_iff_drazinIndex_le_one_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, `drazinInverse A` is an inner inverse of `A` if and only if
`drazinIndex A ≤ 1`. -/
theorem isInnerInverse_drazinInverse_iff_drazinIndex_le_one [Field K] (A : Matrix n n K) :
    Matrix.IsInnerInverse A (drazinInverse A) ↔ drazinIndex A ≤ 1 :=
  isInnerInverse_drazinInverse_iff_drazinIndex_le_one_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, `drazinInverse A` is a reflexive inverse of `A` if and only if
`drazinIndex A ≤ 1`. -/
theorem isReflexiveInverse_drazinInverse_iff_drazinIndex_le_one [Field K] (A : Matrix n n K) :
    Matrix.IsReflexiveInverse A (drazinInverse A) ↔ drazinIndex A ≤ 1 :=
  isReflexiveInverse_drazinInverse_iff_drazinIndex_le_one_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, `drazinIndex A ≤ 1` holds if and only if `A.rank = (A ^ 2).rank`. -/
theorem drazinIndex_le_one_iff_rank_eq_rank_sq [Field K] (A : Matrix n n K) :
    drazinIndex A ≤ 1 ↔ A.rank = (A ^ 2).rank := by
  rw [← isGroupInvertible_iff_drazinIndex_le_one, Matrix.isGroupInvertible_iff_rank_eq_rank_pow_two]

end IndexLeOne

/-! ### Section 2: Hermitian, Normal, and EP Matrices over Star-Ordered Fields -/

section ProjectorsAndEP

variable {R : Type*} {m n : Type*}

private lemma isStarNormal_of_isHermitian [Semiring R] [StarRing R] [Fintype n]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    IsStarNormal A :=
  IsSelfAdjoint.isStarNormal hA

private lemma isMoorePenroseInverse_iff_starRing [Semiring R] [StarRing R] [Fintype n]
    {A G : Matrix n n R} :
    Matrix.IsMoorePenroseInverse A G ↔ StarRing.IsMoorePenroseInverse A G := by
  rw [Matrix.isMoorePenroseInverse_iff, StarRing.isMoorePenroseInverse_iff]
  rfl

/-- Two Hermitian idempotent matrices with equal column spaces are equal. -/
theorem eq_of_isHermitian_of_idempotent_of_range_eq [CommSemiring R] [StarRing R]
    [Fintype n] {P Q : Matrix n n R}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hrange : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q := by
  classical
  have hPQ : P * Q = Q := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : Q *ᵥ Pi.single j 1 ∈ LinearMap.range P.mulVecLin := by
      rw [hrange]
      exact ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨u, hu⟩
    change (P * Q) *ᵥ Pi.single j 1 = Q *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, ← hu]
    change P *ᵥ (P *ᵥ u) = P *ᵥ u
    rw [Matrix.mulVec_mulVec, hP2]
  have hQP : Q * P = P := by
    apply Matrix.ext_of_mulVec_single
    intro j
    have hmem : P *ᵥ Pi.single j 1 ∈ LinearMap.range Q.mulVecLin := by
      rw [← hrange]
      exact ⟨Pi.single j 1, rfl⟩
    rcases hmem with ⟨u, hu⟩
    change (Q * P) *ᵥ Pi.single j 1 = P *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, ← hu]
    change Q *ᵥ (Q *ᵥ u) = Q *ᵥ u
    rw [Matrix.mulVec_mulVec, hQ2]
  have hQP_eq_Q : Q * P = Q := by
    calc
      Q * P = Qᴴ * Pᴴ := by rw [hQ.eq, hP.eq]
      _ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
      _ = Qᴴ := by rw [hPQ]
      _ = Q := hQ.eq
  exact hQP.symm.trans hQP_eq_Q

private lemma range_one_sub_eq_ker_of_idempotent [CommRing R] [Fintype n] [DecidableEq n]
    {P : Matrix n n R} (hP2 : P * P = P) :
    LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2,
      sub_self]
  · intro hv
    refine ⟨v, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]

/-- Two Hermitian idempotent matrices with equal kernels are equal. -/
theorem eq_of_isHermitian_of_idempotent_of_ker_eq [CommRing R] [StarRing R]
    [Fintype n] {P Q : Matrix n n R}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q)
    (hker : LinearMap.ker P.mulVecLin = LinearMap.ker Q.mulVecLin) : P = Q := by
  classical
  have h1P : (1 - P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
  have h1Q : (1 - Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ.eq]
  have h1P2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hP2, sub_self, sub_zero]
  have h1Q2 : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hQ2, sub_self, sub_zero]
  have hrange : LinearMap.range (1 - P).mulVecLin = LinearMap.range (1 - Q).mulVecLin := by
    rw [range_one_sub_eq_ker_of_idempotent hP2, range_one_sub_eq_ker_of_idempotent hQ2, hker]
  have hsub := eq_of_isHermitian_of_idempotent_of_range_eq h1P h1Q h1P2 h1Q2 hrange
  exact sub_right_inj.mp hsub

variable [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

private lemma isMoorePenroseInvertible_of_starOrderedRing [Fintype n] (A : Matrix n n R) :
    StarRing.IsMoorePenroseInvertible A :=
  ⟨A.pinv, isMoorePenroseInverse_iff_starRing.mp (Matrix.isMoorePenroseInverse_pinv A)⟩

private lemma pinv_eq_starRing_moorePenroseInverse [Fintype n] (A : Matrix n n R) :
    A.pinv = StarRing.moorePenroseInverse A :=
  (isMoorePenroseInverse_iff_starRing.mp
    (Matrix.isMoorePenroseInverse_pinv A)).eq_moorePenroseInverse

/-- The column space of `A * A.pinv` equals the column space of `A`. -/
theorem range_mul_pinv_mulVecLin [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.range (A * A.pinv).mulVecLin = LinearMap.range A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨A.pinv *ᵥ w, Matrix.mulVec_mulVec w A A.pinv⟩
  · rintro ⟨w, rfl⟩
    refine ⟨A *ᵥ w, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- The column space of `A.pinv * A` equals the column space of `Aᴴ`. -/
theorem range_pinv_mul_mulVecLin [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨A.pinvᴴ *ᵥ w, ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul A).eq]
  · rintro ⟨w, rfl⟩
    refine ⟨Aᴴ *ᵥ w, ?_⟩
    have hmul : A.pinv * A * Aᴴ = Aᴴ := by
      calc
        A.pinv * A * Aᴴ = (A.pinv * A)ᴴ * Aᴴ := by rw [(Matrix.isHermitian_pinv_mul A).eq]
        _ = (A * (A.pinv * A))ᴴ := (Matrix.conjTranspose_mul A (A.pinv * A)).symm
        _ = (A * A.pinv * A)ᴴ := by rw [Matrix.mul_assoc]
        _ = Aᴴ := by rw [Matrix.mul_pinv_mul_self]
    rw [Matrix.mulVec_mulVec, hmul]

/-- The kernel of `A.pinv * A` equals the kernel of `A`. -/
theorem ker_pinv_mul_mulVecLin [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.ker (A.pinv * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    calc
      A *ᵥ v = (A * A.pinv * A) *ᵥ v := by rw [Matrix.mul_pinv_mul_self]
      _ = (A * (A.pinv * A)) *ᵥ v := by rw [Matrix.mul_assoc]
      _ = A *ᵥ ((A.pinv * A) *ᵥ v) := (Matrix.mulVec_mulVec v A (A.pinv * A)).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- The kernel of `A * A.pinv` equals the kernel of `Aᴴ`. -/
theorem ker_mul_pinv_mulVecLin [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.ker (A * A.pinv).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hmul : Aᴴ * (A * A.pinv) = Aᴴ := by
      calc
        Aᴴ * (A * A.pinv) = Aᴴ * (A * A.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv A).eq]
        _ = (A * A.pinv * A)ᴴ := (Matrix.conjTranspose_mul (A * A.pinv) A).symm
        _ = Aᴴ := by rw [Matrix.mul_pinv_mul_self]
    calc
      Aᴴ *ᵥ v = (Aᴴ * (A * A.pinv)) *ᵥ v := by rw [hmul]
      _ = Aᴴ *ᵥ ((A * A.pinv) *ᵥ v) := (Matrix.mulVec_mulVec v Aᴴ (A * A.pinv)).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]
  · intro hv
    calc
      (A * A.pinv) *ᵥ v = (A * A.pinv)ᴴ *ᵥ v := by rw [(Matrix.isHermitian_mul_pinv A).eq]
      _ = (A.pinvᴴ * Aᴴ) *ᵥ v := by rw [Matrix.conjTranspose_mul]
      _ = A.pinvᴴ *ᵥ (Aᴴ *ᵥ v) := (Matrix.mulVec_mulVec v A.pinvᴴ Aᴴ).symm
      _ = 0 := by rw [hv, Matrix.mulVec_zero]

private lemma commute_pinv_iff_isDrazinInverseOf_one [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    A * A.pinv = A.pinv * A ↔ IsDrazinInverseOf A A.pinv 1 := by
  rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
  exact ⟨fun h ↦ ⟨Matrix.mul_pinv_mul_self A, Matrix.pinv_mul_self_mul_pinv A, h⟩, fun h ↦ h.2.2⟩

/-- `drazinInverse A = A.pinv` holds if and only if `A.pinv` is a Drazin inverse of `A` of
index `1`. -/
theorem drazinInverse_eq_pinv_iff_isDrazinInverseOf_pinv_one [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    drazinInverse A = A.pinv ↔ IsDrazinInverseOf A A.pinv 1 := by
  constructor
  · intro h
    rw [← commute_pinv_iff_isDrazinInverseOf_one, ← h]
    exact (commute_drazinInverse A).eq
  · intro h
    exact h.eq_drazinInverse.symm

/-- `drazinInverse A = A.pinv` holds if and only if `A` commutes with `A.pinv`. -/
theorem drazinInverse_eq_pinv_iff_commute_pinv [Fintype n] [DecidableEq n] (A : Matrix n n R) :
    drazinInverse A = A.pinv ↔ A * A.pinv = A.pinv * A := by
  rw [drazinInverse_eq_pinv_iff_isDrazinInverseOf_pinv_one,
    commute_pinv_iff_isDrazinInverseOf_one]

/-- `drazinInverse A = A.pinv` holds if and only if `A` and `Aᴴ` have the same column space
(the EP matrix condition). -/
theorem drazinInverse_eq_pinv_iff_range_eq_conjTranspose [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    drazinInverse A = A.pinv ↔
      LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  rw [drazinInverse_eq_pinv_iff_commute_pinv]
  constructor
  · intro hcomm
    rw [← range_mul_pinv_mulVecLin, hcomm, range_pinv_mul_mulVecLin]
  · intro hrange
    have hP2 : (A * A.pinv) * (A * A.pinv) = A * A.pinv :=
      (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left.eq
    have hQ2 : (A.pinv * A) * (A.pinv * A) = A.pinv * A :=
      (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right.eq
    refine eq_of_isHermitian_of_idempotent_of_range_eq
      (Matrix.isHermitian_mul_pinv A) (Matrix.isHermitian_pinv_mul A) hP2 hQ2 ?_
    rw [range_mul_pinv_mulVecLin, range_pinv_mul_mulVecLin, hrange]

/-- `drazinInverse A = A.pinv` holds if and only if `A` and `Aᴴ` have the same kernel. -/
theorem drazinInverse_eq_pinv_iff_ker_eq_ker_conjTranspose [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    drazinInverse A = A.pinv ↔
      LinearMap.ker A.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  rw [drazinInverse_eq_pinv_iff_commute_pinv]
  constructor
  · intro hcomm
    rw [← ker_pinv_mul_mulVecLin, ← hcomm, ker_mul_pinv_mulVecLin]
  · intro hker
    have hP2 : (A * A.pinv) * (A * A.pinv) = A * A.pinv :=
      (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left.eq
    have hQ2 : (A.pinv * A) * (A.pinv * A) = A.pinv * A :=
      (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right.eq
    refine eq_of_isHermitian_of_idempotent_of_ker_eq
      (Matrix.isHermitian_mul_pinv A) (Matrix.isHermitian_pinv_mul A) hP2 hQ2 ?_
    rw [ker_mul_pinv_mulVecLin, ker_pinv_mul_mulVecLin, hker]

/-- A square matrix over a star-ordered field is group invertible with group inverse equal to
`A.pinv` if and only if `A` and `Aᴴ` have the same column space. -/
theorem groupInverse_eq_pinv_iff_range_eq_conjTranspose [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    (IsGroupInvertible A ∧ drazinInverse A = A.pinv) ↔
      LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  rw [← drazinInverse_eq_pinv_iff_range_eq_conjTranspose]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨?_, h⟩
    exact ⟨A.pinv, (drazinInverse_eq_pinv_iff_isDrazinInverseOf_pinv_one A).mp h⟩

/-- Over a star-ordered field, the kernel of `Aᴴ * A` equals the kernel of `A`. -/
theorem ker_conjTranspose_mul_self [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.ker (Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hdot : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = 0 := by
      calc
        star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
            = (star v ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ v)) := (Matrix.dotProduct_mulVec (star v) Aᴴ (A *ᵥ v)).symm
        _ = star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, dotProduct_zero]
    exact dotProduct_star_self_eq_zero.mp hdot
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Over a star-ordered field, the kernel of `A * Aᴴ` equals the kernel of `Aᴴ`. -/
theorem ker_mul_conjTranspose [Fintype m] [Fintype n] (A : Matrix m n R) :
    LinearMap.ker (A * Aᴴ).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  simpa [Matrix.conjTranspose_conjTranspose] using ker_conjTranspose_mul_self Aᴴ

/-- A normal matrix over a star-ordered field satisfies `ker A = ker Aᴴ`. -/
theorem ker_eq_ker_conjTranspose_of_isStarNormal [Fintype n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    LinearMap.ker A.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  have hcomm : Aᴴ * A = A * Aᴴ := hA.star_comm_self.eq
  rw [← ker_conjTranspose_mul_self A, hcomm, ker_mul_conjTranspose A]

/-- A normal matrix over a star-ordered field satisfies `range A = range Aᴴ`. -/
theorem range_eq_range_conjTranspose_of_isStarNormal [Fintype n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  classical
  rw [← drazinInverse_eq_pinv_iff_range_eq_conjTranspose,
    drazinInverse_eq_pinv_iff_ker_eq_ker_conjTranspose]
  exact ker_eq_ker_conjTranspose_of_isStarNormal hA

/-- For any normal matrix over a star-ordered field, the Drazin inverse equals the
Moore–Penrose pseudoinverse. -/
theorem drazin_eq_pinv_of_isStarNormal [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    drazinInverse A = A.pinv :=
  (drazinInverse_eq_pinv_iff_ker_eq_ker_conjTranspose A).mpr
    (ker_eq_ker_conjTranspose_of_isStarNormal hA)

/-- Every normal matrix over a star-ordered field is group invertible. -/
theorem isGroupInvertible_of_isStarNormal [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    IsGroupInvertible A :=
  ((groupInverse_eq_pinv_iff_range_eq_conjTranspose A).mpr
    (range_eq_range_conjTranspose_of_isStarNormal hA)).1

/-- Every normal matrix over a star-ordered field has Drazin index at most `1`. -/
theorem drazinIndex_le_one_of_isStarNormal [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    drazinIndex A ≤ 1 :=
  (isGroupInvertible_iff_drazinIndex_le_one A).mp (isGroupInvertible_of_isStarNormal hA)

/-- For any normal matrix over a star-ordered field, `drazinInverse A` is the Moore–Penrose
inverse of `A`. -/
theorem isMoorePenroseInverse_drazinInverse_of_isStarNormal [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    Matrix.IsMoorePenroseInverse A (drazinInverse A) := by
  rw [drazin_eq_pinv_of_isStarNormal hA]
  exact Matrix.isMoorePenroseInverse_pinv A

/-- For any Hermitian matrix over a star-ordered field, the Drazin inverse coincides with the
Moore–Penrose pseudoinverse. -/
theorem drazin_eq_pinv_of_isHermitian [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    drazinInverse A = A.pinv :=
  drazin_eq_pinv_of_isStarNormal (isStarNormal_of_isHermitian hA)

/-- Every Hermitian matrix over a star-ordered field is group invertible. -/
theorem isGroupInvertible_of_isHermitian [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    IsGroupInvertible A :=
  isGroupInvertible_of_isStarNormal (isStarNormal_of_isHermitian hA)

/-- Every Hermitian matrix over a star-ordered field has Drazin index at most `1`. -/
theorem drazinIndex_le_one_of_isHermitian [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    drazinIndex A ≤ 1 :=
  drazinIndex_le_one_of_isStarNormal (isStarNormal_of_isHermitian hA)

/-- For any Hermitian matrix over a star-ordered field, `drazinInverse A` is the Moore–Penrose
inverse of `A`. -/
theorem isMoorePenroseInverse_drazinInverse_of_isHermitian [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    Matrix.IsMoorePenroseInverse A (drazinInverse A) :=
  isMoorePenroseInverse_drazinInverse_of_isStarNormal (isStarNormal_of_isHermitian hA)

/-- For a group-invertible matrix over a star-ordered field, the Moore–Penrose inverse of the
group inverse equals `A.pinv * A ^ 3 * A.pinv`. -/
theorem pinv_drazinInverse_of_isGroupInvertible [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsGroupInvertible A) :
    (drazinInverse A).pinv = A.pinv * A ^ 3 * A.pinv := by
  rw [pinv_eq_starRing_moorePenroseInverse, pinv_eq_starRing_moorePenroseInverse]
  exact StarRing.moorePenroseInverse_drazinInverse hA
    (isMoorePenroseInvertible_of_starOrderedRing A)

/-- For a group-invertible matrix over a star-ordered field, its Moore–Penrose pseudoinverse is
also group invertible. -/
theorem isGroupInvertible_pinv_of_isGroupInvertible [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsGroupInvertible A) :
    IsGroupInvertible A.pinv := by
  rw [pinv_eq_starRing_moorePenroseInverse]
  exact StarRing.isGroupInvertible_moorePenroseInverse hA
    (isMoorePenroseInvertible_of_starOrderedRing A)

/-- For a group-invertible matrix over a star-ordered field, the group inverse of `A.pinv` equals
`(A * drazinInverse A)ᴴ * A * (A * drazinInverse A)ᴴ`. -/
theorem drazinInverse_pinv_of_isGroupInvertible [Fintype n] [DecidableEq n]
    {A : Matrix n n R} (hA : IsGroupInvertible A) :
    drazinInverse A.pinv = (A * drazinInverse A)ᴴ * A * (A * drazinInverse A)ᴴ := by
  rw [pinv_eq_starRing_moorePenroseInverse]
  exact StarRing.drazinInverse_moorePenroseInverse hA
    (isMoorePenroseInvertible_of_starOrderedRing A)

end ProjectorsAndEP

/-! ### Section 3: Spectral and Polynomial Transfer -/

section SpectralAndPolynomial

variable {R K : Type*} {n : Type*} [Fintype n] [DecidableEq n]

/-- Over any field, the Drazin inverse of a square matrix is a polynomial in `A`. -/
theorem exists_aeval_eq_drazinInverse [Field K] (A : Matrix n n K) :
    ∃ p : K[X], Polynomial.aeval A p = drazinInverse A := by
  let k := drazinIndex A
  let g := minpoly K A /ₘ Polynomial.X ^ k
  refine ⟨Polynomial.X ^ k * (Polynomial.C (-(g.eval 0)⁻¹) * g.divX) ^ (k + 1), ?_⟩
  rw [Matrix.drazinInverse_eq_of_minpoly A]
  simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, k, g]

/-- Over any field, the Drazin spectral idempotent of a square matrix is a polynomial in `A`. -/
theorem exists_aeval_eq_drazinSpectralIdempotent [Field K] (A : Matrix n n K) :
    ∃ p : K[X], Polynomial.aeval A p = drazinSpectralIdempotent A := by
  rcases exists_aeval_eq_drazinInverse A with ⟨p, hp⟩
  refine ⟨1 - Polynomial.X * p, ?_⟩
  rw [drazinSpectralIdempotent_def, map_sub, map_one, map_mul, Polynomial.aeval_X, hp]

/-- For an EP matrix over a star-ordered field, `A.pinv` is a polynomial in `A`. -/
theorem exists_aeval_eq_pinv_of_range_eq_conjTranspose
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix n n R} (hA : LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin) :
    ∃ p : R[X], Polynomial.aeval A p = A.pinv := by
  rw [← (drazinInverse_eq_pinv_iff_range_eq_conjTranspose A).mpr hA]
  exact exists_aeval_eq_drazinInverse A

/-- For a normal matrix over a star-ordered field, `A.pinv` is a polynomial in `A`. -/
theorem exists_aeval_eq_pinv_of_isStarNormal
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix n n R} (hA : IsStarNormal A) :
    ∃ p : R[X], Polynomial.aeval A p = A.pinv := by
  rw [← drazin_eq_pinv_of_isStarNormal hA]
  exact exists_aeval_eq_drazinInverse A

/-- For a Hermitian matrix over a star-ordered field, `A.pinv` is a polynomial in `A`. -/
theorem exists_aeval_eq_pinv_of_isHermitian
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {A : Matrix n n R} (hA : A.IsHermitian) :
    ∃ p : R[X], Polynomial.aeval A p = A.pinv :=
  exists_aeval_eq_pinv_of_isStarNormal (isStarNormal_of_isHermitian hA)

/-- The spectrum of `A.mulVecLin` coincides with the spectrum of `A`. -/
theorem spectrum_mulVecLin [CommRing R] (A : Matrix n n R) :
    spectrum R A.mulVecLin = spectrum R A := by
  simpa [toLinAlgEquiv'_eq_mulVecLin] using
    (AlgEquiv.spectrum_eq
      (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] Module.End R (n → R)) A)

/-- The Drazin spectrum of `A.mulVecLin` coincides with the Drazin spectrum of `A`. -/
theorem drazinSpectrum_mulVecLin [CommRing R] (A : Matrix n n R) :
    drazinSpectrum R A.mulVecLin = drazinSpectrum R A := by
  ext z
  rw [mem_drazinSpectrum_iff, mem_drazinSpectrum_iff]
  have hmap : A.mulVecLin - algebraMap R (Module.End R (n → R)) z =
      (A - algebraMap R (Matrix n n R) z).mulVecLin := by
    change Matrix.toLinAlgEquiv' A - algebraMap R (Module.End R (n → R)) z =
      Matrix.toLinAlgEquiv' (A - algebraMap R (Matrix n n R) z)
    rw [map_sub, AlgEquiv.commutes]
  rw [hmap, isDrazinInvertible_mulVecLin_iff]

private lemma pow_mulVec_of_eigenvector [CommSemiring R] {A : Matrix n n R} {μ : R} {v : n → R}
    (hv : A *ᵥ v = μ • v) : ∀ m : ℕ, (A ^ m) *ᵥ v = μ ^ m • v
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', ← Matrix.mulVec_mulVec, pow_mulVec_of_eigenvector hv m,
        Matrix.mulVec_smul, hv, smul_smul, mul_comm, pow_succ']

/-- On any eigenvector with nonzero eigenvalue `μ`, `drazinInverse A` acts as scalar
multiplication by `μ⁻¹`. -/
theorem drazinInverse_mulVec_of_eigenvector [Field K] {A : Matrix n n K} {μ : K} {v : n → K}
    (hv : A *ᵥ v = μ • v) (hμ : μ ≠ 0) :
    drazinInverse A *ᵥ v = μ⁻¹ • v := by
  set k := drazinIndex A
  have hD : IsDrazinInverseOf A (drazinInverse A) k :=
    (Matrix.isDrazinInvertible_of_field A).isDrazinInverseOf_drazinInverse
  have hmul : drazinInverse A * A ^ (k + 1) = A ^ k :=
    hD.mul_pow_succ_eq_pow le_rfl
  have hstep : μ ^ (k + 1) • (drazinInverse A *ᵥ v) = μ ^ k • v := by
    calc
      μ ^ (k + 1) • (drazinInverse A *ᵥ v)
          = drazinInverse A *ᵥ (μ ^ (k + 1) • v) := (Matrix.mulVec_smul _ _ _).symm
      _ = drazinInverse A *ᵥ ((A ^ (k + 1)) *ᵥ v) := by rw [pow_mulVec_of_eigenvector hv]
      _ = (drazinInverse A * A ^ (k + 1)) *ᵥ v := Matrix.mulVec_mulVec v _ _
      _ = (A ^ k) *ᵥ v := by rw [hmul]
      _ = μ ^ k • v := pow_mulVec_of_eigenvector hv k
  have hpow : μ ^ (k + 1) ≠ 0 := pow_ne_zero _ hμ
  calc
    drazinInverse A *ᵥ v
        = (μ ^ (k + 1))⁻¹ • (μ ^ (k + 1) • (drazinInverse A *ᵥ v)) := by
          rw [inv_smul_smul₀ hpow]
    _ = (μ ^ (k + 1))⁻¹ • (μ ^ k • v) := by rw [hstep]
    _ = ((μ ^ (k + 1))⁻¹ * μ ^ k) • v := by rw [smul_smul]
    _ = μ⁻¹ • v := by
          congr 1
          field_simp
          rw [pow_succ]

/-- Any vector annihilated by a power of `A` is annihilated by `drazinInverse A`. -/
theorem drazinInverse_mulVec_of_pow_mulVec_eq_zero [Semiring R] {A : Matrix n n R} {m : ℕ}
    {v : n → R} (hv : (A ^ m) *ᵥ v = 0) :
    drazinInverse A *ᵥ v = 0 := by
  have heq : drazinInverse A = drazinInverse A ^ (m + 1) * A ^ m :=
    eq_pow_succ_mul_pow_of_commute_of_mul_self
      (commute_drazinInverse A) (drazinInverse_mul_self A) m
  rw [heq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- For a Drazin-invertible matrix over a commutative ring, the range of the Drazin spectral
idempotent equals the kernel of `A ^ drazinIndex A`. -/
theorem range_drazinSpectralIdempotent_eq_ker_pow_of_isDrazinInvertible [CommRing R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    LinearMap.range (drazinSpectralIdempotent A).mulVecLin =
      LinearMap.ker (A ^ drazinIndex A).mulVecLin := by
  have hD : IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
    hA.isDrazinInverseOf_drazinInverse
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    have hkill : A ^ drazinIndex A * drazinSpectralIdempotent A = 0 := by
      rw [drazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc, ← pow_succ,
        hD.pow_succ_mul_eq_pow le_rfl, sub_self]
    rw [Matrix.mulVec_mulVec, hkill, Matrix.zero_mulVec]
  · intro hv
    refine ⟨v, ?_⟩
    rw [drazinSpectralIdempotent_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, drazinInverse_mulVec_of_pow_mulVec_eq_zero hv,
      Matrix.mulVec_zero, sub_zero]

/-- For a Drazin-invertible matrix over a commutative ring, the kernel of the Drazin spectral
idempotent equals the range of `A ^ drazinIndex A`. -/
theorem ker_drazinSpectralIdempotent_eq_range_pow_of_isDrazinInvertible [CommRing R]
    {A : Matrix n n R} (hA : IsDrazinInvertible A) :
    LinearMap.ker (drazinSpectralIdempotent A).mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin := by
  have hD : IsDrazinInverseOf A (drazinInverse A) (drazinIndex A) :=
    hA.isDrazinInverseOf_drazinInverse
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    have hv' : (A * drazinInverse A) *ᵥ v = v := by
      rw [drazinSpectralIdempotent_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
      exact hv.symm
    cases hk : drazinIndex A with
    | zero =>
        exact ⟨v, by simp⟩
    | succ k =>
        refine ⟨drazinInverse A ^ (k + 1) *ᵥ v, ?_⟩
        rw [Matrix.mulVec_mulVec,
          pow_mul_pow_eq_mul_of_commute_of_mul_self
            (commute_drazinInverse A) (drazinInverse_mul_self A) (Nat.succ_pos k),
          hv']
  · rintro ⟨w, rfl⟩
    have hkill : drazinSpectralIdempotent A * A ^ drazinIndex A = 0 := by
      rw [drazinSpectralIdempotent_def, sub_mul, one_mul, (commute_drazinInverse A).eq,
        mul_assoc, ← pow_succ', hD.mul_pow_succ_eq_pow le_rfl, sub_self]
    rw [Matrix.mulVec_mulVec, hkill, Matrix.zero_mulVec]

/-- Over a field, the range of `drazinSpectralIdempotent A` equals `ker (A ^ drazinIndex A)`. -/
theorem range_drazinSpectralIdempotent_eq_ker_pow [Field K] (A : Matrix n n K) :
    LinearMap.range (drazinSpectralIdempotent A).mulVecLin =
      LinearMap.ker (A ^ drazinIndex A).mulVecLin :=
  range_drazinSpectralIdempotent_eq_ker_pow_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, the kernel of `drazinSpectralIdempotent A` equals `range (A ^ drazinIndex A)`. -/
theorem ker_drazinSpectralIdempotent_eq_range_pow [Field K] (A : Matrix n n K) :
    LinearMap.ker (drazinSpectralIdempotent A).mulVecLin =
      LinearMap.range (A ^ drazinIndex A).mulVecLin :=
  ker_drazinSpectralIdempotent_eq_range_pow_of_isDrazinInvertible
    (Matrix.isDrazinInvertible_of_field A)

/-- Over a field, the range and kernel of `A ^ drazinIndex A` form a direct sum decomposition of
`n → K`. -/
theorem isCompl_range_pow_ker_pow [Field K] (A : Matrix n n K) :
    IsCompl (LinearMap.range (A ^ drazinIndex A).mulVecLin)
      (LinearMap.ker (A ^ drazinIndex A).mulVecLin) := by
  rw [← ker_drazinSpectralIdempotent_eq_range_pow A,
    ← range_drazinSpectralIdempotent_eq_ker_pow A]
  set P := drazinSpectralIdempotent A
  have hP2 : P * P = P := (isIdempotentElem_drazinSpectralIdempotent A).eq
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range,
      Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · rintro ⟨hvker, ⟨w, rfl⟩⟩
      rw [Matrix.mulVec_mulVec, hP2] at hvker
      exact hvker
    · rintro rfl
      exact ⟨Matrix.mulVec_zero _, ⟨0, Matrix.mulVec_zero _⟩⟩
  · rw [codisjoint_iff]
    ext v
    simp only [Submodule.mem_top, iff_true, Submodule.mem_sup, LinearMap.mem_ker,
      LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨v - P *ᵥ v, ?_, P *ᵥ v, ⟨v, rfl⟩, sub_add_cancel v (P *ᵥ v)⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP2, sub_self]

end SpectralAndPolynomial

/-! ### Section 4: Concrete 5-Way Strict Hierarchy Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- A `2 × 2` rational singular Hermitian orthogonal projection. -/
def hermitianProjWitness : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 0], ![0, 0]]

/-- Defining equation for `hermitianProjWitness`. -/
theorem hermitianProjWitness_def :
    hermitianProjWitness = Matrix.of ![![1, 0], ![0, 0]] := by
  rfl

/-- Entry evaluation of `hermitianProjWitness`. -/
@[simp]
theorem hermitianProjWitness_apply (i j : Fin 2) :
    hermitianProjWitness i j = ![![(1 : ℚ), 0], ![0, 0]] i j := by
  rfl

/-- `hermitianProjWitness` is Hermitian, singular, and its Drazin inverse is its Moore–Penrose
inverse. -/
theorem hermitianProjWitness_properties :
    hermitianProjWitness.IsHermitian ∧
      IsStarNormal hermitianProjWitness ∧
      LinearMap.range hermitianProjWitness.mulVecLin =
        LinearMap.range hermitianProjWitnessᴴ.mulVecLin ∧
      IsGroupInvertible hermitianProjWitness ∧
      ¬ IsUnit hermitianProjWitness ∧
      drazinIndex hermitianProjWitness = 1 ∧
      drazinInverse hermitianProjWitness = hermitianProjWitness ∧
      Matrix.IsMoorePenroseInverse hermitianProjWitness
        (drazinInverse hermitianProjWitness) := by
  have hH : hermitianProjWitness.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermitianProjWitness_def]
  have hN : IsStarNormal hermitianProjWitness := isStarNormal_of_isHermitian hH
  have hEP : LinearMap.range hermitianProjWitness.mulVecLin =
      LinearMap.range hermitianProjWitnessᴴ.mulVecLin := by
    rw [hH.eq]
  have hIdem : IsIdempotentElem hermitianProjWitness := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermitianProjWitness_def, Matrix.mul_apply]
  have hG : IsGroupInvertible hermitianProjWitness := hIdem.isGroupInvertible
  have hdrazin : drazinInverse hermitianProjWitness = hermitianProjWitness :=
    hIdem.drazinInverse_eq_self
  have hMP : Matrix.IsMoorePenroseInverse hermitianProjWitness
      (drazinInverse hermitianProjWitness) := by
    rw [hdrazin, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hIdem.eq, hIdem.eq]
    · rw [hIdem.eq, hIdem.eq]
    · rw [hIdem.eq]; exact hH
    · rw [hIdem.eq]; exact hH
  have hnu : ¬ IsUnit hermitianProjWitness := by
    intro hu
    have hdet : hermitianProjWitness.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hdet0 : hermitianProjWitness.det = 0 := by
      simp [hermitianProjWitness_def, Matrix.det_fin_two]
    exact hdet hdet0
  have hidx : drazinIndex hermitianProjWitness = 1 := by
    have hle := (isGroupInvertible_iff_drazinIndex_le_one _).mp hG
    have hge : 1 ≤ drazinIndex hermitianProjWitness :=
      (Matrix.one_le_drazinIndex_iff_not_isUnit _).mpr hnu
    omega
  exact ⟨hH, hN, hEP, hG, hnu, hidx, hdrazin, hMP⟩

/-- A `3 × 3` rational singular skew-symmetric normal matrix that is not Hermitian. -/
def skewNormalWitness : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]

/-- Defining equation for `skewNormalWitness`. -/
theorem skewNormalWitness_def :
    skewNormalWitness = Matrix.of ![![0, -1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  rfl

/-- Entry evaluation of `skewNormalWitness`. -/
@[simp]
theorem skewNormalWitness_apply (i j : Fin 3) :
    skewNormalWitness i j = ![![(0 : ℚ), -1, 0], ![1, 0, 0], ![0, 0, 0]] i j := by
  rfl

/-- `skewNormalWitness` is normal and singular, not Hermitian, and its Drazin inverse
`-skewNormalWitness` is its Moore–Penrose inverse. -/
theorem skewNormalWitness_properties :
    ¬ skewNormalWitness.IsHermitian ∧
      IsStarNormal skewNormalWitness ∧
      LinearMap.range skewNormalWitness.mulVecLin =
        LinearMap.range skewNormalWitnessᴴ.mulVecLin ∧
      IsGroupInvertible skewNormalWitness ∧
      ¬ IsUnit skewNormalWitness ∧
      drazinIndex skewNormalWitness = 1 ∧
      drazinInverse skewNormalWitness = -skewNormalWitness ∧
      Matrix.IsMoorePenroseInverse skewNormalWitness (drazinInverse skewNormalWitness) := by
  have hnotH : ¬ skewNormalWitness.IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp [skewNormalWitness_def] at h01
    norm_num at h01
  have hskew : skewNormalWitnessᴴ = -skewNormalWitness := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewNormalWitness_def]
  have hN : IsStarNormal skewNormalWitness := by
    refine ⟨?_⟩
    change skewNormalWitnessᴴ * skewNormalWitness = skewNormalWitness * skewNormalWitnessᴴ
    rw [hskew, neg_mul, mul_neg]
  have hEP : LinearMap.range skewNormalWitness.mulVecLin =
      LinearMap.range skewNormalWitnessᴴ.mulVecLin := by
    rw [hskew]
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨-w, by rw [Matrix.mulVec_neg, neg_neg, hw]⟩,
      fun ⟨w, hw⟩ ↦ ⟨-w, by rw [Matrix.mulVec_neg, hw]⟩⟩
  have hD : IsDrazinInverseOf skewNormalWitness (-skewNormalWitness) 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [skewNormalWitness_def, Matrix.mul_apply, Fin.sum_univ_three])
  have hG : IsGroupInvertible skewNormalWitness := ⟨-skewNormalWitness, hD⟩
  have hdrazin : drazinInverse skewNormalWitness = -skewNormalWitness :=
    hD.eq_drazinInverse.symm
  have hMP : Matrix.IsMoorePenroseInverse skewNormalWitness (drazinInverse skewNormalWitness) := by
    rw [hdrazin, Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [skewNormalWitness_def, Matrix.mul_apply, Fin.sum_univ_three])
  have hnu : ¬ IsUnit skewNormalWitness := by
    intro hu
    have hdet : skewNormalWitness.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hdet0 : skewNormalWitness.det = 0 := by
      simp [skewNormalWitness_def, Matrix.det_fin_three]
    exact hdet hdet0
  have hidx : drazinIndex skewNormalWitness = 1 := by
    have hle := (isGroupInvertible_iff_drazinIndex_le_one _).mp hG
    have hge : 1 ≤ drazinIndex skewNormalWitness :=
      (Matrix.one_le_drazinIndex_iff_not_isUnit _).mpr hnu
    omega
  exact ⟨hnotH, hN, hEP, hG, hnu, hidx, hdrazin, hMP⟩

/-- A `3 × 3` rational singular EP matrix that is not normal. -/
def epNonNormalWitness : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 0]]

/-- Defining equation for `epNonNormalWitness`. -/
theorem epNonNormalWitness_def :
    epNonNormalWitness = Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 0]] := by
  rfl

/-- Entry evaluation of `epNonNormalWitness`. -/
@[simp]
theorem epNonNormalWitness_apply (i j : Fin 3) :
    epNonNormalWitness i j = ![![(1 : ℚ), 1, 0], ![0, 1, 0], ![0, 0, 0]] i j := by
  rfl

/-- `epNonNormalWitness` is EP, singular, and group invertible with Drazin inverse equal to its
Moore–Penrose inverse, yet not normal. -/
theorem epNonNormalWitness_properties :
    ¬ IsStarNormal epNonNormalWitness ∧
      LinearMap.range epNonNormalWitness.mulVecLin =
        LinearMap.range epNonNormalWitnessᴴ.mulVecLin ∧
      IsGroupInvertible epNonNormalWitness ∧
      ¬ IsUnit epNonNormalWitness ∧
      drazinIndex epNonNormalWitness = 1 ∧
      drazinInverse epNonNormalWitness = Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 0]] ∧
      Matrix.IsMoorePenroseInverse epNonNormalWitness (drazinInverse epNonNormalWitness) := by
  let G : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, -1, 0], ![0, 1, 0], ![0, 0, 0]]
  have hnotN : ¬ IsStarNormal epNonNormalWitness := by
    intro hN
    have h00 := congrFun (congrFun hN.star_comm_self.eq 0) 0
    simp [epNonNormalWitness_def, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hMP : Matrix.IsMoorePenroseInverse epNonNormalWitness G := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [epNonNormalWitness_def, G, Matrix.mul_apply, Fin.sum_univ_three])
  have hcomm : epNonNormalWitness * G = G * epNonNormalWitness := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [epNonNormalWitness_def, G, Matrix.mul_apply, Fin.sum_univ_three]
  have hD : IsDrazinInverseOf epNonNormalWitness G 1 := by
    rw [Matrix.isDrazinInverseOf_one_iff_mul_and_comm]
    rcases (Matrix.isMoorePenroseInverse_iff).mp hMP with ⟨h1, h2, _, _⟩
    exact ⟨h1, h2, hcomm⟩
  have hdrazin : drazinInverse epNonNormalWitness = G := hD.eq_drazinInverse.symm
  have hEP : LinearMap.range epNonNormalWitness.mulVecLin =
      LinearMap.range epNonNormalWitnessᴴ.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨![w 0 + w 1, -w 0, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [epNonNormalWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rintro ⟨w, rfl⟩
      refine ⟨![-w 1, w 0 + w 1, 0], ?_⟩
      ext i
      fin_cases i <;>
        simp [epNonNormalWitness_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hG : IsGroupInvertible epNonNormalWitness := ⟨G, hD⟩
  have hnu : ¬ IsUnit epNonNormalWitness := by
    intro hu
    have hdet : epNonNormalWitness.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hdet0 : epNonNormalWitness.det = 0 := by
      simp [epNonNormalWitness_def, Matrix.det_fin_three]
    exact hdet hdet0
  have hidx : drazinIndex epNonNormalWitness = 1 := by
    have hle := (isGroupInvertible_iff_drazinIndex_le_one _).mp hG
    have hge : 1 ≤ drazinIndex epNonNormalWitness :=
      (Matrix.one_le_drazinIndex_iff_not_isUnit _).mpr hnu
    omega
  exact ⟨hnotN, hEP, hG, hnu, hidx, hdrazin, by rwa [hdrazin]⟩

/-- A `2 × 2` rational group-invertible singular matrix that is not EP. -/
def groupNonEPWitness : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![1, 1], ![0, 0]]

/-- Defining equation for `groupNonEPWitness`. -/
theorem groupNonEPWitness_def :
    groupNonEPWitness = Matrix.of ![![1, 1], ![0, 0]] := by
  rfl

/-- Entry evaluation of `groupNonEPWitness`. -/
@[simp]
theorem groupNonEPWitness_apply (i j : Fin 2) :
    groupNonEPWitness i j = ![![(1 : ℚ), 1], ![0, 0]] i j := by
  rfl

/-- `groupNonEPWitness` is group invertible and singular, yet not EP, with distinct group and
Moore–Penrose inverses. -/
theorem groupNonEPWitness_properties :
    IsGroupInvertible groupNonEPWitness ∧
      ¬ IsUnit groupNonEPWitness ∧
      drazinIndex groupNonEPWitness = 1 ∧
      drazinInverse groupNonEPWitness = groupNonEPWitness ∧
      Matrix.IsMoorePenroseInverse groupNonEPWitness
        (Matrix.of ![![(1 : ℚ) / 2, 0], ![(1 : ℚ) / 2, 0]]) ∧
      ¬ Matrix.IsMoorePenroseInverse groupNonEPWitness (drazinInverse groupNonEPWitness) ∧
      LinearMap.range groupNonEPWitness.mulVecLin ≠
        LinearMap.range groupNonEPWitnessᴴ.mulVecLin := by
  let G : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(1 : ℚ) / 2, 0], ![(1 : ℚ) / 2, 0]]
  have hIdem : IsIdempotentElem groupNonEPWitness := by
    rw [IsIdempotentElem]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [groupNonEPWitness_def, Matrix.mul_apply]
  have hG : IsGroupInvertible groupNonEPWitness := hIdem.isGroupInvertible
  have hdrazin : drazinInverse groupNonEPWitness = groupNonEPWitness :=
    hIdem.drazinInverse_eq_self
  have hMP : Matrix.IsMoorePenroseInverse groupNonEPWitness G := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [groupNonEPWitness_def, G, Matrix.mul_apply] <;> norm_num)
  have hnotMP : ¬ Matrix.IsMoorePenroseInverse groupNonEPWitness
      (drazinInverse groupNonEPWitness) := by
    rw [hdrazin, Matrix.isMoorePenroseInverse_iff]
    rintro ⟨_, _, hH, _⟩
    rw [hIdem.eq] at hH
    have h01 := congrFun (congrFun hH.eq 0) 1
    simp [groupNonEPWitness_def] at h01
  have hnotEP : LinearMap.range groupNonEPWitness.mulVecLin ≠
      LinearMap.range groupNonEPWitnessᴴ.mulVecLin := by
    intro hEP
    have hmem : (![(1 : ℚ), 0] : Fin 2 → ℚ) ∈ LinearMap.range groupNonEPWitness.mulVecLin := by
      refine ⟨![1, 0], ?_⟩
      ext i
      fin_cases i <;> simp [groupNonEPWitness_def, Matrix.mulVec, dotProduct]
    rw [hEP] at hmem
    rcases hmem with ⟨w, hw⟩
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    simp [groupNonEPWitness_def, Function.swap, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  have hnu : ¬ IsUnit groupNonEPWitness := by
    intro hu
    have hdet : groupNonEPWitness.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    have hdet0 : groupNonEPWitness.det = 0 := by
      simp [groupNonEPWitness_def, Matrix.det_fin_two]
    exact hdet hdet0
  have hidx : drazinIndex groupNonEPWitness = 1 := by
    have hle := (isGroupInvertible_iff_drazinIndex_le_one _).mp hG
    have hge : 1 ≤ drazinIndex groupNonEPWitness :=
      (Matrix.one_le_drazinIndex_iff_not_isUnit _).mpr hnu
    omega
  exact ⟨hG, hnu, hidx, hdrazin, hMP, hnotMP, hnotEP⟩

/-- A `2 × 2` rational index-`2` nilpotent matrix that is Drazin invertible but not group
invertible. -/
def indexTwoNilpotentWitness : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![0, 1], ![0, 0]]

/-- Defining equation for `indexTwoNilpotentWitness`. -/
theorem indexTwoNilpotentWitness_def :
    indexTwoNilpotentWitness = Matrix.of ![![0, 1], ![0, 0]] := by
  rfl

/-- Entry evaluation of `indexTwoNilpotentWitness`. -/
@[simp]
theorem indexTwoNilpotentWitness_apply (i j : Fin 2) :
    indexTwoNilpotentWitness i j = ![![(0 : ℚ), 1], ![0, 0]] i j := by
  rfl

/-- `indexTwoNilpotentWitness` is Drazin invertible of index `2`, not group invertible, with
`drazinInverse = 0` and distinct Moore–Penrose inverse. -/
theorem indexTwoNilpotentWitness_properties :
    IsDrazinInvertible indexTwoNilpotentWitness ∧
      ¬ IsGroupInvertible indexTwoNilpotentWitness ∧
      drazinIndex indexTwoNilpotentWitness = 2 ∧
      drazinInverse indexTwoNilpotentWitness = 0 ∧
      Matrix.IsMoorePenroseInverse indexTwoNilpotentWitness (Matrix.of ![![0, 0], ![1, 0]]) ∧
      ¬ Matrix.IsMoorePenroseInverse indexTwoNilpotentWitness
        (drazinInverse indexTwoNilpotentWitness) := by
  let G : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 0], ![1, 0]]
  have hsq : indexTwoNilpotentWitness ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [indexTwoNilpotentWitness_def, Matrix.mul_apply]
  have hne0 : indexTwoNilpotentWitness ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [indexTwoNilpotentWitness_def] at h01
  have hD2 : IsDrazinInverseOf indexTwoNilpotentWitness 0 2 :=
    IsDrazinInverseOf.zero_of_pow_eq_zero hsq
  have hDI : IsDrazinInvertible indexTwoNilpotentWitness := ⟨0, 2, hD2⟩
  have hdrazin : drazinInverse indexTwoNilpotentWitness = 0 := hD2.eq_drazinInverse.symm
  have hnotG : ¬ IsGroupInvertible indexTwoNilpotentWitness := by
    intro hG
    have hmul := Matrix.IsGroupInvertible.mul_drazinInverse_mul hG
    rw [hdrazin, mul_zero, zero_mul] at hmul
    exact hne0 hmul.symm
  have hidx : drazinIndex indexTwoNilpotentWitness = 2 := by
    have hle : drazinIndex indexTwoNilpotentWitness ≤ 2 := hD2.drazinIndex_le
    have hnotle1 : ¬ drazinIndex indexTwoNilpotentWitness ≤ 1 := by
      intro hle1
      exact hnotG ((isGroupInvertible_iff_drazinIndex_le_one _).mpr hle1)
    omega
  have hMP : Matrix.IsMoorePenroseInverse indexTwoNilpotentWitness G := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [indexTwoNilpotentWitness_def, G, Matrix.mul_apply])
  have hnotMP : ¬ Matrix.IsMoorePenroseInverse indexTwoNilpotentWitness
      (drazinInverse indexTwoNilpotentWitness) := by
    rw [hdrazin, Matrix.isMoorePenroseInverse_iff]
    rintro ⟨h1, _, _, _⟩
    rw [mul_zero, zero_mul] at h1
    exact hne0 h1.symm
  exact ⟨hDI, hnotG, hidx, hdrazin, hMP, hnotMP⟩

/-- Strict five-level separation over `ℚ` among singular matrices:
Hermitian ⊊ Normal ⊊ EP ⊊ Group-invertible ⊊ Drazin-invertible. -/
theorem exists_strict_five_level_hierarchy_rat :
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ, A.IsHermitian ∧ ¬ IsUnit A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ, IsStarNormal A ∧ ¬ A.IsHermitian ∧ ¬ IsUnit A) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℚ,
      LinearMap.range A.mulVecLin = LinearMap.range Aᴴ.mulVecLin ∧
        ¬ IsStarNormal A ∧ ¬ IsUnit A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      IsGroupInvertible A ∧
        LinearMap.range A.mulVecLin ≠ LinearMap.range Aᴴ.mulVecLin ∧ ¬ IsUnit A) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      IsDrazinInvertible A ∧ ¬ IsGroupInvertible A ∧ drazinIndex A = 2) := by
  refine ⟨⟨hermitianProjWitness, hermitianProjWitness_properties.1,
    hermitianProjWitness_properties.2.2.2.2.1⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨skewNormalWitness, skewNormalWitness_properties.2.1,
      skewNormalWitness_properties.1, skewNormalWitness_properties.2.2.2.2.1⟩
  · exact ⟨epNonNormalWitness, epNonNormalWitness_properties.2.1,
      epNonNormalWitness_properties.1, epNonNormalWitness_properties.2.2.2.1⟩
  · exact ⟨groupNonEPWitness, groupNonEPWitness_properties.1,
      groupNonEPWitness_properties.2.2.2.2.2.2, groupNonEPWitness_properties.2.1⟩
  · exact ⟨indexTwoNilpotentWitness, indexTwoNilpotentWitness_properties.1,
      indexTwoNilpotentWitness_properties.2.1, indexTwoNilpotentWitness_properties.2.2.1⟩

end ConcreteWitnesses

end Matrix.PseudoinverseInterop

end
