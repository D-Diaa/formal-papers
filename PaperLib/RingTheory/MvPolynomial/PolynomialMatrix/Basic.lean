module

public import PaperLib.LinearAlgebra.Matrix.ElementaryOps
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.QuillenSuslin.Theorem
import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unimodular Matrix Equivalence, Normal Rank, and Zero-Left-Prime Polynomial Matrices

This module develops the core algebraic foundations for polynomial matrices over commutative rings
and multivariate polynomial rings `MvPolynomial σ K`:

1. **Unimodular equivalence** (`PaperLib.Matrix.UnimodularEquiv`): two-sided equivalence under
   `GL_l(R) × GL_m(R)` over any semiring `R`, its equivalence relation and setoid structure,
   preservation under transposition (over commutative semirings), ring homomorphisms, and one-sided
   invertible multiplications, and invariance of `Matrix.minorIdeal` and `Matrix.IsMinorGCD`.
2. **Normal rank** (`PaperLib.Matrix.normalRank`): rank after base change to `FractionRing R` over
   an integral domain `R`, minor characterization (`le_normalRank_iff_exists_det_submatrix_ne_zero`,
   `normalRank_le_iff_forall_det_submatrix_eq_zero`), transpose and row-independence
   characterizations, invariance under `PaperLib.Matrix.UnimodularEquiv` and ring isomorphisms,
   product bounds, and evaluation on rectangular identity matrices `Matrix.rectDiagonal`.
3. **Zero-left-prime matrices and Quillen–Suslin completion** (`PaperLib.Matrix.IsZeroLeftPrime`):
   `l ≤ m` and `A.minorIdeal l = ⊤`, explicit right-inverse construction via adjugates of `l × l`
   column blocks (`PaperLib.Matrix.IsZeroLeftPrime.exists_mul_eq_one`) and Cauchy–Binet converse
   over nontrivial commutative rings (`PaperLib.Matrix.isZeroLeftPrime_iff_exists_mul_eq_one`),
   invariance under ring homomorphisms and unimodular equivalence, and Quillen–Suslin unimodular
   matrix completion over `MvPolynomial σ K`
   (`PaperLib.Matrix.IsZeroLeftPrime.exists_gl_mul_eq_rectDiagonal_one`,
   `PaperLib.Matrix.IsZeroLeftPrime.exists_gl_top_rows_eq`).
4. **Concrete witnesses**: nontrivial positive (`1 × 2` and `2 × 3`) and negative (`![![X 0, X 1]]`,
   rank-deficient, and `l > m`) polynomial-matrix witnesses over `MvPolynomial (Fin 2) ℚ`.

## Main declarations

* `PaperLib.Matrix.UnimodularEquiv`, `PaperLib.Matrix.unimodularEquiv_def`,
  `PaperLib.Matrix.unimodularEquiv_iff`, `PaperLib.Matrix.UnimodularEquiv.refl`,
  `PaperLib.Matrix.UnimodularEquiv.symm`, `PaperLib.Matrix.UnimodularEquiv.trans`,
  `PaperLib.Matrix.unimodularEquiv_equivalence`, `PaperLib.Matrix.unimodularEquivSetoid`,
  `PaperLib.Matrix.unimodularEquivSetoid_rel_iff`, `PaperLib.Matrix.UnimodularEquiv.transpose`,
  `PaperLib.Matrix.unimodularEquiv_transpose_iff`, `PaperLib.Matrix.UnimodularEquiv.map`,
  `PaperLib.Matrix.UnimodularEquiv.mul_left`, `PaperLib.Matrix.UnimodularEquiv.mul_right`,
  `PaperLib.Matrix.unimodularEquiv_mul_left_iff`, `PaperLib.Matrix.unimodularEquiv_left_mul_iff`,
  `PaperLib.Matrix.unimodularEquiv_mul_right_iff`,
  `PaperLib.Matrix.unimodularEquiv_right_mul_iff`,
  `PaperLib.Matrix.UnimodularEquiv.minorIdeal_eq`,
  `PaperLib.Matrix.UnimodularEquiv.isMinorGCD_iff`.
* `PaperLib.Matrix.normalRank`, `PaperLib.Matrix.normalRank_def`,
  `PaperLib.Matrix.normalRank_zero`, `PaperLib.Matrix.normalRank_one`,
  `PaperLib.Matrix.normalRank_le_card_rows`, `PaperLib.Matrix.normalRank_le_card_cols`,
  `PaperLib.Matrix.le_normalRank_iff_exists_det_submatrix_ne_zero`,
  `PaperLib.Matrix.normalRank_le_iff_forall_det_submatrix_eq_zero`,
  `PaperLib.Matrix.normalRank_transpose`,
  `PaperLib.Matrix.normalRank_eq_card_iff_linearIndependent_row`,
  `PaperLib.Matrix.UnimodularEquiv.normalRank_eq`, `PaperLib.Matrix.normalRank_map_ringEquiv`,
  `PaperLib.Matrix.normalRank_mul_le_left`, `PaperLib.Matrix.normalRank_mul_le_right`,
  `PaperLib.Matrix.normalRank_rectDiagonal_ones`.
* `PaperLib.Matrix.IsZeroLeftPrime`, `PaperLib.Matrix.isZeroLeftPrime_def`,
  `PaperLib.Matrix.isZeroLeftPrime_iff`, `PaperLib.Matrix.IsZeroLeftPrime.row_le_col`,
  `PaperLib.Matrix.IsZeroLeftPrime.minorIdeal_eq_top`,
  `PaperLib.Matrix.IsZeroLeftPrime.normalRank_eq`,
  `PaperLib.Matrix.IsZeroLeftPrime.exists_mul_eq_one`,
  `PaperLib.Matrix.isZeroLeftPrime_of_mul_eq_one`,
  `PaperLib.Matrix.isZeroLeftPrime_iff_exists_mul_eq_one`,
  `PaperLib.Matrix.IsZeroLeftPrime.map`, `PaperLib.Matrix.IsZeroLeftPrime.mul_left`,
  `PaperLib.Matrix.IsZeroLeftPrime.mul_right`,
  `PaperLib.Matrix.UnimodularEquiv.isZeroLeftPrime_iff`,
  `PaperLib.Matrix.IsZeroLeftPrime.exists_gl_mul_eq_rectDiagonal_one`,
  `PaperLib.Matrix.IsZeroLeftPrime.exists_gl_top_rows_eq`.

## References

* T. Kailath, *Linear Systems*, Prentice-Hall, 1980.
* N. K. Bose, *Applied Multidimensional Systems Theory*, Springer, 2016,
  `doi:10.1007/978-3-319-46825-9`.
* D. C. Youla and G. Gnavi, *Notes on n-Dimensional System Theory*, IEEE Trans. Circuits Syst.
  (1979), `doi:10.1109/tcs.1979.1084614`.
* D. G. Quillen, *Projective modules over polynomial rings*, Invent. Math. (1976),
  `doi:10.1007/bf01390008`.
* A. A. Suslin, *On the structure of the special linear group over polynomial rings*,
  Math. USSR-Izvestiya (1977), `doi:10.1070/im1977v011n02abeh001709`.
* T. Y. Lam, *Serre's Problem on Projective Modules*, Springer, 2006,
  `doi:10.1007/978-3-540-34575-6`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Unimodular matrix equivalence -/

section UnimodularEquiv

/-- Two `l × m` matrices `A` and `B` over a semiring `R` are **unimodularly equivalent** if
there exist invertible matrices `U ∈ GL_l(R)` and `V ∈ GL_m(R)` such that `U * A * V = B`. -/
@[expose]
def UnimodularEquiv {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A B : Matrix l m R) : Prop :=
  ∃ (U : Matrix.GeneralLinearGroup l R) (V : Matrix.GeneralLinearGroup m R),
    (U : Matrix l l R) * A * (V : Matrix m m R) = B

/-- Definitional equation for `PaperLib.Matrix.UnimodularEquiv`. -/
theorem unimodularEquiv_def {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A B : Matrix l m R) :
    UnimodularEquiv A B =
      (∃ (U : Matrix.GeneralLinearGroup l R) (V : Matrix.GeneralLinearGroup m R),
        (U : Matrix l l R) * A * (V : Matrix m m R) = B) :=
  rfl

/-- Existential characterization of `PaperLib.Matrix.UnimodularEquiv`. -/
@[grind =]
theorem unimodularEquiv_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B : Matrix l m R} :
    UnimodularEquiv A B ↔
      ∃ (U : Matrix.GeneralLinearGroup l R) (V : Matrix.GeneralLinearGroup m R),
        (U : Matrix l l R) * A * (V : Matrix m m R) = B :=
  Iff.rfl

/-- Unimodular equivalence is reflexive. -/
@[refl]
theorem UnimodularEquiv.refl {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A : Matrix l m R) : UnimodularEquiv A A :=
  ⟨1, 1, by simp⟩

/-- Unimodular equivalence is symmetric. -/
@[symm]
theorem UnimodularEquiv.symm {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B : Matrix l m R} (h : UnimodularEquiv A B) :
    UnimodularEquiv B A := by
  obtain ⟨U, V, hUV⟩ := h
  exact ⟨U⁻¹, V⁻¹, (GeneralLinearGroup.inv_mul_mul_inv_eq_iff_mul_mul_eq U V).mpr hUV⟩

/-- Unimodular equivalence is transitive. -/
@[trans]
theorem UnimodularEquiv.trans {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B C : Matrix l m R}
    (hAB : UnimodularEquiv A B) (hBC : UnimodularEquiv B C) :
    UnimodularEquiv A C := by
  obtain ⟨U₁, V₁, rfl⟩ := hAB
  obtain ⟨U₂, V₂, rfl⟩ := hBC
  exact ⟨U₂ * U₁, V₁ * V₂, by simp [Matrix.mul_assoc]⟩

/-- Unimodular equivalence is an equivalence relation on `Matrix l m R`. -/
theorem unimodularEquiv_equivalence (R l m : Type*) [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] :
    Equivalence (UnimodularEquiv (R := R) (l := l) (m := m)) :=
  ⟨UnimodularEquiv.refl, UnimodularEquiv.symm, UnimodularEquiv.trans⟩

/-- The `Setoid` of `l × m` matrices over a semiring `R` modulo unimodular equivalence. -/
@[expose]
def unimodularEquivSetoid (R l m : Type*) [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] : Setoid (Matrix l m R) where
  r := UnimodularEquiv
  iseqv := unimodularEquiv_equivalence R l m

@[simp, grind =]
theorem unimodularEquivSetoid_rel_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B : Matrix l m R} :
    (unimodularEquivSetoid R l m).r A B ↔ UnimodularEquiv A B :=
  Iff.rfl

/-- Over a commutative semiring `R`, unimodular equivalence commutes with transposition. -/
theorem UnimodularEquiv.transpose {R l m : Type*} [CommSemiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B : Matrix l m R} (h : UnimodularEquiv A B) :
    UnimodularEquiv Aᵀ Bᵀ := by
  obtain ⟨U, V, rfl⟩ := h
  let Ut : Matrix.GeneralLinearGroup l R :=
    ⟨(U : Matrix l l R)ᵀ, (↑U⁻¹ : Matrix l l R)ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  let Vt : Matrix.GeneralLinearGroup m R :=
    ⟨(V : Matrix m m R)ᵀ, (↑V⁻¹ : Matrix m m R)ᵀ,
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  exact ⟨Vt, Ut, by simp [Vt, Ut, Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Over a commutative semiring `R`, unimodular equivalence is preserved and reflected by
transposition. -/
theorem unimodularEquiv_transpose_iff {R l m : Type*} [CommSemiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] {A B : Matrix l m R} :
    UnimodularEquiv Aᵀ Bᵀ ↔ UnimodularEquiv A B :=
  ⟨fun h ↦ by simpa [Matrix.transpose_transpose] using h.transpose, fun h ↦ h.transpose⟩

/-- Pushing unimodularly equivalent matrices forward along a semiring homomorphism `f : R →+* S`
preserves unimodular equivalence. -/
theorem UnimodularEquiv.map {R S l m : Type*} [Semiring R] [Semiring S] [Fintype l]
    [DecidableEq l] [Fintype m] [DecidableEq m] {A B : Matrix l m R}
    (h : UnimodularEquiv A B) (f : R →+* S) :
    UnimodularEquiv (A.map f) (B.map f) := by
  obtain ⟨U, V, rfl⟩ := h
  refine ⟨Units.map (RingHom.mapMatrix f).toMonoidHom U,
    Units.map (RingHom.mapMatrix f).toMonoidHom V, ?_⟩
  simp [Matrix.map_mul]

/-- Left multiplication by an invertible matrix `U ∈ GL_l(R)` gives a unimodular equivalence
`UnimodularEquiv A (U * A)`. -/
theorem UnimodularEquiv.mul_left {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (U : Matrix.GeneralLinearGroup l R) (A : Matrix l m R) :
    UnimodularEquiv A ((U : Matrix l l R) * A) :=
  ⟨U, 1, by simp⟩

/-- Right multiplication by an invertible matrix `V ∈ GL_m(R)` gives a unimodular equivalence
`UnimodularEquiv A (A * V)`. -/
theorem UnimodularEquiv.mul_right {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A : Matrix l m R) (V : Matrix.GeneralLinearGroup m R) :
    UnimodularEquiv A (A * (V : Matrix m m R)) :=
  ⟨1, V, by simp⟩

/-- Left multiplication by an invertible matrix preserves and reflects unimodular equivalence on
the left argument. -/
theorem unimodularEquiv_mul_left_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (U : Matrix.GeneralLinearGroup l R) (A B : Matrix l m R) :
    UnimodularEquiv ((U : Matrix l l R) * A) B ↔ UnimodularEquiv A B :=
  ⟨fun h ↦ (UnimodularEquiv.mul_left U A).trans h,
    fun h ↦ (UnimodularEquiv.mul_left U A).symm.trans h⟩

/-- Left multiplication by an invertible matrix preserves and reflects unimodular equivalence on
the right argument. -/
theorem unimodularEquiv_left_mul_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A B : Matrix l m R) (U : Matrix.GeneralLinearGroup l R) :
    UnimodularEquiv A ((U : Matrix l l R) * B) ↔ UnimodularEquiv A B :=
  ⟨fun h ↦ h.trans (UnimodularEquiv.mul_left U B).symm,
    fun h ↦ h.trans (UnimodularEquiv.mul_left U B)⟩

/-- Right multiplication by an invertible matrix preserves and reflects unimodular equivalence on
the left argument. -/
theorem unimodularEquiv_mul_right_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A B : Matrix l m R) (V : Matrix.GeneralLinearGroup m R) :
    UnimodularEquiv (A * (V : Matrix m m R)) B ↔ UnimodularEquiv A B :=
  ⟨fun h ↦ (UnimodularEquiv.mul_right A V).trans h,
    fun h ↦ (UnimodularEquiv.mul_right A V).symm.trans h⟩

/-- Right multiplication by an invertible matrix preserves and reflects unimodular equivalence on
the right argument. -/
theorem unimodularEquiv_right_mul_iff {R l m : Type*} [Semiring R] [Fintype l] [DecidableEq l]
    [Fintype m] [DecidableEq m] (A B : Matrix l m R) (V : Matrix.GeneralLinearGroup m R) :
    UnimodularEquiv A (B * (V : Matrix m m R)) ↔ UnimodularEquiv A B :=
  ⟨fun h ↦ h.trans (UnimodularEquiv.mul_right B V).symm,
    fun h ↦ h.trans (UnimodularEquiv.mul_right B V)⟩

/-- Unimodularly equivalent `l × m` matrices over a commutative ring `R` have identical `k × k`
minor ideals for every `k : ℕ`. -/
theorem UnimodularEquiv.minorIdeal_eq {R : Type*} [CommRing R] {l m : ℕ}
    {A B : Matrix (Fin l) (Fin m) R} (h : UnimodularEquiv A B) (k : ℕ) :
    A.minorIdeal k = B.minorIdeal k := by
  obtain ⟨U, V, rfl⟩ := h
  rw [minorIdeal_mul_right_of_isUnit _ V.isUnit, minorIdeal_mul_left_of_isUnit U.isUnit]

/-- Unimodularly equivalent `l × m` matrices over a commutative ring `R` share the same `k × k`
minor greatest common divisors. -/
theorem UnimodularEquiv.isMinorGCD_iff {R : Type*} [CommRing R] {l m : ℕ}
    {A B : Matrix (Fin l) (Fin m) R} (h : UnimodularEquiv A B) (k : ℕ) (g : R) :
    A.IsMinorGCD k g ↔ B.IsMinorGCD k g :=
  isMinorGCD_iff_of_minorIdeal_eq (h.minorIdeal_eq k) g

end UnimodularEquiv

/-! ### Normal rank over an integral domain -/

section NormalRank

/-- The **normal rank** of a matrix `A : Matrix m n R` over an integral domain `R`: the rank of
`A` after scalar extension to the fraction field `FractionRing R`. -/
@[expose] noncomputable def normalRank {R m n : Type*} [CommRing R] [Fintype n]
    (A : Matrix m n R) : ℕ :=
  (A.map (algebraMap R (FractionRing R))).rank

/-- Definitional equation for `PaperLib.Matrix.normalRank`. -/
theorem normalRank_def {R m n : Type*} [CommRing R] [Fintype n]
    (A : Matrix m n R) :
    normalRank A = (A.map (algebraMap R (FractionRing R))).rank :=
  rfl

/-- The normal rank of the zero matrix over an integral domain is `0`. -/
@[simp]
theorem normalRank_zero {R m n : Type*} [CommRing R] [IsDomain R] [Fintype n] :
    normalRank (0 : Matrix m n R) = 0 := by
  rw [normalRank_def]
  have h0 : (0 : Matrix m n R).map (algebraMap R (FractionRing R)) = 0 := by
    ext i j; simp
  rw [h0, Matrix.rank_zero]

/-- The normal rank of the `n × n` identity matrix over an integral domain is `Fintype.card n`. -/
@[simp]
theorem normalRank_one {R n : Type*} [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n] :
    normalRank (1 : Matrix n n R) = Fintype.card n := by
  rw [normalRank_def]
  have h1 : (1 : Matrix n n R).map (algebraMap R (FractionRing R)) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h1, Matrix.rank_one]

/-- The normal rank of `A : Matrix m n R` is at most the number of rows `Fintype.card m`. -/
theorem normalRank_le_card_rows {R m n : Type*} [CommRing R] [IsDomain R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : normalRank A ≤ Fintype.card m := by
  rw [normalRank_def]
  exact (A.map (algebraMap R (FractionRing R))).rank_le_card_height

/-- The normal rank of `A : Matrix m n R` is at most the number of columns `Fintype.card n`. -/
theorem normalRank_le_card_cols {R m n : Type*} [CommRing R] [IsDomain R] [Fintype n]
    (A : Matrix m n R) : normalRank A ≤ Fintype.card n := by
  rw [normalRank_def]
  exact (A.map (algebraMap R (FractionRing R))).rank_le_card_width

/-- Over an integral domain `R`, `p ≤ normalRank A` if and only if some `p × p` minor of `A` is
nonzero. -/
theorem le_normalRank_iff_exists_det_submatrix_ne_zero {R m n : Type*} [CommRing R] [IsDomain R]
    [Finite m] [Fintype n] {A : Matrix m n R} {p : ℕ} :
    p ≤ normalRank A ↔ ∃ (r : Fin p ↪ m) (c : Fin p ↪ n), (A.submatrix r c).det ≠ 0 := by
  rw [normalRank_def, le_rank_iff_exists_det_submatrix_ne_zero]
  simp only [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))]

/-- Over an integral domain `R`, `normalRank A ≤ p` if and only if every `(p + 1) × (p + 1)` minor
of `A` vanishes. -/
theorem normalRank_le_iff_forall_det_submatrix_eq_zero {R m n : Type*} [CommRing R] [IsDomain R]
    [Finite m] [Fintype n] {A : Matrix m n R} {p : ℕ} :
    normalRank A ≤ p ↔
      ∀ (r : Fin (p + 1) ↪ m) (c : Fin (p + 1) ↪ n), (A.submatrix r c).det = 0 := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_normalRank_iff_exists_det_submatrix_ne_zero]
  simp only [not_exists, ne_eq, not_not]

/-- Transposing a matrix over an integral domain preserves its normal rank. -/
@[simp]
theorem normalRank_transpose {R m n : Type*} [CommRing R] [IsDomain R] [Fintype m] [Fintype n]
    (A : Matrix m n R) : normalRank Aᵀ = normalRank A := by
  rw [normalRank_def, normalRank_def]
  exact Matrix.rank_transpose (A.map (algebraMap R (FractionRing R)))

/-- Over an integral domain `R`, `normalRank A = Fintype.card m` if and only if the rows of `A`
are linearly independent over `R`. -/
theorem normalRank_eq_card_iff_linearIndependent_row {R m n : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [Fintype n] (A : Matrix m n R) :
    normalRank A = Fintype.card m ↔ LinearIndependent R A.row := by
  rw [normalRank_def, rank_eq_card_iff_vecMul_injective, vecMul_injective_iff,
    linearIndependent_map_algebraMap_row_iff]

/-- Unimodularly equivalent matrices over a commutative ring have equal normal rank. -/
theorem UnimodularEquiv.normalRank_eq {R l m : Type*} [CommRing R]
    [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
    {A B : Matrix l m R} (h : UnimodularEquiv A B) :
    normalRank A = normalRank B := by
  obtain ⟨U, V, rfl⟩ := h
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hU : IsUnit ((U : Matrix l l R).map f).det :=
    isUnits_det_units (GeneralLinearGroup.map f U)
  have hV : IsUnit ((V : Matrix m m R).map f).det :=
    isUnits_det_units (GeneralLinearGroup.map f V)
  rw [normalRank_def, normalRank_def, Matrix.map_mul, Matrix.map_mul,
    rank_mul_eq_left_of_isUnit_det _ _ hV, rank_mul_eq_right_of_isUnit_det _ _ hU]

/-- Applying a ring isomorphism `e : R ≃+* S` between commutative rings entrywise preserves the
normal rank of a matrix. -/
theorem normalRank_map_ringEquiv {R S m n : Type*} [CommRing R]
    [CommRing S] [Fintype n] (e : R ≃+* S) (A : Matrix m n R) :
    normalRank (A.map (e : R →+* S)) = normalRank A := by
  let K := FractionRing R
  let L := FractionRing S
  let eK : K ≃+* L := IsFractionRing.ringEquivOfRingEquiv e
  let B : Matrix m n K := A.map (algebraMap R K)
  have hcomp : (A.map (e : R →+* S)).map (algebraMap S L) = B.map eK.toRingHom := by
    ext i j
    simp only [Matrix.map_apply, RingHom.coe_coe, B]
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e (A i j)).symm
  rw [normalRank_def, normalRank_def, hcomp, Matrix.rank, Matrix.rank]
  let j : LinearMap.range B.mulVecLin ≃+ LinearMap.range (B.map eK.toRingHom).mulVecLin :=
    { toFun := fun v ↦ ⟨eK ∘ v.1, by
        obtain ⟨x, hx⟩ := v.2
        refine ⟨eK ∘ x, ?_⟩
        ext i
        have hi := congrFun hx i
        simp only [mulVecLin_apply] at hi ⊢
        rw [Function.comp_apply, ← hi]
        exact (RingHom.map_mulVec eK.toRingHom B x i).symm⟩
      invFun := fun w ↦ ⟨eK.symm ∘ w.1, by
        obtain ⟨y, hy⟩ := w.2
        refine ⟨eK.symm ∘ y, ?_⟩
        ext i
        have hi := congrFun hy i
        simp only [mulVecLin_apply] at hi ⊢
        have hback : (B.map eK.toRingHom).map eK.symm.toRingHom = B := by
          ext a b; simp
        have hmap := RingHom.map_mulVec eK.symm.toRingHom (B.map eK.toRingHom) y i
        rw [hback, hi] at hmap
        exact hmap.symm⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ eK.symm_apply_apply (v.1 i))
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ eK.apply_symm_apply (w.1 i))
      map_add' := fun u v ↦ Subtype.ext (funext fun i ↦ map_add eK (u.1 i) (v.1 i)) }
  have hlift := lift_rank_eq_of_equiv_equiv eK j eK.bijective fun c v ↦ by
    apply Subtype.ext; ext i; exact map_mul eK c (v.1 i)
  rw [Module.finrank, Module.finrank, ← Cardinal.toNat_lift, ← hlift, Cardinal.toNat_lift]

/-- Left matrix multiplication cannot increase normal rank: `normalRank (A * B) ≤ normalRank A`. -/
theorem normalRank_mul_le_left {R l m n : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix m n R) :
    normalRank (A * B) ≤ normalRank A := by
  rw [normalRank_def, normalRank_def, Matrix.map_mul]
  exact Matrix.rank_mul_le_left _ _

/-- Right matrix multiplication cannot increase normal rank:
`normalRank (A * B) ≤ normalRank B`. -/
theorem normalRank_mul_le_right {R l m n : Type*} [CommRing R] [IsDomain R]
    [Fintype m] [Fintype n] (A : Matrix l m R) (B : Matrix m n R) :
    normalRank (A * B) ≤ normalRank B := by
  rw [normalRank_def, normalRank_def, Matrix.map_mul]
  exact Matrix.rank_mul_le_right _ _

/-- When `l ≤ m`, the `l × m` rectangular identity matrix `Matrix.rectDiagonal l m (fun _ ↦ 1)`
over an integral domain has normal rank `l`. -/
theorem normalRank_rectDiagonal_ones {R : Type*} [CommRing R] [IsDomain R]
    {l m : ℕ} (hlm : l ≤ m) :
    normalRank (rectDiagonal l m (fun _ : Fin l ↦ (1 : R))) = l := by
  refine le_antisymm ?_ ?_
  · simpa using normalRank_le_card_rows (rectDiagonal l m (fun _ : Fin l ↦ (1 : R)))
  · rw [le_normalRank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl _, Fin.castLEEmb hlm, ?_⟩
    have hsub : (rectDiagonal l m (fun _ : Fin l ↦ (1 : R))).submatrix
        (Function.Embedding.refl _) (Fin.castLEEmb hlm) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [rectDiagonal_apply_same]
      · simp only [submatrix_apply, Function.Embedding.refl_apply, Fin.castLEEmb_apply,
          Matrix.one_apply_ne hij]
        exact rectDiagonal_apply_ne l m _ (Fin.val_ne_of_ne hij)
    rw [hsub, det_one]
    exact one_ne_zero

end NormalRank

/-! ### Zero-left-prime matrices and Quillen–Suslin unimodular completion -/

section ZeroLeftPrime

/-- A matrix `A : Matrix (Fin l) (Fin m) R` over a commutative ring `R` is **zero-left-prime**
(ZLP) if `l ≤ m` and its `l × l` minor ideal equals the unit ideal `⊤`. -/
@[expose]
def IsZeroLeftPrime {R : Type*} [CommRing R] {l m : ℕ} (A : Matrix (Fin l) (Fin m) R) : Prop :=
  l ≤ m ∧ A.minorIdeal l = ⊤

/-- Definitional equation for `PaperLib.Matrix.IsZeroLeftPrime`. -/
theorem isZeroLeftPrime_def {R : Type*} [CommRing R] {l m : ℕ} (A : Matrix (Fin l) (Fin m) R) :
    IsZeroLeftPrime A = (l ≤ m ∧ A.minorIdeal l = ⊤) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsZeroLeftPrime` in terms of dimensions and
`Matrix.minorIdeal`. -/
@[grind =]
theorem isZeroLeftPrime_iff {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} :
    IsZeroLeftPrime A ↔ l ≤ m ∧ A.minorIdeal l = ⊤ :=
  Iff.rfl

/-- A zero-left-prime `l × m` matrix has at least as many columns as rows (`l ≤ m`). -/
theorem IsZeroLeftPrime.row_le_col {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A) : l ≤ m :=
  h.1

/-- The `l × l` minor ideal of a zero-left-prime `l × m` matrix equals `⊤`. -/
theorem IsZeroLeftPrime.minorIdeal_eq_top {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A) : A.minorIdeal l = ⊤ :=
  h.2

private def colPick {R : Type*} [Zero R] [One R] {l m : ℕ} (c : Fin l → Fin m) :
    Matrix (Fin m) (Fin l) R :=
  Matrix.of fun i j ↦ if i = c j then 1 else 0

private lemma mul_colPick {R : Type*} [CommRing R] {l m : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (c : Fin l → Fin m) :
    A * colPick c = A.submatrix id c := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (c j)]
  · simp [colPick]
  · intro k _ hk
    simp [colPick, hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private noncomputable def blockAdj {R : Type*} [CommRing R] {l m : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (rc : (Fin l → Fin l) × (Fin l → Fin m)) :
    Matrix (Fin m) (Fin l) R := by
  classical
  exact if hr : Function.Injective rc.1 then
    (Equiv.Perm.sign (Equiv.ofBijective rc.1 (Finite.injective_iff_bijective.mp hr)) : R) •
      (colPick rc.2 * (A.submatrix id rc.2).adjugate)
  else 0

private lemma mul_blockAdj {R : Type*} [CommRing R] {l m : ℕ}
    (A : Matrix (Fin l) (Fin m) R) (rc : (Fin l → Fin l) × (Fin l → Fin m)) :
    A * blockAdj A rc = (A.submatrix rc.1 rc.2).det • (1 : Matrix (Fin l) (Fin l) R) := by
  classical
  by_cases hr : Function.Injective rc.1
  · let σ : Equiv.Perm (Fin l) :=
      Equiv.ofBijective rc.1 (Finite.injective_iff_bijective.mp hr)
    have hsub : A.submatrix rc.1 rc.2 = (A.submatrix id rc.2).submatrix σ id := by
      ext i j; rfl
    have hdet : (A.submatrix rc.1 rc.2).det =
        (Equiv.Perm.sign σ : R) * (A.submatrix id rc.2).det := by
      rw [hsub, Matrix.det_permute]
    rw [blockAdj, dite_eq_left hr, Matrix.mul_smul, ← Matrix.mul_assoc, mul_colPick,
      Matrix.mul_adjugate, smul_smul, hdet]
  · obtain ⟨i₁, i₂, hrc, hne⟩ := Function.not_injective_iff.mp hr
    have hdet : (A.submatrix rc.1 rc.2).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hrc])
    rw [blockAdj, dite_eq_right hr, Matrix.mul_zero, hdet, zero_smul]

/-- Every zero-left-prime `l × m` matrix over a commutative ring `R` admits a right inverse
`B : Matrix (Fin m) (Fin l) R` satisfying `A * B = 1`, constructed from a Bezout decomposition of
`1 ∈ A.minorIdeal l` using adjugates of `l × l` column blocks. -/
theorem IsZeroLeftPrime.exists_mul_eq_one {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A) :
    ∃ B : Matrix (Fin m) (Fin l) R, A * B = 1 := by
  have h1 : (1 : R) ∈ A.minorIdeal l := h.minorIdeal_eq_top ▸ Submodule.mem_top
  rw [minorIdeal_def, Ideal.mem_span_range_iff_exists_fun] at h1
  obtain ⟨coeff, hcoeff⟩ := h1
  refine ⟨∑ rc, coeff rc • blockAdj A rc, ?_⟩
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, mul_blockAdj, smul_smul]
  rw [← Finset.sum_smul, hcoeff, one_smul]

/-- Over an integral domain `R`, a zero-left-prime `l × m` matrix has normal rank `l`. -/
theorem IsZeroLeftPrime.normalRank_eq {R : Type*} [CommRing R] [IsDomain R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A) : normalRank A = l := by
  obtain ⟨B, hAB⟩ := h.exists_mul_eq_one
  refine le_antisymm (by simpa using normalRank_le_card_rows A) ?_
  calc
    l = normalRank (1 : Matrix (Fin l) (Fin l) R) := by simp
    _ = normalRank (A * B) := by rw [hAB]
    _ ≤ normalRank A := normalRank_mul_le_left A B

/-- Over a nontrivial commutative ring `R`, any `l × m` matrix admitting a right inverse
`B : Matrix (Fin m) (Fin l) R` (`A * B = 1`) is zero-left-prime. -/
theorem isZeroLeftPrime_of_mul_eq_one {R : Type*} [CommRing R] [Nontrivial R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} {B : Matrix (Fin m) (Fin l) R} (hAB : A * B = 1) :
    IsZeroLeftPrime A := by
  rw [isZeroLeftPrime_iff]
  refine ⟨?_, (Ideal.eq_top_iff_one _).mpr ?_⟩
  · by_contra hlt
    have hcard : Fintype.card (Fin m) < Fintype.card (Fin l) := by
      simp only [Fintype.card_fin]; omega
    have hdet0 := Matrix.det_mul_eq_zero_of_card_lt A B hcard
    rw [hAB, Matrix.det_one] at hdet0
    exact one_ne_zero hdet0
  · have hdet1 : (1 : R) = (A * B).det := by rw [hAB, Matrix.det_one]
    rw [hdet1, Matrix.det_mul_eq_sum_fin_orderEmb]
    exact Submodule.sum_mem _ fun e _ ↦
      Ideal.mul_mem_right _ _ (A.det_submatrix_mem_minorIdeal id e)

/-- Over a nontrivial commutative ring `R`, an `l × m` matrix `A` is zero-left-prime if and only
if `A` admits a right inverse `B : Matrix (Fin m) (Fin l) R` (`A * B = 1`). -/
theorem isZeroLeftPrime_iff_exists_mul_eq_one {R : Type*} [CommRing R] [Nontrivial R] {l m : ℕ}
    (A : Matrix (Fin l) (Fin m) R) :
    IsZeroLeftPrime A ↔ ∃ B : Matrix (Fin m) (Fin l) R, A * B = 1 :=
  ⟨fun h ↦ h.exists_mul_eq_one, fun ⟨_, hAB⟩ ↦ isZeroLeftPrime_of_mul_eq_one hAB⟩

/-- Pushing a zero-left-prime matrix forward along any ring homomorphism `f : R →+* S` preserves
zero-left-primality. -/
theorem IsZeroLeftPrime.map {R S : Type*} [CommRing R] [CommRing S] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A) (f : R →+* S) :
    IsZeroLeftPrime (A.map f) := by
  rw [isZeroLeftPrime_iff]
  refine ⟨h.row_le_col, ?_⟩
  obtain ⟨B, hAB⟩ := h.exists_mul_eq_one
  have hmap : A.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hAB]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  have hdet1 : (1 : S) = (A.map f * B.map f).det := by rw [hmap, Matrix.det_one]
  rw [hdet1, Matrix.det_mul_eq_sum_fin_orderEmb]
  exact Submodule.sum_mem _ fun e _ ↦
    Ideal.mul_mem_right _ _ ((A.map f).det_submatrix_mem_minorIdeal id e)

/-- Left multiplication by an invertible `l × l` matrix preserves zero-left-primality. -/
theorem IsZeroLeftPrime.mul_left {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A)
    (U : Matrix.GeneralLinearGroup (Fin l) R) :
    IsZeroLeftPrime ((U : Matrix (Fin l) (Fin l) R) * A) := by
  rw [isZeroLeftPrime_iff]
  exact ⟨h.row_le_col, by rw [minorIdeal_mul_left_of_isUnit U.isUnit, h.minorIdeal_eq_top]⟩

/-- Right multiplication by an invertible `m × m` matrix preserves zero-left-primality. -/
theorem IsZeroLeftPrime.mul_right {R : Type*} [CommRing R] {l m : ℕ}
    {A : Matrix (Fin l) (Fin m) R} (h : IsZeroLeftPrime A)
    (V : Matrix.GeneralLinearGroup (Fin m) R) :
    IsZeroLeftPrime (A * (V : Matrix (Fin m) (Fin m) R)) := by
  rw [isZeroLeftPrime_iff]
  exact ⟨h.row_le_col, by rw [minorIdeal_mul_right_of_isUnit A V.isUnit, h.minorIdeal_eq_top]⟩

/-- Unimodular equivalence preserves and reflects zero-left-primality. -/
theorem UnimodularEquiv.isZeroLeftPrime_iff {R : Type*} [CommRing R] {l m : ℕ}
    {A B : Matrix (Fin l) (Fin m) R} (h : UnimodularEquiv A B) :
    IsZeroLeftPrime A ↔ IsZeroLeftPrime B := by
  rw [PaperLib.Matrix.isZeroLeftPrime_iff, PaperLib.Matrix.isZeroLeftPrime_iff, h.minorIdeal_eq l]

private lemma rectDiagonal_ones_mul_apply {R : Type*} [Semiring R] {l m : ℕ} (hlm : l ≤ m)
    (M : Matrix (Fin m) (Fin m) R) (i : Fin l) (j : Fin m) :
    (rectDiagonal l m (fun _ : Fin l ↦ (1 : R)) * M) i j = M (Fin.castLE hlm i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hlm i)]
  · rw [rectDiagonal_apply_same l m _ i (Fin.castLE hlm i) rfl i.isLt, one_mul]
  · intro k _ hk
    have hne : (i : ℕ) ≠ (k : ℕ) := fun heq ↦ hk (Fin.ext heq.symm)
    rw [rectDiagonal_apply_ne l m _ hne, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- **Quillen–Suslin unimodular matrix completion (right-multiplication form).** Every
zero-left-prime `l × m` polynomial matrix `A` over `MvPolynomial σ K` (with `K` a field and `σ`
finite) can be right-multiplied by an invertible polynomial matrix `V ∈ GL_m(K[σ])` to obtain
`Matrix.rectDiagonal l m (fun _ ↦ 1)`. -/
theorem IsZeroLeftPrime.exists_gl_mul_eq_rectDiagonal_one {K : Type*} [Field K] {σ : Type*}
    [Finite σ] {l m : ℕ} {A : Matrix (Fin l) (Fin m) (MvPolynomial σ K)}
    (h : IsZeroLeftPrime A) :
    ∃ V : Matrix.GeneralLinearGroup (Fin m) (MvPolynomial σ K),
      A * (V : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) =
        Matrix.rectDiagonal l m (fun _ : Fin l ↦ (1 : MvPolynomial σ K)) := by
  let R := MvPolynomial σ K
  obtain ⟨B, hAB⟩ := h.exists_mul_eq_one
  have hlm : l ≤ m := h.row_le_col
  let φ : (Fin m → R) →ₗ[R] (Fin l → R) := A.mulVecLin
  let s : (Fin l → R) →ₗ[R] (Fin m → R) := B.mulVecLin
  have hφs : φ.comp s = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_one]
  let retract : (Fin m → R) →ₗ[R] LinearMap.ker φ :=
    (LinearMap.id - s.comp φ).codRestrict (LinearMap.ker φ) fun x ↦ by
      have hcomp : φ (s (φ x)) = φ x := LinearMap.congr_fun hφs (φ x)
      simp [LinearMap.mem_ker, hcomp]
  let ψ : (LinearMap.ker φ × (Fin l → R)) ≃ₗ[R] (Fin m → R) :=
    LinearEquiv.ofLinearMap
      (LinearMap.coprod (Submodule.subtype (LinearMap.ker φ)) s)
      (LinearMap.prod retract φ)
      (LinearMap.ext fun x ↦ by simp [retract])
      (LinearMap.ext fun ⟨⟨x, hx⟩, y⟩ ↦ by
        have hcomp : φ (s y) = y := LinearMap.congr_fun hφs y
        ext <;> simp [retract, LinearMap.mem_ker.mp hx, hcomp])
  obtain ⟨_, ⟨ek⟩⟩ := MvPolynomial.stably_free_mvPolynomial_rank_and_equiv ψ
  let hadd : l + (m - l) = m := Nat.add_sub_of_le hlm
  let eIdx : Fin l ⊕ Fin (m - l) ≃ Fin m := finSumFinEquiv.trans (finCongr hadd)
  have heIdx_inl (i : Fin l) : eIdx (Sum.inl i) = Fin.castLE hlm i := by
    ext; simp [eIdx]
  let splitM : (Fin m → R) ≃ₗ[R] ((Fin (m - l) → R) × (Fin l → R)) :=
    { toFun := fun y ↦ (fun k ↦ y (eIdx (Sum.inr k)), fun i ↦ y (eIdx (Sum.inl i)))
      invFun := fun p j ↦ Sum.elim p.2 p.1 (eIdx.symm j)
      left_inv := fun y ↦ funext fun j ↦ by
        rcases hsum : eIdx.symm j with i | k <;>
          have hj : eIdx (eIdx.symm j) = j := eIdx.apply_symm_apply j <;>
          simp [hsum] at hj ⊢ <;>
          simp [← hj]
      right_inv := fun p ↦ Prod.ext (funext fun k ↦ by simp) (funext fun i ↦ by simp)
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
  let e : (Fin m → R) ≃ₗ[R] (Fin m → R) :=
    splitM.trans ((ek.symm.prodCongr (LinearEquiv.refl R (Fin l → R))).trans ψ)
  have hφe (y : Fin m → R) : φ (e y) = fun i ↦ y (Fin.castLE hlm i) := by
    have hcomp : φ (s (fun i ↦ y (eIdx (Sum.inl i)))) = fun i ↦ y (eIdx (Sum.inl i)) :=
      LinearMap.congr_fun hφs _
    change φ ((ek.symm (fun k ↦ y (eIdx (Sum.inr k)))).1 + s (fun i ↦ y (eIdx (Sum.inl i)))) = _
    rw [map_add, LinearMap.mem_ker.mp (ek.symm _).2, zero_add, hcomp]
    funext i; rw [heIdx_inl]
  let M : Matrix (Fin m) (Fin m) R := LinearMap.toMatrix' e.toLinearMap
  let Minv : Matrix (Fin m) (Fin m) R := LinearMap.toMatrix' e.symm.toLinearMap
  have hM_Minv : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hMinv_M : Minv * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  refine ⟨⟨M, Minv, hM_Minv, hMinv_M⟩, ?_⟩
  refine Matrix.ext fun i j ↦ ?_
  have hmul_vec : (A * M) *ᵥ Pi.single j (1 : R) =
      rectDiagonal l m (fun _ : Fin l ↦ (1 : R)) *ᵥ Pi.single j (1 : R) := by
    rw [← Matrix.mulVec_mulVec]
    change φ (M *ᵥ Pi.single j (1 : R)) = _
    rw [show M *ᵥ Pi.single j (1 : R) = e (Pi.single j 1) from LinearMap.toMatrix'_mulVec _ _]
    rw [hφe]
    ext a
    rw [rectDiagonal_mulVec_apply, dite_eq_left ⟨a.isLt, lt_of_lt_of_le a.isLt hlm⟩, one_mul]
    rfl
  have hi := congrFun hmul_vec i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hi

/-- **Quillen–Suslin unimodular matrix completion (row-extension form).** Every zero-left-prime
`l × m` polynomial matrix `A` over `MvPolynomial σ K` (with `K` a field and `σ` finite) occurs as
the top `l` rows of an invertible square polynomial matrix `U ∈ GL_m(K[σ])`. -/
theorem IsZeroLeftPrime.exists_gl_top_rows_eq {K : Type*} [Field K] {σ : Type*} [Finite σ]
    {l m : ℕ} {A : Matrix (Fin l) (Fin m) (MvPolynomial σ K)} (h : IsZeroLeftPrime A) :
    ∃ U : Matrix.GeneralLinearGroup (Fin m) (MvPolynomial σ K),
      ∀ (i : Fin l) (j : Fin m),
        (U : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) (Fin.castLE h.row_le_col i) j = A i j := by
  obtain ⟨V, hV⟩ := h.exists_gl_mul_eq_rectDiagonal_one
  refine ⟨V⁻¹, fun i j ↦ ?_⟩
  have hA : A = rectDiagonal l m (fun _ : Fin l ↦ (1 : MvPolynomial σ K)) *
      (↑V⁻¹ : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) := by
    calc
      A = A * ((V : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) *
          (↑V⁻¹ : Matrix (Fin m) (Fin m) (MvPolynomial σ K))) := by simp
      _ = (A * (V : Matrix (Fin m) (Fin m) (MvPolynomial σ K))) *
          (↑V⁻¹ : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) := by rw [Matrix.mul_assoc]
      _ = rectDiagonal l m (fun _ : Fin l ↦ (1 : MvPolynomial σ K)) *
          (↑V⁻¹ : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) := by rw [hV]
  rw [← rectDiagonal_ones_mul_apply h.row_le_col
    (↑V⁻¹ : Matrix (Fin m) (Fin m) (MvPolynomial σ K)) i j, ← hA]

end ZeroLeftPrime

/-! ### Concrete positive and negative witnesses -/

section Witnesses

private lemma one_sub_eval_zero_mem_ideal_check {p : MvPolynomial (Fin 2) ℚ}
    (hp : p ∈ (Matrix.of ![![MvPolynomial.X 0, MvPolynomial.X 1]]).minorIdeal 1) :
    MvPolynomial.eval (0 : Fin 2 → ℚ) p = 0 := by
  let A : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
    Matrix.of ![![MvPolynomial.X 0, MvPolynomial.X 1]]
  have hle : A.minorIdeal 1 ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
    rw [minorIdeal_le_iff]
    intro r c
    rw [RingHom.mem_ker, Matrix.det_unique, Matrix.submatrix_apply]
    have hc : c 0 = 0 ∨ c 0 = 1 := by generalize c 0 = x; fin_cases x <;> simp
    have hr : r 0 = 0 := Fin.eq_zero (r 0)
    rcases hc with h0 | h1
    · simp [A, hr, h0]
    · simp [A, hr, h1]
  exact RingHom.mem_ker.mp (hle hp)

/-- Positive `1 × 2` witness over `ℚ[X₀, X₁]`: `[X₀ * X₁ + 1, X₀]` has non-unit entries,
is zero-left-prime with normal rank `1`, admits an explicit right inverse, and completes to
`GL_2(ℚ[X₀, X₁])`. -/
private theorem zlp_witness_one_two_rat :
    let A : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![MvPolynomial.X 0 * MvPolynomial.X 1 + 1, MvPolynomial.X 0]]
    let B : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![1], ![-MvPolynomial.X 1]]
    A * B = 1 ∧ IsZeroLeftPrime A ∧ normalRank A = 1 ∧
      ∃ U : Matrix.GeneralLinearGroup (Fin 2) (MvPolynomial (Fin 2) ℚ),
        ∀ (i : Fin 1) (j : Fin 2),
          (U : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℚ))
            (Fin.castLE (by omega) i) j = A i j := by
  intro A B
  have hAB : A * B = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq, Fin.sum_univ_two]
    norm_num
  have hzlp : IsZeroLeftPrime A := isZeroLeftPrime_of_mul_eq_one hAB
  obtain ⟨U, hU⟩ := hzlp.exists_gl_top_rows_eq
  exact ⟨hAB, hzlp, hzlp.normalRank_eq, U, fun i j ↦ hU i j⟩

/-- Positive `2 × 3` witness over `ℚ[X₀, X₁]`: none of the `2 × 2` minors of
`![![X₀ * X₁ - 1, X₀, 0], ![0, X₀ * X₁ - 1, X₀]]` is a unit, yet the matrix has an explicit right
inverse, is zero-left-prime with normal rank `2`, and completes to `GL_3(ℚ[X₀, X₁])`. -/
private theorem zlp_witness_two_three_rat :
    let a : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1 - 1
    let b : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    let A : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![a, b, 0], ![0, a, b]]
    let B : Matrix (Fin 3) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![-1 - b * x1, -b], ![b * x1 ^ 2, a], ![-a * x1 ^ 2, 2 * x1 - b * x1 ^ 2]]
    A * B = 1 ∧ IsZeroLeftPrime A ∧ normalRank A = 2 ∧
      ∃ V : Matrix.GeneralLinearGroup (Fin 3) (MvPolynomial (Fin 2) ℚ),
        A * (V : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℚ)) =
          rectDiagonal 2 3 (fun _ : Fin 2 ↦ (1 : MvPolynomial (Fin 2) ℚ)) := by
  intro a b x1 A B
  have hAB : A * B = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
    · simp only [A, B, a, b, x1, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
      ring
  have hzlp : IsZeroLeftPrime A := isZeroLeftPrime_of_mul_eq_one hAB
  exact ⟨hAB, hzlp, hzlp.normalRank_eq, hzlp.exists_gl_mul_eq_rectDiagonal_one⟩

/-- Negative `1 × 2` witness over `ℚ[X₀, X₁]`: `[X₀, X₁]` has full normal rank `1`, yet is not
zero-left-prime and admits no polynomial right inverse. -/
private theorem not_zlp_witness_one_two_rat :
    let A : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ) :=
      Matrix.of ![![MvPolynomial.X 0, MvPolynomial.X 1]]
    normalRank A = 1 ∧ ¬ IsZeroLeftPrime A ∧
      ¬ ∃ B : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ), A * B = 1 := by
  intro A
  have hrank : normalRank A = 1 := by
    refine le_antisymm (by simpa using normalRank_le_card_rows A) ?_
    rw [le_normalRank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl _, ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
    simp only [A, Matrix.det_unique, Matrix.submatrix_apply, Function.Embedding.refl_apply,
      Matrix.of_apply, Fin.default_eq_zero, Fin.isValue, Matrix.cons_val_zero]
    exact MvPolynomial.X_ne_zero 0
  have hnot : ¬ IsZeroLeftPrime A := by
    intro h
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ A.minorIdeal 1 :=
      h.minorIdeal_eq_top ▸ Submodule.mem_top
    have hev := one_sub_eval_zero_mem_ideal_check h1
    simp at hev
  have hnoinv : ¬ ∃ B : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ), A * B = 1 := by
    rwa [← isZeroLeftPrime_iff_exists_mul_eq_one]
  exact ⟨hrank, hnot, hnoinv⟩

/-- Negative tall-matrix witness over `ℚ[X₀, X₁]`: a `2 × 1` matrix violates `l ≤ m`, hence is
neither zero-left-prime nor right-invertible. -/
private theorem not_zlp_witness_two_one_rat :
    let A : Matrix (Fin 2) (Fin 1) (MvPolynomial (Fin 2) ℚ) := Matrix.of ![![1], ![0]]
    ¬ IsZeroLeftPrime A ∧
      ¬ ∃ B : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ), A * B = 1 := by
  intro A
  have hnot : ¬ IsZeroLeftPrime A := fun h ↦ by
    have := h.row_le_col
    omega
  have hnoinv : ¬ ∃ B : Matrix (Fin 1) (Fin 2) (MvPolynomial (Fin 2) ℚ), A * B = 1 := by
    rwa [← isZeroLeftPrime_iff_exists_mul_eq_one]
  exact ⟨hnot, hnoinv⟩

end Witnesses

end PaperLib.Matrix
