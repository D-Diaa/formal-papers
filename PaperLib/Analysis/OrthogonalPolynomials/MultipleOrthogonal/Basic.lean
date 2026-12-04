module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.RealLine

import PaperLib.LinearAlgebra.Determinant.Cauchy

/-!
# Type I and Type II Multiple Orthogonal Polynomial Systems

Building on the canonical multiple orthogonal polynomial carriers from
`PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.RealLine`
(`Polynomial.moprlMomentMatrix`, `Polynomial.IsMoprlNormal`, `Polynomial.IsMoprlPerfect`,
`Polynomial.IsMoprlTypeI`, `Polynomial.IsMoprlTypeII`, `Polynomial.moprlTypeI`,
`Polynomial.moprlPoly`), this module develops the algebraic and kernel-dimension theory of multiple
orthogonal polynomials with respect to a vector of `r` moment functionals
`μ : Fin r → R[X] →ₗ[R] R`:

1. **Type I and Type II orthogonality submodules and nonzero predicates**
   (`PaperLib.Polynomial.IsTypeIOrthogonal`, `PaperLib.Polynomial.typeISubmodule`,
   `PaperLib.Polynomial.IsTypeI`,
   `PaperLib.Polynomial.IsTypeIIOrthogonal`, `PaperLib.Polynomial.typeIISubmodule`,
   `PaperLib.Polynomial.IsTypeII`).
2. **Multi-index Hankel matrices and seven-way normality** (`PaperLib.Polynomial.multiHankelMatrix`,
   `PaperLib.Polynomial.IsNormalIndex`, `PaperLib.Polynomial.IsPerfect`,
   `PaperLib.Polynomial.det_multiHankelMatrix_single_eq_det_hankelMatrix`,
   `PaperLib.Polynomial.isPerfect_finOne_iff_isQuasiDefinite`,
   `PaperLib.Polynomial.isNormalIndex_tfae`).
3. **Canonical normalized systems and truncated moment kernels** (`PaperLib.Polynomial.normTypeI`,
   `PaperLib.Polynomial.normTypeII`, `PaperLib.Polynomial.typeIKernel`,
   `PaperLib.Polynomial.typeIIKernel`): normalized Type I
   vectors and monic Type II polynomials at normal indices together with exact dimension formulas
   `PaperLib.Polynomial.finrank_typeIKernel` and `PaperLib.Polynomial.finrank_typeIIKernel`.
4. **Canonical benchmark systems**: the characteristic-zero Jacobi--Piñeiro functional system
   `PaperLib.Polynomial.jacobiPineiroFunctional`, proved perfect via Cauchy determinants
   (`PaperLib.Polynomial.isPerfect_jacobiPineiro`), and the duplicate Chebyshev U negative witness
   `PaperLib.Polynomial.not_isPerfect_chebyshevU_pair`, separating componentwise quasi-definiteness
   from
   perfection.

## Main declarations

* `PaperLib.Polynomial.IsTypeIOrthogonal`, `PaperLib.Polynomial.typeISubmodule`,
  `PaperLib.Polynomial.IsTypeI`,
  `PaperLib.Polynomial.IsTypeIIOrthogonal`, `PaperLib.Polynomial.typeIISubmodule`,
  `PaperLib.Polynomial.IsTypeII`.
* `PaperLib.Polynomial.multiHankelMatrix`, `PaperLib.Polynomial.IsNormalIndex`,
  `PaperLib.Polynomial.IsPerfect`,
  `PaperLib.Polynomial.det_multiHankelMatrix_single_eq_det_hankelMatrix`,
  `PaperLib.Polynomial.IsPerfect.isQuasiDefinite`,
  `PaperLib.Polynomial.isPerfect_finOne_iff_isQuasiDefinite`.
* `PaperLib.Polynomial.exists_isTypeI`, `PaperLib.Polynomial.exists_isTypeII`,
  `PaperLib.Polynomial.typeI_existsUnique_iff`,
  `PaperLib.Polynomial.typeII_existsUnique_iff`, `PaperLib.Polynomial.isNormalIndex_tfae`,
  `PaperLib.Polynomial.normTypeI`, `PaperLib.Polynomial.normTypeII`,
  `PaperLib.Polynomial.typeIKernel`,
  `PaperLib.Polynomial.typeIIKernel`, `PaperLib.Polynomial.finrank_typeIKernel`,
  `PaperLib.Polynomial.finrank_typeIIKernel`.
* `PaperLib.Polynomial.jacobiPineiroFunctional`, `PaperLib.Polynomial.isPerfect_jacobiPineiro`,
  `PaperLib.Polynomial.not_isPerfect_chebyshevU_pair`.
-/

public section

noncomputable section

open scoped Matrix

open Polynomial
namespace PaperLib.Polynomial

/-! ### 1. Type I and Type II Orthogonality, Block Hankel Matrices, and Perfection -/

section CommRing
variable {r : ℕ} {R : Type*} [CommRing R]

/-- The `(∑ j, n j) × (∑ j, n j)` multi-index block Hankel moment matrix of `μ` at `n`,
aliasing the canonical carrier `Polynomial.moprlMomentMatrix`. -/
abbrev multiHankelMatrix (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ) :
    Matrix (Fin (∑ j : Fin r, n j)) (Fin (∑ j : Fin r, n j)) R :=
  moprlMomentMatrix μ n

theorem multiHankelMatrix_apply (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ)
    (i q : Fin (∑ j : Fin r, n j)) :
    multiHankelMatrix μ n i q =
      μ ((finSigmaFinEquiv (n := n)).symm i).1
        (X ^ ((((finSigmaFinEquiv (n := n)).symm i).2 : ℕ) + (q : ℕ))) := by
  dsimp only [multiHankelMatrix]
  rw [moprlMomentMatrix_apply, add_comm]

theorem multiHankelMatrix_def (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ) :
    multiHankelMatrix μ n =
      Matrix.of fun (i q : Fin (∑ j : Fin r, n j)) ↦
        let jp := (finSigmaFinEquiv (n := n)).symm i
        μ jp.1 (X ^ ((jp.2 : ℕ) + (q : ℕ))) := by
  ext i q; exact multiHankelMatrix_apply μ n i q

theorem multiHankelMatrix_finSigmaFinEquiv (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ)
    (j : Fin r) (p : Fin (n j)) (q : Fin (∑ j : Fin r, n j)) :
    multiHankelMatrix μ n (finSigmaFinEquiv ⟨j, p⟩) q = μ j (X ^ ((p : ℕ) + (q : ℕ))) := by
  dsimp only [multiHankelMatrix]
  rw [moprlMomentMatrix_apply_sigma, add_comm]

/-- A multi-index `n : Fin r → ℕ` is *normal* for `μ` when `det (multiHankelMatrix μ n) ≠ 0`,
aliasing `Polynomial.IsMoprlNormal`. -/
abbrev IsNormalIndex (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ) : Prop :=
  IsMoprlNormal μ n

theorem isNormalIndex_def (μ : Fin r → R[X] →ₗ[R] R) (n : Fin r → ℕ) :
    IsNormalIndex μ n = ((multiHankelMatrix μ n).det ≠ 0) := rfl

theorem isNormalIndex_iff {μ : Fin r → R[X] →ₗ[R] R} {n : Fin r → ℕ} :
    IsNormalIndex μ n ↔ (multiHankelMatrix μ n).det ≠ 0 := Iff.rfl

theorem isNormalIndex_zero [Nontrivial R] (μ : Fin r → R[X] →ₗ[R] R) :
    IsNormalIndex μ 0 :=
  isMoprlNormal_zero μ

/-- A system `μ` is *perfect* if every multi-index `n : Fin r → ℕ` is normal for `μ`,
aliasing `Polynomial.IsMoprlPerfect`. -/
abbrev IsPerfect (μ : Fin r → R[X] →ₗ[R] R) : Prop := IsMoprlPerfect μ

theorem isPerfect_def (μ : Fin r → R[X] →ₗ[R] R) :
    IsPerfect μ = ∀ n : Fin r → ℕ, IsNormalIndex μ n := rfl

theorem isPerfect_iff {μ : Fin r → R[X] →ₗ[R] R} :
    IsPerfect μ ↔ ∀ n : Fin r → ℕ, IsNormalIndex μ n := Iff.rfl

theorem IsPerfect.isNormalIndex {μ : Fin r → R[X] →ₗ[R] R} (hμ : IsPerfect μ) (n : Fin r → ℕ) :
    IsNormalIndex μ n := hμ n

/-- Truncated Type I moment kernel: vectors `A : Fin r → R[X]` with `(A j).degree < u j` and
`∑ j, μ j (A j * X ^ p) = 0` for all `p < ∑ j, m j`. -/
@[expose] def typeIKernel (μ : Fin r → R[X] →ₗ[R] R) (m u : Fin r → ℕ) :
    Submodule R (Fin r → R[X]) where
  carrier :=
    { A | (∀ j : Fin r, (A j).degree < (u j : WithBot ℕ)) ∧
        ∀ p : ℕ, p < ∑ j : Fin r, m j → ∑ j : Fin r, μ j (A j * X ^ p) = 0 }
  zero_mem' := ⟨fun _ ↦ WithBot.bot_lt_coe _, fun _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨fun j ↦ (degree_add_le _ _).trans_lt (max_lt (ha.1 j) (hb.1 j)),
    fun p hp ↦ by
      simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib, ha.2 p hp, hb.2 p hp,
        add_zero]⟩
  smul_mem' c a ha := ⟨fun j ↦ (degree_smul_le _ _).trans_lt (ha.1 j), fun p hp ↦ by
    simp only [Pi.smul_apply, Algebra.smul_mul_assoc, map_smul, ← Finset.smul_sum, ha.2 p hp,
      smul_zero]⟩

@[simp, grind =] theorem mem_typeIKernel {μ : Fin r → R[X] →ₗ[R] R} {m u : Fin r → ℕ}
    {A : Fin r → R[X]} :
    A ∈ typeIKernel μ m u ↔
      (∀ j : Fin r, (A j).degree < (u j : WithBot ℕ)) ∧
        ∀ p : ℕ, p < ∑ j : Fin r, m j → ∑ j : Fin r, μ j (A j * X ^ p) = 0 := Iff.rfl

/-- Truncated Type II moment kernel: polynomials `P : R[X]` with `P.degree < ∑ j, m j` and
`μ j (P * X ^ p) = 0` for all `j` and `p < u j`. -/
@[expose] def typeIIKernel (μ : Fin r → R[X] →ₗ[R] R) (u m : Fin r → ℕ) : Submodule R R[X] where
  carrier :=
    { P | P.degree < ((∑ j : Fin r, m j : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin r, ∀ p : ℕ, p < u j → μ j (P * X ^ p) = 0 }
  zero_mem' := ⟨WithBot.bot_lt_coe _, fun _ _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1),
    fun j p hp ↦ by rw [add_mul, map_add, ha.2 j p hp, hb.2 j p hp, add_zero]⟩
  smul_mem' c p hp := ⟨(degree_smul_le _ _).trans_lt hp.1,
    fun j q hq ↦ by rw [Algebra.smul_mul_assoc, map_smul, hp.2 j q hq, smul_zero]⟩

@[simp, grind =] theorem mem_typeIIKernel {μ : Fin r → R[X] →ₗ[R] R} {u m : Fin r → ℕ}
    {P : R[X]} :
    P ∈ typeIIKernel μ u m ↔
      P.degree < ((∑ j : Fin r, m j : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin r, ∀ p : ℕ, p < u j → μ j (P * X ^ p) = 0 := Iff.rfl

/-- Coordinate reduction along axis `m • Pi.single j 1`: the multi-index Hankel determinant
coincides with the univariate `m × m` Hankel determinant of `μ j`. -/
theorem det_multiHankelMatrix_single_eq_det_hankelMatrix (μ : Fin r → R[X] →ₗ[R] R) (j : Fin r)
    (m : ℕ) : (multiHankelMatrix μ (m • Pi.single j 1)).det = (hankelMatrix (μ j) m).det := by
  have h : m • Pi.single j (1 : ℕ) = Pi.single (M := fun _ ↦ ℕ) j m := by
    ext i; by_cases hi : i = j <;> simp [hi]
  rw [h]
  exact moprlMomentMatrix_single_det μ j m

/-- Each coordinate functional of a perfect system is quasi-definite. -/
theorem IsPerfect.isQuasiDefinite {μ : Fin r → R[X] →ₗ[R] R} (hμ : IsPerfect μ) (j : Fin r) :
    IsQuasiDefinite (μ j) :=
  IsMoprlPerfect.isQuasiDefinite hμ j

/-- For `r = 1`, perfection of `(μ 0)` is equivalent to quasi-definiteness of `μ 0`. -/
theorem isPerfect_finOne_iff_isQuasiDefinite (μ : Fin 1 → R[X] →ₗ[R] R) :
    IsPerfect μ ↔ IsQuasiDefinite (μ 0) :=
  isMoprlPerfect_fin_one_iff μ

end CommRing

/-! ### 2. Type I/II Orthogonality Submodules, Existence, Seven-Way Normality, and Kernels -/

section FieldTheory
variable {r : ℕ} {K : Type*} [Field K]

/-- Type I orthogonality predicate for `A : Fin r → K[X]` at multi-index `n`,
aliasing `Polynomial.IsMoprlTypeI`. -/
abbrev IsTypeIOrthogonal (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ)
    (A : Fin r → K[X]) : Prop :=
  IsMoprlTypeI μ n A

theorem isTypeIOrthogonal_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (A : Fin r → K[X]) :
    IsTypeIOrthogonal μ n A =
      ((∀ j : Fin r, (A j).degree < (n j : WithBot ℕ)) ∧
        ∀ p : ℕ, p + 1 < ∑ j : Fin r, n j → ∑ j : Fin r, μ j (A j * X ^ p) = 0) := rfl

theorem isTypeIOrthogonal_iff {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} :
    IsTypeIOrthogonal μ n A ↔
      (∀ j : Fin r, (A j).degree < (n j : WithBot ℕ)) ∧
        ∀ p : ℕ, p + 1 < ∑ j : Fin r, n j → ∑ j : Fin r, μ j (A j * X ^ p) = 0 := Iff.rfl

theorem IsTypeIOrthogonal.degree_lt {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} (hA : IsTypeIOrthogonal μ n A) (j : Fin r) :
    (A j).degree < (n j : WithBot ℕ) := hA.1 j

theorem IsTypeIOrthogonal.zero_of_coord_eq_zero {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} (hA : IsTypeIOrthogonal μ n A) {j : Fin r} (hj : n j = 0) : A j = 0 := by
  have hlt : (A j).degree < (0 : ℕ) := by simpa [hj] using hA.degree_lt j
  ext m
  exact (degree_lt_iff_coeff_zero _ 0).mp hlt m (Nat.zero_le m)

theorem IsTypeIOrthogonal.sum_apply_X_pow {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} (hA : IsTypeIOrthogonal μ n A) {p : ℕ}
    (hp : p + 1 < ∑ j : Fin r, n j) : ∑ j : Fin r, μ j (A j * X ^ p) = 0 := hA.2 p hp

/-- The `K`-submodule of polynomial vectors satisfying Type I orthogonality at `n`. -/
@[expose] def typeISubmodule (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    Submodule K (Fin r → K[X]) where
  carrier := { A | IsTypeIOrthogonal μ n A }
  zero_mem' := ⟨fun _ ↦ WithBot.bot_lt_coe _, fun _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨fun j ↦ (degree_add_le _ _).trans_lt (max_lt (ha.1 j) (hb.1 j)),
    fun p hp ↦ by
      simp only [Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib, ha.2 p hp, hb.2 p hp,
        add_zero]⟩
  smul_mem' c a ha := ⟨fun j ↦ (degree_smul_le _ _).trans_lt (ha.1 j), fun p hp ↦ by
    simp only [Pi.smul_apply, Algebra.smul_mul_assoc, map_smul, ← Finset.smul_sum, ha.2 p hp,
      smul_zero]⟩

@[simp, grind =] theorem mem_typeISubmodule {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} : A ∈ typeISubmodule μ n ↔ IsTypeIOrthogonal μ n A := Iff.rfl

/-- Predicate characterizing a Type I multiple orthogonal polynomial vector at multi-index `n`
(`A ≠ 0` whenever `n ≠ 0`, while allowing `A = 0` at `n = 0`). -/
@[expose] def IsTypeI (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (A : Fin r → K[X]) : Prop :=
  IsTypeIOrthogonal μ n A ∧ (n ≠ 0 → A ≠ 0)

theorem isTypeI_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (A : Fin r → K[X]) :
    IsTypeI μ n A = (IsTypeIOrthogonal μ n A ∧ (n ≠ 0 → A ≠ 0)) := rfl

@[simp, grind =] theorem isTypeI_iff {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} :
    IsTypeI μ n A ↔ IsTypeIOrthogonal μ n A ∧ (n ≠ 0 → A ≠ 0) := Iff.rfl

theorem isTypeI_zero_iff {μ : Fin r → K[X] →ₗ[K] K} {A : Fin r → K[X]} :
    IsTypeI μ 0 A ↔ A = 0 := by
  refine ⟨fun h ↦ _root_.funext fun j ↦ h.1.zero_of_coord_eq_zero rfl, ?_⟩
  rintro rfl
  exact ⟨⟨fun _ ↦ WithBot.bot_lt_coe _, fun _ hp ↦ by simp at hp⟩, fun h0 ↦ (h0 rfl).elim⟩

theorem IsTypeI.ne_zero {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {A : Fin r → K[X]}
    (hA : IsTypeI μ n A) (hn : n ≠ 0) : A ≠ 0 := hA.2 hn

theorem IsTypeI.mem_typeISubmodule {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {A : Fin r → K[X]} (hA : IsTypeI μ n A) : A ∈ typeISubmodule μ n := hA.1

/-- Type II orthogonality predicate for `P : K[X]` at multi-index `n`,
aliasing `Polynomial.IsMoprlTypeII`. -/
abbrev IsTypeIIOrthogonal (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (P : K[X]) : Prop :=
  IsMoprlTypeII μ n P

theorem isTypeIIOrthogonal_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (P : K[X]) :
    IsTypeIIOrthogonal μ n P =
      (P.degree ≤ ((∑ j : Fin r, n j : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin r, ∀ p : ℕ, p < n j → μ j (P * X ^ p) = 0) := rfl

theorem isTypeIIOrthogonal_iff {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {P : K[X]} :
    IsTypeIIOrthogonal μ n P ↔
      P.degree ≤ ((∑ j : Fin r, n j : ℕ) : WithBot ℕ) ∧
        ∀ j : Fin r, ∀ p : ℕ, p < n j → μ j (P * X ^ p) = 0 := Iff.rfl

theorem IsTypeIIOrthogonal.degree_le {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]}
    (hP : IsTypeIIOrthogonal μ n P) : P.degree ≤ ((∑ j : Fin r, n j : ℕ) : WithBot ℕ) := hP.1

theorem IsTypeIIOrthogonal.natDegree_le {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]}
    (hP : IsTypeIIOrthogonal μ n P) : P.natDegree ≤ ∑ j : Fin r, n j :=
  natDegree_le_of_degree_le hP.1

theorem IsTypeIIOrthogonal.apply_mul_X_pow {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]}
    (hP : IsTypeIIOrthogonal μ n P) (j : Fin r) {p : ℕ} (hp : p < n j) :
    μ j (P * X ^ p) = 0 := hP.2 j p hp

theorem IsTypeIIOrthogonal.apply_mul_eq_zero_of_degree_lt {μ : Fin r → K[X] →ₗ[K] K}
    {n : Fin r → ℕ} {P q : K[X]} (hP : IsTypeIIOrthogonal μ n P) (j : Fin r)
    (hq : q.degree < (n j : WithBot ℕ)) : μ j (P * q) = 0 :=
  IsMoprlTypeII.orthog_of_degree_lt hP j hq

/-- The `K`-submodule of polynomials satisfying Type II orthogonality at multi-index `n`. -/
@[expose] def typeIISubmodule (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) : Submodule K K[X] where
  carrier := { P | IsTypeIIOrthogonal μ n P }
  zero_mem' := ⟨bot_le, fun _ _ _ ↦ by simp⟩
  add_mem' ha hb := ⟨(degree_add_le _ _).trans (max_le ha.1 hb.1),
    fun j p hp ↦ by rw [add_mul, map_add, ha.2 j p hp, hb.2 j p hp, add_zero]⟩
  smul_mem' c p hp := ⟨(degree_smul_le _ _).trans hp.1,
    fun j q hq ↦ by rw [Algebra.smul_mul_assoc, map_smul, hp.2 j q hq, smul_zero]⟩

@[simp, grind =] theorem mem_typeIISubmodule {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    {P : K[X]} : P ∈ typeIISubmodule μ n ↔ IsTypeIIOrthogonal μ n P := Iff.rfl

/-- Predicate characterizing a nonzero Type II multiple orthogonal polynomial at `n`. -/
@[expose] def IsTypeII (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (P : K[X]) : Prop :=
  IsTypeIIOrthogonal μ n P ∧ P ≠ 0

theorem isTypeII_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (P : K[X]) :
    IsTypeII μ n P = (IsTypeIIOrthogonal μ n P ∧ P ≠ 0) := rfl

@[simp, grind =] theorem isTypeII_iff {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]} :
    IsTypeII μ n P ↔ IsTypeIIOrthogonal μ n P ∧ P ≠ 0 := Iff.rfl

theorem IsTypeII.mem_typeIISubmodule {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]}
    (hP : IsTypeII μ n P) : P ∈ typeIISubmodule μ n := hP.1

theorem IsTypeII.ne_zero {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} {P : K[X]}
    (hP : IsTypeII μ n P) : P ≠ 0 := hP.2

private def degreeLTPiEquiv (n : Fin r → ℕ) :
    ((j : Fin r) → degreeLT K (n j)) ≃ₗ[K] (Fin (∑ j : Fin r, n j) → K) where
  toFun A i :=
    let jp := (finSigmaFinEquiv (n := n)).symm i
    (A jp.1 : K[X]).coeff (jp.2 : ℕ)
  invFun v j :=
    ⟨∑ p : Fin (n j), monomial (p : ℕ) (v (finSigmaFinEquiv (n := n) ⟨j, p⟩)),
      (degreeLT K (n j)).sum_mem fun p _ ↦ monomial_coe_mem_degreeLT p _⟩
  map_add' A B := by ext i; simp
  map_smul' c A := by ext i; simp
  left_inv A := by
    refine _root_.funext fun j ↦ Subtype.ext ?_
    have hj : ((A j : K[X])).degree < (n j : WithBot ℕ) := mem_degreeLT.mp (A j).2
    have hterm : ∀ p : Fin (n j),
        (let jp := (finSigmaFinEquiv (n := n)).symm (finSigmaFinEquiv (n := n) ⟨j, p⟩)
         (A jp.1 : K[X]).coeff (jp.2 : ℕ)) = (A j : K[X]).coeff (p : ℕ) := fun p ↦
      congrArg (fun x : (i : Fin r) × Fin (n i) ↦ (A x.1 : K[X]).coeff (x.2 : ℕ))
        ((finSigmaFinEquiv (n := n)).symm_apply_apply ⟨j, p⟩)
    change ∑ p : Fin (n j), monomial (p : ℕ)
        (let jp := (finSigmaFinEquiv (n := n)).symm (finSigmaFinEquiv (n := n) ⟨j, p⟩)
         (A jp.1 : K[X]).coeff (jp.2 : ℕ)) = (A j : K[X])
    simp_rw [hterm]
    exact (((A j : K[X]).sum_fin (fun k c ↦ monomial k c) (by simp) hj).trans
      (A j : K[X]).sum_monomial_eq)
  right_inv v := by
    ext i
    dsimp only
    simp only [finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_eq_single ((finSigmaFinEquiv (n := n)).symm i).2]
    · simp
    · intro b _ hb
      rw [ite_eq_right (fun h ↦ hb (Fin.ext h))]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma degreeLTPiEquiv_symm_val (n : Fin r → ℕ) (v : Fin (∑ j : Fin r, n j) → K)
    (j : Fin r) :
    ((degreeLTPiEquiv n).symm v j : K[X]) =
      ∑ p : Fin (n j), monomial (p : ℕ) (v (finSigmaFinEquiv (n := n) ⟨j, p⟩)) := rfl

private lemma vecMul_multiHankelMatrix_eq (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ)
    (v : Fin (∑ j : Fin r, n j) → K) (q : Fin (∑ j : Fin r, n j)) :
    (v ᵥ* multiHankelMatrix μ n) q =
      ∑ j : Fin r, μ j (((degreeLTPiEquiv n).symm v j : K[X]) * X ^ (q : ℕ)) := by
  rw [Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, multiHankelMatrix_apply]
  rw [← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degreeLTPiEquiv_symm_val, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← C_mul_X_pow_eq_monomial, (finSigmaFinEquiv (n := n)).symm_apply_apply, mul_assoc,
    ← pow_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma mulVec_multiHankelMatrix_eq (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ)
    (w : Fin (∑ j : Fin r, n j) → K) (j : Fin r) (p : Fin (n j)) :
    (multiHankelMatrix μ n *ᵥ w) (finSigmaFinEquiv ⟨j, p⟩) =
      μ j (((degreeLTEquiv K (∑ i : Fin r, n i)).symm w : K[X]) * X ^ (p : ℕ)) := by
  rw [Matrix.mulVec, dotProduct]
  change ∑ q, multiHankelMatrix μ n (finSigmaFinEquiv ⟨j, p⟩) q * w q =
    μ j ((∑ q : Fin (∑ i : Fin r, n i), monomial (q : ℕ) (w q)) * X ^ (p : ℕ))
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [multiHankelMatrix_finSigmaFinEquiv, ← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add,
    ← smul_eq_C_mul, map_smul, smul_eq_mul, add_comm, mul_comm]

private lemma finrank_pi_degreeLT (n : Fin r → ℕ) :
    Module.finrank K ((j : Fin r) → degreeLT K (n j)) = ∑ j : Fin r, n j := by
  rw [(degreeLTPiEquiv (K := K) n).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_degreeLT (m : ℕ) : Module.finrank K (degreeLT K m) = m := by
  rw [(degreeLTEquiv K m).finrank_eq, Module.finrank_fin_fun]

/-- Unconditional existence of a Type I multiple orthogonal polynomial vector at every index `n`. -/
theorem exists_isTypeI (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    ∃ A : Fin r → K[X], IsTypeI μ n A := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, isTypeI_zero_iff.mpr rfl⟩
  have hN : 0 < ∑ j : Fin r, n j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn0
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  let f : ((j : Fin r) → degreeLT K (n j)) →ₗ[K] (Fin ((∑ j : Fin r, n j) - 1) → K) :=
    { toFun := fun A p ↦ ∑ j : Fin r, μ j ((A j : K[X]) * X ^ (p : ℕ))
      map_add' := fun A B ↦ by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        ext p; simp [Algebra.smul_mul_assoc, Finset.mul_sum] }
  have hfin : Module.Finite K ((j : Fin r) → degreeLT K (n j)) :=
    (degreeLTPiEquiv (K := K) n).symm.finiteDimensional
  have hlt : Module.finrank K (Fin ((∑ j : Fin r, n j) - 1) → K) <
      Module.finrank K ((j : Fin r) → degreeLT K (n j)) := by
    rw [Module.finrank_fin_fun, finrank_pi_degreeLT]; omega
  obtain ⟨A, hAker, hAne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  refine ⟨fun j ↦ (A j : K[X]), ⟨fun j ↦ mem_degreeLT.mp (A j).2, fun p hp ↦ ?_⟩, fun _ hzero ↦ ?_⟩
  · have hfp := congrFun (LinearMap.mem_ker.mp hAker) ⟨p, Nat.lt_sub_of_add_lt hp⟩
    exact hfp
  · apply hAne; exact _root_.funext fun j ↦ Subtype.ext (congrFun hzero j)

/-- Unconditional existence of a nonzero Type II multiple orthogonal polynomial at every index
`n`. -/
theorem exists_isTypeII (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    ∃ P : K[X], IsTypeII μ n P := by
  let f : degreeLT K (∑ j : Fin r, n j + 1) →ₗ[K] (Fin (∑ j : Fin r, n j) → K) :=
    { toFun := fun P i ↦
        let jp := (finSigmaFinEquiv (n := n)).symm i
        μ jp.1 ((P : K[X]) * X ^ (jp.2 : ℕ))
      map_add' := fun P Q ↦ by ext i; simp [add_mul]
      map_smul' := fun c P ↦ by ext i; simp [Algebra.smul_mul_assoc] }
  have hfin : Module.Finite K (degreeLT K (∑ j : Fin r, n j + 1)) :=
    (degreeLTEquiv K (∑ j : Fin r, n j + 1)).symm.finiteDimensional
  have hlt : Module.finrank K (Fin (∑ j : Fin r, n j) → K) <
      Module.finrank K (degreeLT K (∑ j : Fin r, n j + 1)) := by
    rw [Module.finrank_fin_fun, finrank_degreeLT]; omega
  obtain ⟨P, hPker, hPne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  refine ⟨(P : K[X]), ⟨?_, fun j p hp ↦ ?_⟩, fun h0 ↦ hPne (Subtype.ext h0)⟩
  · rw [← mem_degreeLE, ← degreeLT_succ_eq_degreeLE]; exact P.2
  · have hfp : (let jp := (finSigmaFinEquiv (n := n)).symm (finSigmaFinEquiv ⟨j, ⟨p, hp⟩⟩)
        μ jp.1 ((P : K[X]) * X ^ (jp.2 : ℕ))) = 0 :=
      congrFun (LinearMap.mem_ker.mp hPker) (finSigmaFinEquiv ⟨j, ⟨p, hp⟩⟩)
    exact (congrArg (fun x : (i : Fin r) × Fin (n i) ↦ μ x.1 ((P : K[X]) * X ^ (x.2 : ℕ)))
      ((finSigmaFinEquiv (n := n)).symm_apply_apply ⟨j, ⟨p, hp⟩⟩)).symm.trans hfp

private lemma typeI_pairing_ne_zero_iff (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} (hn0 : n ≠ 0) :
    IsNormalIndex μ n ↔
      ∀ A : Fin r → K[X], IsTypeI μ n A →
        ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) ≠ 0 := by
  have hN : 0 < ∑ j : Fin r, n j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn0
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  let H := multiHankelMatrix μ n
  let last : Fin (∑ j : Fin r, n j) := ⟨∑ j : Fin r, n j - 1, Nat.sub_lt hN Nat.one_pos⟩
  constructor
  · intro hnorm A hA hpair
    let A' : (j : Fin r) → degreeLT K (n j) := fun j ↦ ⟨A j, mem_degreeLT.mpr (hA.1.1 j)⟩
    let v := degreeLTPiEquiv n A'
    have hv : v ᵥ* H = 0 := by
      ext q
      rw [vecMul_multiHankelMatrix_eq, (degreeLTPiEquiv n).symm_apply_apply]
      by_cases hq : (q : ℕ) + 1 < ∑ j : Fin r, n j
      · exact hA.1.2 q hq
      · have hqeq : (q : ℕ) = ∑ j : Fin r, n j - 1 := by have := q.isLt; omega
        simpa [hqeq] using hpair
    have hv0 : v = 0 := Matrix.eq_zero_of_vecMul_eq_zero hnorm hv
    have hA'0 : A' = 0 := (degreeLTPiEquiv n).injective (by simpa [v] using hv0)
    exact hA.2 hn0 (_root_.funext fun j ↦ congrArg Subtype.val (congrFun hA'0 j))
  · intro hall
    by_contra hdet
    have hnu : ¬ IsUnit H := by rwa [H.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [← Matrix.vecMul_injective_iff_isUnit] at hnu
    obtain ⟨v₁, v₂, hveq, hvne⟩ := Function.not_injective_iff.mp hnu
    let v := v₁ - v₂
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hvne
    have hvm : v ᵥ* H = 0 := by
      dsimp [v]; rw [Matrix.sub_vecMul, hveq, sub_self]
    let A' := (degreeLTPiEquiv n).symm v
    have hAne : (fun j ↦ (A' j : K[X])) ≠ 0 := fun h0 ↦ hv0 <|
      (degreeLTPiEquiv n).symm.map_eq_zero_iff.mp <|
        _root_.funext fun j ↦ Subtype.ext (congrFun h0 j)
    have hA : IsTypeI μ n (fun j ↦ (A' j : K[X])) := ⟨⟨fun j ↦ mem_degreeLT.mp (A' j).2,
      fun p hp ↦ by
        have hfp := congrFun hvm ⟨p, by omega⟩
        dsimp only [H] at hfp
        rw [vecMul_multiHankelMatrix_eq] at hfp
        exact hfp⟩, fun _ ↦ hAne⟩
    have hpair : ∑ j : Fin r, μ j ((A' j : K[X]) * X ^ (∑ i : Fin r, n i - 1)) = 0 := by
      have hfp := congrFun hvm last
      dsimp only [H] at hfp
      rw [vecMul_multiHankelMatrix_eq] at hfp
      exact hfp
    exact hall _ hA hpair

private lemma typeII_natDegree_eq_iff (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} :
    IsNormalIndex μ n ↔ ∀ P : K[X], IsTypeII μ n P → P.natDegree = ∑ j : Fin r, n j := by
  let N := ∑ j : Fin r, n j
  let H := multiHankelMatrix μ n
  constructor
  · intro hnorm P hP
    by_contra hne
    have hlt : P.natDegree < N := lt_of_le_of_ne hP.1.natDegree_le hne
    have hdeg : P.degree < (N : WithBot ℕ) := (natDegree_lt_iff_degree_lt hP.2).mp hlt
    let P' : degreeLT K N := ⟨P, mem_degreeLT.mpr hdeg⟩
    let w := degreeLTEquiv K N P'
    have hw : H *ᵥ w = 0 := by
      ext i
      obtain ⟨jp, rfl⟩ := (finSigmaFinEquiv (n := n)).surjective i
      rw [mulVec_multiHankelMatrix_eq, (degreeLTEquiv K N).symm_apply_apply]
      exact hP.1.2 jp.1 jp.2 jp.2.isLt
    have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hnorm hw
    have hP'0 : P' = 0 := (degreeLTEquiv K N).map_eq_zero_iff.mp (by simpa [w] using hw0)
    exact hP.2 (congrArg Subtype.val hP'0)
  · intro hall
    by_contra hdet
    have hnu : ¬ IsUnit H := by rwa [H.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rw [← Matrix.mulVec_injective_iff_isUnit] at hnu
    obtain ⟨w₁, w₂, hweq, hwne⟩ := Function.not_injective_iff.mp hnu
    let w := w₁ - w₂
    have hw0 : w ≠ 0 := sub_ne_zero.mpr hwne
    have hwm : H *ᵥ w = 0 := by dsimp [w]; rw [Matrix.mulVec_sub, hweq, sub_self]
    let P' := (degreeLTEquiv K N).symm w
    have hPne : (P' : K[X]) ≠ 0 := fun h0 ↦ hw0 <| by
      have hP'0 : P' = 0 := Subtype.ext h0
      exact (degreeLTEquiv K N).symm.map_eq_zero_iff.mp hP'0
    have hP : IsTypeII μ n (P' : K[X]) := ⟨⟨(mem_degreeLT.mp P'.2).le, fun j p hp ↦ by
      have hfp := congrFun hwm (finSigmaFinEquiv ⟨j, ⟨p, hp⟩⟩)
      dsimp only [H] at hfp
      rw [mulVec_multiHankelMatrix_eq] at hfp
      exact hfp⟩, hPne⟩
    have hdeg := hall _ hP
    have hlt := (natDegree_lt_iff_degree_lt hPne).mpr (mem_degreeLT.mp P'.2)
    omega

/-- Equivalence between normality at nonzero `n` and unique existence of the normalized Type I
multiple orthogonal polynomial vector. -/
theorem typeI_existsUnique_iff (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} (hn0 : n ≠ 0) :
    IsNormalIndex μ n ↔
      ∃! A : Fin r → K[X], IsTypeI μ n A ∧
        ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
  have hN : 0 < ∑ j : Fin r, n j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn0
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  let H := multiHankelMatrix μ n
  let last : Fin (∑ j : Fin r, n j) := ⟨∑ j : Fin r, n j - 1, Nat.sub_lt hN Nat.one_pos⟩
  constructor
  · intro hnorm
    have hisu : IsUnit H := H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hnorm)
    obtain ⟨v, hv⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hisu (Pi.single last (1 : K))
    let A' := (degreeLTPiEquiv n).symm v
    have hpair : ∑ j : Fin r, μ j ((A' j : K[X]) * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
      have hfp := congrFun hv last
      dsimp only [H] at hfp
      rw [vecMul_multiHankelMatrix_eq] at hfp
      simpa [last, A'] using hfp
    have hAne : (fun j ↦ (A' j : K[X])) ≠ 0 := fun h0 ↦ by
      have hj : ∀ j, (A' j : K[X]) = 0 := congrFun h0
      simp [hj] at hpair
    refine ⟨fun j ↦ (A' j : K[X]), ⟨⟨⟨fun j ↦ mem_degreeLT.mp (A' j).2, fun p hp ↦ ?_⟩,
        fun _ ↦ hAne⟩, hpair⟩, fun B ⟨hB, hBpair⟩ ↦ ?_⟩
    · have hp' : p < ∑ j : Fin r, n j := by omega
      have hne : (⟨p, hp'⟩ : Fin (∑ j : Fin r, n j)) ≠ last := by
        intro h; have := congrArg Fin.val h; simp [last] at this; omega
      have hfp := congrFun hv ⟨p, hp'⟩
      dsimp only [H] at hfp
      rw [vecMul_multiHankelMatrix_eq, Pi.single_eq_of_ne hne] at hfp
      exact hfp
    · let B' : (j : Fin r) → degreeLT K (n j) := fun j ↦ ⟨B j, mem_degreeLT.mpr (hB.1.1 j)⟩
      let w := degreeLTPiEquiv n B'
      have hw : w ᵥ* H = Pi.single last 1 := by
        ext q
        rw [vecMul_multiHankelMatrix_eq, (degreeLTPiEquiv n).symm_apply_apply]
        by_cases hq : q = last
        · subst hq; simpa [last] using hBpair
        · rw [Pi.single_eq_of_ne hq]
          have hqlt : (q : ℕ) + 1 < ∑ j : Fin r, n j := by
            have := q.isLt
            have hval : (q : ℕ) ≠ ∑ j : Fin r, n j - 1 := fun heq ↦
              hq (Fin.ext (by simpa [last] using heq))
            omega
          exact hB.1.2 q hqlt
      have hwv : w = v := Matrix.vecMul_injective_iff_isUnit.mpr hisu (hw.trans hv.symm)
      have hB' : B' = (degreeLTPiEquiv n).symm w :=
        ((degreeLTPiEquiv n).symm_apply_apply B').symm
      have hB'A' : B' = A' := hB'.trans (congrArg (degreeLTPiEquiv n).symm hwv)
      exact _root_.funext fun j ↦ congrArg Subtype.val (congrFun hB'A' j)
  · rintro ⟨A₀, ⟨hA₀, hA₀pair⟩, huniq⟩
    rw [typeI_pairing_ne_zero_iff μ hn0]
    intro A hA hpair
    have hsum : IsTypeI μ n (A₀ + A) ∧
        ∑ j : Fin r, μ j ((A₀ j + A j) * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
      have hmem : A₀ + A ∈ typeISubmodule μ n :=
        (typeISubmodule μ n).add_mem hA₀.1 hA.1
      have hpsum : ∑ j : Fin r, μ j ((A₀ j + A j) * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
        simp_rw [add_mul, map_add, Finset.sum_add_distrib, hA₀pair, hpair, add_zero]
      have hne : A₀ + A ≠ 0 := fun h0 ↦ by
        have hj : ∀ j, A₀ j + A j = 0 := congrFun h0
        simp [hj] at hpsum
      exact ⟨⟨hmem, fun _ ↦ hne⟩, hpsum⟩
    have heq := huniq (A₀ + A) hsum
    have hA0 : A = 0 := by simpa using congrArg (fun x ↦ x - A₀) heq
    exact hA.2 hn0 hA0

/-- Equivalence between normality at `n` and unique existence of the monic Type II multiple
orthogonal polynomial of exact degree `∑ j, n j`. -/
theorem typeII_existsUnique_iff (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} :
    IsNormalIndex μ n ↔ ∃! P : K[X], IsTypeII μ n P ∧ P.Monic ∧ P.natDegree = ∑ j : Fin r, n j := by
  let N := ∑ j : Fin r, n j
  let H := multiHankelMatrix μ n
  constructor
  · intro hnorm
    have hisu : IsUnit H := H.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hnorm)
    let rhs : Fin N → K := fun i ↦
      -(μ ((finSigmaFinEquiv (n := n)).symm i).1
        (X ^ (N + (((finSigmaFinEquiv (n := n)).symm i).2 : ℕ))))
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hisu rhs
    let R := ((degreeLTEquiv K N).symm w : K[X])
    let P := X ^ N + R
    have hRdeg : R.degree < (N : WithBot ℕ) := mem_degreeLT.mp ((degreeLTEquiv K N).symm w).2
    have hPmonic : P.Monic := monic_X_pow_add hRdeg
    have hPnat : P.natDegree = N := by
      rw [natDegree_add_eq_left_of_degree_lt (by simpa using hRdeg), natDegree_X_pow]
    have hPdeg : P.degree ≤ (N : WithBot ℕ) := by rw [degree_eq_natDegree hPmonic.ne_zero, hPnat]
    have hPorth : ∀ j : Fin r, ∀ p : ℕ, p < n j → μ j (P * X ^ p) = 0 := fun j p hp ↦ by
      have hfp := congrFun hw (finSigmaFinEquiv ⟨j, ⟨p, hp⟩⟩)
      dsimp only [H] at hfp
      rw [mulVec_multiHankelMatrix_eq] at hfp
      dsimp only [rhs] at hfp
      rw [(finSigmaFinEquiv (n := n)).symm_apply_apply] at hfp
      dsimp only [P, R] at hfp ⊢
      rw [add_mul, map_add, ← pow_add, hfp, add_neg_cancel]
    refine ⟨P, ⟨⟨⟨hPdeg, hPorth⟩, hPmonic.ne_zero⟩, hPmonic, hPnat⟩, fun Q ⟨hQ, hQmon, hQnat⟩ ↦ ?_⟩
    have hQPdeg : (Q - P).degree < (N : WithBot ℕ) := by
      have hsub := degree_sub_lt_left (p := Q) (q := P)
        (by rw [degree_eq_natDegree hQmon.ne_zero, degree_eq_natDegree hPmonic.ne_zero,
          hQnat, hPnat]) hQmon.ne_zero (by rw [hQmon.leadingCoeff, hPmonic.leadingCoeff])
      rwa [degree_eq_natDegree hQmon.ne_zero, hQnat] at hsub
    have hQPmem : Q - P ∈ typeIISubmodule μ n :=
      (typeIISubmodule μ n).sub_mem hQ.1 ⟨hPdeg, hPorth⟩
    by_contra hne
    have hQPh : IsTypeII μ n (Q - P) := ⟨hQPmem, sub_ne_zero.mpr hne⟩
    have hQPnat := (typeII_natDegree_eq_iff μ).mp hnorm (Q - P) hQPh
    have hQPlt := (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr hQPdeg
    omega
  · rintro ⟨P₀, ⟨hP₀, hP₀mon, hP₀nat⟩, huniq⟩
    rw [typeII_natDegree_eq_iff μ]
    intro P hP
    by_contra hne
    have hlt : P.natDegree < N := lt_of_le_of_ne hP.1.natDegree_le hne
    have hdeg : P.degree < (N : WithBot ℕ) := (natDegree_lt_iff_degree_lt hP.2).mp hlt
    have hP₀deg : P₀.degree = (N : WithBot ℕ) := by
      rw [degree_eq_natDegree hP₀mon.ne_zero, hP₀nat]
    have hsum_mon : (P₀ + P).Monic := hP₀mon.add_of_left (hdeg.trans_eq hP₀deg.symm)
    have hsum_nat : (P₀ + P).natDegree = N := by
      rw [natDegree_add_eq_left_of_degree_lt (hdeg.trans_eq hP₀deg.symm), hP₀nat]
    have hsum_mem : P₀ + P ∈ typeIISubmodule μ n := (typeIISubmodule μ n).add_mem hP₀.1 hP.1
    have heq := huniq (P₀ + P) ⟨⟨hsum_mem, hsum_mon.ne_zero⟩, hsum_mon, hsum_nat⟩
    exact hP.2 (by simpa using congrArg (fun x ↦ x - P₀) heq)

/-- Boundary degree identity at `n = 0` for `(v)`: any Type I vector for `Pi.single j 1` has
exact `j`-th component degree `0`. -/
theorem degree_eq_zero_of_isTypeI_single (μ : Fin r → K[X] →ₗ[K] K) {j : Fin r}
    {A : Fin r → K[X]} (hA : IsTypeI μ (Pi.single j 1) A) : (A j).degree = 0 := by
  have hjne : (Pi.single j (1 : ℕ) : Fin r → ℕ) ≠ 0 := fun h ↦ by
    have := congrFun h j; simp at this
  have hAne := hA.2 hjne
  have hlt : (A j).degree < ((1 : ℕ) : WithBot ℕ) := by
    simpa using hA.1.1 j
  have hAjne : A j ≠ 0 := fun h0 ↦ hAne <| _root_.funext fun i ↦ by
    by_cases hij : i = j
    · subst hij; exact h0
    · exact hA.1.zero_of_coord_eq_zero (Pi.single_eq_of_ne hij 1)
  have hnat0 : (A j).natDegree = 0 := by
    have := (natDegree_lt_iff_degree_lt hAjne).mpr hlt; omega
  rw [degree_eq_natDegree hAjne, hnat0, Nat.cast_zero]

private lemma typeI_pairing_ne_zero_iff_step (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ}
    (hn0 : n ≠ 0) :
    (∀ A : Fin r → K[X], IsTypeI μ n A →
        ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) ≠ 0) ↔
      ∀ j : Fin r, ∀ A : Fin r → K[X], IsTypeI μ (n + Pi.single j 1) A →
        (A j).degree = (n j : WithBot ℕ) := by
  have hN : 0 < ∑ j : Fin r, n j := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn0
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  constructor
  · intro hall j A hA
    have hjne : n + (Pi.single j (1 : ℕ) : Fin r → ℕ) ≠ 0 := fun h ↦ by
      have := congrFun h j; simp at this
    have hlt : (A j).degree < ((n j + 1 : ℕ) : WithBot ℕ) := by
      simpa using hA.1.1 j
    by_contra hne
    have hlt_j : (A j).degree < (n j : WithBot ℕ) := by
      rcases eq_or_ne (A j) 0 with h0 | hAjne
      · simp [h0]
      · rw [degree_eq_natDegree hAjne] at hlt ⊢
        have h1 : (A j).natDegree < n j + 1 := WithBot.coe_lt_coe.mp hlt
        have h2 : (A j).natDegree ≠ n j := fun h ↦ hne (by rw [degree_eq_natDegree hAjne, h])
        exact WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) h2)
    have hdeg_all : ∀ i : Fin r, (A i).degree < (n i : WithBot ℕ) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; exact hlt_j
      · have h0 := hA.1.1 i
        rw [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero] at h0
        exact h0
    have horth : ∀ p : ℕ, p + 1 < ∑ i : Fin r, n i → ∑ i : Fin r, μ i (A i * X ^ p) = 0 :=
      fun p hp ↦ hA.1.2 p (by simp [Finset.sum_add_distrib]; omega)
    have hAn : IsTypeI μ n A := ⟨⟨hdeg_all, horth⟩, fun _ ↦ hA.2 hjne⟩
    have hpair0 : ∑ i : Fin r, μ i (A i * X ^ (∑ k : Fin r, n k - 1)) = 0 :=
      hA.1.2 (∑ k : Fin r, n k - 1) (by simp [Finset.sum_add_distrib]; omega)
    exact hall A hAn hpair0
  · intro hstep A hA hpair0
    obtain ⟨j, _⟩ := Function.ne_iff.mp hn0
    have hdeg_step :
        ∀ i : Fin r, (A i).degree < ((n + (Pi.single j (1 : ℕ) : Fin r → ℕ)) i : WithBot ℕ) :=
      fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp only [Pi.add_apply, Pi.single_eq_same]
          exact (hA.1.1 i).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
        · rw [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
          exact hA.1.1 i
    have horth_step :
        ∀ p : ℕ, p + 1 < ∑ i : Fin r, (n + (Pi.single j (1 : ℕ) : Fin r → ℕ)) i →
          ∑ i : Fin r, μ i (A i * X ^ p) = 0 := fun p hp ↦ by
      rw [Pi.add_def, Finset.sum_add_distrib, Finset.sum_pi_single'] at hp
      simp only [Finset.mem_univ, ↓reduceIte] at hp
      have hp' : p + 1 < ∑ i : Fin r, n i ∨ p = ∑ i : Fin r, n i - 1 := by omega
      rcases hp' with hlt | rfl
      · exact hA.1.2 p hlt
      · exact hpair0
    have hAstep : IsTypeI μ (n + Pi.single j 1) A :=
      ⟨⟨hdeg_step, horth_step⟩, fun _ ↦ hA.2 hn0⟩
    have heq := hstep j A hAstep
    have hlt := hA.1.1 j
    rw [heq] at hlt
    exact lt_irrefl _ hlt

private lemma typeII_natDegree_eq_iff_step (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ}
    (hn0 : n ≠ 0) :
    (∀ P : K[X], IsTypeII μ n P → P.natDegree = ∑ j : Fin r, n j) ↔
      ∀ j : Fin r, 0 < n j → ∀ P : K[X], IsTypeII μ (n - Pi.single j 1) P →
        μ j (P * X ^ (n j - 1)) ≠ 0 := by
  let N := ∑ j : Fin r, n j
  have hN : 0 < N := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn0
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨j, Finset.mem_univ j, Nat.pos_of_ne_zero hj⟩
  have hsum_sub (j : Fin r) (hj : 0 < n j) :
      ∑ i : Fin r, (n - (Pi.single j (1 : ℕ) : Fin r → ℕ)) i = N - 1 := by
    have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
    dsimp only [N]
    rw [← Finset.add_sum_erase Finset.univ (n - (Pi.single j (1 : ℕ) : Fin r → ℕ)) hj_mem,
      ← Finset.add_sum_erase Finset.univ n hj_mem]
    have hrest :
        ∑ i ∈ Finset.univ.erase j, (n - (Pi.single j (1 : ℕ) : Fin r → ℕ)) i =
          ∑ i ∈ Finset.univ.erase j, n i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [(Finset.mem_erase.mp hi).1]
    rw [hrest, Pi.sub_apply, Pi.single_eq_same]
    have hle : n j ≤ ∑ i ∈ Finset.univ, n i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj_mem
    rw [← Finset.add_sum_erase Finset.univ n hj_mem] at hle
    omega
  constructor
  · intro hall j hj P hP hzero
    have hdeg_le : P.degree ≤ (N : WithBot ℕ) := by
      have h1 := hP.1.1
      rw [hsum_sub j hj] at h1
      exact h1.trans (WithBot.coe_le_coe.mpr (Nat.sub_le N 1))
    have horth : ∀ i : Fin r, ∀ p : ℕ, p < n i → μ i (P * X ^ p) = 0 := fun i p hp ↦ by
      by_cases hij : i = j
      · subst hij
        have hp' : p < n i - 1 ∨ p = n i - 1 := by omega
        rcases hp' with hlt | rfl
        · exact hP.1.2 i p (by simpa using hlt)
        · exact hzero
      · exact hP.1.2 i p (by simpa [Pi.single_eq_of_ne hij] using hp)
    have hPn : IsTypeII μ n P := ⟨⟨hdeg_le, horth⟩, hP.2⟩
    have hnat := hall P hPn
    have hnat_sub : P.natDegree ≤ N - 1 := by
      have h1 := hP.1.natDegree_le
      rwa [hsum_sub j hj] at h1
    omega
  · intro hstep P hP
    by_contra hne
    have hlt : P.natDegree < N := lt_of_le_of_ne hP.1.natDegree_le hne
    obtain ⟨j, hjne⟩ := Function.ne_iff.mp hn0
    have hj : 0 < n j := Nat.pos_of_ne_zero hjne
    have hdeg_sub :
        P.degree ≤ ((∑ i : Fin r, (n - (Pi.single j (1 : ℕ) : Fin r → ℕ)) i : ℕ) : WithBot ℕ) := by
      rw [hsum_sub j hj, degree_eq_natDegree hP.2]
      exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt hlt)
    have horth_sub :
        ∀ i : Fin r, ∀ p : ℕ, p < (n - (Pi.single j (1 : ℕ) : Fin r → ℕ)) i → μ i (P * X ^ p) = 0 :=
      fun i p hp ↦ hP.1.2 i p (hp.trans_le (Nat.sub_le _ _))
    have hPsub : IsTypeII μ (n - Pi.single j 1) P := ⟨⟨hdeg_sub, horth_sub⟩, hP.2⟩
    exact hstep j hj P hPsub (hP.1.2 j (n j - 1) (Nat.sub_lt hj Nat.one_pos))

/-- **Normality Equivalence (`List.TFAE`)**: for any nonzero multi-index `n` over a field `K`,
all seven classical Type I, Type II, step-degree, and block-Hankel conditions are equivalent. -/
theorem isNormalIndex_tfae (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} (hn0 : n ≠ 0) :
    List.TFAE [
      (∃! A : Fin r → K[X], IsTypeI μ n A ∧
        ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) = 1),
      (∃! P : K[X], IsTypeII μ n P ∧ P.Monic ∧ P.natDegree = ∑ j : Fin r, n j),
      (∀ A : Fin r → K[X], IsTypeI μ n A →
        ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) ≠ 0),
      (∀ P : K[X], IsTypeII μ n P → P.natDegree = ∑ j : Fin r, n j),
      (∀ j : Fin r, ∀ A : Fin r → K[X], IsTypeI μ (n + Pi.single j 1) A →
        (A j).degree = (n j : WithBot ℕ)),
      (∀ j : Fin r, 0 < n j → ∀ P : K[X], IsTypeII μ (n - Pi.single j 1) P →
        μ j (P * X ^ (n j - 1)) ≠ 0),
      IsNormalIndex μ n
    ] := by
  have h17 := (typeI_existsUnique_iff μ hn0).symm
  have h27 := (typeII_existsUnique_iff μ (n := n)).symm
  have h37 := (typeI_pairing_ne_zero_iff μ hn0).symm
  have h47 := (typeII_natDegree_eq_iff μ (n := n)).symm
  have h53 := (typeI_pairing_ne_zero_iff_step μ hn0).symm
  have h64 := (typeII_natDegree_eq_iff_step μ hn0).symm
  tfae_have 1 ↔ 7 := h17
  tfae_have 2 ↔ 7 := h27
  tfae_have 3 ↔ 7 := h37
  tfae_have 4 ↔ 7 := h47
  tfae_have 5 ↔ 3 := h53
  tfae_have 6 ↔ 4 := h64
  tfae_finish

section NormSystem

/-- Canonical normalized Type I multiple orthogonal polynomial vector at `n`,
aliasing `Polynomial.moprlTypeI` (`0` when `n = 0` or `¬ IsNormalIndex μ n`). -/
abbrev normTypeI (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) : Fin r → K[X] :=
  moprlTypeI μ n

theorem normTypeI_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    normTypeI μ n = moprlTypeI μ n := rfl

theorem normTypeI_zero (μ : Fin r → K[X] →ₗ[K] K) : normTypeI μ 0 = 0 :=
  moprlTypeI_zero μ

theorem normTypeI_of_not_isNormalIndex {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : ¬ IsNormalIndex μ n) : normTypeI μ n = 0 := by
  have hnot : ¬ IsUnit (moprlMomentMatrix μ n)ᵀ.det := by
    rw [Matrix.det_transpose, isUnit_iff_ne_zero]; exact hn
  ext j
  simp [moprlTypeI_def, Matrix.nonsing_inv_apply_not_isUnit _ hnot]

theorem isTypeI_normTypeI {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} (hn : IsNormalIndex μ n) :
    IsTypeI μ n (normTypeI μ n) := by
  refine ⟨isMoprlTypeI_moprlTypeI hn, fun hn0 h0 ↦ ?_⟩
  have hN : 1 ≤ ∑ i : Fin r, n i := by
    by_contra hlt
    have hsum0 : ∑ i : Fin r, n i = 0 := by omega
    exact hn0 (_root_.funext fun j ↦ (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j))
  have h1 := moprlTypeI_norm hn hN
  change moprlTypeI μ n = 0 at h0
  rw [h0] at h1
  simp at h1

theorem normTypeI_mem_typeISubmodule (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    normTypeI μ n ∈ typeISubmodule μ n := by
  by_cases hn : IsNormalIndex μ n
  · exact (isTypeI_normTypeI hn).1
  · rw [normTypeI_of_not_isNormalIndex hn]; exact (typeISubmodule μ n).zero_mem

theorem normTypeI_pair_eq_one {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} (hn0 : n ≠ 0)
    (hn : IsNormalIndex μ n) :
    ∑ j : Fin r, μ j (normTypeI μ n j * X ^ (∑ i : Fin r, n i - 1)) = 1 := by
  have hN : 1 ≤ ∑ i : Fin r, n i := by
    by_contra hlt
    have hsum0 : ∑ i : Fin r, n i = 0 := by omega
    exact hn0 (_root_.funext fun j ↦ (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j))
  exact moprlTypeI_norm hn hN

theorem normTypeI_eq_of_isTypeI {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} (hn0 : n ≠ 0)
    (hn : IsNormalIndex μ n) {A : Fin r → K[X]} (hA : IsTypeI μ n A)
    (hpair : ∑ j : Fin r, μ j (A j * X ^ (∑ i : Fin r, n i - 1)) = 1) :
    normTypeI μ n = A := by
  have hN : 1 ≤ ∑ i : Fin r, n i := by
    by_contra hlt
    have hsum0 : ∑ i : Fin r, n i = 0 := by omega
    exact hn0 (_root_.funext fun j ↦ (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_univ j))
  exact (moprlTypeI_unique hn hN hA.1 hpair).symm

theorem normTypeI_ne_zero {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} (hn0 : n ≠ 0)
    (hn : IsNormalIndex μ n) : normTypeI μ n ≠ 0 := (isTypeI_normTypeI hn).2 hn0

theorem degree_normTypeI_lt (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) (j : Fin r) :
    (normTypeI μ n j).degree < (n j : WithBot ℕ) :=
  (normTypeI_mem_typeISubmodule μ n).1 j

theorem normTypeI_apply_eq_zero_of_zero (μ : Fin r → K[X] →ₗ[K] K) {n : Fin r → ℕ} {j : Fin r}
    (hj : n j = 0) : normTypeI μ n j = 0 :=
  (normTypeI_mem_typeISubmodule μ n).zero_of_coord_eq_zero hj

theorem degree_normTypeI_single_eq {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : IsNormalIndex μ n) (j : Fin r) (hstep : IsNormalIndex μ (n + Pi.single j 1)) :
    (normTypeI μ (n + Pi.single j 1) j).degree = (n j : WithBot ℕ) := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [zero_add] at hstep ⊢
    simpa using degree_eq_zero_of_isTypeI_single μ (isTypeI_normTypeI hstep)
  · have h5 : ∀ k : Fin r, ∀ A : Fin r → K[X],
        IsTypeI μ (n + Pi.single k 1) A → (A k).degree = (n k : WithBot ℕ) :=
      ((isNormalIndex_tfae μ hn0).out 7 5).mp hn
    exact h5 j _ (isTypeI_normTypeI hstep)

/-- Canonical monic normalized Type II multiple orthogonal polynomial at `n`,
aliasing `Polynomial.moprlPoly` (`X ^ (∑ j, n j)` when `¬ IsNormalIndex μ n`). -/
abbrev normTypeII (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) : K[X] :=
  moprlPoly μ n

theorem normTypeII_def (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    normTypeII μ n = moprlPoly μ n := rfl

theorem normTypeII_zero (μ : Fin r → K[X] →ₗ[K] K) : normTypeII μ 0 = 1 :=
  moprlPoly_zero μ

theorem normTypeII_of_not_isNormalIndex {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : ¬ IsNormalIndex μ n) : normTypeII μ n = X ^ (∑ j : Fin r, n j) := by
  have hnot : ¬ IsUnit (moprlMomentMatrix μ n).det := by
    rw [isUnit_iff_ne_zero]; exact hn
  simp [moprlPoly_def, Matrix.nonsing_inv_apply_not_isUnit _ hnot]

theorem isTypeII_normTypeII {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ} (hn : IsNormalIndex μ n) :
    IsTypeII μ n (normTypeII μ n) :=
  ⟨isMoprlTypeII_moprlPoly hn, (moprlPoly_monic μ n).ne_zero⟩

theorem normTypeII_mem_typeIISubmodule {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : IsNormalIndex μ n) : normTypeII μ n ∈ typeIISubmodule μ n :=
  (isTypeII_normTypeII hn).1

theorem normTypeII_monic (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    (normTypeII μ n).Monic :=
  moprlPoly_monic μ n

theorem normTypeII_ne_zero (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) : normTypeII μ n ≠ 0 :=
  (normTypeII_monic μ n).ne_zero

theorem natDegree_normTypeII (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    (normTypeII μ n).natDegree = ∑ j : Fin r, n j :=
  moprlPoly_natDegree μ n

theorem degree_normTypeII (μ : Fin r → K[X] →ₗ[K] K) (n : Fin r → ℕ) :
    (normTypeII μ n).degree = ((∑ j : Fin r, n j : ℕ) : WithBot ℕ) :=
  moprlPoly_degree μ n

theorem normTypeII_eq_of_isTypeII {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : IsNormalIndex μ n) {P : K[X]} (hP : IsTypeII μ n P) (hmon : P.Monic)
    (_hnat : P.natDegree = ∑ j : Fin r, n j) : normTypeII μ n = P :=
  (moprlPoly_unique hn hmon hP.1).symm

theorem apply_normTypeII_mul_X_pow_eq_zero {μ : Fin r → K[X] →ₗ[K] K} {n : Fin r → ℕ}
    (hn : IsNormalIndex μ n) (j : Fin r) {p : ℕ} (hp : p < n j) :
    μ j (normTypeII μ n * X ^ p) = 0 :=
  moprlPoly_orthog hn j hp

theorem apply_normTypeII_sub_single_mul_X_pow_ne_zero {μ : Fin r → K[X] →ₗ[K] K}
    {n : Fin r → ℕ} (hn : IsNormalIndex μ n) {j : Fin r} (hj : 0 < n j)
    (hsub : IsNormalIndex μ (n - Pi.single j 1)) :
    μ j (normTypeII μ (n - Pi.single j 1) * X ^ (n j - 1)) ≠ 0 := by
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hj
  have h6 : ∀ k : Fin r, 0 < n k → ∀ P : K[X],
      IsTypeII μ (n - Pi.single k 1) P → μ k (P * X ^ (n k - 1)) ≠ 0 :=
    ((isNormalIndex_tfae μ hn0).out 7 6).mp hn
  exact h6 j hj _ (isTypeII_normTypeII hsub)

end NormSystem

/-- Dimension of the truncated Type I moment kernel `typeIKernel μ m u` whenever `m ≤ u` and `m`
is normal. -/
theorem finrank_typeIKernel (μ : Fin r → K[X] →ₗ[K] K) {m u : Fin r → ℕ}
    (hm : IsNormalIndex μ m) (hmu : m ≤ u) :
    Module.finrank K (typeIKernel μ m u) = (∑ j : Fin r, u j) - ∑ j : Fin r, m j := by
  let L : ((j : Fin r) → degreeLT K (u j)) →ₗ[K] (Fin (∑ j : Fin r, m j) → K) :=
    { toFun := fun A p ↦ ∑ j : Fin r, μ j ((A j : K[X]) * X ^ (p : ℕ))
      map_add' := fun A B ↦ by ext p; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by ext p; simp [Algebra.smul_mul_assoc, Finset.mul_sum] }
  have heq : Module.finrank K (typeIKernel μ m u) = Module.finrank K (LinearMap.ker L) := by
    let e : typeIKernel μ m u ≃ₗ[K] LinearMap.ker L :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨fun j ↦ ⟨A j, mem_degreeLT.mpr (hA.1 j)⟩,
            LinearMap.mem_ker.mpr (by ext p; exact hA.2 p p.isLt)⟩
        invFun := fun ⟨A, hA⟩ ↦
          ⟨fun j ↦ (A j : K[X]), ⟨fun j ↦ mem_degreeLT.mp (A j).2,
            fun p hp ↦ congrFun (LinearMap.mem_ker.mp hA) ⟨p, hp⟩⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact e.finrank_eq
  have hsurj : Function.Surjective L := fun b ↦ by
    have hisu : IsUnit (multiHankelMatrix μ m) :=
      (multiHankelMatrix μ m).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hm)
    obtain ⟨v, hv⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hisu b
    let A0 := (degreeLTPiEquiv m).symm v
    refine ⟨fun j ↦ ⟨(A0 j : K[X]), degreeLT_mono (hmu j) (A0 j).2⟩, ?_⟩
    ext p
    have hfp := congrFun hv p
    dsimp only at hfp
    rw [vecMul_multiHankelMatrix_eq] at hfp
    exact hfp
  have hfin : Module.Finite K ((j : Fin r) → degreeLT K (u j)) :=
    (degreeLTPiEquiv (K := K) u).symm.finiteDimensional
  have htot := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    finrank_pi_degreeLT] at htot
  rw [heq]; omega

/-- Dimension of the truncated Type II moment kernel `typeIIKernel μ u m` whenever `u ≤ m` and
`m` is normal. -/
theorem finrank_typeIIKernel (μ : Fin r → K[X] →ₗ[K] K) {u m : Fin r → ℕ}
    (hm : IsNormalIndex μ m) (hum : u ≤ m) :
    Module.finrank K (typeIIKernel μ u m) = (∑ j : Fin r, m j) - ∑ j : Fin r, u j := by
  let L : degreeLT K (∑ j : Fin r, m j) →ₗ[K] (Fin (∑ j : Fin r, u j) → K) :=
    { toFun := fun P i ↦
        let jp := (finSigmaFinEquiv (n := u)).symm i
        μ jp.1 ((P : K[X]) * X ^ (jp.2 : ℕ))
      map_add' := fun P Q ↦ by ext i; simp [add_mul]
      map_smul' := fun c P ↦ by ext i; simp [Algebra.smul_mul_assoc] }
  have heq : Module.finrank K (typeIIKernel μ u m) = Module.finrank K (LinearMap.ker L) := by
    let e : typeIIKernel μ u m ≃ₗ[K] LinearMap.ker L :=
      { toFun := fun ⟨P, hP⟩ ↦ ⟨⟨P, mem_degreeLT.mpr hP.1⟩, LinearMap.mem_ker.mpr (by
          ext i; exact hP.2 _ _ ((finSigmaFinEquiv (n := u)).symm i).2.isLt)⟩
        invFun := fun ⟨P, hP⟩ ↦ ⟨(P : K[X]), ⟨mem_degreeLT.mp P.2, fun j p hp ↦ by
          have hker : (let jp :=
              (finSigmaFinEquiv (n := u)).symm (finSigmaFinEquiv (n := u) ⟨j, ⟨p, hp⟩⟩)
              μ jp.1 ((P : K[X]) * X ^ (jp.2 : ℕ))) = 0 :=
            congrFun (LinearMap.mem_ker.mp hP) (finSigmaFinEquiv (n := u) ⟨j, ⟨p, hp⟩⟩)
          exact (congrArg
            (fun x : (i : Fin r) × Fin (u i) ↦ μ x.1 ((P : K[X]) * X ^ (x.2 : ℕ)))
            ((finSigmaFinEquiv (n := u)).symm_apply_apply ⟨j, ⟨p, hp⟩⟩)).symm.trans hker⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    exact e.finrank_eq
  have hsurj : Function.Surjective L := fun b ↦ by
    let b' : Fin (∑ j : Fin r, m j) → K := fun i ↦
      let jp := (finSigmaFinEquiv (n := m)).symm i
      if hp : (jp.2 : ℕ) < u jp.1 then b (finSigmaFinEquiv (n := u) ⟨jp.1, ⟨jp.2, hp⟩⟩) else 0
    have hisu : IsUnit (multiHankelMatrix μ m) :=
      (multiHankelMatrix μ m).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hm)
    obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hisu b'
    refine ⟨(degreeLTEquiv K (∑ j : Fin r, m j)).symm w, ?_⟩
    ext i
    obtain ⟨⟨j, p⟩, rfl⟩ := (finSigmaFinEquiv (n := u)).surjective i
    have hp : (p : ℕ) < m j := p.isLt.trans_le (hum j)
    have hfp := congrFun hw (finSigmaFinEquiv (n := m) ⟨j, ⟨p, hp⟩⟩)
    rw [mulVec_multiHankelMatrix_eq] at hfp
    change (let jp := (finSigmaFinEquiv (n := u)).symm (finSigmaFinEquiv ⟨j, p⟩)
      μ jp.1 (((degreeLTEquiv K (∑ i, m i)).symm w : K[X]) * X ^ (jp.2 : ℕ))) =
      b (finSigmaFinEquiv ⟨j, p⟩)
    have hlhs : (let jp := (finSigmaFinEquiv (n := u)).symm (finSigmaFinEquiv ⟨j, p⟩)
        μ jp.1 (((degreeLTEquiv K (∑ i, m i)).symm w : K[X]) * X ^ (jp.2 : ℕ))) =
        μ j (((degreeLTEquiv K (∑ i, m i)).symm w : K[X]) * X ^ (p : ℕ)) :=
      congrArg (fun x : (i : Fin r) × Fin (u i) ↦
          μ x.1 (((degreeLTEquiv K (∑ i, m i)).symm w : K[X]) * X ^ (x.2 : ℕ)))
        ((finSigmaFinEquiv (n := u)).symm_apply_apply ⟨j, p⟩)
    have hrhs : b' (finSigmaFinEquiv (n := m) ⟨j, ⟨p, hp⟩⟩) = b (finSigmaFinEquiv ⟨j, p⟩) := by
      have h1 : b' (finSigmaFinEquiv (n := m) ⟨j, ⟨p, hp⟩⟩) =
          (if h : (p : ℕ) < u j then b (finSigmaFinEquiv (n := u) ⟨j, ⟨p, h⟩⟩) else 0) :=
        congrArg (fun y : (i : Fin r) × Fin (m i) ↦
            if h : (y.2 : ℕ) < u y.1 then
              b (finSigmaFinEquiv (n := u) ⟨y.1, ⟨y.2, h⟩⟩)
            else 0)
          ((finSigmaFinEquiv (n := m)).symm_apply_apply ⟨j, ⟨p, hp⟩⟩)
      exact h1.trans (dite_eq_left p.isLt)
    exact hlhs.trans (hfp.trans hrhs)
  have hfin : Module.Finite K (degreeLT K (∑ j : Fin r, m j)) :=
    (degreeLTEquiv K (∑ j : Fin r, m j)).symm.finiteDimensional
  have htot := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    finrank_degreeLT] at htot
  rw [heq]; omega

end FieldTheory

/-! ### 3. Benchmark Witnesses: Jacobi–Piñeiro Perfection vs. Duplicate Chebyshev U -/

section Witnesses

/-- The Jacobi--Piñeiro moment functional system on `K[X]`, sending `X ^ k` to
`(k + (j + 1) / (r + 1))⁻¹` for `j : Fin r`. -/
@[expose] def jacobiPineiroFunctional (K : Type*) [Field K] (r : ℕ) (j : Fin r) :
    K[X] →ₗ[K] K :=
  momentFunctional fun k ↦ ((k : K) + ((j : K) + 1) / ((r : K) + 1))⁻¹

theorem jacobiPineiroFunctional_def (K : Type*) [Field K] (r : ℕ) (j : Fin r) :
    jacobiPineiroFunctional K r j =
      momentFunctional fun k ↦ ((k : K) + ((j : K) + 1) / ((r : K) + 1))⁻¹ := rfl

@[simp, grind =] theorem jacobiPineiroFunctional_X_pow (K : Type*) [Field K]
    (r : ℕ) (j : Fin r) (k : ℕ) :
    jacobiPineiroFunctional K r j (X ^ k) = ((k : K) + ((j : K) + 1) / ((r : K) + 1))⁻¹ :=
  momentFunctional_X_pow _ k

/-- Positive witness: over any field of characteristic zero, the Jacobi--Piñeiro system is
perfect (via Cauchy's determinant formula). -/
theorem isPerfect_jacobiPineiro (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    IsPerfect (jacobiPineiroFunctional K r) := by
  intro n
  rw [isMoprlNormal_iff]
  let N := ∑ j : Fin r, n j
  let x : Fin N → K := fun i ↦
    let jp := (finSigmaFinEquiv (n := n)).symm i
    (jp.2 : K) + ((jp.1 : K) + 1) / ((r : K) + 1)
  let y : Fin N → K := fun q ↦ (q : K)
  have hmat : moprlMomentMatrix (jacobiPineiroFunctional K r) n = Matrix.cauchyMatrix x y := by
    ext i q
    change multiHankelMatrix (jacobiPineiroFunctional K r) n i q = Matrix.cauchyMatrix x y i q
    rw [multiHankelMatrix_apply, jacobiPineiroFunctional_X_pow, Matrix.cauchyMatrix_apply]
    dsimp [x, y]
    push_cast
    congr 1; ring
  have hr1 : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have hne : ∀ i q, x i + y q ≠ 0 := fun i q ↦ by
    intro h0
    have hmul : ((r : K) + 1) * (x i + y q) = 0 := by rw [h0, mul_zero]
    let jp := (finSigmaFinEquiv (n := n)).symm i
    have hid : ((r : K) + 1) * (x i + y q) =
        ((((jp.2 : ℕ) + (q : ℕ)) * (r + 1) + (jp.1 : ℕ) + 1 : ℕ) : K) := by
      dsimp [x, y]
      rw [show ((jp.2 : K) + ((jp.1 : K) + 1) / ((r : K) + 1) + (q : K)) =
          ((jp.2 : K) + (q : K)) + ((jp.1 : K) + 1) / ((r : K) + 1) by ring,
        mul_add, mul_div_cancel₀ _ hr1]
      push_cast; ring
    rw [hid, Nat.cast_eq_zero] at hmul
    omega
  have hxin : Function.Injective x := fun i₁ i₂ heq ↦ by
    let jp₁ := (finSigmaFinEquiv (n := n)).symm i₁
    let jp₂ := (finSigmaFinEquiv (n := n)).symm i₂
    have hmul : ((r : K) + 1) * x i₁ = ((r : K) + 1) * x i₂ := congrArg (((r : K) + 1) * ·) heq
    have hcast : (((jp₁.2 : ℕ) * (r + 1) + (jp₁.1 : ℕ) + 1 : ℕ) : K) =
        (((jp₂.2 : ℕ) * (r + 1) + (jp₂.1 : ℕ) + 1 : ℕ) : K) := by
      have hid (jp : (j : Fin r) × Fin (n j)) :
          ((r : K) + 1) * ((jp.2 : K) + ((jp.1 : K) + 1) / ((r : K) + 1)) =
            (((jp.2 : ℕ) * (r + 1) + (jp.1 : ℕ) + 1 : ℕ) : K) := by
        rw [mul_add, mul_div_cancel₀ _ hr1]; push_cast; ring
      simpa only [x, jp₁, jp₂, hid] using hmul
    have hnat := Nat.cast_injective hcast
    have hj1 := jp₁.1.isLt
    have hj2 := jp₂.1.isLt
    have hp2 : (jp₁.2 : ℕ) = (jp₂.2 : ℕ) := by
      rcases lt_trichotomy (jp₁.2 : ℕ) (jp₂.2 : ℕ) with h | h | h
      · have : (jp₁.2 : ℕ) + 1 ≤ jp₂.2 := h
        nlinarith
      · exact h
      · have : (jp₂.2 : ℕ) + 1 ≤ jp₁.2 := h
        nlinarith
    have hp1 : (jp₁.1 : ℕ) = (jp₂.1 : ℕ) := by rw [hp2] at hnat; omega
    have h1 : jp₁.1 = jp₂.1 := Fin.ext hp1
    have h2 : jp₁.2 ≍ jp₂.2 := (Fin.heq_ext_iff (congrArg n h1)).mpr hp2
    exact (finSigmaFinEquiv (n := n)).symm.injective (Sigma.ext h1 h2)
  have hyin : Function.Injective y := fun q₁ q₂ hq ↦ Fin.ext (Nat.cast_injective hq)
  rw [hmat]
  exact Matrix.det_cauchyMatrix_ne_zero hne hxin hyin

/-- Negative witness over `ℚ`: although both coordinates of `(chebyshevUFunctional,
chebyshevUFunctional)` are quasi-definite (`isQuasiDefinite_chebyshevUFunctional`), the paired
system is not perfect since `det H_{(1, 1)} = 0`. -/
theorem not_isPerfect_chebyshevU_pair :
    ¬ IsPerfect (fun _ : Fin 2 ↦ chebyshevUFunctional) :=
  not_isMoprlPerfect_const_pair chebyshevUFunctional

end Witnesses

end PaperLib.Polynomial

end
