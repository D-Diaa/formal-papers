module

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Eigenpairs, Eigenvalue Multiplicities, and Matrix Spectral Radius

Matrix-level eigenpair and eigenvalue predicates, eigenspectrum, spectral radius, algebraic and
geometric multiplicities, non-defective ("simple") matrices, similarity invariance, the
inequality `geomMultiplicity A μ ≤ algMultiplicity A μ`, and the multiplicity-splitting
characterization of diagonalizability over arbitrary fields.

## Main declarations

* **Eigenpairs, eigenvalues, and eigenvectors (`Matrix`)**:
  `IsEigenpair`, `isEigenpair_def`, `isEigenpair_iff`, `IsEigenpair.ne_zero`,
  `IsEigenpair.mulVec`, `IsEigenpair.smul`, `IsEigenpair.neg`,
  `IsEigenvalue`, `isEigenvalue_def`, `isEigenvalue_iff`,
  `IsEigenvector`, `isEigenvector_def`, `isEigenvector_iff`,
  `isEigenpair_iff_hasEigenvector`, `isEigenvalue_iff_hasEigenvalue`,
  `isEigenvalue_iff_isRoot_charpoly`, `isEigenvalue_iff_det_sub_eq_zero`,
  `isUnit_iff_forall_isEigenvalue_ne_zero`, `exists_unit_eigenvector_of_isEigenvalue`.
* **Eigenspectrum and spectral radius (`Matrix`)**:
  `eigenSpectrum`, `eigenSpectrum_def`, `mem_eigenSpectrum_iff`, `finite_eigenSpectrum`,
  `spectralRadius`, `spectralRadius_def`, `spectralRadius_nonneg`, `norm_le_spectralRadius`,
  `exists_isEigenvalue_norm_eq_spectralRadius`.
* **Algebraic and geometric multiplicities and similarity invariance (`Matrix`)**:
  `algMultiplicity`, `algMultiplicity_def`, `geomMultiplicity`, `geomMultiplicity_def`,
  `IsSimpleMatrix`, `isSimpleMatrix_def`, `isSimpleMatrix_iff`, `IsSimilar.isEigenvalue_iff`,
  `IsSimilar.eigenSpectrum_eq`, `IsSimilar.spectralRadius_eq`,
  `IsSimilar.algMultiplicity_eq`, `IsSimilar.geomMultiplicity_eq`,
  `IsSimilar.isSimpleMatrix_iff`, `geomMultiplicity_pos_iff_isEigenvalue`,
  `geomMultiplicity_le_algMultiplicity`, `isDiagonalizable_iff_isSimpleMatrix_and_splits`.
* **Concrete witnesses (`Matrix`)**:
  `diag_one_two_eigenSpectrum`, `diag_one_two_isSimpleMatrix`,
  `upperJordanBlock_two_one_algMultiplicity`, `upperJordanBlock_two_one_geomMultiplicity`,
  `upperJordanBlock_two_one_not_isSimpleMatrix`, `upperJordanBlock_two_one_not_isDiagonalizable`.
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Eigenpairs, eigenvalues, eigenvectors, and spectral radius -/

section EigenDefs

variable {n K : Type*} [Fintype n] [Semiring K]

/-- A scalar-vector pair `(μ, u)` is an **eigenpair** of `A : Matrix n n K` if `u ≠ 0` and
`A *ᵥ u = μ • u`. -/
def IsEigenpair (A : Matrix n n K) (μ : K) (u : n → K) : Prop :=
  u ≠ 0 ∧ A *ᵥ u = μ • u

/-- Definitional equality for `Matrix.IsEigenpair`. -/
theorem isEigenpair_def (A : Matrix n n K) (μ : K) (u : n → K) :
    IsEigenpair A μ u = (u ≠ 0 ∧ A *ᵥ u = μ • u) := by
  rfl

/-- Characterization of `Matrix.IsEigenpair`. -/
@[simp] theorem isEigenpair_iff {A : Matrix n n K} {μ : K} {u : n → K} :
    IsEigenpair A μ u ↔ u ≠ 0 ∧ A *ᵥ u = μ • u :=
  Iff.rfl

/-- An eigenvector in an eigenpair is nonzero. -/
theorem IsEigenpair.ne_zero {A : Matrix n n K} {μ : K} {u : n → K}
    (h : IsEigenpair A μ u) : u ≠ 0 :=
  h.1

/-- The eigenpair equation `A *ᵥ u = μ • u`. -/
theorem IsEigenpair.mulVec {A : Matrix n n K} {μ : K} {u : n → K}
    (h : IsEigenpair A μ u) : A *ᵥ u = μ • u :=
  h.2

/-- A scalar `μ : K` is an **eigenvalue** of `A : Matrix n n K` if there exists `u` such that
`IsEigenpair A μ u`. -/
def IsEigenvalue (A : Matrix n n K) (μ : K) : Prop :=
  ∃ u : n → K, IsEigenpair A μ u

/-- Definitional equivalence for `Matrix.IsEigenvalue`. -/
theorem isEigenvalue_def (A : Matrix n n K) (μ : K) :
    IsEigenvalue A μ ↔ ∃ u : n → K, IsEigenpair A μ u :=
  Iff.rfl

/-- Characterization of `Matrix.IsEigenvalue`. -/
theorem isEigenvalue_iff {A : Matrix n n K} {μ : K} :
    IsEigenvalue A μ ↔ ∃ u : n → K, IsEigenpair A μ u :=
  Iff.rfl

/-- A vector `u : n → K` is an **eigenvector** of `A : Matrix n n K` if `u ≠ 0` and `A *ᵥ u = μ • u`
for some scalar `μ : K`. -/
def IsEigenvector (A : Matrix n n K) (u : n → K) : Prop :=
  u ≠ 0 ∧ ∃ μ : K, A *ᵥ u = μ • u

/-- Definitional equivalence for `Matrix.IsEigenvector`. -/
theorem isEigenvector_def (A : Matrix n n K) (u : n → K) :
    IsEigenvector A u ↔ u ≠ 0 ∧ ∃ μ : K, A *ᵥ u = μ • u :=
  Iff.rfl

/-- Characterization of `Matrix.IsEigenvector`. -/
@[simp] theorem isEigenvector_iff {A : Matrix n n K} {u : n → K} :
    IsEigenvector A u ↔ u ≠ 0 ∧ ∃ μ : K, A *ᵥ u = μ • u :=
  Iff.rfl

/-- The **eigenspectrum** of `A : Matrix n n K`, consisting of all scalars `μ : K` satisfying
`IsEigenvalue A μ`. -/
def eigenSpectrum (A : Matrix n n K) : Set K :=
  {μ : K | IsEigenvalue A μ}

/-- Definitional equality for `Matrix.eigenSpectrum`. -/
theorem eigenSpectrum_def (A : Matrix n n K) :
    eigenSpectrum A = {μ : K | IsEigenvalue A μ} := by
  rfl

/-- Membership in `Matrix.eigenSpectrum A` characterizes eigenvalues of `A`. -/
@[simp] theorem mem_eigenSpectrum_iff (A : Matrix n n K) (μ : K) :
    μ ∈ eigenSpectrum A ↔ IsEigenvalue A μ :=
  Iff.rfl

/-- The **spectral radius** of `A : Matrix n n K` with respect to a norm `[Norm K]`, defined as
`sSup (norm '' eigenSpectrum A)`. -/
noncomputable def spectralRadius [Norm K] (A : Matrix n n K) : ℝ :=
  sSup (norm '' eigenSpectrum A)

/-- Definitional equality for `Matrix.spectralRadius`. -/
theorem spectralRadius_def [Norm K] (A : Matrix n n K) :
    spectralRadius A = sSup (norm '' eigenSpectrum A) := by
  rfl

end EigenDefs

section EigenClosure

variable {n K : Type*} [Fintype n]

/-- Negating an eigenvector preserves `Matrix.IsEigenpair`. -/
theorem IsEigenpair.neg [Ring K] {A : Matrix n n K} {μ : K} {u : n → K}
    (h : IsEigenpair A μ u) : IsEigenpair A μ (-u) :=
  ⟨neg_ne_zero.mpr h.ne_zero, by rw [mulVec_neg, h.mulVec, smul_neg]⟩

/-- Scaling an eigenvector by a nonzero scalar preserves `Matrix.IsEigenpair` over an integral
domain. -/
theorem IsEigenpair.smul [CommRing K] [IsDomain K] {A : Matrix n n K} {μ c : K} {u : n → K}
    (hc : c ≠ 0) (h : IsEigenpair A μ u) : IsEigenpair A μ (c • u) :=
  ⟨smul_ne_zero hc h.ne_zero, by rw [mulVec_smul, h.mulVec, smul_comm]⟩

end EigenClosure

section EigenEndBridge

variable {n K : Type*} [Fintype n] [CommRing K]

/-- Over a commutative ring `K`, `IsEigenpair A μ u` holds if and only if `u` is an eigenvector of
`A.mulVecLin` for eigenvalue `μ`. -/
theorem isEigenpair_iff_hasEigenvector {A : Matrix n n K} {μ : K} {u : n → K} :
    IsEigenpair A μ u ↔ Module.End.HasEigenvector A.mulVecLin μ u := by
  rw [isEigenpair_iff, Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff,
    Matrix.mulVecLin_apply, and_comm]

/-- Over a commutative ring `K`, `IsEigenvalue A μ` holds if and only if `μ` is an eigenvalue of
`A.mulVecLin`. -/
theorem isEigenvalue_iff_hasEigenvalue {A : Matrix n n K} {μ : K} :
    IsEigenvalue A μ ↔ Module.End.HasEigenvalue A.mulVecLin μ := by
  refine ⟨fun ⟨u, hu⟩ ↦ Module.End.hasEigenvalue_of_hasEigenvector
    (isEigenpair_iff_hasEigenvector.mp hu), fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := h.exists_hasEigenvector
  exact ⟨u, isEigenpair_iff_hasEigenvector.mpr hu⟩

end EigenEndBridge

section EigenField

variable {n K : Type*} [Fintype n] [Field K]

/-- Over a field `K`, the eigenvalues of `A` are precisely the roots of `A.charpoly`. -/
theorem isEigenvalue_iff_isRoot_charpoly [DecidableEq n] {A : Matrix n n K} {μ : K} :
    IsEigenvalue A μ ↔ A.charpoly.IsRoot μ := by
  rw [isEigenvalue_iff_hasEigenvalue, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_mulVecLin]

/-- Over a field `K`, `μ` is an eigenvalue of `A` if and only if
`(A - Matrix.scalar n μ).det = 0`. -/
theorem isEigenvalue_iff_det_sub_eq_zero [DecidableEq n] {A : Matrix n n K} {μ : K} :
    IsEigenvalue A μ ↔ (A - Matrix.scalar n μ).det = 0 := by
  rw [isEigenvalue_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have hneg : A - Matrix.scalar n μ = -(Matrix.scalar n μ - A) := (neg_sub _ _).symm
  rw [hneg, Matrix.det_neg]
  simp [pow_eq_zero_iff']

/-- Over any field `K` (without assuming `A.charpoly` splits), `A` is invertible if and only if
every eigenvalue of `A` in `K` is nonzero. -/
theorem isUnit_iff_forall_isEigenvalue_ne_zero [DecidableEq n] {A : Matrix n n K} :
    IsUnit A ↔ ∀ μ : K, IsEigenvalue A μ → μ ≠ 0 := by
  have hnot0 : (∀ μ : K, IsEigenvalue A μ → μ ≠ 0) ↔ ¬ IsEigenvalue A 0 :=
    ⟨fun h h0 ↦ h 0 h0 rfl, fun h μ hμ heq ↦ h (heq ▸ hμ)⟩
  rw [hnot0, isEigenvalue_iff_det_sub_eq_zero, map_zero, sub_zero, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-- Over any field `K`, a square matrix has only finitely many eigenvalues in `K`. -/
theorem finite_eigenSpectrum (A : Matrix n n K) : (eigenSpectrum A).Finite := by
  classical
  have hsub : eigenSpectrum A ⊆ (A.charpoly.roots.toFinset : Set K) := by
    intro μ hμ
    rw [mem_eigenSpectrum_iff, isEigenvalue_iff_isRoot_charpoly] at hμ
    simpa [Polynomial.mem_roots A.charpoly_monic.ne_zero] using hμ
  exact (Finset.finite_toSet _).subset hsub

/-- Over a seminormed ring `R`, `Matrix.spectralRadius A` is nonnegative. -/
theorem spectralRadius_nonneg {R : Type*} [SeminormedRing R] (A : Matrix n n R) :
    0 ≤ spectralRadius A := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨μ, _, rfl⟩
  exact norm_nonneg μ

/-- Over a field `K` with `[Norm K]`, every eigenvalue `μ` satisfies `‖μ‖ ≤ spectralRadius A`. -/
theorem norm_le_spectralRadius [Norm K] {A : Matrix n n K} {μ : K} (hμ : IsEigenvalue A μ) :
    ‖μ‖ ≤ spectralRadius A := by
  rw [spectralRadius_def]
  have hfin : (norm '' eigenSpectrum A).Finite := (finite_eigenSpectrum A).image norm
  exact le_csSup hfin.bddAbove ⟨μ, hμ, rfl⟩

/-- If `eigenSpectrum A` is nonempty over a field `K` with `[Norm K]`, there exists an eigenvalue
whose norm attains `spectralRadius A`. -/
theorem exists_isEigenvalue_norm_eq_spectralRadius [Norm K] {A : Matrix n n K}
    (hne : (eigenSpectrum A).Nonempty) :
    ∃ μ : K, IsEigenvalue A μ ∧ ‖μ‖ = spectralRadius A := by
  have hfin : (norm '' eigenSpectrum A).Finite := (finite_eigenSpectrum A).image norm
  have hmem : spectralRadius A ∈ norm '' eigenSpectrum A := by
    rw [spectralRadius_def]
    exact (hne.image norm).csSup_mem hfin
  obtain ⟨μ, hμ, hnorm⟩ := hmem
  exact ⟨μ, hμ, hnorm⟩

end EigenField

section RealUnitEigenvector

variable {n : Type*} [Fintype n]

/-- Every real eigenvalue admits a Euclidean-unit eigenvector `‖WithLp.toLp 2 u‖ = 1`. -/
theorem exists_unit_eigenvector_of_isEigenvalue {A : Matrix n n ℝ} {μ : ℝ}
    (hμ : IsEigenvalue A μ) :
    ∃ u : n → ℝ, IsEigenpair A μ u ∧ ‖WithLp.toLp 2 u‖ = 1 := by
  obtain ⟨v, hv⟩ := hμ
  have hv_lp : WithLp.toLp 2 v ≠ 0 := by
    intro h0
    apply hv.ne_zero
    exact congrArg WithLp.ofLp h0
  set r : ℝ := ‖WithLp.toLp 2 v‖
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mpr hv_lp
  have hr_pos : 0 < r := norm_pos_iff.mpr hv_lp
  refine ⟨r⁻¹ • v, hv.smul (inv_ne_zero hr_ne), ?_⟩
  have hsmul : WithLp.toLp 2 (r⁻¹ • v) = r⁻¹ • WithLp.toLp 2 v := rfl
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_ne]

end RealUnitEigenvector

/-! ### 2. Algebraic multiplicity, geometric multiplicity, and similarity invariance -/

section GeomMultiplicity

variable {n K : Type*} [Fintype n] [CommRing K]

/-- The **geometric multiplicity** of `μ : K` for `A : Matrix n n K`, defined as the `K`-rank
(`Module.finrank`) of the `μ`-eigenspace of `A.mulVecLin`. -/
noncomputable def geomMultiplicity (A : Matrix n n K) (μ : K) : ℕ :=
  Module.finrank K (Module.End.eigenspace A.mulVecLin μ)

/-- Definitional equality for `Matrix.geomMultiplicity`. -/
theorem geomMultiplicity_def (A : Matrix n n K) (μ : K) :
    geomMultiplicity A μ = Module.finrank K (Module.End.eigenspace A.mulVecLin μ) := by
  rfl

end GeomMultiplicity

section Multiplicities

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]

/-- The **algebraic multiplicity** of `μ : K` as an eigenvalue of `A : Matrix n n K`, defined as
its root multiplicity in `A.charpoly`. -/
noncomputable def algMultiplicity (A : Matrix n n K) (μ : K) : ℕ :=
  Polynomial.rootMultiplicity μ A.charpoly

/-- Definitional equality for `Matrix.algMultiplicity`. -/
theorem algMultiplicity_def (A : Matrix n n K) (μ : K) :
    algMultiplicity A μ = Polynomial.rootMultiplicity μ A.charpoly := by
  rfl

/-- A square matrix `A : Matrix n n K` is **simple** (non-defective over `K`) if the algebraic and
geometric multiplicities coincide for every scalar `μ : K`. -/
def IsSimpleMatrix (A : Matrix n n K) : Prop :=
  ∀ μ : K, algMultiplicity A μ = geomMultiplicity A μ

/-- Definitional equivalence for `Matrix.IsSimpleMatrix`. -/
theorem isSimpleMatrix_def (A : Matrix n n K) :
    IsSimpleMatrix A ↔ ∀ μ : K, algMultiplicity A μ = geomMultiplicity A μ :=
  Iff.rfl

/-- Characterization of `Matrix.IsSimpleMatrix`. -/
@[simp] theorem isSimpleMatrix_iff {A : Matrix n n K} :
    IsSimpleMatrix A ↔ ∀ μ : K, algMultiplicity A μ = geomMultiplicity A μ :=
  Iff.rfl

end Multiplicities

section SimilarityInvariance

variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]

/-- Similar matrices have the same eigenvalues. -/
theorem IsSimilar.isEigenvalue_iff {A B : Matrix n n K} (h : IsSimilar A B) (μ : K) :
    IsEigenvalue A μ ↔ IsEigenvalue B μ := by
  rw [isEigenvalue_iff_hasEigenvalue, isEigenvalue_iff_hasEigenvalue]
  exact h.hasEigenvalue_iff μ

/-- Similar matrices have equal eigenspectra. -/
theorem IsSimilar.eigenSpectrum_eq {A B : Matrix n n K} (h : IsSimilar A B) :
    eigenSpectrum A = eigenSpectrum B := by
  ext μ
  exact h.isEigenvalue_iff μ

/-- Similar matrices have equal spectral radii. -/
theorem IsSimilar.spectralRadius_eq [Norm K] {A B : Matrix n n K} (h : IsSimilar A B) :
    spectralRadius A = spectralRadius B := by
  rw [spectralRadius_def, spectralRadius_def, h.eigenSpectrum_eq]

/-- Similar matrices have equal algebraic multiplicities at every scalar `μ : K`. -/
theorem IsSimilar.algMultiplicity_eq {A B : Matrix n n K} (h : IsSimilar A B) (μ : K) :
    algMultiplicity A μ = algMultiplicity B μ := by
  rw [algMultiplicity_def, algMultiplicity_def, h.charpoly_eq]

private lemma mulVecLin_sub_algebraMap (M : Matrix n n K) (μ : K) :
    ((M - algebraMap K (Matrix n n K) μ) ^ 1).mulVecLin =
      M.mulVecLin - μ • (1 : Module.End K (n → K)) := by
  rw [pow_one]
  ext v i
  simp [Algebra.algebraMap_eq_smul_one]

/-- Similar matrices have equal geometric multiplicities at every scalar `μ : K`. -/
theorem IsSimilar.geomMultiplicity_eq {A B : Matrix n n K} (h : IsSimilar A B) (μ : K) :
    geomMultiplicity A μ = geomMultiplicity B μ := by
  rw [geomMultiplicity_def, geomMultiplicity_def, Module.End.eigenspace_def,
    Module.End.eigenspace_def, ← mulVecLin_sub_algebraMap A μ, ← mulVecLin_sub_algebraMap B μ]
  exact h.finrank_ker_sub_pow_eq μ 1

/-- Matrix simplicity (`IsSimpleMatrix`) is invariant under similarity. -/
theorem IsSimilar.isSimpleMatrix_iff {A B : Matrix n n K} (h : IsSimilar A B) :
    IsSimpleMatrix A ↔ IsSimpleMatrix B := by
  simp only [isSimpleMatrix_def]
  refine forall_congr' fun μ ↦ ?_
  rw [h.algMultiplicity_eq μ, h.geomMultiplicity_eq μ]

end SimilarityInvariance

/-! ### 3. Geometric vs algebraic multiplicity and diagonalizability -/

section MultiplicityDiagonalizability

variable {n K : Type*} [Fintype n] [Field K]

/-- Over a field `K`, `μ` has positive geometric multiplicity if and only if `μ` is an eigenvalue
of `A`. -/
theorem geomMultiplicity_pos_iff_isEigenvalue (A : Matrix n n K) (μ : K) :
    0 < geomMultiplicity A μ ↔ IsEigenvalue A μ := by
  rw [geomMultiplicity_def, isEigenvalue_iff_hasEigenvalue, Module.End.hasEigenvalue_iff,
    Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]

/-- Over a field `K`, the geometric multiplicity of any scalar `μ` is at most its algebraic
multiplicity. -/
theorem geomMultiplicity_le_algMultiplicity [DecidableEq n] (A : Matrix n n K) (μ : K) :
    geomMultiplicity A μ ≤ algMultiplicity A μ := by
  rw [geomMultiplicity_def, algMultiplicity_def, ← Matrix.charpoly_mulVecLin A]
  exact LinearMap.finrank_eigenspace_le A.mulVecLin μ

private lemma finrank_biSup_eq_sum_of_iSupIndep {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] {p : K → Submodule K V} (hp : iSupIndep p) (S : Finset K) :
    Module.finrank K (⨆ μ ∈ S, p μ : Submodule K V) = ∑ μ ∈ S, Module.finrank K (p μ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert μ S hμ ih =>
    rw [Finset.sum_insert hμ]
    have hsup : (⨆ ν ∈ insert μ S, p ν) = p μ ⊔ (⨆ ν ∈ S, p ν) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hdisj : Disjoint (p μ) (⨆ ν ∈ S, p ν) := hp.disjoint_biSup hμ
    have hfin := Submodule.finrank_sup_add_finrank_inf_eq (p μ) (⨆ ν ∈ S, p ν)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hfin
    rw [hsup, hfin, ih]

/-- Over any field `K`, a square matrix `A : Matrix n n K` is diagonalizable if and only if it is
simple (`IsSimpleMatrix A`) and its characteristic polynomial splits over `K`. -/
theorem isDiagonalizable_iff_isSimpleMatrix_and_splits [DecidableEq n] {A : Matrix n n K} :
    A.IsDiagonalizable ↔ A.IsSimpleMatrix ∧ A.charpoly.Splits := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨hSimple, hSplits⟩ ↦ ?_⟩
  · constructor
    · rw [isSimpleMatrix_def]
      intro μ
      let φ : Module.End K (n → K) := A.mulVecLin
      have hlin : Module.End.IsDiagonalizable φ := by
        simpa [φ, Matrix.toLin'_apply'] using hA.isDiagonalizable_toLin'
      have hss : φ.IsFinitelySemisimple := hlin.isSemisimple.isFinitelySemisimple
      rw [algMultiplicity_def, geomMultiplicity_def, ← Matrix.charpoly_mulVecLin A]
      exact hss.rootMultiplicity_charpoly μ
    · obtain ⟨u, d, hu⟩ := hA
      have hsim : IsSimilar A (Matrix.diagonal d) :=
        ⟨u⁻¹, by simpa [Matrix.mul_assoc] using hu⟩
      rw [hsim.charpoly_eq, Matrix.charpoly_diagonal]
      exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  · rw [isDiagonalizable_iff_isDiagonalizable_toLin', Matrix.toLin'_apply',
      Module.End.isDiagonalizable_iff]
    let φ : Module.End K (n → K) := A.mulVecLin
    set S : Finset K := A.charpoly.roots.toFinset
    set W : Submodule K (n → K) := ⨆ μ ∈ S, φ.eigenspace μ
    have hW_fin : Module.finrank K W = Module.finrank K (n → K) := by
      have hsum : Module.finrank K W = ∑ μ ∈ S, geomMultiplicity A μ := by
        simpa [W, φ, geomMultiplicity_def] using
          finrank_biSup_eq_sum_of_iSupIndep (Module.End.eigenspaces_iSupIndep φ) S
      rw [hsum]
      have halg : ∑ μ ∈ S, geomMultiplicity A μ = ∑ μ ∈ S, algMultiplicity A μ :=
        Finset.sum_congr rfl fun μ _ ↦ (hSimple μ).symm
      rw [halg]
      have hroots : ∑ μ ∈ S, algMultiplicity A μ = A.charpoly.roots.card := by
        simp only [algMultiplicity_def, ← Polynomial.count_roots]
        exact Multiset.toFinset_sum_count_eq A.charpoly.roots
      rw [hroots, ← hSplits.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim A,
        Module.finrank_fintype_fun_eq_card K]
    have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq hW_fin
    refine eq_top_iff.mpr ?_
    rw [← hW_top]
    exact iSup₂_le fun μ _ ↦ le_iSup φ.eigenspace μ

end MultiplicityDiagonalizability

/-! ### 4. Concrete witnesses -/

section ConcreteWitnesses

/-- The `2 × 2` diagonal matrix `Matrix.diagonal ![1, (2 : ℚ)]` has eigenspectrum `{1, 2}`. -/
theorem diag_one_two_eigenSpectrum :
    eigenSpectrum (Matrix.diagonal ![1, (2 : ℚ)]) = {1, 2} := by
  ext μ
  rw [mem_eigenSpectrum_iff, isEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_diagonal]
  simp only [Polynomial.IsRoot.def, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero]

/-- The `2 × 2` diagonal matrix `Matrix.diagonal ![1, (2 : ℚ)]` is simple (`IsSimpleMatrix`). -/
theorem diag_one_two_isSimpleMatrix :
    IsSimpleMatrix (Matrix.diagonal ![1, (2 : ℚ)]) :=
  (isDiagonalizable_iff_isSimpleMatrix_and_splits.mp
    (isDiagonalizable_diagonal ![1, (2 : ℚ)])).1

/-- The `2 × 2` Jordan block `upperJordanBlock 2 (1 : ℚ)` has algebraic multiplicity `2` at `1`. -/
theorem upperJordanBlock_two_one_algMultiplicity :
    algMultiplicity (upperJordanBlock 2 (1 : ℚ)) 1 = 2 := by
  have htri : (upperJordanBlock 2 (1 : ℚ)).IsUpperTriangular :=
    upperJordanBlock_isUpperTriangular 2 (1 : ℚ)
  rw [algMultiplicity_def, Matrix.charpoly_of_isUpperTriangular _ htri]
  have hprod : (∏ i : Fin 2, (X - C (upperJordanBlock 2 (1 : ℚ) i i))) = (X - C 1) ^ 2 := by
    rw [Fin.prod_univ_two, upperJordanBlock_apply_diag, upperJordanBlock_apply_diag, sq]
  rw [hprod, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- The `2 × 2` Jordan block `upperJordanBlock 2 (1 : ℚ)` has geometric multiplicity `1` at `1`. -/
theorem upperJordanBlock_two_one_geomMultiplicity :
    geomMultiplicity (upperJordanBlock 2 (1 : ℚ)) 1 = 1 := by
  let J := upperJordanBlock 2 (1 : ℚ)
  have heig : Module.End.eigenspace J.mulVecLin 1 = Submodule.span ℚ {![1, 0]} := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv
      have hv1 : (J *ᵥ v) 0 = v 0 := by simpa using congrFun hv 0
      have hv1' : v 1 = 0 := by
        have : v 0 + v 1 = v 0 := by
          simpa [J, Matrix.mulVec, Fin.sum_univ_two, upperJordanBlock_apply] using hv1
        linarith
      have hvec : v = v 0 • ![1, 0] := by
        ext i
        fin_cases i <;> simp [hv1']
      rw [hvec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
        Matrix.mulVecLin_apply]
      ext i
      fin_cases i <;>
        simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperJordanBlock_apply]
  have hne : (![1, 0] : Fin 2 → ℚ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp at this
  rw [geomMultiplicity_def, heig, finrank_span_singleton hne]

/-- The `2 × 2` Jordan block `upperJordanBlock 2 (1 : ℚ)` is not simple (`¬ IsSimpleMatrix`). -/
theorem upperJordanBlock_two_one_not_isSimpleMatrix :
    ¬ IsSimpleMatrix (upperJordanBlock 2 (1 : ℚ)) := by
  intro h
  have heq := h 1
  rw [upperJordanBlock_two_one_algMultiplicity, upperJordanBlock_two_one_geomMultiplicity] at heq
  omega

/-- The `2 × 2` Jordan block `upperJordanBlock 2 (1 : ℚ)` is not diagonalizable. -/
theorem upperJordanBlock_two_one_not_isDiagonalizable :
    ¬ (upperJordanBlock 2 (1 : ℚ)).IsDiagonalizable := by
  intro h
  exact upperJordanBlock_two_one_not_isSimpleMatrix
    (isDiagonalizable_iff_isSimpleMatrix_and_splits.mp h).1

end ConcreteWitnesses

end Matrix
