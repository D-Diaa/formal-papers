module

public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.CircularGaussian
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.OrthogonalRows
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Complex Hermitian PCA, Subspace Optimality, and CSCG Karhunen–Loève Diagonalization

Foundational theory for Principal Component Analysis (PCA) of complex Hermitian matrices and
circularly symmetric proper complex Gaussian (CSCG) random vectors:

1. **Sorted unitary eigendecomposition (`PaperLib.Matrix.IsSortedComplexEigenDecomp`)**:
   - Characterization `R = V * diagonal (Complex.ofReal ∘ lam) * Vᴴ` with
     `V ∈ Matrix.unitaryGroup (Fin M) ℂ` and `Antitone lam`, definitional API
     (`PaperLib.Matrix.isSortedComplexEigenDecomp_def`,
     `PaperLib.Matrix.isSortedComplexEigenDecomp_iff`), projections (`.unitary_mem`, `.antitone`,
     `.eq_conj`, `.isHermitian`, `.eigenvalues_nonneg`, `.trace_eq_sum`), and existence for every
     complex Hermitian matrix (`PaperLib.Matrix.IsHermitian.exists_isSortedComplexEigenDecomp`).
2. **Complex Ky Fan and Eckart–Young–Mirsky subspace optimality**:
   - Trace maximization (`PaperLib.Matrix.IsSortedComplexEigenDecomp.re_trace_mul_le_sum_top`):
     for any orthonormal `N_P`-frame `W : Matrix (Fin M) (Fin N_P) ℂ` (`Wᴴ * W = 1`, `N_P ≤ M`),
     `Complex.re (Matrix.trace (Wᴴ * R * W)) ≤ ∑ j : Fin N_P, lam ⟨j.1, lt_of_lt_of_le j.2 hNP⟩`,
     attained with equality by the leading eigenvector submatrix `V.submatrix id (Fin.castLE hNP)`
     (`PaperLib.Matrix.IsSortedComplexEigenDecomp.re_trace_mul_submatrix_eq_sum_top`).
   - Frobenius low-rank projection optimality
     (`PaperLib.Matrix.IsSortedComplexEigenDecomp.frobNormSq_sub_proj_ge`): the orthogonal projector
     onto the top `N_P` eigenvectors of `(c : ℂ) • (Hᴴ * H)` (`0 < c`) minimizes the squared
     Frobenius reconstruction error `∑ i, ∑ j, ‖(H - H * W * Wᴴ) i j‖ ^ 2` over all frames `W`
     with `Wᴴ * W = 1`.
3. **Proper complex Gaussian (CSCG) PCA diagonalization and coordinate independence**:
   - Unitary modal transformation `z ↦ Vᴴ *ᵥ z` diagonalizes a centered proper complex Gaussian
     law:
     `PaperLib.ProbabilityTheory.map_mulVec_conjTranspose_properComplexGaussianMeasure_diagonal`
     and
     `PaperLib.ProbabilityTheory.HasLaw.mulVec_conjTranspose_properComplexGaussian_diagonal`,
     yielding coordinatewise scalar Rayleigh marginal laws
     (`PaperLib.ProbabilityTheory.HasLaw.eval_mulVec_conjTranspose_properComplexGaussian`) and
     mutual coordinate independence
     (`PaperLib.ProbabilityTheory.HasLaw.iIndepFun_mulVec_conjTranspose_properComplexGaussian`).
4. **Concrete `Fin 2` witnesses**:
   - Non-diagonal complex Hermitian positive-definite eigendecomposition witness
     (`PaperLib.Matrix.exists_nontrivial_isSortedComplexEigenDecomp_fin2`) and strict subspace
     optimality gap witness (`PaperLib.Matrix.exists_nontrivial_complexPCA_subspace_gap_fin2`).

## Main declarations

- `PaperLib.Matrix.IsSortedComplexEigenDecomp`, `PaperLib.Matrix.isSortedComplexEigenDecomp_def`,
  `PaperLib.Matrix.isSortedComplexEigenDecomp_iff`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.unitary_mem`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.antitone`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.eq_conj`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.isHermitian`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.eigenvalues_nonneg`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.trace_eq_sum`,
  `PaperLib.Matrix.IsHermitian.exists_isSortedComplexEigenDecomp`
- `PaperLib.Matrix.IsSortedComplexEigenDecomp.re_trace_mul_le_sum_top`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.re_trace_mul_submatrix_eq_sum_top`,
  `PaperLib.Matrix.IsSortedComplexEigenDecomp.frobNormSq_sub_proj_ge`
- `PaperLib.ProbabilityTheory.map_mulVec_conjTranspose_properComplexGaussianMeasure_diagonal`,
  `PaperLib.ProbabilityTheory.map_eval_properComplexGaussianMeasure_diagonal`,
  `PaperLib.ProbabilityTheory.HasLaw.mulVec_conjTranspose_properComplexGaussian_diagonal`,
  `PaperLib.ProbabilityTheory.HasLaw.eval_properComplexGaussian_diagonal`,
  `PaperLib.ProbabilityTheory.HasLaw.iIndepFun_eval_properComplexGaussian_diagonal`,
  `PaperLib.ProbabilityTheory.HasLaw.eval_mulVec_conjTranspose_properComplexGaussian`,
  `PaperLib.ProbabilityTheory.HasLaw.iIndepFun_mulVec_conjTranspose_properComplexGaussian`
- `PaperLib.Matrix.exists_nontrivial_isSortedComplexEigenDecomp_fin2`,
  `PaperLib.Matrix.exists_nontrivial_complexPCA_subspace_gap_fin2`

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
- P. J. Schreier and L. L. Scharf, *Statistical Signal Processing of Complex-Valued Data*,
  Cambridge University Press, 2010.
- D. Tse and P. Viswanath, *Fundamentals of Wireless Communication*, Cambridge University Press,
  2005, Appendix A.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder RealInnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Sorted unitary eigendecomposition of complex Hermitian matrices -/

section SortedComplexEigenDecomp

/-- `PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V` states that `V` is a unitary matrix of
eigenvectors and `lam` is an antitone (non-increasing) real eigenvalue profile satisfying
`R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ`. -/
def IsSortedComplexEigenDecomp {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (lam : Fin M → ℝ)
    (V : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  V ∈ Matrix.unitaryGroup (Fin M) ℂ ∧ Antitone lam ∧
    R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ

/-- Definitional expansion of `PaperLib.Matrix.IsSortedComplexEigenDecomp`. -/
theorem isSortedComplexEigenDecomp_def {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) (lam : Fin M → ℝ)
    (V : Matrix (Fin M) (Fin M) ℂ) :
    IsSortedComplexEigenDecomp R lam V ↔
      V ∈ Matrix.unitaryGroup (Fin M) ℂ ∧ Antitone lam ∧
        R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ :=
  Iff.rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsSortedComplexEigenDecomp`. -/
@[grind =]
theorem isSortedComplexEigenDecomp_iff {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    {V : Matrix (Fin M) (Fin M) ℂ} :
    IsSortedComplexEigenDecomp R lam V ↔
      V ∈ Matrix.unitaryGroup (Fin M) ℂ ∧ Antitone lam ∧
        R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ :=
  Iff.rfl

/-- Unitarity projection `V ∈ Matrix.unitaryGroup (Fin M) ℂ` of a sorted complex
eigendecomposition. -/
theorem IsSortedComplexEigenDecomp.unitary_mem {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    V ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  (isSortedComplexEigenDecomp_iff.mp heig).1

/-- Antitone ordering projection `Antitone lam` of a sorted complex eigendecomposition. -/
theorem IsSortedComplexEigenDecomp.antitone {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    Antitone lam :=
  (isSortedComplexEigenDecomp_iff.mp heig).2.1

/-- Spectral factorization projection `R = V * diagonal (Complex.ofReal ∘ lam) * Vᴴ`. -/
theorem IsSortedComplexEigenDecomp.eq_conj {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ :=
  (isSortedComplexEigenDecomp_iff.mp heig).2.2

/-- Left unitary identity `Vᴴ * V = 1` for a sorted complex eigendecomposition. -/
theorem IsSortedComplexEigenDecomp.conjTranspose_mul_self {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    Vᴴ * V = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp heig.unitary_mem

/-- Right unitary identity `V * Vᴴ = 1` for a sorted complex eigendecomposition. -/
theorem IsSortedComplexEigenDecomp.mul_conjTranspose {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    V * Vᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp heig.unitary_mem

/-- Any matrix admitting a sorted complex unitary eigendecomposition is Hermitian. -/
theorem IsSortedComplexEigenDecomp.isHermitian {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    R.IsHermitian := by
  rw [IsHermitian, heig.eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Every eigenvalue in a sorted complex eigendecomposition of a positive-semidefinite matrix is
nonnegative. -/
theorem IsSortedComplexEigenDecomp.eigenvalues_nonneg {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) (hR : R.PosSemidef) (i : Fin M) :
    0 ≤ lam i := by
  have hdiag : Vᴴ * R * V = Matrix.diagonal (Complex.ofReal ∘ lam) := by
    rw [heig.eq_conj]
    calc Vᴴ * (V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ) * V
      _ = (Vᴴ * V) * Matrix.diagonal (Complex.ofReal ∘ lam) * (Vᴴ * V) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (Complex.ofReal ∘ lam) := by
        rw [heig.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hpsd : (Matrix.diagonal (Complex.ofReal ∘ lam)).PosSemidef := by
    rw [← hdiag]
    exact hR.conjTranspose_mul_mul_same V
  have hentry : (0 : ℂ) ≤ (lam i : ℂ) := by
    simpa using hpsd.diag_nonneg (i := i)
  exact Complex.zero_le_real.mp hentry

/-- Trace identity `R.trace = ∑ i, (lam i : ℂ)` for a sorted complex eigendecomposition. -/
theorem IsSortedComplexEigenDecomp.trace_eq_sum {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp R lam V) :
    R.trace = ∑ i : Fin M, (lam i : ℂ) := by
  calc R.trace
    _ = (V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ).trace := by rw [heig.eq_conj]
    _ = (Vᴴ * (V * Matrix.diagonal (Complex.ofReal ∘ lam))).trace :=
      Matrix.trace_mul_comm (V * Matrix.diagonal (Complex.ofReal ∘ lam)) Vᴴ
    _ = ((Vᴴ * V) * Matrix.diagonal (Complex.ofReal ∘ lam)).trace := by rw [← Matrix.mul_assoc]
    _ = (Matrix.diagonal (Complex.ofReal ∘ lam)).trace := by
      rw [heig.conjTranspose_mul_self, Matrix.one_mul]
    _ = ∑ i : Fin M, (lam i : ℂ) := by simp [Matrix.trace_diagonal]

/-- Every complex Hermitian `M × M` matrix admits a sorted unitary eigendecomposition
`R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ` with `Antitone lam`. -/
theorem IsHermitian.exists_isSortedComplexEigenDecomp {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.IsHermitian) :
    ∃ (lam : Fin M → ℝ) (V : Matrix (Fin M) (Fin M) ℂ), IsSortedComplexEigenDecomp R lam V := by
  let eCard : Fin M ≃ Fin (Fintype.card (Fin M)) := finCongr (Fintype.card_fin M).symm
  let σ : Fin M ≃ Fin (Fintype.card (Fin M)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin M)))).symm
  let τ : Fin M ≃ Fin M := σ.trans eCard.symm
  let lam : Fin M → ℝ := fun i ↦ hR.eigenvalues₀ (eCard i)
  let V₀ : Matrix (Fin M) (Fin M) ℂ := (hR.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ)
  let V : Matrix (Fin M) (Fin M) ℂ := V₀.submatrix id τ.symm
  have hanti : Antitone lam := fun i j hij ↦
    hR.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  have hV₀ : V₀ ∈ Matrix.unitaryGroup (Fin M) ℂ := hR.eigenvectorUnitary.2
  have hV : V ∈ Matrix.unitaryGroup (Fin M) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    have hV₀t : V₀ * V₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV₀
    have h := congrArg (fun A ↦ A i j) hV₀t
    simp only [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp τ.symm] at h
    exact h
  have heig : ∀ k : Fin M, lam (τ k) = hR.eigenvalues k := by
    intro k
    simp [lam, τ, σ, IsHermitian.eigenvalues]
  have hdecomp : R = V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ := by
    have hspec : R = V₀ * Matrix.diagonal (Complex.ofReal ∘ hR.eigenvalues) * V₀ᴴ := by
      simpa [V₀, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hR.spectral_theorem
    rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [V, Matrix.mul_diagonal, conjTranspose_apply, submatrix_apply, id_eq,
      Function.comp_apply]
    rw [← Equiv.sum_comp τ.symm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrArg (fun x : ℝ ↦ V₀ i (τ.symm k) * (x : ℂ) * star (V₀ j (τ.symm k)))
      (by rw [← heig, τ.apply_symm_apply])
  exact ⟨lam, V, hV, hanti, hdecomp⟩

end SortedComplexEigenDecomp

/-! ### 2. Complex Ky Fan and Eckart–Young–Mirsky subspace optimality -/

section ComplexKyFanOptimality

private lemma sum_filter_lt_eq_sum_fin {M N_P : ℕ} (hNP : N_P ≤ M) (f : Fin M → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ j.1 < N_P), f j =
      ∑ j : Fin N_P, f ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ := by
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Fin.ext (congrArg (Fin.val : Fin N_P → ℕ) hab))
    (fun b _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hNP⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma submatrix_castLE_conjTranspose_mul_self {M N_P : ℕ}
    {V : Matrix (Fin M) (Fin M) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin M) ℂ) (hNP : N_P ≤ M) :
    (V.submatrix id (Fin.castLE hNP))ᴴ * (V.submatrix id (Fin.castLE hNP)) = 1 := by
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  ext a b
  have h := congrArg
    (fun A : Matrix (Fin M) (Fin M) ℂ ↦
      A ⟨a.1, lt_of_lt_of_le a.2 hNP⟩ ⟨b.1, lt_of_lt_of_le b.2 hNP⟩)
    hVhV
  simpa [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Fin.castLE,
    Matrix.one_apply, Fin.ext_iff] using h

private lemma re_trace_unitary_conj_diag_eq {M : ℕ}
    {D : Matrix (Fin M) (Fin M) ℂ} (lam : Fin M → ℝ) (i : Fin M) :
    Complex.re ((D * Matrix.diagonal (Complex.ofReal ∘ lam) * Dᴴ) i i) =
      ∑ k : Fin M, lam k * ‖D i k‖ ^ 2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm : D i k * (lam k : ℂ) * star (D i k) =
      (lam k : ℂ) * (D i k * star (D i k)) := by ring
  have hnorm : D i k * star (D i k) = ((‖D i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hcomm, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Equality in `PaperLib.Matrix.IsSortedComplexEigenDecomp.re_trace_mul_le_sum_top` is attained by
the leading `N_P` columns `W = V.submatrix id (Fin.castLE hNP)`. -/
theorem IsSortedComplexEigenDecomp.re_trace_mul_submatrix_eq_sum_top {M N_P : ℕ}
    {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (heig : IsSortedComplexEigenDecomp R lam V) (hNP : N_P ≤ M) :
    Complex.re (Matrix.trace
      ((V.submatrix id (Fin.castLE hNP))ᴴ * R * (V.submatrix id (Fin.castLE hNP)))) =
      ∑ j : Fin N_P, lam ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ := by
  let V_NP := V.submatrix id (Fin.castLE hNP)
  have hleft : V_NPᴴ * V =
      Matrix.of fun (j : Fin N_P) (r : Fin M) ↦
        if (⟨j.1, lt_of_lt_of_le j.2 hNP⟩ : Fin M) = r then (1 : ℂ) else 0 := by
    ext j r
    have h := congrArg
      (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ r)
      heig.conjTranspose_mul_self
    simpa [V_NP, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Fin.castLE,
      Matrix.one_apply] using h
  have hright : Vᴴ * V_NP =
      Matrix.of fun (r : Fin M) (j : Fin N_P) ↦
        if r = (⟨j.1, lt_of_lt_of_le j.2 hNP⟩ : Fin M) then (1 : ℂ) else 0 := by
    ext r j
    have h := congrArg
      (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A r ⟨j.1, lt_of_lt_of_le j.2 hNP⟩)
      heig.conjTranspose_mul_self
    simpa [V_NP, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Fin.castLE,
      Matrix.one_apply] using h
  have hdiag : V_NPᴴ * R * V_NP =
      Matrix.diagonal (fun j : Fin N_P ↦ (lam ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ : ℂ)) := by
    rw [heig.eq_conj]
    calc V_NPᴴ * (V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ) * V_NP
      _ = (V_NPᴴ * V) * Matrix.diagonal (Complex.ofReal ∘ lam) * (Vᴴ * V_NP) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun j : Fin N_P ↦ (lam ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ : ℂ)) := by
        rw [hleft, hright]
        ext a b
        simp only [Matrix.mul_apply, of_apply, Matrix.diagonal_apply, Function.comp_apply,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hab : a = b
        · simp [hab]
        · have hne : (⟨a.1, lt_of_lt_of_le a.2 hNP⟩ : Fin M) ≠ ⟨b.1, lt_of_lt_of_le b.2 hNP⟩ :=
            fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin M → ℕ) h))
          simp [hab, hne]
  change Complex.re (Matrix.trace (V_NPᴴ * R * V_NP)) = _
  rw [hdiag, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _

/-- **Complex Ky Fan PCA Trace Optimality**: for any sorted complex eigendecomposition
`IsSortedComplexEigenDecomp R lam V`, `hNP : N_P ≤ M`, and any isometric `N_P`-frame
`W : Matrix (Fin M) (Fin N_P) ℂ` (`Wᴴ * W = 1`), the real part of the projected trace
`Complex.re (Matrix.trace (Wᴴ * R * W))` is bounded above by the sum of the top `N_P` eigenvalues
of `R`. -/
theorem IsSortedComplexEigenDecomp.re_trace_mul_le_sum_top {M N_P : ℕ}
    {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (heig : IsSortedComplexEigenDecomp R lam V) (hNP : N_P ≤ M)
    {W : Matrix (Fin M) (Fin N_P) ℂ} (hW : Wᴴ * W = 1) :
    Complex.re (Matrix.trace (Wᴴ * R * W)) ≤
      ∑ j : Fin N_P, lam ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ := by
  rcases Nat.eq_zero_or_pos N_P with rfl | hpos
  · simp
  have hWW : Wᴴ * (Wᴴ)ᴴ = 1 := by
    simpa only [conjTranspose_conjTranspose] using hW
  obtain ⟨Q, hQQ, hQ_sub⟩ :=
    exists_mul_conjTranspose_eq_one_and_submatrix_eq Wᴴ (Fin.castLE_injective hNP) hWW
  have hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ := Matrix.mem_unitaryGroup_iff.mpr hQQ
  have hrow : ∀ (j : Fin N_P) (r : Fin M), Q ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ r = Wᴴ j r :=
    fun j r ↦ by
    simpa [submatrix_apply, Fin.castLE] using congrFun (congrFun hQ_sub j) r
  let D : Matrix (Fin M) (Fin M) ℂ := Q * V
  have hD : D ∈ Matrix.unitaryGroup (Fin M) ℂ := Submonoid.mul_mem _ hQ heig.unitary_mem
  have hDrow : ∀ i : Fin M, ∑ k : Fin M, ‖D i k‖ ^ 2 = 1 := fun i ↦ by
    have hDDh : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
    have h := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ (A i i).re) hDDh
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    have hterm : ∀ k : Fin M, (D i k * star (D i k)).re = ‖D i k‖ ^ 2 := fun k ↦ by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [hterm] using h
  have hDcol : ∀ k : Fin M, ∑ i : Fin M, ‖D i k‖ ^ 2 = 1 := fun k ↦ by
    have hDhD : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
    have h := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ (A k k).re) hDhD
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h
    have hterm : ∀ i : Fin M, (star (D i k) * D i k).re = ‖D i k‖ ^ 2 := fun i ↦ by
      rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    simpa only [hterm] using h
  have hQRQ : Q * R * Qᴴ = D * Matrix.diagonal (Complex.ofReal ∘ lam) * Dᴴ := by
    rw [heig.eq_conj]
    simp [D, conjTranspose_mul, Matrix.mul_assoc]
  let F_NP : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ i.1 < N_P)
  have htrace : Complex.re (Matrix.trace (Wᴴ * R * W)) =
      ∑ i ∈ F_NP, ∑ k : Fin M, lam k * ‖D i k‖ ^ 2 := by
    rw [sum_filter_lt_eq_sum_fin hNP]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hentry : (Wᴴ * R * W) j j =
        (Q * R * Qᴴ) ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ ⟨j.1, lt_of_lt_of_le j.2 hNP⟩ := by
      simp only [Matrix.mul_apply, conjTranspose_apply, hrow, star_star]
    rw [hentry, hQRQ, re_trace_unitary_conj_diag_eq]
  rw [htrace, ← sum_filter_lt_eq_sum_fin hNP lam]
  let idx : Fin M := ⟨N_P - 1, by omega⟩
  let c : ℝ := lam idx
  have hshift_lhs : (∑ i ∈ F_NP, ∑ k : Fin M, lam k * ‖D i k‖ ^ 2) - (F_NP.card : ℝ) * c =
      ∑ k : Fin M, (lam k - c) * (∑ i ∈ F_NP, ‖D i k‖ ^ 2) := by
    have hcard : (F_NP.card : ℝ) * c = ∑ i ∈ F_NP, ∑ k : Fin M, c * ‖D i k‖ ^ 2 := by
      have h1 : ∀ i ∈ F_NP, ∑ k : Fin M, c * ‖D i k‖ ^ 2 = c := fun i _ ↦ by
        rw [← Finset.mul_sum, hDrow i, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← Finset.sum_sub_distrib]
    have h2 : ∑ i ∈ F_NP, ((∑ k : Fin M, lam k * ‖D i k‖ ^ 2) - ∑ k : Fin M, c * ‖D i k‖ ^ 2) =
        ∑ i ∈ F_NP, ∑ k : Fin M, (lam k - c) * ‖D i k‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum F_NP _ _).symm
  have hterm_le : ∀ k : Fin M,
      (lam k - c) * (∑ i ∈ F_NP, ‖D i k‖ ^ 2) ≤ if k ∈ F_NP then lam k - c else 0 := by
    intro k
    have hsub_nn : 0 ≤ ∑ i ∈ F_NP, ‖D i k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsub_le1 : ∑ i ∈ F_NP, ‖D i k‖ ^ 2 ≤ 1 := by
      rw [← hDcol k]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    by_cases hk : k ∈ F_NP
    · simp only [hk, ↓reduceIte]
      have hklt : k.1 < N_P := (Finset.mem_filter.mp hk).2
      have hkle : k ≤ idx := Fin.mk_le_mk.mpr (by omega)
      have hdiff_nn : 0 ≤ lam k - c := sub_nonneg.mpr (heig.antitone hkle)
      nlinarith
    · simp only [hk, ↓reduceIte]
      have hkge : ¬ k.1 < N_P := fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
      have hidx_le : idx ≤ k := Fin.mk_le_mk.mpr (by omega)
      have hdiff_np : lam k - c ≤ 0 := sub_nonpos.mpr (heig.antitone hidx_le)
      exact mul_nonpos_of_nonpos_of_nonneg hdiff_np hsub_nn
  have hsum_le : ∑ k : Fin M, (lam k - c) * (∑ i ∈ F_NP, ‖D i k‖ ^ 2) ≤
      (∑ k ∈ F_NP, lam k) - (F_NP.card : ℝ) * c := by
    calc ∑ k : Fin M, (lam k - c) * (∑ i ∈ F_NP, ‖D i k‖ ^ 2)
      _ ≤ ∑ k : Fin M, (if k ∈ F_NP then lam k - c else 0) :=
        Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = ∑ k ∈ F_NP, (lam k - c) := by simp
      _ = (∑ k ∈ F_NP, lam k) - (F_NP.card : ℝ) * c := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

private lemma frobNormSq_eq_re_trace {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℂ) :
    ∑ i : Fin N, ∑ j : Fin M, ‖A i j‖ ^ 2 = Complex.re (Matrix.trace (Aᴴ * A)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma frobNormSq_sub_proj_eq_re_trace_sub {N M N_P : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ) {U : Matrix (Fin M) (Fin N_P) ℂ} (hU : Uᴴ * U = 1) :
    ∑ i : Fin N, ∑ j : Fin M, ‖(H - H * U * Uᴴ) i j‖ ^ 2 =
      Complex.re (Matrix.trace (Hᴴ * H)) - Complex.re (Matrix.trace (Uᴴ * (Hᴴ * H) * U)) := by
  rw [frobNormSq_eq_re_trace]
  have hconj : (H - H * U * Uᴴ)ᴴ = Hᴴ - U * Uᴴ * Hᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hexp : (H - H * U * Uᴴ)ᴴ * (H - H * U * Uᴴ) =
      Hᴴ * H - Hᴴ * (H * U * Uᴴ) - (U * Uᴴ * Hᴴ) * H +
        (U * Uᴴ * Hᴴ) * (H * U * Uᴴ) := by
    rw [hconj, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, sub_sub_eq_add_sub,
      add_sub_right_comm]
  have ht1 : Matrix.trace (Hᴴ * (H * U * Uᴴ)) = Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by
    calc Matrix.trace (Hᴴ * (H * U * Uᴴ))
      _ = Matrix.trace ((Hᴴ * (H * U)) * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (Hᴴ * (H * U))) := Matrix.trace_mul_comm _ Uᴴ
      _ = Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by simp [Matrix.mul_assoc]
  have ht2 : Matrix.trace ((U * Uᴴ * Hᴴ) * H) = Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by
    calc Matrix.trace ((U * Uᴴ * Hᴴ) * H)
      _ = Matrix.trace (U * (Uᴴ * (Hᴴ * H))) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((Uᴴ * (Hᴴ * H)) * U) := Matrix.trace_mul_comm U _
  have ht3 : Matrix.trace ((U * Uᴴ * Hᴴ) * (H * U * Uᴴ)) = Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by
    calc Matrix.trace ((U * Uᴴ * Hᴴ) * (H * U * Uᴴ))
      _ = Matrix.trace ((U * (Uᴴ * (Hᴴ * H) * U)) * Uᴴ) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (U * (Uᴴ * (Hᴴ * H) * U))) := Matrix.trace_mul_comm _ Uᴴ
      _ = Matrix.trace ((Uᴴ * U) * (Uᴴ * (Hᴴ * H) * U)) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by rw [hU, Matrix.one_mul]
  have htr : Matrix.trace ((H - H * U * Uᴴ)ᴴ * (H - H * U * Uᴴ)) =
      Matrix.trace (Hᴴ * H) - Matrix.trace (Uᴴ * (Hᴴ * H) * U) := by
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, ht1, ht2, ht3]
    ring
  rw [htr, Complex.sub_re]

/-- **Eckart–Young–Mirsky Frobenius Subspace Optimality**: for any matrix
`H : Matrix (Fin N) (Fin M) ℂ` and `c > 0` such that `(c : ℂ) • (Hᴴ * H)` admits a sorted
complex eigendecomposition `IsSortedComplexEigenDecomp ((c : ℂ) • (Hᴴ * H)) lam V`, the leading
`N_P` columns `V_NP = V.submatrix id (Fin.castLE hNP)` (`hNP : N_P ≤ M`) minimize the squared
Frobenius reconstruction error `∑ i, ∑ j, ‖(H - H * W * Wᴴ) i j‖ ^ 2` over all isometric frames
`W : Matrix (Fin M) (Fin N_P) ℂ` (`Wᴴ * W = 1`). -/
theorem IsSortedComplexEigenDecomp.frobNormSq_sub_proj_ge {N M N_P : ℕ}
    {H : Matrix (Fin N) (Fin M) ℂ} {c : ℝ} (hc : 0 < c)
    {lam : Fin M → ℝ} {V : Matrix (Fin M) (Fin M) ℂ}
    (heig : IsSortedComplexEigenDecomp ((c : ℂ) • (Hᴴ * H)) lam V)
    (hNP : N_P ≤ M) {W : Matrix (Fin M) (Fin N_P) ℂ} (hW : Wᴴ * W = 1) :
    ∑ i : Fin N, ∑ j : Fin M,
      ‖(H - H * V.submatrix id (Fin.castLE hNP) * (V.submatrix id (Fin.castLE hNP))ᴴ) i j‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin M, ‖(H - H * W * Wᴴ) i j‖ ^ 2 := by
  let V_NP := V.submatrix id (Fin.castLE hNP)
  have hV_NP : V_NPᴴ * V_NP = 1 :=
    submatrix_castLE_conjTranspose_mul_self heig.unitary_mem hNP
  have hscale : ∀ U : Matrix (Fin M) (Fin N_P) ℂ,
      Complex.re (Matrix.trace (Uᴴ * ((c : ℂ) • (Hᴴ * H)) * U)) =
        c * Complex.re (Matrix.trace (Uᴴ * (Hᴴ * H) * U)) := fun U ↦ by
    have hmat : Uᴴ * ((c : ℂ) • (Hᴴ * H)) * U = (c : ℂ) • (Uᴴ * (Hᴴ * H) * U) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hle : Complex.re (Matrix.trace (Wᴴ * ((c : ℂ) • (Hᴴ * H)) * W)) ≤
      Complex.re (Matrix.trace (V_NPᴴ * ((c : ℂ) • (Hᴴ * H)) * V_NP)) := by
    rw [heig.re_trace_mul_submatrix_eq_sum_top hNP]
    exact heig.re_trace_mul_le_sum_top hNP hW
  rw [hscale W, hscale V_NP] at hle
  have htr_le : Complex.re (Matrix.trace (Wᴴ * (Hᴴ * H) * W)) ≤
      Complex.re (Matrix.trace (V_NPᴴ * (Hᴴ * H) * V_NP)) :=
    le_of_mul_le_mul_left hle hc
  rw [frobNormSq_sub_proj_eq_re_trace_sub H hV_NP, frobNormSq_sub_proj_eq_re_trace_sub H hW]
  linarith

end ComplexKyFanOptimality

end PaperLib.Matrix

/-! ### 3. Proper complex Gaussian (CSCG) PCA diagonalization and independence -/

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open TauCeti.Probability

private lemma measurable_mulVec_complex {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    Measurable (fun z : Fin M → ℂ ↦ A *ᵥ z) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- Unitary modal diagonalization of a centered proper complex Gaussian law: if `R` is positive
semidefinite and admits a sorted unitary eigendecomposition `R = V * diag(lam) * Vᴴ`, then
pushing `properComplexGaussianMeasure 0 R` forward by `z ↦ Vᴴ *ᵥ z` yields the diagonal proper
complex Gaussian law `properComplexGaussianMeasure 0 (Matrix.diagonal (Complex.ofReal ∘ lam))`. -/
theorem map_mulVec_conjTranspose_properComplexGaussianMeasure_diagonal {M : ℕ}
    {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (heig : PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V) (hR : R.PosSemidef) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) R).map (fun z ↦ Vᴴ *ᵥ z) =
      properComplexGaussianMeasure (0 : Fin M → ℂ)
        (Matrix.diagonal (Complex.ofReal ∘ lam)) := by
  have hcov : Vᴴ * R * (Vᴴ)ᴴ = Matrix.diagonal (Complex.ofReal ∘ lam) := by
    rw [Matrix.conjTranspose_conjTranspose, heig.eq_conj]
    calc Vᴴ * (V * Matrix.diagonal (Complex.ofReal ∘ lam) * Vᴴ) * V
      _ = (Vᴴ * V) * Matrix.diagonal (Complex.ofReal ∘ lam) * (Vᴴ * V) := by
        simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (Complex.ofReal ∘ lam) := by
        rw [heig.conjTranspose_mul_self, Matrix.one_mul, Matrix.mul_one]
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ) hR Vᴴ 0
  rw [Matrix.mulVec_zero, add_zero, hcov] at haff
  simpa only [add_zero] using haff

/-- Each coordinate `n` of a centered diagonal proper complex Gaussian vector with nonnegative
variances `d` has scalar Rayleigh law `PaperLib.ProbabilityTheory.complexScalarRayleighLaw (d n)`.
-/
theorem map_eval_properComplexGaussianMeasure_diagonal {M : ℕ} {d : Fin M → ℝ}
    (hd : ∀ i, 0 ≤ d i) (n : Fin M) :
    (properComplexGaussianMeasure (0 : Fin M → ℂ) (Matrix.diagonal (Complex.ofReal ∘ d))).map
        (fun z ↦ z n) =
      PaperLib.ProbabilityTheory.complexScalarRayleighLaw (d n) := by
  have hD : (Matrix.diagonal (Complex.ofReal ∘ d)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Complex.zero_le_real.mpr (hd i)
  have hcomp := map_comp_properComplexGaussianMeasure (0 : Fin M → ℂ) hD (fun _ : Fin 1 ↦ n)
  have hsub : (Matrix.diagonal (Complex.ofReal ∘ d)).submatrix
      (fun _ : Fin 1 ↦ n) (fun _ : Fin 1 ↦ n) =
      ((d n : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext a b
    fin_cases a
    fin_cases b
    simp [Matrix.submatrix_apply]
  have hzero : ((0 : Fin M → ℂ) ∘ fun _ : Fin 1 ↦ n) = (0 : Fin 1 → ℂ) := rfl
  rw [hsub, hzero] at hcomp
  have hmap0 := congrArg (fun ν : Measure (Fin 1 → ℂ) ↦ ν.map (fun w ↦ w 0)) hcomp
  have hmeas1 : Measurable (fun z : Fin M → ℂ ↦ z ∘ fun _ : Fin 1 ↦ n) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply n
  rw [Measure.map_map (measurable_pi_apply 0) hmeas1] at hmap0
  simpa [Function.comp_def, PaperLib.ProbabilityTheory.complexScalarRayleighLaw_def] using hmap0

/-- Random-vector form of CSCG PCA diagonalization: if `Z ~ properComplexGaussianMeasure 0 R`
with `R.PosSemidef` and `PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V`, then `Vᴴ *ᵥ Z` has
diagonal proper complex Gaussian law
`properComplexGaussianMeasure 0 (Matrix.diagonal (Complex.ofReal ∘ lam))`. -/
theorem HasLaw.mulVec_conjTranspose_properComplexGaussian_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Z : Ω → Fin M → ℂ} {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure (0 : Fin M → ℂ) R) P)
    (heig : PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V) (hR : R.PosSemidef) :
    HasLaw (fun ω ↦ Vᴴ *ᵥ Z ω)
      (properComplexGaussianMeasure (0 : Fin M → ℂ)
        (Matrix.diagonal (Complex.ofReal ∘ lam))) P := by
  rw [← map_mulVec_conjTranspose_properComplexGaussianMeasure_diagonal heig hR]
  exact (HasLaw.mk (measurable_mulVec_complex Vᴴ).aemeasurable rfl).comp hZ

/-- Each coordinate `n` of a centered diagonal proper complex Gaussian random vector with
nonnegative variances `d` has scalar Rayleigh law
`PaperLib.ProbabilityTheory.complexScalarRayleighLaw (d n)`. -/
theorem HasLaw.eval_properComplexGaussian_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Y : Ω → Fin M → ℂ} {d : Fin M → ℝ}
    (hY : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ)
      (Matrix.diagonal (Complex.ofReal ∘ d))) P)
    (hd : ∀ i, 0 ≤ d i) (n : Fin M) :
    HasLaw (fun ω ↦ Y ω n) (PaperLib.ProbabilityTheory.complexScalarRayleighLaw (d n)) P := by
  rw [← map_eval_properComplexGaussianMeasure_diagonal hd n]
  exact (HasLaw.mk (measurable_pi_apply n).aemeasurable rfl).comp hY

/-- The coordinates of a centered diagonal proper complex Gaussian random vector with nonnegative
variances `d` are mutually independent (`iIndepFun`). -/
theorem HasLaw.iIndepFun_eval_properComplexGaussian_diagonal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Y : Ω → Fin M → ℂ} {d : Fin M → ℝ}
    (hY : HasLaw Y (properComplexGaussianMeasure (0 : Fin M → ℂ)
      (Matrix.diagonal (Complex.ofReal ∘ d))) P)
    (hd : ∀ i, 0 ≤ d i) :
    iIndepFun (fun (n : Fin M) ω ↦ Y ω n) P := by
  have hind := iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_eval_properComplexGaussianMeasure_diagonal hd)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : MeasurableSet (⋂ i ∈ S, (fun z : Fin M → ℂ ↦ z i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  have hpre_inter : (⋂ i ∈ S, (fun ω ↦ Y ω i) ⁻¹' sets i) =
      Y ⁻¹' (⋂ i ∈ S, (fun z : Fin M → ℂ ↦ z i) ⁻¹' sets i) := by
    ext ω
    simp
  have hpre_single : ∀ i ∈ S, (fun ω ↦ Y ω i) ⁻¹' sets i =
      Y ⁻¹' ((fun z : Fin M → ℂ ↦ z i) ⁻¹' sets i) := fun _ _ ↦ rfl
  rw [hpre_inter, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hinter, hY.map_eq,
    Function.comp_def, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hpre_single i hi, ← Measure.map_apply_of_aemeasurable hY.aemeasurable
    ((measurable_pi_apply i) (hsets i hi)), hY.map_eq, Function.comp_def]

/-- Coordinatewise scalar Rayleigh marginal law of the PCA modal coordinates `(Vᴴ *ᵥ Z) n` of a
centered proper complex Gaussian random vector `Z ~ properComplexGaussianMeasure 0 R`. -/
theorem HasLaw.eval_mulVec_conjTranspose_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Z : Ω → Fin M → ℂ} {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure (0 : Fin M → ℂ) R) P)
    (heig : PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V) (hR : R.PosSemidef) (n : Fin M) :
    HasLaw (fun ω ↦ (Vᴴ *ᵥ Z ω) n)
      (PaperLib.ProbabilityTheory.complexScalarRayleighLaw (lam n)) P :=
  HasLaw.eval_properComplexGaussian_diagonal
    (HasLaw.mulVec_conjTranspose_properComplexGaussian_diagonal hZ heig hR)
    (heig.eigenvalues_nonneg hR) n

/-- Mutual independence of the PCA modal coordinates `n ↦ (Vᴴ *ᵥ Z ω) n` of a centered proper
complex Gaussian random vector `Z ~ properComplexGaussianMeasure 0 R`. -/
theorem HasLaw.iIndepFun_mulVec_conjTranspose_properComplexGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    {Z : Ω → Fin M → ℂ} {R V : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (hZ : HasLaw Z (properComplexGaussianMeasure (0 : Fin M → ℂ) R) P)
    (heig : PaperLib.Matrix.IsSortedComplexEigenDecomp R lam V) (hR : R.PosSemidef) :
    iIndepFun (fun (n : Fin M) ω ↦ (Vᴴ *ᵥ Z ω) n) P :=
  HasLaw.iIndepFun_eval_properComplexGaussian_diagonal
    (HasLaw.mulVec_conjTranspose_properComplexGaussian_diagonal hZ heig hR)
    (heig.eigenvalues_nonneg hR)

end PaperLib.ProbabilityTheory

/-! ### 4. Concrete non-degenerate `Fin 2` witnesses -/

namespace PaperLib.Matrix

open _root_.Matrix

private def fin2ComplexWitnessUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2)⁻¹ : ℂ) • !![(1 : ℂ), (1 : ℂ); Complex.I, -Complex.I]

private def fin2ComplexWitnessCov : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ), -Complex.I; Complex.I, (2 : ℂ)]

private def fin2ComplexWitnessEigenvalues : Fin 2 → ℝ :=
  ![3, 1]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
  have hreal : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2⁻¹ : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcomplex := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
  simpa using hcomplex

private lemma fin2ComplexWitnessUnitary_conjTranspose_mul_self :
    fin2ComplexWitnessUnitaryᴴ * fin2ComplexWitnessUnitary = 1 := by
  have hsq := inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fin2ComplexWitnessUnitary, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [sq, hsq] <;>
    norm_num

private lemma fin2ComplexWitness_decomp :
    IsSortedComplexEigenDecomp fin2ComplexWitnessCov fin2ComplexWitnessEigenvalues
      fin2ComplexWitnessUnitary := by
  have hV : fin2ComplexWitnessUnitary ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr fin2ComplexWitnessUnitary_conjTranspose_mul_self
  have hanti : Antitone fin2ComplexWitnessEigenvalues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [fin2ComplexWitnessEigenvalues] at hij ⊢
  have hsq := inv_sqrt_two_mul_self
  have heq : fin2ComplexWitnessCov =
      fin2ComplexWitnessUnitary *
        Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) *
        fin2ComplexWitnessUnitaryᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fin2ComplexWitnessCov, fin2ComplexWitnessUnitary, fin2ComplexWitnessEigenvalues,
        Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [sq, hsq] <;>
      ring
  exact ⟨hV, hanti, heq⟩

private lemma fin2ComplexWitnessCov_posDef : fin2ComplexWitnessCov.PosDef := by
  have heig := fin2ComplexWitness_decomp
  rw [heig.eq_conj]
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> simp [fin2ComplexWitnessEigenvalues]
  have hu : IsUnit fin2ComplexWitnessUnitary := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : fin2ComplexWitnessUnitary.det * star fin2ComplexWitnessUnitary.det = 1 := by
      have h := congrArg Matrix.det fin2ComplexWitnessUnitary_conjTranspose_mul_self
      rw [mul_comm]
      simpa [Matrix.det_mul, Matrix.det_conjTranspose] using h
    exact IsUnit.of_mul_eq_one (star fin2ComplexWitnessUnitary.det) hdet
  have hconj : fin2ComplexWitnessUnitary *
      Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) *
      fin2ComplexWitnessUnitaryᴴ =
      fin2ComplexWitnessUnitary *
        Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) *
        star fin2ComplexWitnessUnitary := rfl
  rw [hconj]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hu).mpr hdiag

/-- Concrete `Fin 2` non-degenerate witness of a sorted complex unitary eigendecomposition for a
positive-definite Hermitian matrix with non-real off-diagonal entries and strictly distinct
positive eigenvalues `3 > 1 > 0`. -/
theorem exists_nontrivial_isSortedComplexEigenDecomp_fin2 :
    ∃ (R V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ),
      R.PosDef ∧
      R 0 1 ≠ 0 ∧
      (R 0 1).im ≠ 0 ∧
      IsSortedComplexEigenDecomp R lam V ∧
      lam 1 < lam 0 ∧
      0 < lam 1 := by
  refine ⟨fin2ComplexWitnessCov, fin2ComplexWitnessUnitary, fin2ComplexWitnessEigenvalues,
    fin2ComplexWitnessCov_posDef, ?_, ?_, fin2ComplexWitness_decomp, ?_, ?_⟩
  · simp [fin2ComplexWitnessCov]
  · simp [fin2ComplexWitnessCov]
  · norm_num [fin2ComplexWitnessEigenvalues]
  · norm_num [fin2ComplexWitnessEigenvalues]

/-- Concrete `Fin 2` non-degenerate subspace optimality gap witness: for `N_P = 1 ≤ 2`, the
leading eigenvector frame `V_1 = V.submatrix id (Fin.castLE (by omega))` captures trace `3` and
achieves Frobenius squared residual `1`, strictly beating the trailing eigenvector frame `W_bad`
(trace `1`, Frobenius squared residual `3`) as well as every other isometric `1`-frame `W`. -/
theorem exists_nontrivial_complexPCA_subspace_gap_fin2 :
    ∃ (R V : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ)
      (W_bad : Matrix (Fin 2) (Fin 1) ℂ) (H : Matrix (Fin 2) (Fin 2) ℂ),
      IsSortedComplexEigenDecomp R lam V ∧
      IsSortedComplexEigenDecomp ((1 : ℝ) • (Hᴴ * H)) lam V ∧
      W_badᴴ * W_bad = 1 ∧
      Complex.re (Matrix.trace (W_badᴴ * R * W_bad)) <
        Complex.re (Matrix.trace
          ((V.submatrix id (Fin.castLE (by omega : 1 ≤ 2)))ᴴ * R *
            (V.submatrix id (Fin.castLE (by omega : 1 ≤ 2))))) ∧
      ∑ i : Fin 2, ∑ j : Fin 2,
        ‖(H - H * V.submatrix id (Fin.castLE (by omega : 1 ≤ 2)) *
          (V.submatrix id (Fin.castLE (by omega : 1 ≤ 2)))ᴴ) i j‖ ^ 2 <
        ∑ i : Fin 2, ∑ j : Fin 2, ‖(H - H * W_bad * W_badᴴ) i j‖ ^ 2 := by
  let hNP : 1 ≤ 2 := by omega
  let V := fin2ComplexWitnessUnitary
  let R := fin2ComplexWitnessCov
  let heig := fin2ComplexWitness_decomp
  let W_bad : Matrix (Fin 2) (Fin 1) ℂ := V.submatrix id (fun _ : Fin 1 ↦ (1 : Fin 2))
  let s : Fin 2 → ℂ := ![(Real.sqrt 3 : ℂ), 1]
  let H : Matrix (Fin 2) (Fin 2) ℂ := V * Matrix.diagonal s * Vᴴ
  have hW_bad : W_badᴴ * W_bad = 1 := by
    have hVhV : Vᴴ * V = 1 := heig.conjTranspose_mul_self
    ext a b
    fin_cases a
    fin_cases b
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 1) hVhV
    simpa [W_bad, Matrix.mul_apply, conjTranspose_apply, submatrix_apply] using h
  have hH_eq : (1 : ℝ) • (Hᴴ * H) = R := by
    rw [one_smul]
    have hHh : Hᴴ = H := by
      simp only [H, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [s]
    rw [hHh]
    have hss : Matrix.diagonal s * Matrix.diagonal s =
        Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) := by
      have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = (3 : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      ext i j
      fin_cases i <;> fin_cases j <;> simp [s, fin2ComplexWitnessEigenvalues, hsq3]
    calc H * H
      _ = V * (Matrix.diagonal s * (Vᴴ * V) * Matrix.diagonal s) * Vᴴ := by
        simp [H, Matrix.mul_assoc]
      _ = V * Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) * Vᴴ := by
        rw [heig.conjTranspose_mul_self, Matrix.mul_one, hss]
      _ = R := heig.eq_conj.symm
  have htr_top : Complex.re (Matrix.trace
      ((V.submatrix id (Fin.castLE hNP))ᴴ * R * (V.submatrix id (Fin.castLE hNP)))) = 3 := by
    rw [heig.re_trace_mul_submatrix_eq_sum_top hNP]
    simp [fin2ComplexWitnessEigenvalues]
  have htr_bad : Complex.re (Matrix.trace (W_badᴴ * R * W_bad)) = 1 := by
    have hleft : W_badᴴ * V =
        Matrix.of fun (_ : Fin 1) (r : Fin 2) ↦ if (1 : Fin 2) = r then 1 else 0 := by
      ext a r
      fin_cases a
      have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 r) heig.conjTranspose_mul_self
      simpa [W_bad, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply]
        using h
    have hright : Vᴴ * W_bad =
        Matrix.of fun (r : Fin 2) (_ : Fin 1) ↦ if r = (1 : Fin 2) then 1 else 0 := by
      ext r b
      fin_cases b
      have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A r 1) heig.conjTranspose_mul_self
      simpa [W_bad, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.one_apply]
        using h
    have hconjR : R =
        V * Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) * Vᴴ :=
      heig.eq_conj
    have hmat : W_badᴴ * R * W_bad = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
      rw [hconjR]
      calc W_badᴴ *
            (V * Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) * Vᴴ) *
            W_bad
        _ = (W_badᴴ * V) *
              Matrix.diagonal (Complex.ofReal ∘ fin2ComplexWitnessEigenvalues) *
              (Vᴴ * W_bad) := by
          simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) := by
          rw [hleft, hright]
          ext a b
          fin_cases a
          fin_cases b
          simp [Matrix.mul_apply, fin2ComplexWitnessEigenvalues]
    rw [hmat, Matrix.trace_diagonal]
    simp
  have hV_top : (V.submatrix id (Fin.castLE hNP))ᴴ * (V.submatrix id (Fin.castLE hNP)) = 1 :=
    submatrix_castLE_conjTranspose_mul_self heig.unitary_mem hNP
  have htr_HH : Complex.re (Matrix.trace (Hᴴ * H)) = 4 := by
    have h1 : Complex.re (Matrix.trace ((1 : ℝ) • (Hᴴ * H))) = Complex.re (Matrix.trace R) := by
      rw [hH_eq]
    rw [one_smul, heig.trace_eq_sum, Complex.re_sum] at h1
    simp only [Fin.sum_univ_two, fin2ComplexWitnessEigenvalues, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_re] at h1
    linarith
  have htr_proj_top : Complex.re (Matrix.trace
      ((V.submatrix id (Fin.castLE hNP))ᴴ * (Hᴴ * H) *
        (V.submatrix id (Fin.castLE hNP)))) = 3 := by
    have hR_eq : Hᴴ * H = R := by simpa only [one_smul] using hH_eq
    rw [hR_eq]
    exact htr_top
  have htr_proj_bad : Complex.re (Matrix.trace (W_badᴴ * (Hᴴ * H) * W_bad)) = 1 := by
    have hR_eq : Hᴴ * H = R := by simpa only [one_smul] using hH_eq
    rw [hR_eq]
    exact htr_bad
  refine ⟨R, V, fin2ComplexWitnessEigenvalues, W_bad, H, heig, ?_, hW_bad, ?_, ?_⟩
  · rwa [hH_eq]
  · linarith
  · rw [frobNormSq_sub_proj_eq_re_trace_sub H hV_top,
      frobNormSq_sub_proj_eq_re_trace_sub H hW_bad,
      htr_HH, htr_proj_top, htr_proj_bad]
    norm_num

end PaperLib.Matrix
