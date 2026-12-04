module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Field
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Vector Spectral Measure, Active Spectrum, and Vector Resolvent of Hermitian Matrices

For a complex Hermitian matrix `T : Matrix n n ℂ` (`hT : T.IsHermitian`) and a state vector
`φ : EuclideanSpace ℂ n`, this module develops the diagonal scalar spectral measure
$\mu_{T,\varphi}$ on $\mathbb{R}$, the active (bright) spectrum
$\sigma_{\mathrm{act}}(T, \varphi)$, the complex and real vector resolvents
$R_{T,\varphi}(z) = \langle \varphi, (T - z I)^{-1} \varphi \rangle$, and the continuous
Riemann-sphere extension of $R_{T,\varphi}$ to `OnePoint ℂ`.

## Main declarations

* `Matrix.IsHermitian.vectorSpectralMeasure`, `Matrix.IsHermitian.vectorSpectralMeasure_def`,
  `Matrix.IsHermitian.vectorSpectralMeasure_apply`,
  `Matrix.IsHermitian.vectorSpectralMeasure_real_apply`,
  `Matrix.IsHermitian.isFiniteMeasure_vectorSpectralMeasure`,
  `Matrix.IsHermitian.vectorSpectralMeasure_univ`,
  `Matrix.IsHermitian.integral_vectorSpectralMeasure`: diagonal scalar spectral measure
  $\mu_{T,\varphi} = \sum_i |\langle u_i, \varphi \rangle|^2 \delta_{\lambda_i}$, finiteness, total
  mass $\|\varphi\|^2$, and Bochner integration formula.
* `Matrix.IsHermitian.activeSpectrum`, `Matrix.IsHermitian.activeSpectrum_def`,
  `Matrix.IsHermitian.mem_activeSpectrum_iff`, `Matrix.IsHermitian.activeSpectrumFinset`,
  `Matrix.IsHermitian.activeSpectrumFinset_def`, `Matrix.IsHermitian.mem_activeSpectrumFinset_iff`,
  `Matrix.IsHermitian.activeSpectrum_subset_range_eigenvalues`,
  `Matrix.IsHermitian.vectorSpectralMeasure_singleton_eq_zero_iff`: active spectrum of `(T, φ)`
  and characterization as the point-mass support of $\mu_{T,\varphi}$.
* `Matrix.IsHermitian.vectorResolvent`, `Matrix.IsHermitian.vectorResolvent_def`,
  `Matrix.IsHermitian.vectorResolvent_apply`, `Matrix.IsHermitian.vectorResolventReal`,
  `Matrix.IsHermitian.vectorResolventReal_def`, `Matrix.IsHermitian.vectorResolventReal_apply`,
  `Matrix.IsHermitian.vectorResolvent_ofReal_eq_of_notMem_activeSpectrum`,
  `Matrix.IsHermitian.resolventTransform_vectorSpectralMeasure`,
  `Matrix.IsHermitian.vectorResolvent_eq_inner_inv`,
  `Matrix.IsHermitian.im_vectorResolvent_ge_of_mem_Icc`,
  `Matrix.IsHermitian.strictMonoOn_vectorResolventReal`: complex and real vector resolvents,
  identification with `MeasureTheory.resolventTransform` and $\langle \varphi, (T - z)^{-1}\varphi
  \rangle$, quantitative imaginary-part lower bound on intervals, and strict monotonicity on
  convex subsets outside the active spectrum.
* `Matrix.IsHermitian.vectorResolventOnePoint`, `Matrix.IsHermitian.vectorResolventOnePoint_def`,
  `Matrix.IsHermitian.vectorResolventOnePoint_infty`,
  `Matrix.IsHermitian.vectorResolventOnePoint_coe`,
  `Matrix.IsHermitian.vectorResolventOnePoint_coe_eq_top_iff`,
  `Matrix.IsHermitian.continuous_vectorResolventOnePoint`: continuous extension of the vector
  resolvent to the Riemann sphere `OnePoint ℂ`.
* `Matrix.IsHermitian.activeSpectrum_k2_single`,
  `Matrix.IsHermitian.one_mem_activeSpectrum_k2_const_one`,
  `Matrix.IsHermitian.neg_one_notMem_activeSpectrum_k2_const_one`,
  `Matrix.exists_k2_activeSpectrum_witnesses`: positive and dark-eigenvalue witnesses on $K_2$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace OnePoint

namespace Matrix

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {T : Matrix n n ℂ}

/-! ### Vector Spectral Measure -/

/-- The diagonal scalar spectral measure $\mu_{T,\varphi} = \sum_i |\langle u_i, \varphi
\rangle|^2 \delta_{\lambda_i}$ on $\mathbb{R}$ associated with a Hermitian matrix `T` and vector
`φ`. -/
def IsHermitian.vectorSpectralMeasure (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    Measure ℝ :=
  ∑ i : n, ENNReal.ofReal (‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2) •
    Measure.dirac (hT.eigenvalues i)

/-- Definitional equality for `Matrix.IsHermitian.vectorSpectralMeasure`. -/
theorem IsHermitian.vectorSpectralMeasure_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.vectorSpectralMeasure φ =
      ∑ i : n, ENNReal.ofReal (‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2) •
        Measure.dirac (hT.eigenvalues i) := by
  rfl

/-- Evaluation of `Matrix.IsHermitian.vectorSpectralMeasure` on an arbitrary subset of
$\mathbb{R}$. -/
@[simp]
theorem IsHermitian.vectorSpectralMeasure_apply (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (s : Set ℝ) :
    hT.vectorSpectralMeasure φ s =
      ∑ i : n, ENNReal.ofReal (‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2) *
        s.indicator 1 (hT.eigenvalues i) := by
  rw [vectorSpectralMeasure_def]
  simp [smul_eq_mul, Measure.dirac_apply]

/-- Real-valued evaluation of `Matrix.IsHermitian.vectorSpectralMeasure` on a subset of
$\mathbb{R}$. -/
theorem IsHermitian.vectorSpectralMeasure_real_apply (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) (s : Set ℝ) :
    (hT.vectorSpectralMeasure φ).real s =
      ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 *
        s.indicator (1 : ℝ → ℝ) (hT.eigenvalues i) := by
  rw [Measure.real, vectorSpectralMeasure_apply, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    by_cases hi : hT.eigenvalues i ∈ s <;> simp [hi]
  · intro i _
    by_cases hi : hT.eigenvalues i ∈ s <;> simp [hi]

/-- Every vector spectral measure `hT.vectorSpectralMeasure φ` is a finite Borel measure on
$\mathbb{R}$. -/
instance IsHermitian.isFiniteMeasure_vectorSpectralMeasure (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) : IsFiniteMeasure (hT.vectorSpectralMeasure φ) := by
  refine ⟨?_⟩
  rw [vectorSpectralMeasure_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  simp

private lemma sum_sq_norm_inner_eigenvectorBasis (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) :
    ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hnorm : ‖hT.eigenvectorBasis.repr φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [hT.eigenvectorBasis.repr.norm_map]
  rw [← hnorm, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT.eigenvectorBasis.repr_apply_apply]

/-- The total mass of `hT.vectorSpectralMeasure φ` equals `‖φ‖ ^ 2`. -/
theorem IsHermitian.vectorSpectralMeasure_univ (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    (hT.vectorSpectralMeasure φ).real Set.univ = ‖φ‖ ^ 2 := by
  rw [vectorSpectralMeasure_real_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact sum_sq_norm_inner_eigenvectorBasis hT φ

/-- Bochner integration of any function `f : ℝ → E` against `hT.vectorSpectralMeasure φ` reduces
to the finite eigenbasis sum. -/
theorem IsHermitian.integral_vectorSpectralMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (f : ℝ → E) :
    ∫ t, f t ∂(hT.vectorSpectralMeasure φ) =
      ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 • f (hT.eigenvalues i) := by
  rw [vectorSpectralMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _)]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

/-! ### Active Spectrum -/

/-- The active (bright) spectrum of a Hermitian matrix `T` with respect to `φ`: real eigenvalues
possessing an eigenvector not orthogonal to `φ`. -/
def IsHermitian.activeSpectrum (_hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) : Set ℝ :=
  {lam : ℝ | ∃ ψ : EuclideanSpace ℂ n,
    T.toEuclideanLin ψ = (lam : ℂ) • ψ ∧ ⟪φ, ψ⟫_ℂ ≠ 0}

/-- Definitional equality for `Matrix.IsHermitian.activeSpectrum`. -/
theorem IsHermitian.activeSpectrum_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.activeSpectrum φ =
      {lam : ℝ | ∃ ψ : EuclideanSpace ℂ n,
        T.toEuclideanLin ψ = (lam : ℂ) • ψ ∧ ⟪φ, ψ⟫_ℂ ≠ 0} := by
  rfl

/-- Membership characterization of `Matrix.IsHermitian.activeSpectrum`. -/
@[simp]
theorem IsHermitian.mem_activeSpectrum_iff (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (lam : ℝ) :
    lam ∈ hT.activeSpectrum φ ↔
      ∃ ψ : EuclideanSpace ℂ n, T.toEuclideanLin ψ = (lam : ℂ) • ψ ∧ ⟪φ, ψ⟫_ℂ ≠ 0 := by
  rfl

private lemma mem_activeSpectrum_iff_exists_eigenvectorBasis (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) (lam : ℝ) :
    lam ∈ hT.activeSpectrum φ ↔
      ∃ i : n, hT.eigenvalues i = lam ∧ ⟪hT.eigenvectorBasis i, φ⟫_ℂ ≠ 0 := by
  constructor
  · rintro ⟨ψ, hψ, hφψ⟩
    have hcoeff (i : n) :
        ((hT.eigenvalues i : ℂ) - (lam : ℂ)) * ⟪hT.eigenvectorBasis i, ψ⟫_ℂ = 0 := by
      have hsymm : ⟪T.toEuclideanLin (hT.eigenvectorBasis i), ψ⟫_ℂ =
          ⟪hT.eigenvectorBasis i, T.toEuclideanLin ψ⟫_ℂ :=
        isSymmetric_toEuclideanLin_iff.mpr hT (hT.eigenvectorBasis i) ψ
      rw [hT.toEuclideanLin_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal, hψ,
        inner_smul_right] at hsymm
      linear_combination hsymm
    have hexp : ⟪φ, ψ⟫_ℂ =
        ∑ i : n, ⟪hT.eigenvectorBasis i, ψ⟫_ℂ * ⟪φ, hT.eigenvectorBasis i⟫_ℂ := by
      conv_lhs => rw [← hT.eigenvectorBasis.sum_repr' ψ]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right]
    rw [hexp] at hφψ
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hφψ
    have h1 : ⟪hT.eigenvectorBasis i, ψ⟫_ℂ ≠ 0 := left_ne_zero_of_mul hi
    have h2 : ⟪φ, hT.eigenvectorBasis i⟫_ℂ ≠ 0 := right_ne_zero_of_mul hi
    have heig : hT.eigenvalues i = lam := by
      have hsub : (hT.eigenvalues i : ℂ) - (lam : ℂ) = 0 :=
        (mul_eq_zero.mp (hcoeff i)).resolve_right h1
      exact Complex.ofReal_injective (sub_eq_zero.mp hsub)
    refine ⟨i, heig, fun hzero ↦ h2 ?_⟩
    rw [← inner_conj_symm, hzero, map_zero]
  · rintro ⟨i, rfl, hi⟩
    refine ⟨hT.eigenvectorBasis i, hT.toEuclideanLin_eigenvectorBasis i, ?_⟩
    rw [← inner_conj_symm]
    exact star_ne_zero.mpr hi

/-- The finite set of active eigenvalues of a Hermitian matrix `T` with respect to `φ`,
obtained by filtering the eigenvalue image by membership in `hT.activeSpectrum φ`. -/
def IsHermitian.activeSpectrumFinset (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    Finset ℝ :=
  @Finset.filter ℝ (· ∈ hT.activeSpectrum φ) (fun _ ↦ Classical.propDecidable _)
    (@Finset.image n ℝ (fun a b ↦ Classical.propDecidable (a = b)) hT.eigenvalues Finset.univ)

/-- Definitional equality for `Matrix.IsHermitian.activeSpectrumFinset`. -/
theorem IsHermitian.activeSpectrumFinset_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.activeSpectrumFinset φ =
      @Finset.filter ℝ (· ∈ hT.activeSpectrum φ) (fun _ ↦ Classical.propDecidable _)
        (@Finset.image n ℝ (fun a b ↦ Classical.propDecidable (a = b))
          hT.eigenvalues Finset.univ) := by
  rfl

/-- Membership in `hT.activeSpectrumFinset φ` coincides with membership in `hT.activeSpectrum φ`. -/
@[simp]
theorem IsHermitian.mem_activeSpectrumFinset_iff (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (lam : ℝ) :
    lam ∈ hT.activeSpectrumFinset φ ↔ lam ∈ hT.activeSpectrum φ := by
  classical
  rw [activeSpectrumFinset_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨i, hi, _⟩ := (mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ lam).mp h
  exact ⟨i, hi⟩

/-- The active spectrum of `(T, φ)` is contained in the range of `hT.eigenvalues`. -/
theorem IsHermitian.activeSpectrum_subset_range_eigenvalues (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) :
    hT.activeSpectrum φ ⊆ Set.range hT.eigenvalues := by
  intro lam hlam
  obtain ⟨i, hi, _⟩ := (mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ lam).mp hlam
  exact ⟨i, hi⟩

/-- A real number `lam` carries zero mass under `hT.vectorSpectralMeasure φ` if and only if
`lam` lies outside the active spectrum of `(T, φ)`. -/
theorem IsHermitian.vectorSpectralMeasure_singleton_eq_zero_iff (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) (lam : ℝ) :
    (hT.vectorSpectralMeasure φ).real {lam} = 0 ↔ lam ∉ hT.activeSpectrum φ := by
  rw [vectorSpectralMeasure_real_apply]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n),
      0 ≤ ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 *
        ({lam} : Set ℝ).indicator (1 : ℝ → ℝ) (hT.eigenvalues i) :=
    fun i _ ↦ mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg, mem_activeSpectrum_iff_exists_eigenvectorBasis]
  push Not
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hmul := h i (Finset.mem_univ i)
    rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hi), Pi.one_apply, mul_one,
      sq_eq_zero_iff, norm_eq_zero] at hmul
    exact hmul
  · by_cases hi : hT.eigenvalues i = lam
    · simp [hi, h i hi]
    · simp [hi]

/-! ### Complex and Real Vector Resolvents -/

/-- The complex vector resolvent $R_{T,\varphi}(z) = \sum_i |\langle u_i, \varphi \rangle|^2 /
(\lambda_i - z)$ of a Hermitian matrix `T` and vector `φ`. -/
def IsHermitian.vectorResolvent (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) (z : ℂ) : ℂ :=
  ∑ i : n, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((hT.eigenvalues i : ℂ) - z)

/-- Definitional equality for `Matrix.IsHermitian.vectorResolvent`. -/
theorem IsHermitian.vectorResolvent_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.vectorResolvent φ = fun z : ℂ ↦
      ∑ i : n, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((hT.eigenvalues i : ℂ) - z) := by
  rfl

/-- Evaluation formula for `Matrix.IsHermitian.vectorResolvent`. -/
@[simp]
theorem IsHermitian.vectorResolvent_apply (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) (z : ℂ) :
    hT.vectorResolvent φ z =
      ∑ i : n, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((hT.eigenvalues i : ℂ) - z) := by
  rfl

/-- The real vector resolvent $R_{T,\varphi}(\lambda) = \sum_i |\langle u_i, \varphi \rangle|^2 /
(\lambda_i - \lambda)$ for real spectral parameters $\lambda \in \mathbb{R}$. -/
def IsHermitian.vectorResolventReal (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) (lam : ℝ) : ℝ :=
  ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - lam)

/-- Definitional equality for `Matrix.IsHermitian.vectorResolventReal`. -/
theorem IsHermitian.vectorResolventReal_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.vectorResolventReal φ = fun lam : ℝ ↦
      ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - lam) := by
  rfl

/-- Evaluation formula for `Matrix.IsHermitian.vectorResolventReal`. -/
@[simp]
theorem IsHermitian.vectorResolventReal_apply (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (lam : ℝ) :
    hT.vectorResolventReal φ lam =
      ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - lam) := by
  rfl

/-- Outside the active spectrum, evaluating the complex vector resolvent at a real scalar `lam`
agrees with the real vector resolvent. -/
theorem IsHermitian.vectorResolvent_ofReal_eq_of_notMem_activeSpectrum (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) {lam : ℝ} (hlam : lam ∉ hT.activeSpectrum φ) :
    hT.vectorResolvent φ (lam : ℂ) = (hT.vectorResolventReal φ lam : ℂ) := by
  rw [vectorResolvent_apply, vectorResolventReal_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : hT.eigenvalues i = lam
  · have hzero : ⟪hT.eigenvectorBasis i, φ⟫_ℂ = 0 := by
      by_contra hne
      exact hlam ((mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ lam).mpr ⟨i, hi, hne⟩)
    simp [hzero]
  · rw [← Complex.ofReal_sub, Complex.ofReal_div]

/-- Off the real axis, the resolvent transform of `hT.vectorSpectralMeasure φ` equals
`hT.vectorResolvent φ`. -/
theorem IsHermitian.resolventTransform_vectorSpectralMeasure (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) {z : ℂ} (hz : z.im ≠ 0) :
    MeasureTheory.resolventTransform (hT.vectorSpectralMeasure φ) z =
      hT.vectorResolvent φ z := by
  rw [MeasureTheory.resolventTransform_apply, hT.integral_vectorSpectralMeasure,
    vectorResolvent_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : hT.eigenvalues i ∈ resolventSet ℝ z := Complex.mem_resolventSet_real hz _
  have hunit : IsUnit ((hT.eigenvalues i : ℂ) - z) := by
    simpa [spectrum.mem_resolventSet_iff] using hmem
  change ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 • Ring.inverse ((hT.eigenvalues i : ℂ) - z) =
    ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((hT.eigenvalues i : ℂ) - z)
  rw [← hunit.unit_spec, Ring.inverse_unit, Complex.real_smul, div_eq_mul_inv,
    Units.val_inv_eq_inv_val]

/-- Off the real axis, `hT.vectorResolvent φ z` equals the matrix resolvent quadratic form
`⟪φ, (T - z • 1)⁻¹.toEuclideanLin φ⟫_ℂ`. -/
theorem IsHermitian.vectorResolvent_eq_inner_inv (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    {z : ℂ} (hz : z.im ≠ 0) :
    hT.vectorResolvent φ z = ⟪φ, (T - z • 1)⁻¹.toEuclideanLin φ⟫_ℂ := by
  have hunit : IsUnit (T - z • 1) := hT.isUnit_sub_smul_one_of_im_ne_zero hz
  have hinv_mul : (T - z • 1)⁻¹ * (T - z • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have heig (i : n) :
      (T - z • 1)⁻¹.toEuclideanLin (hT.eigenvectorBasis i) =
        ((hT.eigenvalues i : ℂ) - z)⁻¹ • hT.eigenvectorBasis i := by
    have hact : (T - z • 1).toEuclideanLin (hT.eigenvectorBasis i) =
        ((hT.eigenvalues i : ℂ) - z) • hT.eigenvectorBasis i := by
      rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_sub, map_smul, map_one]
      simp [coe_toEuclideanCLM_eq_toEuclideanLin, hT.toEuclideanLin_eigenvectorBasis, sub_smul]
    have hne : (hT.eigenvalues i : ℂ) - z ≠ 0 := fun h0 ↦
      hz (by simpa using congrArg Complex.im h0)
    have h1 : (T - z • 1)⁻¹.toEuclideanLin ((T - z • 1).toEuclideanLin (hT.eigenvectorBasis i)) =
        hT.eigenvectorBasis i := by
      have hmul := congrArg
        (fun f : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n ↦ f (hT.eigenvectorBasis i))
        (map_mul (toEuclideanCLM (𝕜 := ℂ)) (T - z • 1)⁻¹ (T - z • 1))
      rw [hinv_mul, map_one, one_apply_eq_self, mul_apply_eq_comp] at hmul
      rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ← coe_toEuclideanCLM_eq_toEuclideanLin]
      exact hmul.symm
    rw [hact, map_smul] at h1
    exact ((inv_smul_eq_iff₀ hne).mpr h1.symm).symm
  conv_rhs =>
    rw [← hT.eigenvectorBasis.sum_repr' φ]
  rw [map_sum]
  simp_rw [map_smul, heig, smul_smul]
  rw [hT.eigenvectorBasis.orthonormal.inner_sum, vectorResolvent_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, RCLike.conj_mul, div_eq_mul_inv]
  norm_cast

/-- Quantitative lower bound on the imaginary part of `hT.vectorResolvent φ z` in a strip above
`[a, b] ⊆ [-N, N]` in terms of the spectral mass on `[-N, N]`. -/
theorem IsHermitian.im_vectorResolvent_ge_of_mem_Icc (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) {N a b : ℝ} {z : ℂ} (hN : 0 < N) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-N) N) (hzre : z.re ∈ Set.Icc a b)
    (hzim_pos : 0 < z.im) (hzim_lt : z.im < 1) :
    z.im * (1 + max (|a - N| ^ 2) (|b + N| ^ 2))⁻¹ *
      (hT.vectorSpectralMeasure φ).real (Set.Icc (-N) N) ≤
        (hT.vectorResolvent φ z).im := by
  have ha : -N ≤ a := (hsub (Set.left_mem_Icc.mpr hab)).1
  have hb : b ≤ N := (hsub (Set.right_mem_Icc.mpr hab)).2
  have hNN : -N < N := by linarith
  set M : ℝ := 1 + max (|a - N| ^ 2) (|b + N| ^ 2)
  have hM_pos : 0 < M := by positivity
  rw [← hT.resolventTransform_vectorSpectralMeasure φ hzim_pos.ne',
    MeasureTheory.im_resolventTransform, hT.integral_vectorSpectralMeasure,
    vectorSpectralMeasure_real_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hi : hT.eigenvalues i ∈ Set.Icc (-N) N
  · rw [Set.indicator_of_mem hi, Pi.one_apply, mul_one]
    have hdiff_sq : (hT.eigenvalues i - z.re) ^ 2 ≤ max (|a - N| ^ 2) (|b + N| ^ 2) := by
      rcases le_total z.re (hT.eigenvalues i) with hle | hle
      · refine le_trans ?_ (le_max_left _ _)
        have h1 : 0 ≤ hT.eigenvalues i - z.re := sub_nonneg.mpr hle
        have h2 : hT.eigenvalues i - z.re ≤ |a - N| := by
          rw [abs_of_nonpos (by linarith)]
          linarith [hi.2, hzre.1]
        exact pow_le_pow_left₀ h1 h2 2
      · refine le_trans ?_ (le_max_right _ _)
        have h1 : 0 ≤ z.re - hT.eigenvalues i := sub_nonneg.mpr hle
        have h2 : z.re - hT.eigenvalues i ≤ |b + N| := by
          rw [abs_of_nonneg (by linarith [hNN])]
          linarith [hi.1, hzre.2]
        have hsq : (hT.eigenvalues i - z.re) ^ 2 = (z.re - hT.eigenvalues i) ^ 2 := by ring
        rw [hsq]
        exact pow_le_pow_left₀ h1 h2 2
    have hzim_sq : z.im ^ 2 ≤ 1 := by nlinarith
    have hden_le : (hT.eigenvalues i - z.re) ^ 2 + z.im ^ 2 ≤ M := by
      dsimp only [M]
      linarith
    have hden_pos : 0 < (hT.eigenvalues i - z.re) ^ 2 + z.im ^ 2 := by positivity
    have hinv : M⁻¹ ≤ ((hT.eigenvalues i - z.re) ^ 2 + z.im ^ 2)⁻¹ :=
      inv_anti₀ hden_pos hden_le
    have hker : z.im * M⁻¹ ≤ z.im / ((hT.eigenvalues i - z.re) ^ 2 + z.im ^ 2) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hzim_pos.le
    calc
      z.im * M⁻¹ * ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2
        = ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 * (z.im * M⁻¹) := by ring
      _ ≤ ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 *
            (z.im / ((hT.eigenvalues i - z.re) ^ 2 + z.im ^ 2)) :=
          mul_le_mul_of_nonneg_left hker (sq_nonneg _)
  · rw [Set.indicator_of_notMem hi, mul_zero, mul_zero]
    exact mul_nonneg (sq_nonneg _) (div_nonneg hzim_pos.le (by positivity))

private lemma strictMono_realResolvent_term (hT : T.IsHermitian) {φ : EuclideanSpace ℂ n}
    {S : Set ℝ} (hS : Convex ℝ S) (hS_sub : S ⊆ (hT.activeSpectrum φ)ᶜ) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) {i : n}
    (hw : ⟪hT.eigenvectorBasis i, φ⟫_ℂ ≠ 0) :
    ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - x) <
      ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - y) := by
  have hnotMem : hT.eigenvalues i ∉ S := fun hmem ↦
    hS_sub hmem ((mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ _).mpr ⟨i, rfl, hw⟩)
  have hnotIcc : hT.eigenvalues i ∉ Set.Icc x y := fun hmem ↦
    hnotMem (hS.ordConnected.out hx hy hmem)
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotIcc
  have hprod_pos : 0 < (hT.eigenvalues i - y) * (hT.eigenvalues i - x) := by
    rcases hnotIcc with hlt | hgt
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rw [← sub_pos]
  have hdiff :
      ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - y) -
        ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 / (hT.eigenvalues i - x) =
      ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 * (y - x) /
        ((hT.eigenvalues i - y) * (hT.eigenvalues i - x)) := by
    have h1 : hT.eigenvalues i - y ≠ 0 := by rcases hnotIcc with h | h <;> linarith
    have h2 : hT.eigenvalues i - x ≠ 0 := by rcases hnotIcc with h | h <;> linarith
    field_simp [h1, h2]
    ring
  rw [hdiff]
  exact div_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)) (sub_pos.mpr hxy)) hprod_pos

/-- On any convex subset of $\mathbb{R}$ disjoint from the active spectrum of `(T, φ)` with
`φ ≠ 0`, the real vector resolvent is strictly increasing. -/
theorem IsHermitian.strictMonoOn_vectorResolventReal (hT : T.IsHermitian)
    {φ : EuclideanSpace ℂ n} (hφ : φ ≠ 0) {S : Set ℝ} (hS : Convex ℝ S)
    (hS_sub : S ⊆ (hT.activeSpectrum φ)ᶜ) :
    StrictMonoOn (hT.vectorResolventReal φ) S := by
  intro x hx y hy hxy
  rw [vectorResolventReal_apply, vectorResolventReal_apply]
  have hsum_pos : 0 < ∑ i : n, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 := by
    rw [sum_sq_norm_inner_eigenvectorBasis hT φ]
    exact sq_pos_of_pos (norm_pos_iff.mpr hφ)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hw₀ : ⟪hT.eigenvectorBasis i₀, φ⟫_ℂ ≠ 0 := by
    intro h0
    apply hi₀
    simp [h0]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_univ i₀, strictMono_realResolvent_term hT hS hS_sub hx hy hxy hw₀⟩
  by_cases hw : ⟪hT.eigenvectorBasis i, φ⟫_ℂ = 0
  · simp [hw]
  · exact (strictMono_realResolvent_term hT hS hS_sub hx hy hxy hw).le

/-! ### Continuous Riemann-Sphere Extension -/

/-- Continuous Riemann-sphere extension of `hT.vectorResolvent φ` to `OnePoint ℂ`, sending
`∞ ↦ (0 : ℂ)` and active poles in `Complex.ofReal '' hT.activeSpectrum φ` to `∞`. -/
def IsHermitian.vectorResolventOnePoint (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    OnePoint ℂ → OnePoint ℂ :=
  fun x ↦ x.elim ((0 : ℂ) : OnePoint ℂ) fun z : ℂ ↦
    @ite (OnePoint ℂ) (z ∈ Complex.ofReal '' hT.activeSpectrum φ)
      (Classical.propDecidable _) ∞ ↑(hT.vectorResolvent φ z)

/-- Definitional equality for `Matrix.IsHermitian.vectorResolventOnePoint`. -/
theorem IsHermitian.vectorResolventOnePoint_def (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    hT.vectorResolventOnePoint φ = fun x : OnePoint ℂ ↦
      x.elim ((0 : ℂ) : OnePoint ℂ) fun z : ℂ ↦
        @ite (OnePoint ℂ) (z ∈ Complex.ofReal '' hT.activeSpectrum φ)
          (Classical.propDecidable _) ∞ ↑(hT.vectorResolvent φ z) := by
  rfl

/-- The Riemann-sphere vector resolvent maps `∞` to `(0 : ℂ)`. -/
@[simp]
theorem IsHermitian.vectorResolventOnePoint_infty (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) :
    hT.vectorResolventOnePoint φ ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  rfl

/-- Evaluation of `Matrix.IsHermitian.vectorResolventOnePoint` on finite points `z : ℂ`. -/
@[simp]
theorem IsHermitian.vectorResolventOnePoint_coe (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n)
    (z : ℂ) :
    hT.vectorResolventOnePoint φ z =
      @ite (OnePoint ℂ) (z ∈ Complex.ofReal '' hT.activeSpectrum φ)
        (Classical.propDecidable _) ∞ ↑(hT.vectorResolvent φ z) := by
  rfl

/-- A finite point `z : ℂ` is mapped to `∞` by `hT.vectorResolventOnePoint φ` if and only if
`z` lies in the complex image of `hT.activeSpectrum φ`. -/
theorem IsHermitian.vectorResolventOnePoint_coe_eq_top_iff (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) (z : ℂ) :
    hT.vectorResolventOnePoint φ z = ∞ ↔ z ∈ Complex.ofReal '' hT.activeSpectrum φ := by
  rw [vectorResolventOnePoint_coe]
  split_ifs with hz
  · exact iff_of_true rfl hz
  · exact iff_of_false (OnePoint.coe_ne_infty _) hz

private lemma tendsto_finset_sum_complex {ι α : Type*} (s : Finset ι) {f : ι → α → ℂ}
    {l : Filter α} {a : ι → ℂ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma finite_image_activeSpectrum (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    (Complex.ofReal '' hT.activeSpectrum φ).Finite :=
  ((Set.finite_range hT.eigenvalues).subset
    (hT.activeSpectrum_subset_range_eigenvalues φ)).image Complex.ofReal

private lemma tendsto_vectorResolvent_cobounded (hT : T.IsHermitian) (φ : EuclideanSpace ℂ n) :
    Tendsto (hT.vectorResolvent φ) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hzero : (0 : ℂ) = ∑ i : n, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) * 0 := by
    simp
  rw [hzero]
  refine tendsto_finset_sum_complex Finset.univ fun i _ ↦ ?_
  simp_rw [div_eq_mul_inv]
  refine Tendsto.const_mul _ (tendsto_inv₀_cobounded.comp (tendsto_const_sub_cobounded _))

private lemma continuousAt_vectorResolvent_of_notMem (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) {z : ℂ} (hz : z ∉ Complex.ofReal '' hT.activeSpectrum φ) :
    ContinuousAt (hT.vectorResolvent φ) z := by
  rw [ContinuousAt, IsHermitian.vectorResolvent_def]
  refine tendsto_finset_sum_complex Finset.univ fun i _ ↦ ?_
  by_cases hw : ⟪hT.eigenvectorBasis i, φ⟫_ℂ = 0
  · have hconst :
        (fun w : ℂ ↦ ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) /
          ((hT.eigenvalues i : ℂ) - w)) = fun _ ↦ 0 := by
      ext w
      simp [hw]
    rw [hconst, congrFun hconst z]
    exact tendsto_const_nhds
  · have hne : (hT.eigenvalues i : ℂ) - z ≠ 0 := by
      intro h0
      apply hz
      refine ⟨hT.eigenvalues i, ?_, sub_eq_zero.mp h0⟩
      exact (mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ _).mpr ⟨i, rfl, hw⟩
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) hne

private lemma continuousAt_vectorResolventOnePoint_coe_of_mem (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) {z₀ : ℂ} (hz₀ : z₀ ∈ Complex.ofReal '' hT.activeSpectrum φ) :
    ContinuousAt (fun z : ℂ ↦ hT.vectorResolventOnePoint φ z) z₀ := by
  classical
  obtain ⟨lam₀, hlam₀, rfl⟩ := hz₀
  let S_eq : Finset n := Finset.univ.filter fun i ↦ hT.eigenvalues i = lam₀
  let S_ne : Finset n := Finset.univ.filter fun i ↦ hT.eigenvalues i ≠ lam₀
  let c₀ : ℝ := ∑ i ∈ S_eq, ‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2
  let g : ℂ → ℂ := fun z ↦
    ∑ i ∈ S_ne, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((hT.eigenvalues i : ℂ) - z)
  let h : ℂ → ℂ := fun z ↦ (c₀ : ℂ) + ((lam₀ : ℂ) - z) * g z
  let q : ℂ → ℂ := fun z ↦ ((lam₀ : ℂ) - z) / h z
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨i₀, hi₀_eq, hi₀_ne⟩ :=
      (mem_activeSpectrum_iff_exists_eigenvectorBasis hT φ lam₀).mp hlam₀
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, ?_, sq_pos_of_pos (norm_pos_iff.mpr hi₀_ne)⟩
    simp [S_eq, hi₀_eq]
  have hg_cont : ContinuousAt g (lam₀ : ℂ) := by
    rw [ContinuousAt]
    refine tendsto_finset_sum_complex S_ne fun i hi ↦ ?_
    have hne : hT.eigenvalues i ≠ lam₀ := (Finset.mem_filter.mp hi).2
    refine ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) ?_
    exact sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
  have hh_cont : ContinuousAt h (lam₀ : ℂ) :=
    continuousAt_const.add ((continuousAt_const.sub continuousAt_id).mul hg_cont)
  have hh_val : h (lam₀ : ℂ) = (c₀ : ℂ) := by simp [h]
  have hh_ne : h (lam₀ : ℂ) ≠ 0 := by
    rw [hh_val]
    exact Complex.ofReal_ne_zero.mpr hc₀_pos.ne'
  have hq_cont : ContinuousAt q (lam₀ : ℂ) :=
    (continuousAt_const.sub continuousAt_id).div hh_cont hh_ne
  have hq_zero : q (lam₀ : ℂ) = 0 := by simp [q]
  have hdecomp :
      ∀ z : ℂ, z ≠ (lam₀ : ℂ) → hT.vectorResolvent φ z = h z / ((lam₀ : ℂ) - z) := by
    intro z hz
    have hsplit : hT.vectorResolvent φ z =
        (∑ i ∈ S_eq, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) /
          ((hT.eigenvalues i : ℂ) - z)) + g z := by
      rw [IsHermitian.vectorResolvent_apply]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i ↦ hT.eigenvalues i = lam₀) _).symm
    have hsum_eq :
        (∑ i ∈ S_eq, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) /
          ((hT.eigenvalues i : ℂ) - z)) = (c₀ : ℂ) / ((lam₀ : ℂ) - z) := by
      have hcongr :
          (∑ i ∈ S_eq, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) /
            ((hT.eigenvalues i : ℂ) - z)) =
          ∑ i ∈ S_eq, ((‖⟪hT.eigenvectorBasis i, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) / ((lam₀ : ℂ) - z) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, ← Finset.sum_div, Complex.ofReal_sum]
    have hsub_ne : (lam₀ : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
    rw [hsplit, hsum_eq]
    dsimp only [h]
    field_simp [hsub_ne]
  have hothers_closed :
      IsClosed ((Complex.ofReal '' hT.activeSpectrum φ) \ {(lam₀ : ℂ)}) :=
    (finite_image_activeSpectrum hT φ).sdiff.isClosed
  have hnhds_other : ∀ᶠ z in 𝓝 (lam₀ : ℂ),
      z ∉ (Complex.ofReal '' hT.activeSpectrum φ) \ {(lam₀ : ℂ)} :=
    hothers_closed.isOpen_compl.mem_nhds (by simp)
  have hnhds_h : ∀ᶠ z in 𝓝 (lam₀ : ℂ), h z ≠ 0 :=
    hh_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hh_ne)
  have hev : (fun z : ℂ ↦ hT.vectorResolventOnePoint φ z) =ᶠ[𝓝 (lam₀ : ℂ)]
      fun z : ℂ ↦ OnePoint.invChart.symm (q z) := by
    filter_upwards [hnhds_other, hnhds_h] with z hz_other hh_z
    rcases eq_or_ne z (lam₀ : ℂ) with rfl | hz_ne
    · rw [hq_zero, OnePoint.invChart_symm_zero, IsHermitian.vectorResolventOnePoint_coe]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨lam₀, hlam₀, rfl⟩)
    · have hz_not_act : z ∉ Complex.ofReal '' hT.activeSpectrum φ := by
        intro hmem
        exact hz_other ⟨hmem, hz_ne⟩
      have hq_ne : q z ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz_ne.symm) hh_z
      rw [OnePoint.invChart_symm_of_ne_zero hq_ne, IsHermitian.vectorResolventOnePoint_coe,
        ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hz_not_act hmem)), hdecomp z hz_ne]
      have hq_inv : (q z)⁻¹ = h z / ((lam₀ : ℂ) - z) := by
        dsimp only [q]
        rw [inv_div]
      rw [hq_inv]
  refine ContinuousAt.congr ?_ hev.symm
  exact (OnePoint.contMDiff_invChart_symm (𝕜 := ℂ)).continuous.continuousAt.comp hq_cont

/-- The Riemann-sphere vector resolvent `hT.vectorResolventOnePoint φ : OnePoint ℂ → OnePoint ℂ`
is continuous everywhere on `OnePoint ℂ`. -/
theorem IsHermitian.continuous_vectorResolventOnePoint (hT : T.IsHermitian)
    (φ : EuclideanSpace ℂ n) :
    Continuous (hT.vectorResolventOnePoint φ) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', vectorResolventOnePoint_infty]
    have hcomp : Tendsto (fun z : ℂ ↦ ((hT.vectorResolvent φ z : ℂ) : OnePoint ℂ))
        (coclosedCompact ℂ) (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      refine OnePoint.continuous_coe.continuousAt.tendsto.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_vectorResolvent_cobounded hT φ
    refine hcomp.congr' ?_
    have hfin := finite_image_activeSpectrum hT φ
    have hmem : (Complex.ofReal '' hT.activeSpectrum φ)ᶜ ∈ coclosedCompact ℂ :=
      hfin.isCompact.compl_mem_coclosedCompact_of_isClosed hfin.isClosed
    filter_upwards [hmem] with z hz
    rw [Function.comp_apply, vectorResolventOnePoint_coe,
      ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hz hmem))]
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    by_cases hz : z ∈ Complex.ofReal '' hT.activeSpectrum φ
    · exact continuousAt_vectorResolventOnePoint_coe_of_mem hT φ hz
    · have hopen : IsOpen (Complex.ofReal '' hT.activeSpectrum φ)ᶜ :=
        (finite_image_activeSpectrum hT φ).isClosed.isOpen_compl
      have hev : (fun w : ℂ ↦ hT.vectorResolventOnePoint φ w) =ᶠ[𝓝 z]
          fun w : ℂ ↦ ((hT.vectorResolvent φ w : ℂ) : OnePoint ℂ) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        rw [vectorResolventOnePoint_coe,
          ite_eq_right_iff.mpr (fun hmem ↦ False.elim (hw hmem))]
      refine ContinuousAt.congr ?_ hev.symm
      exact OnePoint.continuous_coe.continuousAt.comp
        (continuousAt_vectorResolvent_of_notMem hT φ hz)

end General

/-! ### Positive and Dark-Eigenvalue Witnesses on $K_2$ -/

section Witnesses

private lemma toEuclideanLin_k2_eq_iff (ψ : EuclideanSpace ℂ (Fin 2)) (lam : ℝ) :
    (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).toEuclideanLin ψ = (lam : ℂ) • ψ ↔
      ψ 1 = (lam : ℂ) * ψ 0 ∧ ψ 0 = (lam : ℂ) * ψ 1 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h
    simp only [toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero,
      PiLp.smul_apply, smul_eq_mul] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simp [toLpLin_apply, dotProduct, Fin.sum_univ_two, h0]
    · simp [toLpLin_apply, dotProduct, Fin.sum_univ_two, h1]

private lemma activeSpectrum_k2_subset (hT : (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).IsHermitian)
    (φ : EuclideanSpace ℂ (Fin 2)) :
    hT.activeSpectrum φ ⊆ {-1, 1} := by
  intro lam hlam
  obtain ⟨ψ, hψ, hφψ⟩ := (hT.mem_activeSpectrum_iff φ lam).mp hlam
  obtain ⟨h0, h1⟩ := (toEuclideanLin_k2_eq_iff ψ lam).mp hψ
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  have hsq : (lam : ℂ) ^ 2 - 1 ≠ 0 := by
    intro hzero
    have hmul : ((lam : ℂ) - 1) * ((lam : ℂ) + 1) = 0 := by linear_combination hzero
    rcases mul_eq_zero.mp hmul with hsub | hadd
    · exact hnot.2 (Complex.ofReal_injective (sub_eq_zero.mp hsub))
    · have hneg : (lam : ℂ) = ((-1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        linear_combination hadd
      exact hnot.1 (Complex.ofReal_injective hneg)
  have hψ0 : ψ 0 = 0 := by
    have : ((lam : ℂ) ^ 2 - 1) * ψ 0 = 0 := by
      calc
        ((lam : ℂ) ^ 2 - 1) * ψ 0 = (lam : ℂ) * ((lam : ℂ) * ψ 0) - ψ 0 := by ring
        _ = (lam : ℂ) * ψ 1 - ψ 0 := by rw [← h0]
        _ = ψ 0 - ψ 0 := by rw [← h1]
        _ = 0 := sub_self _
    exact (mul_eq_zero.mp this).resolve_left hsq
  have hψ1 : ψ 1 = 0 := by rw [h0, hψ0, mul_zero]
  have hψ_zero : ψ = 0 := by
    ext i
    fin_cases i <;> simp [hψ0, hψ1]
  exact hφψ (by simp [hψ_zero])

/-- Positive spectral witness on $K_2$: for $T = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
and $\varphi = e_0$, the active spectrum is $\{-1, 1\}$. -/
theorem IsHermitian.activeSpectrum_k2_single
    (hT : (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).IsHermitian) :
    hT.activeSpectrum (EuclideanSpace.single 0 1) = {-1, 1} := by
  refine Set.Subset.antisymm (activeSpectrum_k2_subset hT _) ?_
  intro lam hlam
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hlam
  rcases hlam with rfl | rfl
  · refine ⟨WithLp.toLp 2 ![(1 : ℂ), -1], ?_, ?_⟩
    · rw [toEuclideanLin_k2_eq_iff]
      simp
    · simp [EuclideanSpace.inner_single_left]
  · refine ⟨WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ), ?_, ?_⟩
    · rw [toEuclideanLin_k2_eq_iff]
      simp
    · simp [EuclideanSpace.inner_single_left]

/-- Positive active-eigenvalue witness on $K_2$ for the constant vector $\varphi = (1, 1)$:
$\lambda = 1$ lies in the active spectrum. -/
theorem IsHermitian.one_mem_activeSpectrum_k2_const_one
    (hT : (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).IsHermitian) :
    (1 : ℝ) ∈ hT.activeSpectrum (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ)) := by
  refine ⟨WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ), ?_, ?_⟩
  · rw [toEuclideanLin_k2_eq_iff]
    simp
  · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, map_one, one_mul]
    norm_num

/-- Dark-eigenvalue witness on $K_2$ for the constant vector $\varphi = (1, 1)$:
$\lambda = -1$ is an eigenvalue of $T$ that is inactive (orthogonal to the eigenspace). -/
theorem IsHermitian.neg_one_notMem_activeSpectrum_k2_const_one
    (hT : (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).IsHermitian) :
    (-1 : ℝ) ∉ hT.activeSpectrum (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ)) := by
  rintro ⟨ψ, hψ, hφψ⟩
  obtain ⟨h0, _⟩ := (toEuclideanLin_k2_eq_iff ψ (-1)).mp hψ
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h0
  apply hφψ
  simp [PiLp.inner_apply, Fin.sum_univ_two, h0]

/-- Joint non-vacuity witness showing that the $K_2$ adjacency matrix is Hermitian and exhibits
both full active spectrum $\{-1, 1\}$ at $e_0$ and a dark eigenvalue $-1$ at $(1, 1)$. -/
theorem exists_k2_activeSpectrum_witnesses :
    ∃ (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.IsHermitian),
      T = Matrix.of ![![0, 1], ![1, 0]] ∧
      hT.activeSpectrum (EuclideanSpace.single 0 1) = {-1, 1} ∧
      (1 : ℝ) ∈ hT.activeSpectrum (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ)) ∧
      (-1 : ℝ) ∉ hT.activeSpectrum (WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℂ)) := by
  refine ⟨Matrix.of ![![0, 1], ![1, 0]], ?_, rfl, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact IsHermitian.activeSpectrum_k2_single _
  · exact IsHermitian.one_mem_activeSpectrum_k2_const_one _
  · exact IsHermitian.neg_one_notMem_activeSpectrum_k2_const_one _

end Witnesses

end Matrix
