module

public import PaperLib.Analysis.OrthogonalPolynomials.Bivariate.BlockJacobi
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Moments.CompactDeterminacy

/-!
# Bounded Bivariate Jacobi Operators, Weighted Sequence Spaces, and Density Intertwining

This module develops the functional-analytic and spectral theory of bivariate Jacobi operators
associated to a normalized positive-definite measure $\mu$ on $\Omega \subseteq \mathbb{R}^2$,
following C. F. Dunkl and Y. Xu, *Orthogonal Polynomials of Several Variables*, 2nd ed.,
Cambridge University Press, 2014, Chapter 3, Section 3.4.

When $\Omega \subseteq \mathbb{R}^2$ is bounded, Bessel's inequality on the orthonormal polynomial
blocks $\widetilde{\mathbb{P}}_n$ shows that the symmetric block-tridiagonal orthonormal Jacobi
matrices $\bm{L}_0, \bm{L}_1$ have uniformly bounded block $\ell^2$ norms and therefore define
commuting bounded self-adjoint operators on $\ell^2(\Sigma_n \mathrm{Fin}(n+1); \mathbb{K})$ with
purely real spectra and eigenvalues. Pulling the $\ell^2$ Hilbert structure back along the
block-diagonal Gram square root $\bm{H}^{1/2}$ equips the weighted sequence space
`MeasureTheory.BivMonicJacobiSpace` with a complete inner-product structure on which the monic
block Jacobi matrices $\bm{J}_0, \bm{J}_1$ act boundedly entrywise via `mulSeq` with identical
spectrum and eigenvalues.

When $\Omega$ is compact, multivariate moment determinacy implies that the orthonormal polynomials
form a complete `HilbertBasis` of $L^2(\Omega, \mu; \mathbb{K})$ intertwining coordinate
multiplication with `MeasureTheory.bivOrthonormalJacobiCLM`. Consequently, for any two normalized
positive-definite measures $\mu_1, \mu_2$ on compact $\Omega$ related by an almost-everywhere
positive measurable density $\mathrm{d}\mu_2 = \rho\,\mathrm{d}\mu_1$, the monic Jacobi operators
on `BivMonicJacobiSpace` are unitarily equivalent and isospectral.

## Main declarations

* `MeasureTheory.bivMatrixInner_X_smul_bivOrthonormalOPS_eq_block`,
  `MeasureTheory.bivOrthonormalJacobi_block_bound_of_coord_le`,
  `MeasureTheory.hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded`,
  `MeasureTheory.hasUniformBlockBound_bivOrthonormalJacobi_of_isCompact`: polynomial inner-product
  identification of all blocks of $\bm{L}_i$ and uniform block-norm bounds on bounded domains.
* `MeasureTheory.bivOrthonormalJacobiCLM`, `MeasureTheory.isSelfAdjoint_bivOrthonormalJacobiCLM`,
  `MeasureTheory.bivOrthonormalJacobiCLM_commute`,
  `MeasureTheory.im_eq_zero_of_mem_spectrum_bivOrthonormalJacobiCLM`,
  `MeasureTheory.im_eq_zero_of_hasEigenvalue_bivOrthonormalJacobiCLM`: bounded self-adjoint
  orthonormal Jacobi operators on $\ell^2$.
* `MeasureTheory.MemBivMonicJacobiSpace`, `MeasureTheory.BivMonicJacobiSpace`,
  `MeasureTheory.bivGramSqrtIso`, `MeasureTheory.bivMonicJacobiCLM`,
  `MeasureTheory.coe_bivMonicJacobiCLM_apply`, `MeasureTheory.spectrum_bivMonicJacobiCLM_eq`,
  `MeasureTheory.hasEigenvalue_bivMonicJacobiCLM_iff`,
  `MeasureTheory.hasEigenvalue_bivMonicJacobiCLM_iff_exists_seq`: Gram-weighted Hilbert sequence
  space, unitary $\bm{H}^{1/2}$ isomorphism, and bounded monic Jacobi operators.
* `MeasureTheory.bivOrthonormalBasisLp`, `MeasureTheory.bivOrthonormalHilbertBasis`,
  `MeasureTheory.bivCoordMulCLM`, `MeasureTheory.repr_bivCoordMulCLM_eq_bivOrthonormalJacobiCLM`,
  `MeasureTheory.bivMonicJacobiDensityIso`, `MeasureTheory.bivMonicJacobiDensityIso_conj`,
  `MeasureTheory.spectrum_bivMonicJacobiCLM_eq_of_withDensity`,
  `MeasureTheory.hasEigenvalue_bivMonicJacobiCLM_iff_of_withDensity`: Hilbert-basis completeness on
  compact $\Omega$, coordinate-multiplication intertwining, and unitary equivalence under positive
  density changes.
-/

public section

open scoped Matrix ENNReal NNReal InnerProductSpace

namespace MeasureTheory

open MvPolynomial

/-! ### Part 1: Bounded Self-Adjoint Orthonormal Jacobi Operators on `ℓ²` -/

section OrthonormalJacobiCLM

private lemma totalDegree_X_smul_bivOrthonormalOPS_le (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) (k : ℕ) (r : Fin (k + 1)) :
    (((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) • bivOrthonormalOPS μ Ω k) r 0).totalDegree ≤
      k + 1 := by
  have hdeg := (isOrthonormalBivPolySystem_bivOrthonormalOPS hμ).1.1 k r
  rw [Matrix.smul_apply, smul_eq_mul]
  rcases eq_or_ne (bivOrthonormalOPS μ Ω k r 0) 0 with h0 | hne
  · simp [h0]
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega)

/-- Every `(n, m)` block of the orthonormal block Jacobi matrix $\bm{L}_i$ equals the polynomial
matrix pairing $\langle X_i \widetilde{\mathbb{P}}_n, \widetilde{\mathbb{P}}_m^{\top} \rangle$. -/
theorem bivMatrixInner_X_smul_bivOrthonormalOPS_eq_block {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (i : Fin 2) (n m : ℕ) :
    bivMatrixInner μ Ω ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) • bivOrthonormalOPS μ Ω n)
      (bivOrthonormalOPS μ Ω m)ᵀ = (bivOrthonormalJacobi μ Ω i).block n m := by
  have hOPS := (isOrthonormalBivPolySystem_bivOrthonormalOPS hμ).isBivOrthogonalPolySystem
  rcases eq_or_ne m n with rfl | h₁
  · rw [block_bivOrthonormalJacobi_self, bivOrthonormalRecurrenceB_def]
  · rcases eq_or_ne m (n + 1) with rfl | h₂
    · rw [block_bivOrthonormalJacobi_succ_right, bivOrthonormalRecurrenceA_def]
    · rcases eq_or_ne n (m + 1) with rfl | h₃
      · rw [block_bivOrthonormalJacobi_succ_left, bivOrthonormalRecurrenceA_def,
          bivMatrixInner_transpose, Matrix.transpose_transpose, Matrix.transpose_smul,
          ← bivMatrixInner_X_smul_comm]
      · rw [block_bivOrthonormalJacobi_eq_zero μ Ω i h₁ h₂ h₃]
        rcases lt_or_gt_of_ne h₁ with hmn | hnm
        · rw [bivMatrixInner_X_smul_comm, ← Matrix.transpose_smul]
          exact hOPS.bivMatrixInner_eq_zero_of_totalDegree_lt_right hμ fun r ↦
            (totalDegree_X_smul_bivOrthonormalOPS_le μ Ω hμ i m r).trans_lt (by omega)
        · exact hOPS.bivMatrixInner_eq_zero_of_totalDegree_lt_left hμ fun r ↦
            (totalDegree_X_smul_bivOrthonormalOPS_le μ Ω hμ i n r).trans_lt (by omega)

private lemma bivPolyInner_bivOrthonormalOPS_self {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) (k : ℕ) (r s : Fin (k + 1)) :
    bivPolyInner μ Ω (bivOrthonormalOPS μ Ω k r 0) (bivOrthonormalOPS μ Ω k s 0) =
      if r = s then 1 else 0 := by
  have hentry := congr_arg (fun M ↦ M r s)
    ((isOrthonormalBivPolySystem_iff.mp (isOrthonormalBivPolySystem_bivOrthonormalOPS hμ)).2.2 k)
  rwa [bivMatrixInner_apply_eq_sum hμ, Fin.sum_univ_one, Matrix.transpose_apply,
    Matrix.one_apply] at hentry

private lemma bivPolyInner_sum_smul_bivOrthonormalOPS {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) (k : ℕ) (v w : Fin (k + 1) → ℝ) :
    bivPolyInner μ Ω (∑ r : Fin (k + 1), v r • bivOrthonormalOPS μ Ω k r 0)
      (∑ s : Fin (k + 1), w s • bivOrthonormalOPS μ Ω k s 0) =
      ∑ r : Fin (k + 1), v r * w r := by
  rw [bivPolyInner_sum_left hμ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bivPolyInner_sum_right hμ, Finset.sum_eq_single r]
  · rw [bivPolyInner_smul_left, bivPolyInner_smul_right,
      bivPolyInner_bivOrthonormalOPS_self hμ k r r, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      mul_one]
  · intro s _ hsr
    rw [bivPolyInner_smul_left, bivPolyInner_smul_right,
      bivPolyInner_bivOrthonormalOPS_self hμ k r s, ite_eq_right_iff.mpr fun h ↦ absurd h hsr.symm,
      mul_zero, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma ae_restrict_coord_abs_le {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {R : ℝ}
    (hR : ∀ z ∈ Ω, |z.1| ≤ R ∧ |z.2| ≤ R) :
    ∀ᵐ z ∂μ.restrict Ω, |z.1| ≤ R ∧ |z.2| ≤ R := by
  let B : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hsub : Ω ⊆ B := fun z hz ↦ ⟨abs_le.mp (hR z hz).1, abs_le.mp (hR z hz).2⟩
  have hdisj : Bᶜ ∩ Ω = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzB, hzΩ⟩ ↦ hzB (hsub hzΩ)
  have hcompl : (μ.restrict Ω) Bᶜ = 0 := by
    rw [Measure.restrict_apply hB_meas.compl, hdisj, measure_empty]
  filter_upwards [ae_iff.mpr hcompl] with z hz
  exact ⟨abs_le.mpr hz.1, abs_le.mpr hz.2⟩

/-- Bessel block-norm inequality for the orthonormal block Jacobi matrix $\bm{L}_i$: if
$|x| \le R$ and $|y| \le R$ for all $(x, y) \in \Omega$, then every block $(\bm{L}_i)_{n, m}$ has
Euclidean operator norm at most $R$. -/
theorem bivOrthonormalJacobi_block_bound_of_coord_le {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : ∀ z ∈ Ω, |z.1| ≤ R ∧ |z.2| ≤ R) (i : Fin 2) (n m : ℕ) (x : Fin (m + 1) → ℝ) :
    ∑ r : Fin (n + 1), (∑ j : Fin (m + 1), (bivOrthonormalJacobi μ Ω i).block n m r j * x j) ^ 2 ≤
      R ^ 2 * ∑ j : Fin (m + 1), x j ^ 2 := by
  let Ptilde := bivOrthonormalOPS μ Ω
  let q : MvPolynomial (Fin 2) ℝ := ∑ j : Fin (m + 1), x j • Ptilde m j 0
  let c : Fin (n + 1) → ℝ := fun r ↦
    ∑ j : Fin (m + 1), (bivOrthonormalJacobi μ Ω i).block n m r j * x j
  let proj : MvPolynomial (Fin 2) ℝ := ∑ r : Fin (n + 1), c r • Ptilde n r 0
  have hXq_inner (r : Fin (n + 1)) :
      bivPolyInner μ Ω ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q) (Ptilde n r 0) = c r := by
    dsimp only [q, c]
    rw [Finset.mul_sum, bivPolyInner_sum_left hμ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, bivPolyInner_smul_left, bivPolyInner_X_mul_comm, bivPolyInner_comm]
    have hblk := congr_arg (fun M ↦ M r j)
      (bivMatrixInner_X_smul_bivOrthonormalOPS_eq_block hμ i n m)
    rw [bivMatrixInner_apply_eq_sum hμ, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply] at hblk
    rw [hblk, mul_comm]
  have hproj_norm : bivPolyInner μ Ω proj proj = ∑ r : Fin (n + 1), (c r) ^ 2 := by
    simpa only [sq] using bivPolyInner_sum_smul_bivOrthonormalOPS hμ n c c
  have hcross : bivPolyInner μ Ω ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q) proj =
      ∑ r : Fin (n + 1), (c r) ^ 2 := by
    dsimp only [proj]; rw [bivPolyInner_sum_right hμ]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [bivPolyInner_smul_right, hXq_inner r, sq]
  have hbessel : ∑ r : Fin (n + 1), (c r) ^ 2 ≤
      bivPolyInner μ Ω ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q)
        ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q) := by
    have hnonneg := bivPolyInner_self_nonneg μ Ω
      ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q - proj)
    rw [bivPolyInner_sub_left hμ, bivPolyInner_sub_right hμ, bivPolyInner_sub_right hμ,
      bivPolyInner_comm μ Ω proj, hcross, hproj_norm] at hnonneg
    linarith
  have hdom : bivPolyInner μ Ω ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q)
      ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * q) ≤ R ^ 2 * bivPolyInner μ Ω q q := by
    rw [bivPolyInner_def, bivPolyInner_def, ← integral_const_mul]
    refine integral_mono_ae (integrableOn_bivEval_mul hμ _ _)
      ((integrableOn_bivEval_mul hμ q q).const_mul (R ^ 2)) ?_
    filter_upwards [ae_restrict_coord_abs_le hR] with z hz
    rw [bivEval_mul]
    have hxi : |bivEval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) z| ≤ R := by
      fin_cases i <;> [simpa [bivEval_X_zero] using hz.1; simpa [bivEval_X_one] using hz.2]
    have hxi_sq : (bivEval (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) z) ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr ((abs_of_nonneg hR₀).symm ▸ hxi)
    nlinarith [sq_nonneg (bivEval q z)]
  have hq_norm : bivPolyInner μ Ω q q = ∑ j : Fin (m + 1), (x j) ^ 2 := by
    simpa only [sq] using bivPolyInner_sum_smul_bivOrthonormalOPS hμ m x x
  exact hbessel.trans (hq_norm ▸ hdom)

/-- Every orthonormal block Jacobi matrix $\bm{L}_i$ has uniformly bounded block norms when
$\Omega \subseteq \mathbb{R}^2$ is bounded. -/
theorem hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    (bivOrthonormalJacobi μ Ω i).HasUniformBlockBound := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine ⟨max C 0, le_max_right C 0, fun n m x ↦
    bivOrthonormalJacobi_block_bound_of_coord_le hμ (le_max_right C 0) (fun z hz ↦ ?_) i n m x⟩
  have hz_norm : ‖z‖ ≤ max C 0 := (hC z hz).trans (le_max_left C 0)
  exact ⟨(Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans hz_norm,
    (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans hz_norm⟩

/-- Every orthonormal block Jacobi matrix $\bm{L}_i$ has uniformly bounded block norms when
$\Omega \subseteq \mathbb{R}^2$ is compact. -/
theorem hasUniformBlockBound_bivOrthonormalJacobi_of_isCompact {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω) (i : Fin 2) :
    (bivOrthonormalJacobi μ Ω i).HasUniformBlockBound :=
  hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hΩ.isBounded i

/-- Bounded $\mathbb{K}$-linear orthonormal Jacobi operator $\bm{L}_i$ on
$\ell^2(\Sigma_n \mathrm{Fin}(n+1); \mathbb{K})$ for a bounded domain $\Omega$. -/
noncomputable def bivOrthonormalJacobiCLM (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2 →L[𝕜]
      lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2 :=
  (bivOrthonormalJacobi μ Ω i).toLpCLM 𝕜
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd i)

/-- Definitional expansion of `MeasureTheory.bivOrthonormalJacobiCLM`. -/
theorem bivOrthonormalJacobiCLM_def (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    bivOrthonormalJacobiCLM 𝕜 hμ hbdd i = (bivOrthonormalJacobi μ Ω i).toLpCLM 𝕜
      (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd i) := by rfl

@[simp, grind =]
theorem bivOrthonormalJacobiCLM_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (ψ : lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2) (u : Sigma (fun n ↦ Fin (n + 1))) :
    (bivOrthonormalJacobiCLM 𝕜 hμ hbdd i ψ) u = (bivOrthonormalJacobi μ Ω i).mulSeq ψ u := by rfl

/-- Self-adjointness of the bounded orthonormal Jacobi operator on $\ell^2$. -/
theorem isSelfAdjoint_bivOrthonormalJacobiCLM (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    IsSelfAdjoint (bivOrthonormalJacobiCLM 𝕜 hμ hbdd i) :=
  Matrix.BlockBanded.isSelfAdjoint_toLpCLM 𝕜
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd i)
    (transpose_bivOrthonormalJacobi μ Ω i)

/-- Commutativity of the two bounded orthonormal Jacobi operators on $\ell^2$. -/
theorem bivOrthonormalJacobiCLM_commute (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) :
    Commute (bivOrthonormalJacobiCLM 𝕜 hμ hbdd 0) (bivOrthonormalJacobiCLM 𝕜 hμ hbdd 1) :=
  Matrix.BlockBanded.toLpCLM_commute_of_commute 𝕜
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd 0)
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd 1)
    (bivOrthonormalJacobi_comm hμ)

/-- Every element of the complex spectrum of `bivOrthonormalJacobiCLM` is real. -/
theorem im_eq_zero_of_mem_spectrum_bivOrthonormalJacobiCLM {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    {z : ℂ} (hz : z ∈ spectrum ℂ (bivOrthonormalJacobiCLM ℂ hμ hbdd i)) : z.im = 0 :=
  Matrix.BlockBanded.im_eq_zero_of_mem_spectrum_toLpCLM
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd i)
    (transpose_bivOrthonormalJacobi μ Ω i) hz

/-- Every complex eigenvalue of `bivOrthonormalJacobiCLM` is real. -/
theorem im_eq_zero_of_hasEigenvalue_bivOrthonormalJacobiCLM {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    {z : ℂ} (hz : Module.End.HasEigenvalue (bivOrthonormalJacobiCLM ℂ hμ hbdd i).toLinearMap z) :
    z.im = 0 :=
  Matrix.BlockBanded.im_eq_zero_of_hasEigenvalue_toLpCLM
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded hμ hbdd i)
    (transpose_bivOrthonormalJacobi μ Ω i) hz

end OrthonormalJacobiCLM

/-! ### Part 2: Gram-Weighted Hilbert Space `BivMonicJacobiSpace` & Bounded `bivMonicJacobiCLM` -/

section MonicJacobiSpace

private noncomputable def bivGramInvSqrtOrOne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ := by
  classical
  exact if IsPosDefBivMeasure μ Ω then bivGramInvSqrtBlockDiag μ Ω else 1

private noncomputable def bivGramSqrtOrOne (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Matrix.BlockBanded (fun n ↦ Fin (n + 1)) ℝ := by
  classical
  exact if IsPosDefBivMeasure μ Ω then bivGramSqrtBlockDiag μ Ω else 1

private lemma bivGramInvSqrtOrOne_of_posDef {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramInvSqrtOrOne μ Ω = bivGramInvSqrtBlockDiag μ Ω := by
  dsimp only [bivGramInvSqrtOrOne]; split_ifs; rfl

private lemma bivGramSqrtOrOne_of_posDef {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) :
    bivGramSqrtOrOne μ Ω = bivGramSqrtBlockDiag μ Ω := by
  dsimp only [bivGramSqrtOrOne]; split_ifs; rfl

private lemma bivGramSqrtOrOne_mul_inv (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramSqrtOrOne μ Ω * bivGramInvSqrtOrOne μ Ω = 1 := by
  dsimp only [bivGramSqrtOrOne, bivGramInvSqrtOrOne]
  split_ifs with hμ
  · exact bivGramSqrtBlockDiag_mul_inv hμ
  · exact mul_one 1

private lemma bivGramInvSqrtOrOne_mul (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    bivGramInvSqrtOrOne μ Ω * bivGramSqrtOrOne μ Ω = 1 := by
  dsimp only [bivGramSqrtOrOne, bivGramInvSqrtOrOne]
  split_ifs with hμ
  · exact bivGramInvSqrtBlockDiag_mul hμ
  · exact mul_one 1

/-- Membership predicate for the Gram-weighted sequence space $\ell^2(\bm{H}^{-1})$: for a
normalized positive-definite measure $\mu$ on $\Omega$, a sequence $\psi$ belongs to
`MemBivMonicJacobiSpace 𝕜 μ Ω` if and only if $\bm{H}^{-1/2} \psi \in \ell^2$. -/
def MemBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ))
    (ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜) : Prop :=
  Memℓp ((bivGramInvSqrtOrOne μ Ω).mulSeq ψ) 2

/-- Explicit characterization of `MemBivMonicJacobiSpace` for a positive-definite bivariate
measure via `bivGramInvSqrtBlockDiag`. -/
@[grind =]
theorem memBivMonicJacobiSpace_iff (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω)
    {ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜} :
    MemBivMonicJacobiSpace 𝕜 μ Ω ψ ↔ Memℓp ((bivGramInvSqrtBlockDiag μ Ω).mulSeq ψ) 2 := by
  dsimp only [MemBivMonicJacobiSpace]; rw [bivGramInvSqrtOrOne_of_posDef hμ]

/-- The zero sequence belongs to `MemBivMonicJacobiSpace`. -/
theorem memBivMonicJacobiSpace_zero (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) : MemBivMonicJacobiSpace 𝕜 μ Ω 0 := by
  dsimp only [MemBivMonicJacobiSpace]; rw [Matrix.BlockBanded.mulSeq_zero_right]; exact zero_memℓp

/-- Closure of `MemBivMonicJacobiSpace` under addition. -/
theorem MemBivMonicJacobiSpace.add {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} {φ ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜}
    (hφ : MemBivMonicJacobiSpace 𝕜 μ Ω φ) (hψ : MemBivMonicJacobiSpace 𝕜 μ Ω ψ) :
    MemBivMonicJacobiSpace 𝕜 μ Ω (φ + ψ) := by
  dsimp only [MemBivMonicJacobiSpace] at hφ hψ ⊢
  rw [Matrix.BlockBanded.mulSeq_add_right]; exact hφ.add hψ

/-- Closure of `MemBivMonicJacobiSpace` under scalar multiplication. -/
theorem MemBivMonicJacobiSpace.smul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (c : 𝕜) {ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜}
    (hψ : MemBivMonicJacobiSpace 𝕜 μ Ω ψ) : MemBivMonicJacobiSpace 𝕜 μ Ω (c • ψ) := by
  dsimp only [MemBivMonicJacobiSpace] at hψ ⊢
  rw [Matrix.BlockBanded.mulSeq_smul_right]; exact hψ.const_smul c

/-- Closure of `MemBivMonicJacobiSpace` under negation. -/
theorem MemBivMonicJacobiSpace.neg {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} {ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜}
    (hψ : MemBivMonicJacobiSpace 𝕜 μ Ω ψ) : MemBivMonicJacobiSpace 𝕜 μ Ω (-ψ) := by
  simpa using hψ.smul (-1 : 𝕜)

/-- Closure of `MemBivMonicJacobiSpace` under subtraction. -/
theorem MemBivMonicJacobiSpace.sub {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} {φ ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜}
    (hφ : MemBivMonicJacobiSpace 𝕜 μ Ω φ) (hψ : MemBivMonicJacobiSpace 𝕜 μ Ω ψ) :
    MemBivMonicJacobiSpace 𝕜 μ Ω (φ - ψ) :=
  sub_eq_add_neg φ ψ ▸ hφ.add hψ.neg

/-- Gram-weighted sequence Hilbert space $\ell^2(\bm{H}^{-1}; \mathbb{K})$ consisting of all
sequences $\psi : \Sigma_n \mathrm{Fin}(n+1) \to \mathbb{K}$ satisfying
`MemBivMonicJacobiSpace 𝕜 μ Ω ψ`, equipped with the inner product pulled back from $\ell^2$ along
$\bm{H}^{-1/2}$. -/
structure BivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) where
  /-- Underlying scalar sequence on `Sigma (fun n ↦ Fin (n + 1))`. -/
  val : Sigma (fun n ↦ Fin (n + 1)) → 𝕜
  /-- Proof that the sequence belongs to `MemBivMonicJacobiSpace 𝕜 μ Ω`. -/
  property : MemBivMonicJacobiSpace 𝕜 μ Ω val

instance instFunLikeBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) :
    FunLike (BivMonicJacobiSpace 𝕜 μ Ω) (Sigma (fun n ↦ Fin (n + 1))) 𝕜 where
  coe ψ := ψ.val
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext]
theorem BivMonicJacobiSpace.ext {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} {φ ψ : BivMonicJacobiSpace 𝕜 μ Ω} (h : ∀ u, φ u = ψ u) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_mk {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜)
    (hψ : MemBivMonicJacobiSpace 𝕜 μ Ω ψ) :
    ⇑(⟨ψ, hψ⟩ : BivMonicJacobiSpace 𝕜 μ Ω) = ψ := by rfl

@[simp]
theorem BivMonicJacobiSpace.val_eq_coe {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (ψ : BivMonicJacobiSpace 𝕜 μ Ω) : ψ.val = ⇑ψ := by rfl

/-- Every element of `BivMonicJacobiSpace 𝕜 μ Ω` satisfies `MemBivMonicJacobiSpace 𝕜 μ Ω`. -/
theorem BivMonicJacobiSpace.mem {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    MemBivMonicJacobiSpace 𝕜 μ Ω ⇑ψ := ψ.property

/-- Canonical Gram-normalized $\ell^2$ coordinate sequence $\bm{H}^{-1/2} \psi \in \ell^2$ of an
element $\psi \in \mathrm{BivMonicJacobiSpace}\,\mathbb{K}\,\mu\,\Omega$. -/
noncomputable def BivMonicJacobiSpace.toLp {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2 :=
  ⟨(bivGramInvSqrtOrOne μ Ω).mulSeq ⇑ψ, ψ.property⟩

private lemma toLp_injective (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    Function.Injective (BivMonicJacobiSpace.toLp (𝕜 := 𝕜) (μ := μ) (Ω := Ω)) := by
  intro φ ψ h
  dsimp only [BivMonicJacobiSpace.toLp] at h
  have hmul := congr_arg (bivGramSqrtOrOne μ Ω).mulSeq (congr_arg Subtype.val h)
  rw [← Matrix.BlockBanded.mulSeq_mul, ← Matrix.BlockBanded.mulSeq_mul,
    bivGramSqrtOrOne_mul_inv, Matrix.BlockBanded.mulSeq_one,
    Matrix.BlockBanded.mulSeq_one] at hmul
  exact BivMonicJacobiSpace.ext (congr_fun hmul)

private lemma toLp_add {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (φ ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    BivMonicJacobiSpace.toLp (⟨⇑φ + ⇑ψ, φ.property.add ψ.property⟩ :
      BivMonicJacobiSpace 𝕜 μ Ω) = φ.toLp + ψ.toLp :=
  lp.ext ((bivGramInvSqrtOrOne μ Ω).mulSeq_add_right ⇑φ ⇑ψ)

private lemma toLp_smul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (c : 𝕜) (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    BivMonicJacobiSpace.toLp (⟨c • ⇑ψ, ψ.property.smul c⟩ :
      BivMonicJacobiSpace 𝕜 μ Ω) = c • ψ.toLp :=
  lp.ext ((bivGramInvSqrtOrOne μ Ω).mulSeq_smul_right c ⇑ψ)

private lemma toLp_neg {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    BivMonicJacobiSpace.toLp (⟨-⇑ψ, ψ.property.neg⟩ : BivMonicJacobiSpace 𝕜 μ Ω) = -ψ.toLp := by
  have hneg : (⟨-⇑ψ, ψ.property.neg⟩ : BivMonicJacobiSpace 𝕜 μ Ω) =
      ⟨(-1 : 𝕜) • ⇑ψ, ψ.property.smul (-1 : 𝕜)⟩ := by
    ext u; exact (neg_one_smul 𝕜 (ψ u)).symm
  rw [hneg, toLp_smul, neg_one_smul]

noncomputable instance instNormedAddCommGroupBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    NormedAddCommGroup (BivMonicJacobiSpace 𝕜 μ Ω) where
  zero := ⟨0, memBivMonicJacobiSpace_zero 𝕜 μ Ω⟩
  add φ ψ := ⟨⇑φ + ⇑ψ, φ.property.add ψ.property⟩
  neg ψ := ⟨-⇑ψ, ψ.property.neg⟩
  sub φ ψ := ⟨⇑φ - ⇑ψ, φ.property.sub ψ.property⟩
  nsmul n ψ := ⟨n • ⇑ψ, by rw [← Nat.cast_smul_eq_nsmul 𝕜]; exact ψ.property.smul (n : 𝕜)⟩
  zsmul z ψ := ⟨z • ⇑ψ, by rw [← Int.cast_smul_eq_zsmul 𝕜]; exact ψ.property.smul (z : 𝕜)⟩
  add_assoc _ _ _ := by exact BivMonicJacobiSpace.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := by exact BivMonicJacobiSpace.ext fun _ ↦ zero_add _
  add_zero _ := by exact BivMonicJacobiSpace.ext fun _ ↦ add_zero _
  add_comm _ _ := by exact BivMonicJacobiSpace.ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := by exact BivMonicJacobiSpace.ext fun _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := by exact BivMonicJacobiSpace.ext fun _ ↦ zero_smul ℕ _
  nsmul_succ n _ := by exact BivMonicJacobiSpace.ext fun _ ↦ succ_nsmul _ n
  zsmul_zero' _ := by exact BivMonicJacobiSpace.ext fun _ ↦ zero_smul ℤ _
  zsmul_succ' n _ := by exact BivMonicJacobiSpace.ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by exact BivMonicJacobiSpace.ext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by exact BivMonicJacobiSpace.ext fun _ ↦ neg_add_cancel _
  norm ψ := ‖ψ.toLp‖
  dist φ ψ := ‖φ.toLp - ψ.toLp‖
  dist_self ψ := by simp
  dist_comm φ ψ := by exact norm_sub_rev φ.toLp ψ.toLp
  dist_triangle φ ψ χ := by exact norm_sub_le_norm_sub_add_norm_sub φ.toLp ψ.toLp χ.toLp
  eq_of_dist_eq_zero {φ ψ} h := by
    exact toLp_injective 𝕜 μ Ω (sub_eq_zero.mp (norm_eq_zero.mp h))
  dist_eq φ ψ := by
    let negφ : BivMonicJacobiSpace 𝕜 μ Ω := ⟨-⇑φ, φ.property.neg⟩
    change ‖φ.toLp - ψ.toLp‖ = ‖(⟨⇑negφ + ⇑ψ, negφ.property.add ψ.property⟩ :
      BivMonicJacobiSpace 𝕜 μ Ω).toLp‖
    rw [toLp_add negφ ψ, toLp_neg φ, norm_sub_rev, sub_eq_add_neg, add_comm]

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_zero (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) : ⇑(0 : BivMonicJacobiSpace 𝕜 μ Ω) = 0 := by rfl

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_add {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (φ ψ : BivMonicJacobiSpace 𝕜 μ Ω) : ⇑(φ + ψ) = ⇑φ + ⇑ψ := by rfl

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_neg {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (ψ : BivMonicJacobiSpace 𝕜 μ Ω) : ⇑(-ψ) = -⇑ψ := by rfl

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_sub {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (φ ψ : BivMonicJacobiSpace 𝕜 μ Ω) : ⇑(φ - ψ) = ⇑φ - ⇑ψ := by rfl

noncomputable instance instInnerBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) : Inner 𝕜 (BivMonicJacobiSpace 𝕜 μ Ω) where
  inner φ ψ := ⟪φ.toLp, ψ.toLp⟫_𝕜

noncomputable instance instInnerProductSpaceBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure (ℝ × ℝ)) (Ω : Set (ℝ × ℝ)) :
    InnerProductSpace 𝕜 (BivMonicJacobiSpace 𝕜 μ Ω) where
  smul c ψ := ⟨c • ⇑ψ, ψ.property.smul c⟩
  one_smul ψ := by exact BivMonicJacobiSpace.ext fun u ↦ one_smul 𝕜 (ψ u)
  mul_smul a b ψ := by exact BivMonicJacobiSpace.ext fun u ↦ mul_smul a b (ψ u)
  smul_zero c := by exact BivMonicJacobiSpace.ext fun _ ↦ smul_zero c
  smul_add c φ ψ := by exact BivMonicJacobiSpace.ext fun u ↦ smul_add c (φ u) (ψ u)
  add_smul a b ψ := by exact BivMonicJacobiSpace.ext fun u ↦ add_smul a b (ψ u)
  zero_smul ψ := by exact BivMonicJacobiSpace.ext fun u ↦ zero_smul 𝕜 (ψ u)
  norm_smul_le c ψ := by
    change ‖BivMonicJacobiSpace.toLp ⟨c • ⇑ψ, ψ.property.smul c⟩‖ ≤ ‖c‖ * ‖ψ.toLp‖
    rw [toLp_smul]; exact norm_smul_le c ψ.toLp
  norm_sq_eq_re_inner ψ := by exact norm_sq_eq_re_inner ψ.toLp
  conj_inner_symm φ ψ := by exact inner_conj_symm φ.toLp ψ.toLp
  add_left φ ψ χ := by
    change ⟪BivMonicJacobiSpace.toLp ⟨⇑φ + ⇑ψ, φ.property.add ψ.property⟩, χ.toLp⟫_𝕜 =
      ⟪φ.toLp, χ.toLp⟫_𝕜 + ⟪ψ.toLp, χ.toLp⟫_𝕜
    rw [toLp_add, inner_add_left]
  smul_left φ ψ c := by
    change ⟪BivMonicJacobiSpace.toLp ⟨c • ⇑φ, φ.property.smul c⟩, ψ.toLp⟫_𝕜 =
      starRingEnd 𝕜 c * ⟪φ.toLp, ψ.toLp⟫_𝕜
    rw [toLp_smul, inner_smul_left]

@[simp, grind =]
theorem BivMonicJacobiSpace.coe_smul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (c : 𝕜) (ψ : BivMonicJacobiSpace 𝕜 μ Ω) : ⇑(c • ψ) = c • ⇑ψ := by rfl

/-- Unitary `LinearIsometryEquiv` $\bm{H}^{1/2} : \ell^2(\Sigma_n \mathrm{Fin}(n+1); \mathbb{K})
\simeq_{\ell i} \mathrm{BivMonicJacobiSpace}\,\mathbb{K}\,\mu\,\Omega$. -/
noncomputable def bivGramSqrtIso (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) :
    lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2 ≃ₗᵢ[𝕜] BivMonicJacobiSpace 𝕜 μ Ω where
  toFun φ := ⟨(bivGramSqrtOrOne μ Ω).mulSeq ⇑φ, by
    dsimp only [MemBivMonicJacobiSpace]
    rw [← Matrix.BlockBanded.mulSeq_mul, bivGramInvSqrtOrOne_mul, Matrix.BlockBanded.mulSeq_one]
    exact φ.property⟩
  map_add' φ ψ := BivMonicJacobiSpace.ext <|
    congr_fun ((bivGramSqrtOrOne μ Ω).mulSeq_add_right ⇑φ ⇑ψ)
  map_smul' c ψ := BivMonicJacobiSpace.ext <|
    congr_fun ((bivGramSqrtOrOne μ Ω).mulSeq_smul_right c ⇑ψ)
  invFun := BivMonicJacobiSpace.toLp
  left_inv φ := lp.ext (by
    change (bivGramInvSqrtOrOne μ Ω).mulSeq ((bivGramSqrtOrOne μ Ω).mulSeq ⇑φ) = ⇑φ
    rw [← Matrix.BlockBanded.mulSeq_mul, bivGramInvSqrtOrOne_mul, Matrix.BlockBanded.mulSeq_one])
  right_inv ψ := BivMonicJacobiSpace.ext <| congr_fun (by
    change (bivGramSqrtOrOne μ Ω).mulSeq ((bivGramInvSqrtOrOne μ Ω).mulSeq ⇑ψ) = ⇑ψ
    rw [← Matrix.BlockBanded.mulSeq_mul, bivGramSqrtOrOne_mul_inv, Matrix.BlockBanded.mulSeq_one])
  norm_map' φ := by
    change ‖(⟨(bivGramInvSqrtOrOne μ Ω).mulSeq ((bivGramSqrtOrOne μ Ω).mulSeq ⇑φ), _⟩ :
      lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2)‖ = ‖φ‖
    congr 1
    exact lp.ext (by
      change (bivGramInvSqrtOrOne μ Ω).mulSeq ((bivGramSqrtOrOne μ Ω).mulSeq ⇑φ) = ⇑φ
      rw [← Matrix.BlockBanded.mulSeq_mul, bivGramInvSqrtOrOne_mul,
        Matrix.BlockBanded.mulSeq_one])

instance instCompleteSpaceBivMonicJacobiSpace (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    (Ω : Set (ℝ × ℝ)) : CompleteSpace (BivMonicJacobiSpace 𝕜 μ Ω) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e := bivGramSqrtIso 𝕜 μ Ω
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (e.symm.isometry.lipschitzWith.cauchySeq_comp hu)
  exact ⟨e x, by simpa only [Function.comp_def, e.apply_symm_apply] using
    (e.continuous.tendsto x).comp hx⟩

/-- Entrywise action of `bivGramSqrtIso` via `bivGramSqrtBlockDiag`. -/
@[grind =]
theorem coe_bivGramSqrtIso_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω)
    (φ : lp (fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2) :
    ⇑(bivGramSqrtIso 𝕜 μ Ω φ) = (bivGramSqrtBlockDiag μ Ω).mulSeq ⇑φ := by
  change (bivGramSqrtOrOne μ Ω).mulSeq ⇑φ = (bivGramSqrtBlockDiag μ Ω).mulSeq ⇑φ
  rw [bivGramSqrtOrOne_of_posDef hμ]

/-- Entrywise action of `(bivGramSqrtIso 𝕜 μ Ω).symm` via `bivGramInvSqrtBlockDiag`. -/
@[grind =]
theorem coe_bivGramSqrtIso_symm_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω)
    (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    ⇑((bivGramSqrtIso 𝕜 μ Ω).symm ψ) = (bivGramInvSqrtBlockDiag μ Ω).mulSeq ⇑ψ := by
  change (bivGramInvSqrtOrOne μ Ω).mulSeq ⇑ψ = (bivGramInvSqrtBlockDiag μ Ω).mulSeq ⇑ψ
  rw [bivGramInvSqrtOrOne_of_posDef hμ]

/-- Bounded $\mathbb{K}$-linear monic Jacobi operator $\bm{J}_i$ on
`BivMonicJacobiSpace 𝕜 μ Ω` for a bounded domain $\Omega$, conjugate to
`bivOrthonormalJacobiCLM` via `bivGramSqrtIso`. -/
noncomputable def bivMonicJacobiCLM (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    BivMonicJacobiSpace 𝕜 μ Ω →L[𝕜] BivMonicJacobiSpace 𝕜 μ Ω :=
  (bivGramSqrtIso 𝕜 μ Ω).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    bivOrthonormalJacobiCLM 𝕜 hμ hbdd i ∘L
    (bivGramSqrtIso 𝕜 μ Ω).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional expansion of `MeasureTheory.bivMonicJacobiCLM`. -/
theorem bivMonicJacobiCLM_def (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    bivMonicJacobiCLM 𝕜 hμ hbdd i =
      (bivGramSqrtIso 𝕜 μ Ω).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bivOrthonormalJacobiCLM 𝕜 hμ hbdd i ∘L
        (bivGramSqrtIso 𝕜 μ Ω).symm.toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Conjugation formula for applying `MeasureTheory.bivMonicJacobiCLM` to a vector. -/
theorem bivMonicJacobiCLM_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    bivMonicJacobiCLM 𝕜 hμ hbdd i ψ =
      bivGramSqrtIso 𝕜 μ Ω
        (bivOrthonormalJacobiCLM 𝕜 hμ hbdd i ((bivGramSqrtIso 𝕜 μ Ω).symm ψ)) := by rfl

/-- Entrywise action of `bivMonicJacobiCLM`: on every sequence $\psi \in
\mathrm{BivMonicJacobiSpace}\,\mathbb{K}\,\mu\,\Omega$, `bivMonicJacobiCLM` acts literally as
`(bivMonicJacobi μ Ω i).mulSeq ⇑ψ`. -/
@[simp, grind =]
theorem coe_bivMonicJacobiCLM_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (ψ : BivMonicJacobiSpace 𝕜 μ Ω) :
    ⇑(bivMonicJacobiCLM 𝕜 hμ hbdd i ψ) = (bivMonicJacobi μ Ω i).mulSeq ⇑ψ := by
  rw [bivMonicJacobiCLM_apply, coe_bivGramSqrtIso_apply 𝕜 hμ]
  have hL : ⇑(bivOrthonormalJacobiCLM 𝕜 hμ hbdd i ((bivGramSqrtIso 𝕜 μ Ω).symm ψ)) =
      (bivOrthonormalJacobi μ Ω i).mulSeq ((bivGramInvSqrtBlockDiag μ Ω).mulSeq ⇑ψ) := by
    funext u; rw [bivOrthonormalJacobiCLM_apply, coe_bivGramSqrtIso_symm_apply 𝕜 hμ]
  rw [hL, ← Matrix.BlockBanded.mulSeq_mul, ← Matrix.BlockBanded.mulSeq_mul,
    ← bivMonicJacobi_eq_conj hμ i]

/-- Commutativity of the two bounded monic Jacobi operators on `BivMonicJacobiSpace`. -/
theorem bivMonicJacobiCLM_commute (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) :
    Commute (bivMonicJacobiCLM 𝕜 hμ hbdd 0) (bivMonicJacobiCLM 𝕜 hμ hbdd 1) := by
  let e := (bivGramSqrtIso 𝕜 μ Ω).toContinuousLinearEquiv
  have h0 : bivMonicJacobiCLM 𝕜 hμ hbdd 0 =
      e.conjContinuousAlgEquiv (bivOrthonormalJacobiCLM 𝕜 hμ hbdd 0) := by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, bivMonicJacobiCLM_def]; rfl
  have h1 : bivMonicJacobiCLM 𝕜 hμ hbdd 1 =
      e.conjContinuousAlgEquiv (bivOrthonormalJacobiCLM 𝕜 hμ hbdd 1) := by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, bivMonicJacobiCLM_def]; rfl
  rw [h0, h1]; exact (bivOrthonormalJacobiCLM_commute 𝕜 hμ hbdd).map e.conjContinuousAlgEquiv

private lemma hasEigenvalue_conj_toLinearMap_iff {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) (c : 𝕜) :
    Module.End.HasEigenvalue
        (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap c ↔
      Module.End.HasEigenvalue T.toLinearMap c := by
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := e.symm v) ⟨?_, fun h0 ↦ hv.2 (by simpa using congr_arg e h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    have hap : e (T (e.symm v)) = c • v := hv.apply_eq_smul
    simpa [map_smul] using congr_arg e.symm hap
  · intro hc
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := e u) ⟨?_, fun h0 ↦ hu.2 (by simpa using congr_arg e.symm h0)⟩
    rw [Module.End.mem_eigenspace_iff]
    change e (T (e.symm (e u))) = c • e u
    rw [e.symm_apply_apply, ← map_smul]; exact congr_arg e hu.apply_eq_smul

/-- The complex spectrum of `bivMonicJacobiCLM` coincides with that of
`bivOrthonormalJacobiCLM`. -/
theorem spectrum_bivMonicJacobiCLM_eq {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    spectrum ℂ (bivMonicJacobiCLM ℂ hμ hbdd i) =
      spectrum ℂ (bivOrthonormalJacobiCLM ℂ hμ hbdd i) := by
  let e := (bivGramSqrtIso ℂ μ Ω).toContinuousLinearEquiv
  have heq : bivMonicJacobiCLM ℂ hμ hbdd i =
      e.conjContinuousAlgEquiv (bivOrthonormalJacobiCLM ℂ hμ hbdd i) := by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, bivMonicJacobiCLM_def]; rfl
  rw [heq]
  exact AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv
    (bivOrthonormalJacobiCLM ℂ hμ hbdd i)

/-- `bivMonicJacobiCLM` and `bivOrthonormalJacobiCLM` have the exact same eigenvalues. -/
theorem hasEigenvalue_bivMonicJacobiCLM_iff (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (c : 𝕜) :
    Module.End.HasEigenvalue (bivMonicJacobiCLM 𝕜 hμ hbdd i).toLinearMap c ↔
      Module.End.HasEigenvalue (bivOrthonormalJacobiCLM 𝕜 hμ hbdd i).toLinearMap c := by
  rw [bivMonicJacobiCLM_def]
  exact hasEigenvalue_conj_toLinearMap_iff (bivGramSqrtIso 𝕜 μ Ω)
    (bivOrthonormalJacobiCLM 𝕜 hμ hbdd i) c

/-- Sequence-level characterization of eigenvalues of `bivMonicJacobiCLM`: a scalar $c \in
\mathbb{K}$ is an eigenvalue if and only if there exists a nonzero sequence $\psi$ in
`MemBivMonicJacobiSpace 𝕜 μ Ω` satisfying $\bm{J}_i \psi = c \psi$ entrywise. -/
theorem hasEigenvalue_bivMonicJacobiCLM_iff_exists_seq (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω)
    (hbdd : Bornology.IsBounded Ω) (i : Fin 2) (c : 𝕜) :
    Module.End.HasEigenvalue (bivMonicJacobiCLM 𝕜 hμ hbdd i).toLinearMap c ↔
      ∃ ψ : Sigma (fun n ↦ Fin (n + 1)) → 𝕜,
        ψ ≠ 0 ∧ MemBivMonicJacobiSpace 𝕜 μ Ω ψ ∧ (bivMonicJacobi μ Ω i).mulSeq ψ = c • ψ := by
  constructor
  · intro hc
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine ⟨⇑v, fun h0 ↦ hv.2 (BivMonicJacobiSpace.ext fun u ↦ congr_fun h0 u), v.mem, ?_⟩
    have hap : bivMonicJacobiCLM 𝕜 hμ hbdd i v = c • v := hv.apply_eq_smul
    have hcoe := congr_arg (fun w : BivMonicJacobiSpace 𝕜 μ Ω ↦ ⇑w) hap
    rwa [coe_bivMonicJacobiCLM_apply 𝕜 hμ hbdd i v, BivMonicJacobiSpace.coe_smul] at hcoe
  · rintro ⟨ψ, hψ_ne, hψ_mem, hψ_eig⟩
    let v : BivMonicJacobiSpace 𝕜 μ Ω := ⟨ψ, hψ_mem⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      ⟨?_, fun hv0 ↦ hψ_ne (congr_arg DFunLike.coe hv0)⟩
    rw [Module.End.mem_eigenspace_iff]
    exact BivMonicJacobiSpace.ext fun u ↦ by
      change (⇑(bivMonicJacobiCLM 𝕜 hμ hbdd i v)) u = (⇑(c • v)) u
      rw [coe_bivMonicJacobiCLM_apply 𝕜 hμ hbdd i v, BivMonicJacobiSpace.coe_mk, hψ_eig,
        BivMonicJacobiSpace.coe_smul, BivMonicJacobiSpace.coe_mk]

/-- Every element of the complex spectrum of `bivMonicJacobiCLM` is real. -/
theorem im_eq_zero_of_mem_spectrum_bivMonicJacobiCLM {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) {z : ℂ}
    (hz : z ∈ spectrum ℂ (bivMonicJacobiCLM ℂ hμ hbdd i)) : z.im = 0 :=
  im_eq_zero_of_mem_spectrum_bivOrthonormalJacobiCLM hμ hbdd i
    (spectrum_bivMonicJacobiCLM_eq hμ hbdd i ▸ hz)

/-- Every complex eigenvalue of `bivMonicJacobiCLM` is real. -/
theorem im_eq_zero_of_hasEigenvalue_bivMonicJacobiCLM {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hμ : IsPosDefBivMeasure μ Ω) (hbdd : Bornology.IsBounded Ω) (i : Fin 2) {z : ℂ}
    (hz : Module.End.HasEigenvalue (bivMonicJacobiCLM ℂ hμ hbdd i).toLinearMap z) : z.im = 0 :=
  im_eq_zero_of_hasEigenvalue_bivOrthonormalJacobiCLM hμ hbdd i
    ((hasEigenvalue_bivMonicJacobiCLM_iff ℂ hμ hbdd i z).mp hz)

end MonicJacobiSpace

/-! ### Part 3: Hilbert-Basis Completeness, Coordinate Multiplication & Density Equivalence -/

section HilbertBasisAndDensity

private lemma memLp_two_ofReal_bivEval (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (p : MvPolynomial (Fin 2) ℝ) :
    MemLp (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (bivEval p z)) 2 (μ.restrict Ω) :=
  (RCLike.ofRealCLM (K := 𝕜)).comp_memLp' (memLp_two_bivEval hμ p)

/-- Embedding of the orthonormal bivariate polynomials $\widetilde{P}_{n, r}$ into
$L^2(\Omega, \mu; \mathbb{K})$. -/
noncomputable def bivOrthonormalBasisLp (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (u : Sigma (fun n ↦ Fin (n + 1))) :
    Lp 𝕜 2 (μ.restrict Ω) :=
  (memLp_two_ofReal_bivEval 𝕜 hμ (bivOrthonormalOPS μ Ω u.1 u.2 0)).toLp _

/-- Almost-everywhere evaluation of `bivOrthonormalBasisLp`. -/
theorem coeFn_bivOrthonormalBasisLp (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (u : Sigma (fun n ↦ Fin (n + 1))) :
    bivOrthonormalBasisLp 𝕜 hμ u =ᵐ[μ.restrict Ω]
      fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (bivEval (bivOrthonormalOPS μ Ω u.1 u.2 0) z) :=
  MemLp.coeFn_toLp _

private lemma inner_toLp_ofReal_bivEval (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (p q : MvPolynomial (Fin 2) ℝ) :
    ⟪(memLp_two_ofReal_bivEval 𝕜 hμ p).toLp _, (memLp_two_ofReal_bivEval 𝕜 hμ q).toLp _⟫_𝕜 =
      RCLike.ofReal (K := 𝕜) (bivPolyInner μ Ω p q) := by
  rw [L2.inner_def]
  have hcongr : ∫ z, ⟪((memLp_two_ofReal_bivEval 𝕜 hμ p).toLp _ : ℝ × ℝ → 𝕜) z,
        ((memLp_two_ofReal_bivEval 𝕜 hμ q).toLp _ : ℝ × ℝ → 𝕜) z⟫_𝕜 ∂μ.restrict Ω =
      ∫ z, (RCLike.ofRealCLM (K := 𝕜)) (bivEval p z * bivEval q z) ∂μ.restrict Ω := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two_ofReal_bivEval 𝕜 hμ p),
      MemLp.coeFn_toLp (memLp_two_ofReal_bivEval 𝕜 hμ q)] with z hp hq
    rw [hp, hq, RCLike.inner_apply, RCLike.conj_ofReal, ← RCLike.ofReal_mul, mul_comm]
    rfl
  rw [hcongr, (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm (integrableOn_bivEval_mul hμ p q)]
  rfl

/-- Orthonormality of the polynomial family `bivOrthonormalBasisLp` in
$L^2(\Omega, \mu; \mathbb{K})$. -/
theorem orthonormal_bivOrthonormalBasisLp (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) :
    Orthonormal 𝕜 (bivOrthonormalBasisLp 𝕜 hμ) := by
  have hON := isOrthonormalBivPolySystem_iff.mp (isOrthonormalBivPolySystem_bivOrthonormalOPS hμ)
  rw [orthonormal_iff_ite]
  intro u v
  dsimp only [bivOrthonormalBasisLp]
  rw [inner_toLp_ofReal_bivEval 𝕜 hμ]
  rcases u with ⟨n, r⟩
  rcases v with ⟨m, s⟩
  rcases eq_or_ne n m with rfl | hdeg
  · rw [bivPolyInner_bivOrthonormalOPS_self hμ n r s]
    by_cases hrs : r = s
    · subst hrs; simp
    · have huv : (⟨n, r⟩ : Sigma (fun k ↦ Fin (k + 1))) ≠ ⟨n, s⟩ := fun h ↦
        hrs (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      simp [hrs, huv]
  · have h0 := congr_arg (fun M ↦ M r s) (hON.2.1 hdeg)
    rw [bivMatrixInner_apply_eq_sum hμ, Fin.sum_univ_one, Matrix.transpose_apply,
      Matrix.zero_apply] at h0
    have huv : (⟨n, r⟩ : Sigma (fun k ↦ Fin (k + 1))) ≠ ⟨m, s⟩ := fun h ↦
      hdeg (congr_arg Sigma.fst h)
    rw [h0]; simp [huv]

private lemma integrable_monomial_mul_of_isCompact {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsCompact Ω) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} (hg : Integrable g (μ.restrict Ω)) (h k : ℕ) :
    Integrable (fun z : ℝ × ℝ ↦ (z.1 ^ h * z.2 ^ k) • g z) (μ.restrict Ω) := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ z.1 ^ h * z.2 ^ k) :=
    (continuous_fst.pow h).mul (continuous_snd.pow k)
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hcont.continuousOn
  exact hg.bdd_smul C hcont.aestronglyMeasurable
    ((ae_restrict_mem hΩ.measurableSet).mono fun z hz ↦ hC z hz)

private lemma ae_eq_zero_of_forall_setIntegral_monomial_mul_eq_zero {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsCompact Ω) [IsFiniteMeasure (μ.restrict Ω)] {g : ℝ × ℝ → ℝ}
    (hg : Integrable g (μ.restrict Ω))
    (hmom : ∀ h k : ℕ, ∫ z in Ω, z.1 ^ h * z.2 ^ k * g z ∂μ = 0) :
    g =ᵐ[μ.restrict Ω] 0 := by
  let ν := μ.restrict Ω
  let gpos : ℝ × ℝ → ℝ := fun z ↦ max (g z) 0
  let gneg : ℝ × ℝ → ℝ := fun z ↦ max (-g z) 0
  have hgpos_int : Integrable gpos ν := hg.pos_part
  have hgneg_int : Integrable gneg ν := hg.neg.pos_part
  let νpos := ν.withDensity (fun z ↦ ENNReal.ofReal (gpos z))
  let νneg := ν.withDensity (fun z ↦ ENNReal.ofReal (gneg z))
  have _ : IsFiniteMeasure νpos := isFiniteMeasure_withDensity_ofReal hgpos_int.2
  have _ : IsFiniteMeasure νneg := isFiniteMeasure_withDensity_ofReal hgneg_int.2
  have hν_compl : ν Ωᶜ = 0 := by
    rw [Measure.restrict_apply hΩ.measurableSet.compl, Set.compl_inter_self, measure_empty]
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have hK : IsCompact (e '' Ω) := hΩ.image (Homeomorph.finTwoArrow (X := ℝ)).symm.continuous
  have hpre : e ⁻¹' (e '' Ω)ᶜ = Ωᶜ := by ext z; simp
  have hsupp_pos : (νpos.map e) (e '' Ω)ᶜ = 0 := by
    rw [e.map_apply, hpre]; exact withDensity_absolutelyContinuous ν _ hν_compl
  have hsupp_neg : (νneg.map e) (e '' Ω)ᶜ = 0 := by
    rw [e.map_apply, hpre]; exact withDensity_absolutelyContinuous ν _ hν_compl
  have hmap_eq : νpos.map e = νneg.map e := by
    refine TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support hK
      hsupp_pos hsupp_neg fun d ↦ ?_
    rw [e.measurableEmbedding.integral_map, e.measurableEmbedding.integral_map]
    have hprod : (fun z : ℝ × ℝ ↦ ∏ i : Fin 2, e z i ^ d i) =
        fun z : ℝ × ℝ ↦ z.1 ^ d 0 * z.2 ^ d 1 := by
      funext z; rw [Fin.prod_univ_two]; rfl
    rw [hprod]
    have hfpos_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (gpos z)) ν :=
      hgpos_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hfneg_meas : AEMeasurable (fun z ↦ ENNReal.ofReal (gneg z)) ν :=
      hgneg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfpos_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul₀ hfneg_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hto_pos : ∀ z, (ENNReal.ofReal (gpos z)).toReal • (z.1 ^ d 0 * z.2 ^ d 1) =
        (z.1 ^ d 0 * z.2 ^ d 1) * gpos z := fun z ↦ by
      rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
    have hto_neg : ∀ z, (ENNReal.ofReal (gneg z)).toReal • (z.1 ^ d 0 * z.2 ^ d 1) =
        (z.1 ^ d 0 * z.2 ^ d 1) * gneg z := fun z ↦ by
      rw [ENNReal.toReal_ofReal (le_max_right _ _), smul_eq_mul, mul_comm]
    simp_rw [hto_pos, hto_neg]
    have hint_pos : Integrable (fun x : ℝ × ℝ ↦ x.1 ^ d 0 * x.2 ^ d 1 * gpos x) ν :=
      integrable_monomial_mul_of_isCompact hΩ hgpos_int (d 0) (d 1)
    have hint_neg : Integrable (fun x : ℝ × ℝ ↦ x.1 ^ d 0 * x.2 ^ d 1 * gneg x) ν :=
      integrable_monomial_mul_of_isCompact hΩ hgneg_int (d 0) (d 1)
    rw [← sub_eq_zero, ← integral_sub hint_pos hint_neg]
    have hdiff : ∀ z : ℝ × ℝ,
        (z.1 ^ d 0 * z.2 ^ d 1) * gpos z - (z.1 ^ d 0 * z.2 ^ d 1) * gneg z =
          z.1 ^ d 0 * z.2 ^ d 1 * g z := fun z ↦ by
      dsimp only [gpos, gneg]
      rcases le_total 0 (g z) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), mul_zero, sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)]; ring
    simp_rw [hdiff]; exact hmom (d 0) (d 1)
  have hν_eq : νpos = νneg := by
    simpa [Measure.map_map e.symm.measurable e.measurable] using
      congr_arg (Measure.map e.symm) hmap_eq
  have hae_ennreal := (withDensity_eq_iff_of_sigmaFinite
    hgpos_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hgneg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mp hν_eq
  filter_upwards [hae_ennreal] with z hz
  rw [Pi.zero_apply]
  have hreal : gpos z = gneg z := by
    have htr := congr_arg ENNReal.toReal hz
    rwa [ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)] at htr
  dsimp only [gpos, gneg] at hreal
  rcases le_total 0 (g z) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] at hreal; exact hreal
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] at hreal; linarith

/-- Density/completeness of the orthonormal bivariate polynomials in $L^2(\Omega, \mu; \mathbb{K})$
on a compact set $\Omega \subseteq \mathbb{R}^2$: the orthogonal complement of their span is
trivial. -/
theorem orthogonal_span_range_bivOrthonormalBasisLp_eq_bot (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω) :
    (Submodule.span 𝕜 (Set.range (bivOrthonormalBasisLp 𝕜 hμ)))ᗮ = ⊥ := by
  have _ : IsFiniteMeasure (μ.restrict Ω) := hμ.isFiniteMeasure_restrict
  rw [Submodule.eq_bot_iff]
  intro f hf
  have horth_basis (u : Sigma (fun n ↦ Fin (n + 1))) :
      ∫ z in Ω, RCLike.ofReal (K := 𝕜) (bivEval (bivOrthonormalOPS μ Ω u.1 u.2 0) z) *
        f z ∂μ = 0 := by
    have h0 : ⟪bivOrthonormalBasisLp 𝕜 hμ u, f⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (Set.mem_range_self u))
    rw [L2.inner_def] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [coeFn_bivOrthonormalBasisLp 𝕜 hμ u] with z hz
    rw [hz, RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]
  have hf_int : Integrable (f : ℝ × ℝ → 𝕜) (μ.restrict Ω) :=
    (Lp.memLp f).integrable one_le_two
  have horth_monomial (h k : ℕ) :
      ∫ z in Ω, RCLike.ofReal (K := 𝕜) (z.1 ^ h * z.2 ^ k) * f z ∂μ = 0 := by
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ h * MvPolynomial.X 1 ^ k
    have hp_deg : p.totalDegree ≤ h + k :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have h0 : (MvPolynomial.X 0 ^ h : MvPolynomial (Fin 2) ℝ).totalDegree ≤ h :=
          (MvPolynomial.totalDegree_pow _ _).trans (by simp)
        have h1 : (MvPolynomial.X 1 ^ k : MvPolynomial (Fin 2) ℝ).totalDegree ≤ k :=
          (MvPolynomial.totalDegree_pow _ _).trans (by simp)
        omega)
    obtain ⟨b, ⟨_, hp_eq⟩, _⟩ :=
      (isOrthonormalBivPolySystem_bivOrthonormalOPS hμ).1.existsUnique_scalar_expansion hp_deg
    have hp_sum : p = ∑ m ∈ Finset.range (h + k + 1), ∑ j : Fin (m + 1),
        MvPolynomial.C (b m j 0) * bivOrthonormalOPS μ Ω m j 0 := by
      rw [hp_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [bivConstMatrix_apply, Matrix.transpose_apply]
    have heval : ∀ z : ℝ × ℝ, RCLike.ofReal (K := 𝕜) (z.1 ^ h * z.2 ^ k) * f z =
        ∑ m ∈ Finset.range (h + k + 1), ∑ j : Fin (m + 1), RCLike.ofReal (K := 𝕜) (b m j 0) *
          (RCLike.ofReal (K := 𝕜) (bivEval (bivOrthonormalOPS μ Ω m j 0) z) * f z) := fun z ↦ by
      have hpz : z.1 ^ h * z.2 ^ k =
          ∑ m ∈ Finset.range (h + k + 1), ∑ j : Fin (m + 1),
            b m j 0 * bivEval (bivOrthonormalOPS μ Ω m j 0) z := by
        calc
          z.1 ^ h * z.2 ^ k = bivEval p z := by
            simp [p, bivEval_mul, bivEval_pow, bivEval_X_zero, bivEval_X_one]
          _ = _ := by
            rw [hp_sum, bivEval_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [bivEval_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bivEval_mul, bivEval_C]
      have hpz_k := congr_arg (algebraMap ℝ 𝕜) hpz
      simp only [map_sum, map_mul, RCLike.algebraMap_eq_ofReal] at hpz_k
      rw [RCLike.ofReal_mul, hpz_k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc]
    have hint_term (m : ℕ) (j : Fin (m + 1)) :
        Integrable (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (b m j 0) *
          (RCLike.ofReal (K := 𝕜) (bivEval (bivOrthonormalOPS μ Ω m j 0) z) * f z))
          (μ.restrict Ω) := by
      have hcont := continuous_bivEval (bivOrthonormalOPS μ Ω m j 0)
      obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hcont.continuousOn
      exact (hf_int.bdd_mul (RCLike.continuous_ofReal.comp hcont).aestronglyMeasurable
        ((ae_restrict_mem hΩ.measurableSet).mono fun z hz ↦ by
          simpa [RCLike.norm_ofReal] using hC z hz)).const_mul _
    simp_rw [heval]
    rw [integral_finsetSum _ fun m _ ↦ integrable_finsetSum _ fun j _ ↦ hint_term m j]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_term m j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, horth_basis ⟨m, j⟩, mul_zero]
  have hre_zero : (fun z ↦ RCLike.re (f z)) =ᵐ[μ.restrict Ω] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_monomial_mul_eq_zero hΩ
      ((RCLike.reCLM (K := 𝕜)).integrable_comp hf_int) fun h k ↦ ?_
    have hint : Integrable (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (z.1 ^ h * z.2 ^ k) * f z)
        (μ.restrict Ω) := by
      simpa only [RCLike.real_smul_eq_coe_mul] using
        integrable_monomial_mul_of_isCompact hΩ hf_int h k
    have hcomm := (RCLike.reCLM (K := 𝕜)).integral_comp_comm hint
    rw [horth_monomial h k, map_zero] at hcomm
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans hcomm
    simp [RCLike.reCLM_apply, RCLike.mul_re]
  have him_zero : (fun z ↦ RCLike.im (f z)) =ᵐ[μ.restrict Ω] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_monomial_mul_eq_zero hΩ
      ((RCLike.imCLM (K := 𝕜)).integrable_comp hf_int) fun h k ↦ ?_
    have hint : Integrable (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (z.1 ^ h * z.2 ^ k) * f z)
        (μ.restrict Ω) := by
      simpa only [RCLike.real_smul_eq_coe_mul] using
        integrable_monomial_mul_of_isCompact hΩ hf_int h k
    have hcomm := (RCLike.imCLM (K := 𝕜)).integral_comp_comm hint
    rw [horth_monomial h k, map_zero] at hcomm
    refine (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)).trans hcomm
    simp [RCLike.imCLM_apply, RCLike.mul_im]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hre_zero, him_zero, Lp.coeFn_zero 𝕜 2 (μ.restrict Ω)] with z hre him hz0
  rw [hz0, Pi.zero_apply]
  exact RCLike.ext (by simpa using hre) (by simpa using him)

/-- Complete `HilbertBasis` of $L^2(\Omega, \mu; \mathbb{K})$ formed by the orthonormal bivariate
polynomials on a compact domain $\Omega \subseteq \mathbb{R}^2$. -/
noncomputable def bivOrthonormalHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω) :
    HilbertBasis (Sigma (fun n ↦ Fin (n + 1))) 𝕜 (Lp 𝕜 2 (μ.restrict Ω)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bivOrthonormalBasisLp 𝕜 hμ)
    (orthogonal_span_range_bivOrthonormalBasisLp_eq_bot 𝕜 hμ hΩ)

/-- Definitional expansion of `MeasureTheory.bivOrthonormalHilbertBasis`. -/
theorem bivOrthonormalHilbertBasis_def (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω) :
    bivOrthonormalHilbertBasis 𝕜 hμ hΩ =
      HilbertBasis.mkOfOrthogonalEqBot (orthonormal_bivOrthonormalBasisLp 𝕜 hμ)
        (orthogonal_span_range_bivOrthonormalBasisLp_eq_bot 𝕜 hμ hΩ) := by rfl

@[simp, grind =]
theorem bivOrthonormalHilbertBasis_apply (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω)
    (u : Sigma (fun n ↦ Fin (n + 1))) :
    bivOrthonormalHilbertBasis 𝕜 hμ hΩ u = bivOrthonormalBasisLp 𝕜 hμ u := by
  rw [bivOrthonormalHilbertBasis_def, HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma eLpNorm_coord_mul_le (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    {Ω : Set (ℝ × ℝ)} {R : ℝ} (hR₀ : 0 ≤ R) (hR : ∀ z ∈ Ω, |z.1| ≤ R ∧ |z.2| ≤ R)
    (i : Fin 2) (f : Lp 𝕜 2 (μ.restrict Ω)) :
    eLpNorm (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i) * f z) 2 (μ.restrict Ω) ≤
      ENNReal.ofReal R * eLpNorm f 2 (μ.restrict Ω) := by
  have hcont_coord : Continuous (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i)) := by
    fin_cases i
    · exact RCLike.continuous_ofReal.comp continuous_fst
    · exact RCLike.continuous_ofReal.comp continuous_snd
  have haesm : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i) * f z) (μ.restrict Ω) :=
    hcont_coord.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  calc
    eLpNorm (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i) * f z) 2 (μ.restrict Ω) ≤
        eLpNorm (R • (f : ℝ × ℝ → 𝕜)) 2 (μ.restrict Ω) := by
      refine eLpNorm_mono_ae haesm ?_
      filter_upwards [ae_restrict_coord_abs_le hR] with z hz
      rw [Pi.smul_apply, norm_mul, norm_smul, RCLike.norm_ofReal, Real.norm_of_nonneg hR₀]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      fin_cases i <;> [exact hz.1; exact hz.2]
    _ = ENNReal.ofReal R * eLpNorm f 2 (μ.restrict Ω) := by
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hR₀]

private lemma memLp_coord_mul_of_isBounded (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    {Ω : Set (ℝ × ℝ)} (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (f : Lp 𝕜 2 (μ.restrict Ω)) :
    MemLp (fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i) * f z) 2 (μ.restrict Ω) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let R := max C 0
  have hR₀ : 0 ≤ R := le_max_right C 0
  have hR : ∀ z ∈ Ω, |z.1| ≤ R ∧ |z.2| ≤ R := fun z hz ↦ by
    have hz_norm : ‖z‖ ≤ R := (hC z hz).trans (le_max_left C 0)
    exact ⟨(Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans hz_norm,
      (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans hz_norm⟩
  exact memLp_iff.mpr ((eLpNorm_coord_mul_le 𝕜 μ hR₀ hR i f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)))

/-- Bounded coordinate multiplication operator $M_{x_i} f(x, y) = x_i f(x, y)$ on
$L^2(\Omega, \mu; \mathbb{K})$ for a bounded set $\Omega \subseteq \mathbb{R}^2$. -/
noncomputable def bivCoordMulCLM (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    {Ω : Set (ℝ × ℝ)} (hbdd : Bornology.IsBounded Ω) (i : Fin 2) :
    Lp 𝕜 2 (μ.restrict Ω) →L[𝕜] Lp 𝕜 2 (μ.restrict Ω) :=
  let C := (isBounded_iff_forall_norm_le.mp hbdd).choose
  let R := max C 0
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_coord_mul_of_isBounded 𝕜 μ hbdd i f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f g] with z hz
        rw [Pi.add_apply] at hz ⊢
        rw [hz, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with z hz
        rw [Pi.smul_apply] at hz ⊢
        rw [hz, smul_eq_mul, smul_eq_mul, mul_left_comm] }
    R fun f ↦ by
      have hC : ∀ z ∈ Ω, ‖z‖ ≤ C := (isBounded_iff_forall_norm_le.mp hbdd).choose_spec
      have hR₀ : 0 ≤ R := le_max_right C 0
      have hR : ∀ z ∈ Ω, |z.1| ≤ R ∧ |z.2| ≤ R := fun z hz ↦ by
        have hz_norm : ‖z‖ ≤ R := (hC z hz).trans (le_max_left C 0)
        exact ⟨(Real.norm_eq_abs z.1 ▸ norm_fst_le z).trans hz_norm,
          (Real.norm_eq_abs z.2 ▸ norm_snd_le z).trans hz_norm⟩
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have htr := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
        (eLpNorm_coord_mul_le 𝕜 μ hR₀ hR i f)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR₀] at htr

/-- Almost-everywhere evaluation of `bivCoordMulCLM`. -/
theorem coeFn_bivCoordMulCLM (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (ℝ × ℝ))
    {Ω : Set (ℝ × ℝ)} (hbdd : Bornology.IsBounded Ω) (i : Fin 2)
    (f : Lp 𝕜 2 (μ.restrict Ω)) :
    bivCoordMulCLM 𝕜 μ hbdd i f =ᵐ[μ.restrict Ω]
      fun z : ℝ × ℝ ↦ RCLike.ofReal (K := 𝕜) (![z.1, z.2] i) * f z :=
  MemLp.coeFn_toLp (memLp_coord_mul_of_isBounded 𝕜 μ hbdd i f)

/-- Spectral representation / intertwining theorem on compact $\Omega$: in the orthonormal
polynomial `HilbertBasis`, coordinate multiplication `bivCoordMulCLM` corresponds exactly to the
bounded orthonormal Jacobi operator `bivOrthonormalJacobiCLM` on $\ell^2$. -/
theorem repr_bivCoordMulCLM_eq_bivOrthonormalJacobiCLM (𝕜 : Type*) [RCLike 𝕜]
    {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) (hΩ : IsCompact Ω)
    (i : Fin 2) :
    (bivOrthonormalHilbertBasis 𝕜 hμ hΩ).repr.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bivCoordMulCLM 𝕜 μ hΩ.isBounded i ∘L
        (bivOrthonormalHilbertBasis 𝕜 hμ hΩ).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
      = bivOrthonormalJacobiCLM 𝕜 hμ hΩ.isBounded i := by
  classical
  let b := bivOrthonormalHilbertBasis 𝕜 hμ hΩ
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  refine lp.ext_continuousLinearMap hp fun u ↦ ContinuousLinearMap.ext fun a ↦ ?_
  apply lp.ext; funext v
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  have hsingle : lp.single 2 u a = a • lp.single (E := fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜)
      2 u (1 : 𝕜) := by
    apply lp.ext; funext w; simp [Pi.single_apply]
  change (b.repr (bivCoordMulCLM 𝕜 μ hΩ.isBounded i (b.repr.symm (lp.single 2 u a)))) v =
    (bivOrthonormalJacobiCLM 𝕜 hμ hΩ.isBounded i (lp.single 2 u a)) v
  rw [hsingle, map_smul, map_smul, map_smul, b.repr_symm_single u, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, b.repr_apply_apply]
  have hcoord_bu : bivCoordMulCLM 𝕜 μ hΩ.isBounded i (b u) =
      (memLp_two_ofReal_bivEval 𝕜 hμ
        ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) *
          bivOrthonormalOPS μ Ω u.1 u.2 0)).toLp _ := by
    apply Lp.ext_iff.mpr
    rw [bivOrthonormalHilbertBasis_apply]
    filter_upwards [coeFn_bivCoordMulCLM 𝕜 μ hΩ.isBounded i (bivOrthonormalBasisLp 𝕜 hμ u),
      coeFn_bivOrthonormalBasisLp 𝕜 hμ u,
      MemLp.coeFn_toLp (memLp_two_ofReal_bivEval 𝕜 hμ
        ((MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) *
          bivOrthonormalOPS μ Ω u.1 u.2 0))] with z hz1 hz2 hz3
    rw [hz1, hz2, hz3, bivEval_mul, bivEval_X (R := ℝ), RCLike.ofReal_mul]
  have hinner : ⟪b v, bivCoordMulCLM 𝕜 μ hΩ.isBounded i (b u)⟫_𝕜 =
      RCLike.ofReal (K := 𝕜) (bivOrthonormalJacobi μ Ω i v u) := by
    rw [hcoord_bu, show b v = bivOrthonormalBasisLp 𝕜 hμ v from
      bivOrthonormalHilbertBasis_apply 𝕜 hμ hΩ v]
    dsimp only [bivOrthonormalBasisLp]
    rw [inner_toLp_ofReal_bivEval 𝕜 hμ, ← bivPolyInner_X_mul_comm]
    have hblk := congr_arg (fun M ↦ M v.2 u.2)
      (bivMatrixInner_X_smul_bivOrthonormalOPS_eq_block hμ i v.1 u.1)
    rw [bivMatrixInner_apply_eq_sum hμ, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply] at hblk
    rw [hblk]; rfl
  have hrhs : (bivOrthonormalJacobiCLM 𝕜 hμ hΩ.isBounded i
      (a • lp.single 2 u (1 : 𝕜))) v =
      a * RCLike.ofReal (K := 𝕜) (bivOrthonormalJacobi μ Ω i v u) := by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, bivOrthonormalJacobiCLM_apply,
      Matrix.BlockBanded.mulSeq_def, finsum_eq_single _ u]
    · simp [mul_comm]
    · intro w hwu; simp [Pi.single_eq_of_ne hwu]
  rw [hinner, hrhs]

private lemma memLp_inv_sqrt_bivDensity (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (g : Lp 𝕜 2 (μ₁.restrict Ω)) :
    MemLp (fun z : ℝ × ℝ ↦ (√(ρ z))⁻¹ • (g : ℝ × ℝ → 𝕜) z) 2 (μ₂.restrict Ω) := by
  rw [memLp_iff, hμ₂_eq, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (μ₁.restrict Ω) ρ
    hρ_meas (g := fun z ↦ (√(ρ z))⁻¹ • (g : ℝ × ℝ → 𝕜) z)
    (hρ_meas.sqrt.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))]
  refine (eLpNorm_congr_ae ?_).trans_lt (Lp.eLpNorm_lt_top g)
  filter_upwards [hρ_pos] with z hz
  rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hz).ne', one_smul]

private lemma memLp_sqrt_bivDensity (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (f : Lp 𝕜 2 (μ₂.restrict Ω)) :
    MemLp (fun z : ℝ × ℝ ↦ √(ρ z) • (f : ℝ × ℝ → 𝕜) z) 2 (μ₁.restrict Ω) := by
  have hac₁₂ : μ₁.restrict Ω ≪ μ₂.restrict Ω := by
    rw [hμ₂_eq]; exact absolutelyContinuous_withDensity_ofReal hρ_meas hρ_pos
  rw [memLp_iff, TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity (μ₁.restrict Ω) ρ hρ_meas
    ((Lp.aestronglyMeasurable f).mono_ac hac₁₂), ← hμ₂_eq]
  exact Lp.eLpNorm_lt_top f

private noncomputable def bivDensityL2Iso (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) :
    Lp 𝕜 2 (μ₁.restrict Ω) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ₂.restrict Ω) where
  toFun g := (memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq g).toLp _
  invFun f := (memLp_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq f).toLp _
  map_add' g₁ g₂ := by
    have hac₂₁ : μ₂.restrict Ω ≪ μ₁.restrict Ω := by
      rw [hμ₂_eq]; exact withDensity_absolutelyContinuous (μ₁.restrict Ω) _
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_add g₁ g₂).filter_mono hac₂₁.ae_le] with z hz
    simp only [Pi.add_apply, hz, smul_add]
  map_smul' c g := by
    have hac₂₁ : μ₂.restrict Ω ≪ μ₁.restrict Ω := by
      rw [hμ₂_eq]; exact withDensity_absolutelyContinuous (μ₁.restrict Ω) _
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_smul c g).filter_mono hac₂₁.ae_le] with z hz
    rw [hz, Pi.smul_apply, Pi.smul_apply, smul_comm]
  left_inv g := by
    have hac₁₂ : μ₁.restrict Ω ≪ μ₂.restrict Ω := by
      rw [hμ₂_eq]; exact absolutelyContinuous_withDensity_ofReal hρ_meas hρ_pos
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq
        ((memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq g).toLp _)),
      (MemLp.coeFn_toLp (memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq g)).filter_mono
        hac₁₂.ae_le, hρ_pos] with z h1 h2 hz
    rw [h1, h2, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hz).ne', one_smul]
  right_inv f := by
    have hac₂₁ : μ₂.restrict Ω ≪ μ₁.restrict Ω := by
      rw [hμ₂_eq]; exact withDensity_absolutelyContinuous (μ₁.restrict Ω) _
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq
        ((memLp_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq f).toLp _)),
      (MemLp.coeFn_toLp (memLp_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq f)).filter_mono
        hac₂₁.ae_le, hρ_pos.filter_mono hac₂₁.ae_le] with z h1 h2 hz
    rw [h1, h2, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hz).ne', one_smul]
  norm_map' g := (Lp.norm_toLp _ (memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq g)).trans <| by
    rw [Lp.norm_def, hμ₂_eq, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity
      (μ₁.restrict Ω) ρ hρ_meas (g := fun z ↦ (√(ρ z))⁻¹ • (g : ℝ × ℝ → 𝕜) z)
      (hρ_meas.sqrt.inv.aestronglyMeasurable.smul (Lp.aestronglyMeasurable g))]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [hρ_pos] with z hz
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hz).ne', one_smul]

private lemma coeFn_bivDensityL2Iso (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (g : Lp 𝕜 2 (μ₁.restrict Ω)) :
    (bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq g : ℝ × ℝ → 𝕜) =ᵐ[μ₂.restrict Ω]
      fun z ↦ (√(ρ z))⁻¹ • (g : ℝ × ℝ → 𝕜) z :=
  MemLp.coeFn_toLp (memLp_inv_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq g)

private lemma coeFn_bivDensityL2Iso_symm (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (f : Lp 𝕜 2 (μ₂.restrict Ω)) :
    ((bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq).symm f : ℝ × ℝ → 𝕜) =ᵐ[μ₁.restrict Ω]
      fun z ↦ √(ρ z) • (f : ℝ × ℝ → 𝕜) z :=
  MemLp.coeFn_toLp (memLp_sqrt_bivDensity 𝕜 hρ_meas hρ_pos hμ₂_eq f)

private lemma bivDensityL2Iso_conj_bivCoordMulCLM (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hbdd : Bornology.IsBounded Ω) (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω))
    (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (i : Fin 2) :
    (bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bivCoordMulCLM 𝕜 μ₁ hbdd i ∘L
        (bivDensityL2Iso 𝕜 hρ_meas hρ_pos
          hμ₂_eq).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      bivCoordMulCLM 𝕜 μ₂ hbdd i := by
  have hac₂₁ : μ₂.restrict Ω ≪ μ₁.restrict Ω := by
    rw [hμ₂_eq]; exact withDensity_absolutelyContinuous (μ₁.restrict Ω) _
  ext f : 1
  rw [Lp.ext_iff]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe]
  set g₁ := (bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq).symm f
  set h₁ := bivCoordMulCLM 𝕜 μ₁ hbdd i g₁
  filter_upwards [coeFn_bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq h₁,
    (coeFn_bivCoordMulCLM 𝕜 μ₁ hbdd i g₁).filter_mono hac₂₁.ae_le,
    (coeFn_bivDensityL2Iso_symm 𝕜 hρ_meas hρ_pos hμ₂_eq f).filter_mono hac₂₁.ae_le,
    hρ_pos.filter_mono hac₂₁.ae_le,
    coeFn_bivCoordMulCLM 𝕜 μ₂ hbdd i f] with z hW hM₁ hWs hpos hM₂
  rw [hW, hM₁, hWs, hM₂, ← RCLike.real_smul_eq_coe_mul, ← RCLike.real_smul_eq_coe_mul,
    smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]

/-- Canonical unitary `LinearIsometryEquiv` between the Gram-weighted monic Jacobi spaces of two
normalized positive-definite measures $\mu_1, \mu_2$ on compact $\Omega$ related by an
almost-everywhere positive measurable density $\mathrm{d}\mu_2 = \rho\,\mathrm{d}\mu_1$. -/
noncomputable def bivMonicJacobiDensityIso (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hΩ : IsCompact Ω) (hμ₁ : IsPosDefBivMeasure μ₁ Ω) (hμ₂ : IsPosDefBivMeasure μ₂ Ω)
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z))) :
    BivMonicJacobiSpace 𝕜 μ₁ Ω ≃ₗᵢ[𝕜] BivMonicJacobiSpace 𝕜 μ₂ Ω :=
  (bivGramSqrtIso 𝕜 μ₁ Ω).symm.trans <|
    (bivOrthonormalHilbertBasis 𝕜 hμ₁ hΩ).repr.symm.trans <|
      (bivDensityL2Iso 𝕜 hρ_meas hρ_pos hμ₂_eq).trans <|
        (bivOrthonormalHilbertBasis 𝕜 hμ₂ hΩ).repr.trans (bivGramSqrtIso 𝕜 μ₂ Ω)

private lemma conj_lie_trans {𝕜 E F G : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    (e₁ : E ≃ₗᵢ[𝕜] F) (e₂ : F ≃ₗᵢ[𝕜] G) (T : E →L[𝕜] E) :
    (e₁.trans e₂).toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
        (e₁.trans e₂).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      e₂.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (e₁.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  ext x; rfl

private lemma conj_lie_symm_cancel {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (T : E →L[𝕜] E) :
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (e.toContinuousLinearEquiv.toContinuousLinearMap ∘L T ∘L
          e.symm.toContinuousLinearEquiv.toContinuousLinearMap) ∘L
        e.symm.symm.toContinuousLinearEquiv.toContinuousLinearMap = T := by
  ext x
  change e.symm (e (T (e.symm (e x)))) = T x
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Conjugation by `bivMonicJacobiDensityIso` intertwines the bounded monic Jacobi operators of
$\mu_1$ and $\mu_2$ for each coordinate $i \in \{0, 1\}$. -/
theorem bivMonicJacobiDensityIso_conj (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hΩ : IsCompact Ω) (hμ₁ : IsPosDefBivMeasure μ₁ Ω) (hμ₂ : IsPosDefBivMeasure μ₂ Ω)
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (i : Fin 2) :
    (bivMonicJacobiDensityIso 𝕜 hΩ hμ₁ hμ₂ hρ_meas hρ_pos
        hμ₂_eq).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      bivMonicJacobiCLM 𝕜 hμ₁ hΩ.isBounded i ∘L
      (bivMonicJacobiDensityIso 𝕜 hΩ hμ₁ hμ₂ hρ_meas hρ_pos
        hμ₂_eq).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      bivMonicJacobiCLM 𝕜 hμ₂ hΩ.isBounded i := by
  dsimp only [bivMonicJacobiDensityIso]
  rw [conj_lie_trans, bivMonicJacobiCLM_def 𝕜 hμ₁ hΩ.isBounded i, conj_lie_symm_cancel,
    conj_lie_trans, ← repr_bivCoordMulCLM_eq_bivOrthonormalJacobiCLM 𝕜 hμ₁ hΩ i,
    conj_lie_symm_cancel, conj_lie_trans,
    bivDensityL2Iso_conj_bivCoordMulCLM 𝕜 hΩ.isBounded hρ_meas hρ_pos hμ₂_eq i,
    conj_lie_trans, repr_bivCoordMulCLM_eq_bivOrthonormalJacobiCLM 𝕜 hμ₂ hΩ i,
    ← bivMonicJacobiCLM_def 𝕜 hμ₂ hΩ.isBounded i]

/-- Isospectrality of `bivMonicJacobiCLM` under an almost-everywhere positive density change
$\mathrm{d}\mu_2 = \rho\,\mathrm{d}\mu_1$ on a compact domain $\Omega \subseteq \mathbb{R}^2$. -/
theorem spectrum_bivMonicJacobiCLM_eq_of_withDensity
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hΩ : IsCompact Ω) (hμ₁ : IsPosDefBivMeasure μ₁ Ω) (hμ₂ : IsPosDefBivMeasure μ₂ Ω)
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (i : Fin 2) :
    spectrum ℂ (bivMonicJacobiCLM ℂ hμ₂ hΩ.isBounded i) =
      spectrum ℂ (bivMonicJacobiCLM ℂ hμ₁ hΩ.isBounded i) := by
  let e := (bivMonicJacobiDensityIso ℂ hΩ hμ₁ hμ₂ hρ_meas hρ_pos hμ₂_eq).toContinuousLinearEquiv
  have heq : bivMonicJacobiCLM ℂ hμ₂ hΩ.isBounded i =
      e.conjContinuousAlgEquiv (bivMonicJacobiCLM ℂ hμ₁ hΩ.isBounded i) := by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
      ← bivMonicJacobiDensityIso_conj ℂ hΩ hμ₁ hμ₂ hρ_meas hρ_pos hμ₂_eq i]; rfl
  rw [heq]
  exact AlgEquiv.spectrum_eq e.conjContinuousAlgEquiv.toAlgEquiv
    (bivMonicJacobiCLM ℂ hμ₁ hΩ.isBounded i)

/-- Invariance of eigenvalues of `bivMonicJacobiCLM` under an almost-everywhere positive density
change $\mathrm{d}\mu_2 = \rho\,\mathrm{d}\mu_1$ on a compact domain
$\Omega \subseteq \mathbb{R}^2$. -/
theorem hasEigenvalue_bivMonicJacobiCLM_iff_of_withDensity (𝕜 : Type*) [RCLike 𝕜]
    {μ₁ μ₂ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
    (hΩ : IsCompact Ω) (hμ₁ : IsPosDefBivMeasure μ₁ Ω) (hμ₂ : IsPosDefBivMeasure μ₂ Ω)
    (hρ_meas : AEMeasurable ρ (μ₁.restrict Ω)) (hρ_pos : ∀ᵐ z ∂μ₁.restrict Ω, 0 < ρ z)
    (hμ₂_eq : μ₂.restrict Ω = (μ₁.restrict Ω).withDensity (fun z ↦ ENNReal.ofReal (ρ z)))
    (i : Fin 2) (c : 𝕜) :
    Module.End.HasEigenvalue (bivMonicJacobiCLM 𝕜 hμ₂ hΩ.isBounded i).toLinearMap c ↔
      Module.End.HasEigenvalue (bivMonicJacobiCLM 𝕜 hμ₁ hΩ.isBounded i).toLinearMap c := by
  rw [← bivMonicJacobiDensityIso_conj 𝕜 hΩ hμ₁ hμ₂ hρ_meas hρ_pos hμ₂_eq i]
  exact hasEigenvalue_conj_toLinearMap_iff
    (bivMonicJacobiDensityIso 𝕜 hΩ hμ₁ hμ₂ hρ_meas hρ_pos hμ₂_eq)
    (bivMonicJacobiCLM 𝕜 hμ₁ hΩ.isBounded i) c

end HilbertBasisAndDensity

/-! ### Part 4: Uniform Lebesgue Measure Witnesses on the Unit Square -/

section UnitSquareWitness

/-- Concrete witness: the orthonormal block Jacobi matrices for two-dimensional Lebesgue measure
on the compact unit square $[0, 1]^2$ satisfy `HasUniformBlockBound`. -/
theorem hasUniformBlockBound_bivOrthonormalJacobi_volume_bivUnitSquare (i : Fin 2) :
    (bivOrthonormalJacobi volume bivUnitSquare i).HasUniformBlockBound :=
  hasUniformBlockBound_bivOrthonormalJacobi_of_isCompact
    isPosDefBivMeasure_volume_bivUnitSquare isCompact_bivUnitSquare i

/-- Quantitative operator-norm witness: on the compact unit square $[0, 1]^2$, each bounded
orthonormal Jacobi operator satisfies $\|\bm{L}_i\|_{\ell^2 \to \ell^2} \le 3$. -/
theorem norm_bivOrthonormalJacobiCLM_volume_bivUnitSquare_le (𝕜 : Type*) [RCLike 𝕜] (i : Fin 2) :
    ‖bivOrthonormalJacobiCLM 𝕜 isPosDefBivMeasure_volume_bivUnitSquare
        isCompact_bivUnitSquare.isBounded i‖ ≤ 3 := by
  have hcoord : ∀ z ∈ bivUnitSquare, |z.1| ≤ (1 : ℝ) ∧ |z.2| ≤ (1 : ℝ) := fun z hz ↦
    ⟨abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩, abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hle := Matrix.BlockBanded.norm_toLpCLM_le 𝕜
    (hasUniformBlockBound_bivOrthonormalJacobi_of_isBounded
      isPosDefBivMeasure_volume_bivUnitSquare isCompact_bivUnitSquare.isBounded i)
    (isBandwidthLe_bivOrthonormalJacobi_one volume bivUnitSquare i) zero_le_one
    (bivOrthonormalJacobi_block_bound_of_coord_le
      isPosDefBivMeasure_volume_bivUnitSquare zero_le_one hcoord i)
  rw [bivOrthonormalJacobiCLM_def]
  exact hle.trans (by norm_num)

/-- The unit coordinate vector $e_{(0, 0)}$ belongs to `MemBivMonicJacobiSpace` for every
normalized positive-definite bivariate measure. -/
theorem memBivMonicJacobiSpace_bivUnitCoordVec (𝕜 : Type*) [RCLike 𝕜] {μ : Measure (ℝ × ℝ)}
    {Ω : Set (ℝ × ℝ)} (hμ : IsPosDefBivMeasure μ Ω) :
    MemBivMonicJacobiSpace 𝕜 μ Ω (fun u ↦ algebraMap ℝ 𝕜 (bivUnitCoordVec u)) := by
  classical
  rw [memBivMonicJacobiSpace_iff 𝕜 hμ]
  let u₀ : Sigma (fun n ↦ Fin (n + 1)) := ⟨0, 0⟩
  let c : 𝕜 := algebraMap ℝ 𝕜 (bivGramInvSqrtBlockDiag μ Ω u₀ u₀)
  have heq : (bivGramInvSqrtBlockDiag μ Ω).mulSeq
      (fun u ↦ algebraMap ℝ 𝕜 (bivUnitCoordVec u)) =
      Pi.single (M := fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) u₀ c := by
    funext u
    rw [Matrix.BlockBanded.mulSeq_def, finsum_eq_single _ u₀]
    · by_cases hu0 : u = u₀
      · subst hu0; simp [u₀, bivUnitCoordVec_def, c]
      · have hn0 : u.1 ≠ 0 := fun h1 ↦ hu0 (by cases u; subst h1; simp [u₀, Fin.eq_zero])
        have hentry : bivGramInvSqrtBlockDiag μ Ω u u₀ = 0 :=
          congr_arg (fun M ↦ M u.2 0) (block_bivGramInvSqrtBlockDiag_of_ne μ Ω hn0)
        simp [Pi.single_eq_of_ne hu0, hentry]
    · intro w hw0; simp [u₀, bivUnitCoordVec_def, hw0]
  rw [heq]
  exact (lp.single (E := fun _ : Sigma (fun n ↦ Fin (n + 1)) ↦ 𝕜) 2 u₀ c).property

end UnitSquareWitness

end MeasureTheory
