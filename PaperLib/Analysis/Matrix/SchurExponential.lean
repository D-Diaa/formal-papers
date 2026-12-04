module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Positive-Stable Matrices, Van Loan's Schur Exponential Bound, and Matrix Complex Powers

This module develops spectral real-part extrema (`Matrix.spectralLowerRe` and
`Matrix.spectralUpperRe`), complex positive stability (`Matrix.IsPositiveStable`), Van Loan's
Schur upper-triangular bound for the matrix exponential under the Euclidean operator norm
`Matrix.Norms.L2Operator`, and real-variable complex matrix powers `Matrix.cpow` ($t^A$ for
$t > 0$).

## Main declarations

* `Matrix.spectralLowerRe`, `Matrix.spectralUpperRe`, `Matrix.IsPositiveStable`: spectral
  lower/upper real parts $\beta(A) = \min \mathrm{Re}(\sigma(A))$,
  $\alpha(A) = \max \mathrm{Re}(\sigma(A))$, and positive stability ($\mathrm{Re}\,\lambda > 0$
  for every $\lambda \in \sigma(A)$).
* `Matrix.l2_opNorm_exp_smul_le`, `Matrix.l2_opNorm_exp_smul_ofReal_le`: Golub–Van Loan Schur
  bound $\|e^{t A}\|_{2 \to 2} \le e^{t \alpha(A)} \sum_{k=0}^{|I|-1}
  (\|A\|_{2 \to 2} |I|^{1/2} t)^k / k!$ for $t \ge 0$ (and signed real $t$).
* `Matrix.cpow`, `Matrix.cpow_of_pos`, `Matrix.cpow_add_of_commute`, `Matrix.hasDerivAt_cpow`,
  `Matrix.l2_opNorm_cpow_le_of_le_one`, `Matrix.l2_opNorm_cpow_le_of_one_le`: complex matrix
  powers $t^A = \exp((\log t) A)$ on $(0, \infty)$ with algebraic, derivative, and norm bounds.
* `Matrix.schurExpNonNormalWitness`, `Matrix.schurExpNonNormalWitness_props`: concrete `Fin 2`
  non-normal positive-stable witness.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix Pointwise

namespace Matrix

/-! ### 1. Spectrum, Spectral Real-Part Extrema, and Positive Stability -/

section SpectralStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The infimum of real parts of eigenvalues of `A : Matrix ι ι ℂ`, equal to
$\min \{\mathrm{Re}(z) \mid z \in \sigma(A)\}$ when `ι` is nonempty (and totalized to `0` on
empty index types). -/
def spectralLowerRe (A : Matrix ι ι ℂ) : ℝ :=
  sInf (Complex.re '' spectrum ℂ A)

/-- Definitional unfolding of `Matrix.spectralLowerRe`. -/
theorem spectralLowerRe_def (A : Matrix ι ι ℂ) :
    A.spectralLowerRe = sInf (Complex.re '' spectrum ℂ A) := by
  rw [spectralLowerRe]

/-- The supremum of real parts of eigenvalues of `A : Matrix ι ι ℂ`, known as the spectral
abscissa $\alpha(A) = \max \{\mathrm{Re}(z) \mid z \in \sigma(A)\}$ when `ι` is nonempty
(and totalized to `0` on empty index types). -/
def spectralUpperRe (A : Matrix ι ι ℂ) : ℝ :=
  sSup (Complex.re '' spectrum ℂ A)

/-- Definitional unfolding of `Matrix.spectralUpperRe`. -/
theorem spectralUpperRe_def (A : Matrix ι ι ℂ) :
    A.spectralUpperRe = sSup (Complex.re '' spectrum ℂ A) := by
  rw [spectralUpperRe]

/-- A complex square matrix `A` is **positive stable** when every element of its spectrum has
strictly positive real part. -/
def IsPositiveStable (A : Matrix ι ι ℂ) : Prop :=
  ∀ z ∈ spectrum ℂ A, 0 < z.re

/-- Definitional unfolding of `Matrix.IsPositiveStable`. -/
theorem isPositiveStable_def (A : Matrix ι ι ℂ) :
    A.IsPositiveStable = ∀ z ∈ spectrum ℂ A, 0 < z.re := by
  rw [IsPositiveStable]

/-- Characterization of `Matrix.IsPositiveStable`. -/
theorem isPositiveStable_iff {A : Matrix ι ι ℂ} :
    A.IsPositiveStable ↔ ∀ z ∈ spectrum ℂ A, 0 < z.re := by
  rw [isPositiveStable_def]

/-- On a nonempty finite index type `ι`, the spectrum of `A : Matrix ι ι ℂ` is nonempty. -/
theorem nonempty_spectrum [Nonempty ι] (A : Matrix ι ι ℂ) : (spectrum ℂ A).Nonempty := by
  have hdeg : A.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits A.charpoly).exists_eval_eq_zero hdeg
  exact ⟨z, (mem_spectrum_iff_isRoot_charpoly).mpr hz⟩

/-- For nonempty index types, `A.IsPositiveStable` holds if and only if `0 < A.spectralLowerRe`.
-/
theorem isPositiveStable_iff_spectralLowerRe_pos [Nonempty ι] (A : Matrix ι ι ℂ) :
    A.IsPositiveStable ↔ 0 < A.spectralLowerRe := by
  have hne : (Complex.re '' spectrum ℂ A).Nonempty := (nonempty_spectrum A).image Complex.re
  have hfin : (Complex.re '' spectrum ℂ A).Finite := (finite_spectrum A).image Complex.re
  rw [isPositiveStable_iff, spectralLowerRe_def, hfin.lt_csInf_iff hne]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Every eigenvalue `z ∈ spectrum ℂ A` satisfies `A.spectralLowerRe ≤ z.re`. -/
theorem spectralLowerRe_le_re {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    A.spectralLowerRe ≤ z.re :=
  csInf_le ((finite_spectrum A).image Complex.re).bddBelow ⟨z, hz, rfl⟩

/-- Every eigenvalue `z ∈ spectrum ℂ A` satisfies `z.re ≤ A.spectralUpperRe`. -/
theorem re_le_spectralUpperRe {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    z.re ≤ A.spectralUpperRe :=
  le_csSup ((finite_spectrum A).image Complex.re).bddAbove ⟨z, hz, rfl⟩

/-- On nonempty index types, `A.spectralLowerRe ≤ A.spectralUpperRe`. -/
theorem spectralLowerRe_le_spectralUpperRe [Nonempty ι] (A : Matrix ι ι ℂ) :
    A.spectralLowerRe ≤ A.spectralUpperRe := by
  obtain ⟨z, hz⟩ := nonempty_spectrum A
  exact (spectralLowerRe_le_re hz).trans (re_le_spectralUpperRe hz)

private lemma spectrum_neg_eq (A : Matrix ι ι ℂ) :
    spectrum ℂ (-A) = Neg.neg '' spectrum ℂ A := by
  ext z
  simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hz
    refine ⟨-z, ?_, neg_neg z⟩
    have hneg : ((-z : ℂ) • (1 : Matrix ι ι ℂ) - A) = -(z • (1 : Matrix ι ι ℂ) - (-A)) := by
      rw [neg_smul, sub_neg_eq_add, neg_add, sub_eq_add_neg]
    rwa [hneg, Matrix.det_neg, IsUnit.mul_iff,
      iff_true_intro (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)).isUnit, true_and]
  · rintro ⟨w, hw, rfl⟩
    have hneg : ((-w : ℂ) • (1 : Matrix ι ι ℂ) - (-A)) = -(w • (1 : Matrix ι ι ℂ) - A) := by
      rw [neg_smul, sub_neg_eq_add, add_comm, neg_sub, sub_eq_add_neg]
    rwa [hneg, Matrix.det_neg, IsUnit.mul_iff,
      iff_true_intro (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)).isUnit, true_and]

/-- Negating a matrix reflects `spectralLowerRe` and `spectralUpperRe`:
`(-A).spectralLowerRe = -A.spectralUpperRe`. -/
@[simp]
theorem spectralLowerRe_neg (A : Matrix ι ι ℂ) :
    (-A).spectralLowerRe = -A.spectralUpperRe := by
  rw [spectralLowerRe_def, spectralUpperRe_def, spectrum_neg_eq]
  have himg : Complex.re '' (Neg.neg '' spectrum ℂ A) = -(Complex.re '' spectrum ℂ A) := by
    ext x
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp⟩
    · rintro ⟨z, hz, hzx⟩
      exact ⟨-z, ⟨z, hz, rfl⟩, by simp [hzx]⟩
  rw [himg, Real.sInf_neg]

/-- Negating a matrix reflects `spectralUpperRe` and `spectralLowerRe`:
`(-A).spectralUpperRe = -A.spectralLowerRe`. -/
@[simp]
theorem spectralUpperRe_neg (A : Matrix ι ι ℂ) :
    (-A).spectralUpperRe = -A.spectralLowerRe := by
  simpa using (congrArg Neg.neg (spectralLowerRe_neg (-A))).symm

private lemma spectrum_smul_ofReal (c : ℝ) (A : Matrix ι ι ℂ) :
    spectrum ℂ ((c : ℂ) • A) = (fun z : ℂ ↦ (c : ℂ) * z) '' spectrum ℂ A := by
  by_cases hc : c = 0
  · subst hc
    simp only [Complex.ofReal_zero, zero_smul, zero_mul]
    ext z
    by_cases hι : Nonempty ι
    · obtain ⟨w, hw⟩ := nonempty_spectrum A
      rw [spectrum.zero_eq, Set.mem_singleton_iff, Set.mem_image]
      exact ⟨fun hz ↦ ⟨w, hw, hz.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    · have := not_nonempty_iff.mp hι
      simp [spectrum.of_subsingleton]
  · have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    ext z
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Matrix.isUnit_iff_isUnit_det]
    constructor
    · intro hz
      refine ⟨(c : ℂ)⁻¹ * z, ?_, by field_simp [hc']⟩
      have hfac : ((c : ℂ)⁻¹ * z) • (1 : Matrix ι ι ℂ) - A =
          (c : ℂ)⁻¹ • (z • (1 : Matrix ι ι ℂ) - (c : ℂ) • A) := by
        rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul]
      rw [hfac, Matrix.det_smul, IsUnit.mul_iff, not_and]
      exact fun _ ↦ hz
    · rintro ⟨w, hw, rfl⟩
      have hfac : ((c : ℂ) * w) • (1 : Matrix ι ι ℂ) - (c : ℂ) • A =
          (c : ℂ) • (w • (1 : Matrix ι ι ℂ) - A) := by
        rw [smul_sub, smul_smul]
      rw [hfac, Matrix.det_smul, IsUnit.mul_iff]
      exact fun h ↦ hw h.2

/-- Nonnegative real scaling preserves `spectralLowerRe`:
`((c : ℂ) • A).spectralLowerRe = c * A.spectralLowerRe` for `0 ≤ c`. -/
theorem spectralLowerRe_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    ((c : ℂ) • A).spectralLowerRe = c * A.spectralLowerRe := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [spectralLowerRe_def, spectrum.of_subsingleton]
  · rw [spectralLowerRe_def, spectralLowerRe_def, spectrum_smul_ofReal]
    have himg : Complex.re '' ((fun z : ℂ ↦ (c : ℂ) * z) '' spectrum ℂ A) =
        (fun x : ℝ ↦ c * x) '' (Complex.re '' spectrum ℂ A) := by
      ext x; simp
    rw [himg]
    have hne : (Complex.re '' spectrum ℂ A).Nonempty := (nonempty_spectrum A).image Complex.re
    have hfin : (Complex.re '' spectrum ℂ A).Finite := (finite_spectrum A).image Complex.re
    have hbdd : BddBelow (Complex.re '' spectrum ℂ A) := hfin.bddBelow
    have hmem : sInf (Complex.re '' spectrum ℂ A) ∈ Complex.re '' spectrum ℂ A :=
      hfin.isClosed.csInf_mem hne hbdd
    refine le_antisymm (csInf_le ⟨c * sInf (Complex.re '' spectrum ℂ A), ?_⟩ ⟨_, hmem, rfl⟩)
      (le_csInf (hne.image _) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc

/-- Nonnegative real scaling preserves `spectralUpperRe`:
`((c : ℂ) • A).spectralUpperRe = c * A.spectralUpperRe` for `0 ≤ c`. -/
theorem spectralUpperRe_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    ((c : ℂ) • A).spectralUpperRe = c * A.spectralUpperRe := by
  have h := spectralLowerRe_smul_of_nonneg hc (-A)
  rw [smul_neg, spectralLowerRe_neg, spectralLowerRe_neg] at h
  linarith

/-- For commuting matrices `A, B`,
`A.spectralLowerRe + B.spectralLowerRe ≤ (A + B).spectralLowerRe`. -/
theorem spectralLowerRe_add_of_commute [Nonempty ι] {A B : Matrix ι ι ℂ} (hAB : Commute A B) :
    A.spectralLowerRe + B.spectralLowerRe ≤ (A + B).spectralLowerRe := by
  obtain ⟨α, β, hA, hB, hadd, _⟩ := exists_diag_roots_add_and_mul_of_commute hAB
  rw [spectralLowerRe_def]
  refine le_csInf ((nonempty_spectrum (A + B)).image Complex.re) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic (A + B)).ne_zero,
    hadd, Multiset.mem_map] at hz
  obtain ⟨i, _, rfl⟩ := hz
  have hiA : α i ∈ spectrum ℂ A := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic A).ne_zero, hA,
      Multiset.mem_map]
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hiB : β i ∈ spectrum ℂ B := by
    rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic B).ne_zero, hB,
      Multiset.mem_map]
    exact ⟨i, Finset.mem_univ i, rfl⟩
  exact (add_le_add (spectralLowerRe_le_re hiA) (spectralLowerRe_le_re hiB)).trans_eq
    (Complex.add_re _ _).symm

/-- Sum of two commuting positive-stable matrices is positive stable. -/
theorem IsPositiveStable.add_of_commute {A B : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    (hB : B.IsPositiveStable) (hAB : Commute A B) : (A + B).IsPositiveStable := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [IsPositiveStable, spectrum.of_subsingleton]
  · rw [isPositiveStable_iff_spectralLowerRe_pos] at hA hB ⊢
    exact (add_pos hA hB).trans_le (spectralLowerRe_add_of_commute hAB)

private lemma spectrum_add_scalar (A : Matrix ι ι ℂ) (c : ℂ) :
    spectrum ℂ (A + c • (1 : Matrix ι ι ℂ)) = (fun z : ℂ ↦ z + c) '' spectrum ℂ A := by
  ext z
  simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro hz
    refine ⟨z - c, ?_, sub_add_cancel z c⟩
    have heq : (z - c) • (1 : Matrix ι ι ℂ) - A = z • (1 : Matrix ι ι ℂ) - (A + c • 1) := by
      rw [sub_smul]; abel
    rwa [heq]
  · rintro ⟨w, hw, rfl⟩
    have heq : (w + c) • (1 : Matrix ι ι ℂ) - (A + c • 1) = w • (1 : Matrix ι ι ℂ) - A := by
      rw [add_smul]; abel
    rwa [heq]

/-- Adding a complex scalar `c • 1` with `0 ≤ c.re` preserves positive stability. -/
theorem IsPositiveStable.add_scalar_of_nonneg {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable)
    {c : ℂ} (hc : 0 ≤ c.re) : (A + c • (1 : Matrix ι ι ℂ)).IsPositiveStable := by
  intro z hz
  rw [spectrum_add_scalar] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [Complex.add_re]
  exact add_pos_of_pos_of_nonneg (hA w hw) hc

/-- Adding a nonnegative integer multiple of the identity preserves positive stability. -/
theorem IsPositiveStable.add_natCast {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) (n : ℕ) :
    (A + (n : ℂ) • (1 : Matrix ι ι ℂ)).IsPositiveStable :=
  hA.add_scalar_of_nonneg (by simp)

/-- Every positive-stable matrix has unit determinant (is invertible). -/
theorem IsPositiveStable.isUnit_det {A : Matrix ι ι ℂ} (hA : A.IsPositiveStable) :
    IsUnit A.det := by
  by_contra hnot
  have h0 : (0 : ℂ) ∈ spectrum ℂ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, zero_smul,
      zero_sub, Matrix.det_neg, IsUnit.mul_iff, not_and]
    exact fun _ ↦ hnot
  exact lt_irrefl (0 : ℝ) (by simpa using hA 0 h0)

/-- Similarity conjugation preserves positive stability. -/
theorem IsPositiveStable.conj {P A : Matrix ι ι ℂ} (hP : IsUnit P.det)
    (hA : A.IsPositiveStable) : (P * A * P⁻¹).IsPositiveStable := by
  intro z hz
  apply hA z
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly] at hz ⊢
  have hsc : Matrix.scalar ι z = z • (1 : Matrix ι ι ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hsc] at hz ⊢
  have hdet : (z • (1 : Matrix ι ι ℂ) - P * A * P⁻¹).det =
      (P * (z • (1 : Matrix ι ι ℂ) - A) * P⁻¹).det := by
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv P hP]
  rw [hdet, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, mul_right_comm,
    Ring.mul_inverse_cancel P.det hP, one_mul] at hz
  simpa using hz

/-- A diagonal matrix `diagonal d` is positive stable iff every diagonal entry has positive real
part. -/
@[simp]
theorem isPositiveStable_diagonal_iff {d : ι → ℂ} :
    (diagonal d).IsPositiveStable ↔ ∀ i, 0 < (d i).re := by
  have hspec : spectrum ℂ (diagonal d) = Set.range d := by
    ext z
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
    have hsub : z • (1 : Matrix ι ι ℂ) - diagonal d = diagonal (fun i ↦ z - d i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsub, Matrix.det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  rw [isPositiveStable_iff, hspec]
  simp

end SpectralStability

/-! ### 2. Van Loan's Schur Exponential Norm Bound -/

section VanLoanBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_sqrt_sum_sq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    ‖M‖ ≤ Real.sqrt (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsum_nonneg : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrow : ∀ i : Fin r, ‖(M *ᵥ x.ofLp) i‖ ^ 2 ≤
      (∑ j : Fin r, ‖M i j‖ ^ 2) * ∑ j : Fin r, ‖x.ofLp j‖ ^ 2 := fun i ↦ by
    calc ‖∑ j : Fin r, M i j * x.ofLp j‖ ^ 2
        ≤ (∑ j : Fin r, ‖M i j * x.ofLp j‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
      _ = (∑ j : Fin r, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 := by
            simp only [norm_mul]
      _ ≤ (∑ j : Fin r, ‖M i j‖ ^ 2) * (∑ j : Fin r, ‖x.ofLp j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖M i j‖) (fun j ↦ ‖x.ofLp j‖)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin r) M x‖ ^ 2 ≤
      (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    calc ∑ i : Fin r, ‖(M *ᵥ x.ofLp) i‖ ^ 2
        ≤ ∑ i : Fin r, (∑ j : Fin r, ‖M i j‖ ^ 2) * ∑ j : Fin r, ‖x.ofLp j‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2) * ∑ j : Fin r, ‖x.ofLp j‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin r) M x‖
      = Real.sqrt (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin r) M x‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2) * ‖x‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2) * ‖x‖ := by
          rw [Real.sqrt_mul hsum_nonneg, Real.sqrt_sq (norm_nonneg _)]

private lemma sum_norm_sq_le_card_mul_l2_opNorm_sq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℂ) :
    ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2 ≤ (r : ℝ) * ‖M‖ ^ 2 := by
  have hcol : ∀ j : Fin r, ∑ i : Fin r, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := fun j ↦ by
    let ej : EuclideanSpace ℂ (Fin r) := PiLp.single 2 j (1 : ℂ)
    have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    have hmul := M.l2_opNorm_mulVec ej
    rw [hej, mul_one] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rw [PiLp.norm_sq_eq_of_L2] at hsq
    refine le_trans ?_ hsq
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmi : (M *ᵥ ej.ofLp) i = M i j := by simp [ej, Matrix.mulVec_single]
    change ‖M i j‖ ^ 2 ≤ ‖((EuclideanSpace.equiv (Fin r) ℂ).symm (M *ᵥ ej.ofLp)).ofLp i‖ ^ 2
    simp [hmi]
  rw [Finset.sum_comm]
  calc ∑ j : Fin r, ∑ i : Fin r, ‖M i j‖ ^ 2
      ≤ ∑ _j : Fin r, ‖M‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (r : ℝ) * ‖M‖ ^ 2 := by simp

private lemma sum_norm_sq_conj_unitary {r : ℕ} {U : Matrix (Fin r) (Fin r) ℂ}
    (hU : U ∈ unitaryGroup (Fin r) ℂ) (M : Matrix (Fin r) (Fin r) ℂ) :
    ∑ i : Fin r, ∑ j : Fin r, ‖(star U * M * U) i j‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ ^ 2 := by
  have hright : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have htrace (B : Matrix (Fin r) (Fin r) ℂ) :
      ((∑ i : Fin r, ∑ j : Fin r, ‖B i j‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.conj_mul']
  apply Complex.ofReal_injective
  rw [htrace, htrace]
  have hmul : (star U * M * U)ᴴ * (star U * M * U) = star U * (Mᴴ * M) * U := by
    simp only [Matrix.conjTranspose_mul, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, show U * Uᴴ = 1 from hright, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, show U * star U = 1 from hright, Matrix.one_mul]

private lemma l2_opNorm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) :
    ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x' : EuclideanSpace ℂ α := WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
    have hx' : ‖x'‖ = ‖x‖ := by
      simp only [x', PiLp.norm_eq_of_L2]
      exact congrArg Real.sqrt (e.sum_comp fun k ↦ ‖x.ofLp k‖ ^ 2)
    have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := β) (Matrix.reindex e e M) x‖ =
        ‖(EuclideanSpace.equiv α ℂ).symm (M *ᵥ x'.ofLp)‖ := by
      simp only [PiLp.norm_eq_of_L2, Matrix.ofLp_toEuclideanCLM]
      refine congrArg Real.sqrt ?_
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdot : (Matrix.reindex e e M *ᵥ x.ofLp) (e i) = (M *ᵥ x'.ofLp) i := by
        simp only [x', Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply]
        exact (e.sum_comp (fun j ↦ M i (e.symm j) * x.ofLp j)).symm.trans (by simp)
      change ‖(Matrix.reindex e e M *ᵥ x.ofLp) (e i)‖ ^ 2 = ‖(M *ᵥ x'.ofLp) i‖ ^ 2
      rw [hdot]
    have h1 := M.l2_opNorm_mulVec x'
    rwa [hmul, ← hx']
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let x' : EuclideanSpace ℂ β := WithLp.toLp 2 (fun k ↦ x.ofLp (e.symm k))
    have hx' : ‖x'‖ = ‖x‖ := by
      simp only [x', PiLp.norm_eq_of_L2]
      exact congrArg Real.sqrt (e.symm.sum_comp fun i ↦ ‖x.ofLp i‖ ^ 2)
    have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := α) M x‖ =
        ‖(EuclideanSpace.equiv β ℂ).symm (Matrix.reindex e e M *ᵥ x'.ofLp)‖ := by
      simp only [PiLp.norm_eq_of_L2, Matrix.ofLp_toEuclideanCLM]
      refine congrArg Real.sqrt ?_
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdot : (M *ᵥ x.ofLp) (e.symm k) = (Matrix.reindex e e M *ᵥ x'.ofLp) k := by
        simp only [x', Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact (e.symm.sum_comp (fun j ↦ M (e.symm k) j * x.ofLp j)).symm
      change ‖(M *ᵥ x.ofLp) (e.symm k)‖ ^ 2 = ‖(Matrix.reindex e e M *ᵥ x'.ofLp) k‖ ^ 2
      rw [hdot]
    have h1 := (Matrix.reindex e e M).l2_opNorm_mulVec x'
    rwa [hmul, ← hx']

private lemma exp_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) :
    NormedSpace.exp (Matrix.reindex e e M) = Matrix.reindex e e (NormedSpace.exp M) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hcont : Continuous φ :=
    continuous_matrix fun i j ↦ continuous_id.matrix_elem (e.symm i) (e.symm j)
  have hseries := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map
    φ.toLinearMap.toAddMonoidHom hcont
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Matrix.reindex e e M)).unique ?_
  refine hseries.congr_fun fun k ↦ ?_
  change (k.factorial⁻¹ : ℂ) • (φ M) ^ k = φ ((k.factorial⁻¹ : ℂ) • M ^ k)
  rw [map_smul, map_pow]

private lemma mem_spectrum_of_isUpperTriangular {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsUpperTriangular) (i : Fin r) : T i i ∈ spectrum ℂ T := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    Matrix.charpoly_of_isUpperTriangular T hT, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma isUpperTriangular_exp {r : ℕ} {T : Matrix (Fin r) (Fin r) ℂ}
    (hT : T.IsUpperTriangular) : (NormedSpace.exp T).IsUpperTriangular := by
  intro i j hji
  have hcont : Continuous (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) :=
    continuous_apply_apply i j
  have hsum : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • (T ^ k)) i j)
      (NormedSpace.exp T i j) := by
    let e := Matrix.entryLinearMap ℂ ℂ i j
    exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).map e.toAddMonoidHom hcont
  refine hsum.unique ?_
  have hzero : (fun k : ℕ ↦ ((k.factorial⁻¹ : ℂ) • (T ^ k)) i j) = 0 := by
    ext k
    simp [Matrix.smul_apply, (hT.pow k) hji]
  rw [hzero]
  exact hasSum_zero

private lemma continuous_l2Op_to_pi {α : Type*} [Fintype α] [DecidableEq α]
    {X : Type*} [TopologicalSpace X] {f : X → Matrix α α ℂ}
    (hf : @Continuous X (Matrix α α ℂ) _
      (Matrix.instL2OpMetricSpace (m := α) (n := α) (𝕜 := ℂ)).toUniformSpace.toTopologicalSpace
      f) :
    Continuous f := by
  let _ : MetricSpace (Matrix α α ℂ) := Matrix.instL2OpMetricSpace (m := α) (n := α) (𝕜 := ℂ)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf.continuousAt ε hε] with y hy
  rw [Complex.dist_eq]
  exact (Matrix.norm_apply_le_l2_opNorm (f y - f x) i j).trans_lt (by simpa [dist_eq_norm] using hy)

private noncomputable def duhamelStep {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ)
    (F : ℝ → Matrix (Fin r) (Fin r) ℂ) (s : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  ∫ u in (0 : ℝ)..s, NormedSpace.exp (((s - u : ℝ) : ℂ) • D) * N * F u

private lemma continuous_exp_smul {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • M)) := by
  have h : (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • M)) =
      fun s : ℝ ↦ NormedSpace.exp (s • M) := by
    ext s; rw [Complex.coe_smul]
  rw [h]
  let : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ (Matrix α α ℂ)
  exact continuous_l2Op_to_pi
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))

private lemma continuous_duhamelStep {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ)
    {F : ℝ → Matrix (Fin r) (Fin r) ℂ} (hF : Continuous F) :
    Continuous (duhamelStep D N F) := by
  let K : ℝ → ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun s u ↦ NormedSpace.exp (((s - u : ℝ) : ℂ) • D) * N * F u
  have hK : Continuous K.uncurry :=
    (((continuous_exp_smul D).comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul
      (hF.comp continuous_snd)
  exact continuous_l2Op_to_pi <| by
    change @Continuous _ _ _
      (Matrix.instL2OpMetricSpace (m := Fin r) (n := Fin r)
        (𝕜 := ℂ)).toUniformSpace.toTopologicalSpace
      (fun s ↦ ∫ u in (0 : ℝ)..s, K s u)
    simpa only [K, id_eq] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hK continuous_id

private lemma continuous_duhamelStep_iter {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ)
    (j : ℕ) {F : ℝ → Matrix (Fin r) (Fin r) ℂ} (hF : Continuous F) :
    Continuous ((duhamelStep D N)^[j] F) := by
  induction j with
  | zero => exact hF
  | succ j ih =>
    rw [Function.iterate_succ']
    exact continuous_duhamelStep D N ih

private lemma duhamelStep_add {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ)
    {F G : ℝ → Matrix (Fin r) (Fin r) ℂ} (hF : Continuous F) (hG : Continuous G) (s : ℝ) :
    duhamelStep D N (F + G) s = duhamelStep D N F s + duhamelStep D N G s := by
  have h1 : IntervalIntegrable
      (fun u ↦ NormedSpace.exp (((s - u : ℝ) : ℂ) • D) * N * F u) volume 0 s :=
    (((continuous_exp_smul D).comp (continuous_const.sub continuous_id)).mul continuous_const |>.mul
      hF).intervalIntegrable 0 s
  have h2 : IntervalIntegrable
      (fun u ↦ NormedSpace.exp (((s - u : ℝ) : ℂ) • D) * N * G u) volume 0 s :=
    (((continuous_exp_smul D).comp (continuous_const.sub continuous_id)).mul continuous_const |>.mul
      hG).intervalIntegrable 0 s
  simp only [duhamelStep, Pi.add_apply, Matrix.mul_add]
  exact intervalIntegral.integral_add h1 h2

private lemma duhamel_exp_eq {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (D + N)) =
      NormedSpace.exp ((s : ℂ) • D) +
        duhamelStep D N (fun u ↦ NormedSpace.exp ((u : ℂ) • (D + N))) s := by
  let : NormedAlgebra ℝ (Matrix (Fin r) (Fin r) ℂ) := Matrix.l2OpNormedAlgebraReal
  let G : ℝ → Matrix (Fin r) (Fin r) ℂ :=
    fun u ↦ NormedSpace.exp ((-u : ℝ) • D) * NormedSpace.exp (u • (D + N))
  have hderiv : ∀ u : ℝ, HasDerivAt G
      (NormedSpace.exp ((-u : ℝ) • D) * N * NormedSpace.exp (u • (D + N))) u := fun u ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((-t : ℝ) • D))
        (-(NormedSpace.exp ((-u : ℝ) • D) * D)) u := by
      have h0 : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • D))
          (NormedSpace.exp ((-u : ℝ) • D) * D) (-u) := hasDerivAt_exp_smul_const D (-u)
      have hcomp := h0.scomp u (hasDerivAt_neg u)
      simpa [Function.comp_def] using hcomp
    have hd2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • (D + N)))
        ((D + N) * NormedSpace.exp (u • (D + N))) u :=
      hasDerivAt_exp_smul_const' (D + N) u
    refine (hd1.mul hd2).congr_deriv ?_
    calc -(NormedSpace.exp ((-u : ℝ) • D) * D) * NormedSpace.exp (u • (D + N)) +
          NormedSpace.exp ((-u : ℝ) • D) * ((D + N) * NormedSpace.exp (u • (D + N)))
        = NormedSpace.exp ((-u : ℝ) • D) * (-D + (D + N)) *
            NormedSpace.exp (u • (D + N)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]
      _ = NormedSpace.exp ((-u : ℝ) • D) * N * NormedSpace.exp (u • (D + N)) := by
          rw [neg_add_cancel_left]
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((-u : ℝ) • D) * N * NormedSpace.exp (u • (D + N)))
      volume 0 s :=
    ((((continuous_exp_smul D).comp continuous_neg).mul (continuous_const (y := N)) |>.mul
      (continuous_exp_smul (D + N))).congr (fun u ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, Complex.coe_smul])).intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u) hint
  simp only [G, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at hftc
  let L : Matrix (Fin r) (Fin r) ℂ →L[ℝ] Matrix (Fin r) (Fin r) ℂ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin r) (Fin r) ℂ) (NormedSpace.exp (s • D))
  have hcomp := (L.intervalIntegral_comp_comm hint).symm
  change NormedSpace.exp (s • D) * _ = ∫ x in (0 : ℝ)..s,
    NormedSpace.exp (s • D) *
      (NormedSpace.exp ((-x : ℝ) • D) * N * NormedSpace.exp (x • (D + N))) at hcomp
  rw [hftc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    (Commute.smul_right (Commute.smul_left (Commute.refl D) _) _), ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero, Matrix.one_mul, sub_eq_iff_eq_add] at hcomp
  have hcomp' : NormedSpace.exp (s • (D + N)) =
      NormedSpace.exp (s • D) +
        ∫ u in (0 : ℝ)..s,
          NormedSpace.exp (s • D) *
            (NormedSpace.exp ((-u : ℝ) • D) * N * NormedSpace.exp (u • (D + N))) := by
    rw [hcomp, add_comm]
  rw [Complex.coe_smul, hcomp', ← Complex.coe_smul]
  congr 1
  rw [duhamelStep]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [Complex.coe_smul, sub_smul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    (Commute.smul_right (Commute.smul_left (Commute.refl D) _) _), neg_smul, ← sub_eq_add_neg]

private lemma duhamel_iter_eq {r : ℕ} (D N : Matrix (Fin r) (Fin r) ℂ) (k : ℕ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (D + N)) =
      (∑ j ∈ Finset.range k,
        (duhamelStep D N)^[j] (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • D)) s) +
      (duhamelStep D N)^[k] (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (D + N))) s := by
  have hlin_iter : ∀ (j : ℕ) (F G : ℝ → Matrix (Fin r) (Fin r) ℂ),
      Continuous F → Continuous G →
      (duhamelStep D N)^[j] (F + G) = (duhamelStep D N)^[j] F + (duhamelStep D N)^[j] G :=
    fun j ↦ by
      induction j with
      | zero => exact fun _ _ _ _ ↦ rfl
      | succ j ih =>
        intro F G hF hG
        simp only [Function.iterate_succ', Function.comp_apply, ih F G hF hG]
        ext s i a
        exact congrFun (congrFun (duhamelStep_add D N (continuous_duhamelStep_iter D N j hF)
          (continuous_duhamelStep_iter D N j hG) s) i) a
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (D + N))) =
        (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • D)) +
          duhamelStep D N (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (D + N))) :=
      funext (duhamel_exp_eq D N)
    have hs := congrFun (hlin_iter k (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • D))
      (duhamelStep D N (fun u : ℝ ↦ NormedSpace.exp ((u : ℂ) • (D + N))))
      (continuous_exp_smul D) (continuous_duhamelStep D N (continuous_exp_smul (D + N)))) s
    simp only [Pi.add_apply, ← heq] at hs
    rw [Finset.sum_range_succ, add_assoc, Function.iterate_succ_apply (duhamelStep D N) k,
      ← hs, ← ih]

private lemma duhamel_iter_strict_upper_vanish {r : ℕ} (d : Fin r → ℂ)
    {N : Matrix (Fin r) (Fin r) ℂ} (hN : N.IsUpperTriangular) (hNdiag : ∀ i, N i i = 0)
    (k : ℕ) {F : ℝ → Matrix (Fin r) (Fin r) ℂ} (hF_cont : Continuous F)
    (hF : ∀ u, (F u).IsUpperTriangular) (s : ℝ) (i j : Fin r) (hij : (j : ℕ) < (i : ℕ) + k) :
    ((duhamelStep (Matrix.diagonal d) N)^[k] F s) i j = 0 := by
  induction k generalizing s i j with
  | zero => exact hF s (show j < i from hij)
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply, duhamelStep]
    let e : Matrix (Fin r) (Fin r) ℂ →L[ℝ] ℂ :=
      { toLinearMap := Matrix.entryLinearMap ℝ ℂ i j
        cont := continuous_apply_apply i j }
    change e (∫ u in (0 : ℝ)..s,
      NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
        (duhamelStep (Matrix.diagonal d) N)^[k] F u) = 0
    have hint : IntervalIntegrable (fun u ↦
        NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
          (duhamelStep (Matrix.diagonal d) N)^[k] F u) volume 0 s :=
      ((((continuous_exp_smul (Matrix.diagonal d)).comp (continuous_const.sub continuous_id)).mul
        continuous_const).mul (continuous_duhamelStep_iter _ N k hF_cont)).intervalIntegrable 0 s
    rw [← e.intervalIntegral_comp_comm hint]
    have hzero : ∀ u : ℝ, e (NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
        (duhamelStep (Matrix.diagonal d) N)^[k] F u) = 0 := fun u ↦ by
      change (NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
        (duhamelStep (Matrix.diagonal d) N)^[k] F u) i j = 0
      rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.mul_assoc, Matrix.diagonal_mul,
        Matrix.mul_apply, mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases le_or_gt l i with hli | hil
      · rcases eq_or_lt_of_le hli with rfl | hlt
        · rw [hNdiag l, zero_mul]
        · rw [hN hlt, zero_mul]
      · have hjl : (j : ℕ) < (l : ℕ) + k := by omega
        rw [ih u l j hjl, mul_zero]
    simp_rw [hzero, intervalIntegral.integral_zero]

private lemma l2_opNorm_exp_diagonal_le {r : ℕ} (d : Fin r → ℂ) {α u : ℝ}
    (hd : ∀ i, (d i).re ≤ α) (hu : 0 ≤ u) :
    ‖NormedSpace.exp ((u : ℂ) • Matrix.diagonal d)‖ ≤ Real.exp (u * α) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp,
    Complex.re_ofReal_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hd i) hu)

private lemma l2_opNorm_duhamel_iter_le {r : ℕ} (d : Fin r → ℂ) (N : Matrix (Fin r) (Fin r) ℂ)
    {α : ℝ} (hd : ∀ i, (d i).re ≤ α) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(duhamelStep (Matrix.diagonal d) N)^[k]
      (fun u ↦ NormedSpace.exp ((u : ℂ) • Matrix.diagonal d)) s‖ ≤
      Real.exp (s * α) * (‖N‖ * s) ^ k / (k.factorial : ℝ) := by
  induction k generalizing s with
  | zero =>
    simpa using l2_opNorm_exp_diagonal_le d hd hs
  | succ k ih =>
    simp only [Function.iterate_succ', Function.comp_apply, duhamelStep]
    have hnorm_bound : ∀ u ∈ Set.Ioc (0 : ℝ) s,
        ‖NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
          (duhamelStep (Matrix.diagonal d) N)^[k]
            (fun v ↦ NormedSpace.exp ((v : ℂ) • Matrix.diagonal d)) u‖ ≤
          (Real.exp (s * α) * ‖N‖ ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1.le
      have hsu : 0 ≤ s - u := sub_nonneg.mpr hu.2
      have h1 := l2_opNorm_exp_diagonal_le d hd hsu
      have h2 := ih hu0
      calc ‖NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d) * N *
              (duhamelStep (Matrix.diagonal d) N)^[k]
                (fun v ↦ NormedSpace.exp ((v : ℂ) • Matrix.diagonal d)) u‖
          ≤ ‖NormedSpace.exp (((s - u : ℝ) : ℂ) • Matrix.diagonal d)‖ * ‖N‖ *
              ‖(duhamelStep (Matrix.diagonal d) N)^[k]
                (fun v ↦ NormedSpace.exp ((v : ℂ) • Matrix.diagonal d)) u‖ := by
            refine (Matrix.l2_opNorm_mul _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ Real.exp ((s - u) * α) * ‖N‖ *
              (Real.exp (u * α) * (‖N‖ * u) ^ k / (k.factorial : ℝ)) := by
            gcongr
        _ = (Real.exp ((s - u) * α) * Real.exp (u * α)) *
              (‖N‖ * ‖N‖ ^ k / (k.factorial : ℝ) * u ^ k) := by
            rw [mul_pow]; ring
        _ = (Real.exp (s * α) * ‖N‖ ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by
            rw [← Real.exp_add, show (s - u) * α + u * α = s * α by ring, ← pow_succ']
            ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs
      (ae_of_all volume hnorm_bound)
      ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 s)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ, Nat.cast_mul, mul_pow]
    field_simp
    push_cast
    ring

/-- **Golub–Van Loan Schur exponential bound**: for any finite complex square matrix
`A : Matrix ι ι ℂ` and `t ≥ 0`, under the Euclidean operator norm `Matrix.Norms.L2Operator`,
$\|e^{t A}\|_{2 \to 2} \le e^{t \alpha(A)} \sum_{k=0}^{|\iota|-1}
\frac{(\|A\|_{2 \to 2} |\iota|^{1/2} t)^k}{k!}$. -/
theorem l2_opNorm_exp_smul_le (A : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤
      Real.exp (t * A.spectralUpperRe) *
        ∑ k ∈ Finset.range (Fintype.card ι),
          (‖A‖ * Real.sqrt (Fintype.card ι) * t) ^ k / (k.factorial : ℝ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (Matrix ι ι ℂ) := inferInstance
    rw [Subsingleton.elim (NormedSpace.exp ((t : ℂ) • A)) 0, norm_zero]
    positivity
  · let r : ℕ := Fintype.card ι
    let e : ι ≃ Fin r := Fintype.equivFin ι
    let A' : Matrix (Fin r) (Fin r) ℂ := Matrix.reindex e e A
    obtain ⟨U, hU, hT⟩ := exists_mem_unitaryGroup_isUpperTriangular A'
    let T : Matrix (Fin r) (Fin r) ℂ := star U * A' * U
    have hT' : T.IsUpperTriangular := hT
    let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ T i i)
    let N : Matrix (Fin r) (Fin r) ℂ := T - D
    have hN_tri : N.IsUpperTriangular := hT'.sub (Matrix.blockTriangular_diagonal _)
    have hN_diag : ∀ i, N i i = 0 := fun i ↦ by simp [N, D]
    have hT_eq : T = D + N := by simp [N]
    have hstarU_unit : IsUnit (star U) := ⟨⟨star U, U, Unitary.star_mul_self_of_mem hU,
      mem_unitaryGroup_iff.mp hU⟩, rfl⟩
    have hU_coe_inv : (star U)⁻¹ = U :=
      Matrix.inv_eq_right_inv (Unitary.star_mul_self_of_mem hU)
    have hconj_exp : NormedSpace.exp ((t : ℂ) • T) =
        star U * NormedSpace.exp ((t : ℂ) • A') * U := by
      have hsm : (t : ℂ) • T = star U * ((t : ℂ) • A') * (star U)⁻¹ := by
        simp only [T, hU_coe_inv, Matrix.smul_mul, Matrix.mul_smul]
      rw [hsm, Matrix.exp_conj _ _ hstarU_unit, hU_coe_inv]
    have hnorm_eq : ‖NormedSpace.exp ((t : ℂ) • A)‖ = ‖NormedSpace.exp ((t : ℂ) • T)‖ := by
      have hre : Matrix.reindex e e ((t : ℂ) • A) = (t : ℂ) • A' := rfl
      rw [← l2_opNorm_reindex e, ← exp_reindex, hre, hconj_exp]
      symm
      rw [CStarRing.norm_mul_mem_unitary _ hU,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU)]
    have hN_norm : ‖N‖ ≤ ‖A‖ * Real.sqrt r := by
      have hsum_le : ∑ i : Fin r, ∑ j : Fin r, ‖N i j‖ ^ 2 ≤
          ∑ i : Fin r, ∑ j : Fin r, ‖T i j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp [hN_diag i]
        · simp [N, D, hij]
      have hT_sum : ∑ i : Fin r, ∑ j : Fin r, ‖T i j‖ ^ 2 ≤ (r : ℝ) * ‖A‖ ^ 2 := by
        calc ∑ i : Fin r, ∑ j : Fin r, ‖T i j‖ ^ 2
            = ∑ i : Fin r, ∑ j : Fin r, ‖A' i j‖ ^ 2 := sum_norm_sq_conj_unitary hU A'
          _ ≤ (r : ℝ) * ‖A'‖ ^ 2 := sum_norm_sq_le_card_mul_l2_opNorm_sq A'
          _ = (r : ℝ) * ‖A‖ ^ 2 := by rw [l2_opNorm_reindex]
      calc ‖N‖ ≤ Real.sqrt (∑ i : Fin r, ∑ j : Fin r, ‖N i j‖ ^ 2) :=
            l2_opNorm_le_sqrt_sum_sq N
        _ ≤ Real.sqrt ((r : ℝ) * ‖A‖ ^ 2) := Real.sqrt_le_sqrt (hsum_le.trans hT_sum)
        _ = ‖A‖ * Real.sqrt r := by
            rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq (norm_nonneg A), mul_comm]
    have hd_le : ∀ i : Fin r, (T i i).re ≤ A.spectralUpperRe := fun i ↦ by
      have hiT : T i i ∈ spectrum ℂ T := mem_spectrum_of_isUpperTriangular hT' i
      have hspec_T : spectrum ℂ T = spectrum ℂ A := by
        have heq1 : spectrum ℂ T = spectrum ℂ A' := by
          ext z
          simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
          have hdet : (z • (1 : Matrix (Fin r) (Fin r) ℂ) - T).det =
              (star U * (z • (1 : Matrix (Fin r) (Fin r) ℂ) - A') * U).det := by
            congr 1
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Unitary.star_mul_self_of_mem hU]
          rw [hdet, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
            Unitary.star_mul_self_of_mem hU, Matrix.det_one, one_mul]
        have heq2 : spectrum ℂ A' = spectrum ℂ A :=
          AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e) A
        exact heq1.trans heq2
      exact re_le_spectralUpperRe (hspec_T ▸ hiT)
    have hvanish :
        (duhamelStep D N)^[r] (fun u ↦ NormedSpace.exp ((u : ℂ) • (D + N))) t = 0 := by
      ext i j
      apply duhamel_iter_strict_upper_vanish (fun k ↦ T k k) hN_tri hN_diag r
        (continuous_exp_smul (D + N)) (fun u ↦ isUpperTriangular_exp (by
          rw [← hT_eq]
          intro a b hab
          simp [Matrix.smul_apply, hT' hab])) t i j
      omega
    have hdecomp := duhamel_iter_eq D N r t
    rw [← hT_eq] at hvanish hdecomp
    rw [hvanish, add_zero] at hdecomp
    rw [hnorm_eq, hdecomp]
    calc ‖∑ j ∈ Finset.range r,
            (duhamelStep D N)^[j] (fun u ↦ NormedSpace.exp ((u : ℂ) • D)) t‖
        ≤ ∑ j ∈ Finset.range r,
            ‖(duhamelStep D N)^[j] (fun u ↦ NormedSpace.exp ((u : ℂ) • D)) t‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range r,
            Real.exp (t * A.spectralUpperRe) * (‖N‖ * t) ^ j / (j.factorial : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ l2_opNorm_duhamel_iter_le (fun k ↦ T k k) N hd_le j ht
      _ ≤ ∑ j ∈ Finset.range r,
            Real.exp (t * A.spectralUpperRe) * (‖A‖ * Real.sqrt r * t) ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          gcongr
      _ = Real.exp (t * A.spectralUpperRe) *
            ∑ j ∈ Finset.range r, (‖A‖ * Real.sqrt r * t) ^ j / (j.factorial : ℝ) := by
          simp_rw [mul_div_assoc]
          exact (Finset.mul_sum _ _ _).symm

/-- Signed-time Golub–Van Loan Schur exponential bound: for any `A : Matrix ι ι ℂ` and `t : ℝ`,
under `Matrix.Norms.L2Operator`,
$\|e^{t A}\|_{2 \to 2} \le \exp(\dots) \sum_{k=0}^{|\iota|-1}
\frac{(\|A\|_{2 \to 2} |\iota|^{1/2} |t|)^k}{k!}$, where the exponent uses `t * α(A)` for
`0 ≤ t` and `t * β(A)` for `t < 0`. -/
theorem l2_opNorm_exp_smul_ofReal_le (A : Matrix ι ι ℂ) (t : ℝ) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤
      Real.exp (if 0 ≤ t then t * A.spectralUpperRe else t * A.spectralLowerRe) *
        ∑ k ∈ Finset.range (Fintype.card ι),
          (‖A‖ * Real.sqrt (Fintype.card ι) * |t|) ^ k / (k.factorial : ℝ) := by
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, abs_of_nonneg ht]
    exact l2_opNorm_exp_smul_le A ht
  · rw [ite_eq_right ht]
    push Not at ht
    rw [abs_of_neg ht]
    have hsm : (t : ℂ) • A = ((-t : ℝ) : ℂ) • (-A) := by
      simp [Complex.ofReal_neg, neg_smul, smul_neg]
    rw [hsm]
    have h := l2_opNorm_exp_smul_le (-A) (neg_nonneg.mpr ht.le)
    simpa [spectralUpperRe_neg, norm_neg, neg_mul, mul_neg] using h

end VanLoanBound

/-! ### 3. Complex Matrix Powers $t^A$ for $t > 0$ -/

section MatrixCPow

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real-variable complex matrix power $t^A = \exp((\log t) A)$ for $t > 0$ (totalized to
`0` for $t \le 0$). -/
def cpow (t : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if 0 < t then NormedSpace.exp ((Real.log t : ℂ) • A) else 0

/-- Definitional unfolding of `Matrix.cpow`. -/
theorem cpow_def (t : ℝ) (A : Matrix ι ι ℂ) :
    cpow t A = if 0 < t then NormedSpace.exp ((Real.log t : ℂ) • A) else 0 := by
  rw [cpow]

/-- For `0 < t`, `Matrix.cpow t A = NormedSpace.exp ((Real.log t : ℂ) • A)`. -/
theorem cpow_of_pos {t : ℝ} (ht : 0 < t) (A : Matrix ι ι ℂ) :
    cpow t A = NormedSpace.exp ((Real.log t : ℂ) • A) := by
  rw [cpow_def, ite_eq_left ht]

/-- For `t ≤ 0`, `Matrix.cpow t A = 0`. -/
@[simp]
theorem cpow_of_nonpos {t : ℝ} (ht : t ≤ 0) (A : Matrix ι ι ℂ) :
    cpow t A = 0 := by
  rw [cpow_def, ite_eq_right (not_lt.mpr ht)]

/-- For `0 < t`, `Matrix.cpow t 0 = 1`. -/
@[simp]
theorem cpow_zero_mat {t : ℝ} (ht : 0 < t) :
    cpow t (0 : Matrix ι ι ℂ) = 1 := by
  rw [cpow_of_pos ht, smul_zero, NormedSpace.exp_zero]

/-- At `t = 1`, `Matrix.cpow 1 A = 1`. -/
@[simp]
theorem cpow_one (A : Matrix ι ι ℂ) : cpow 1 A = 1 := by
  rw [cpow_of_pos zero_lt_one, Real.log_one, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]

private lemma exp_smul_one (z : ℂ) :
    NormedSpace.exp (z • (1 : Matrix ι ι ℂ)) = Complex.exp z • (1 : Matrix ι ι ℂ) := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  ext i j; by_cases hij : i = j <;> simp [hij, ← Complex.exp_eq_exp_ℂ]

/-- For `0 < t` and scalar `c : ℂ`, `Matrix.cpow t (c • 1) = (t : ℂ) ^ c • 1`. -/
@[simp]
theorem cpow_scalar {t : ℝ} (ht : 0 < t) (c : ℂ) :
    cpow t (c • (1 : Matrix ι ι ℂ)) = (t : ℂ) ^ c • (1 : Matrix ι ι ℂ) := by
  rw [cpow_of_pos ht, smul_smul, exp_smul_one, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le, mul_comm]

/-- For `0 < t` and `n : ℕ`, `Matrix.cpow t ((n : ℂ) • 1) = (t : ℂ) ^ n • 1`. -/
theorem cpow_natCast_mul_one {t : ℝ} (ht : 0 < t) (n : ℕ) :
    cpow t ((n : ℂ) • (1 : Matrix ι ι ℂ)) = (t : ℂ) ^ n • (1 : Matrix ι ι ℂ) := by
  rw [cpow_scalar ht (n : ℂ), Complex.cpow_natCast]

/-- For `0 < t` and commuting matrices `A, B`, `cpow t (A + B) = cpow t A * cpow t B`. -/
theorem cpow_add_of_commute {t : ℝ} (ht : 0 < t) {A B : Matrix ι ι ℂ} (hAB : Commute A B) :
    cpow t (A + B) = cpow t A * cpow t B := by
  rw [cpow_of_pos ht, cpow_of_pos ht, cpow_of_pos ht, smul_add]
  exact Matrix.exp_add_of_commute _ _ (hAB.smul_left _ |>.smul_right _)

/-- For `0 < t` and scalar `c : ℂ`, `cpow t (A + c • 1) = (t : ℂ) ^ c • cpow t A`. -/
theorem cpow_add_scalar {t : ℝ} (ht : 0 < t) (A : Matrix ι ι ℂ) (c : ℂ) :
    cpow t (A + c • (1 : Matrix ι ι ℂ)) = (t : ℂ) ^ c • cpow t A := by
  rw [cpow_add_of_commute ht (Commute.smul_right (Commute.one_right A) c), cpow_scalar ht c,
    Matrix.mul_smul, Matrix.mul_one]

/-- For `0 < t`, `cpow t (-A) = (cpow t A)⁻¹`. -/
@[simp]
theorem cpow_neg {t : ℝ} (ht : 0 < t) (A : Matrix ι ι ℂ) :
    cpow t (-A) = (cpow t A)⁻¹ := by
  rw [cpow_of_pos ht, cpow_of_pos ht, smul_neg, Matrix.exp_neg]

/-- Similarity equivariance for `Matrix.cpow`. -/
theorem cpow_conj {P A : Matrix ι ι ℂ} (hP : IsUnit P.det) (t : ℝ) :
    cpow t (P * A * P⁻¹) = P * cpow t A * P⁻¹ := by
  by_cases ht : 0 < t
  · have hsm : (Real.log t : ℂ) • (P * A * P⁻¹) = P * ((Real.log t : ℂ) • A) * P⁻¹ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [cpow_of_pos ht, cpow_of_pos ht, hsm]
    exact Matrix.exp_conj P ((Real.log t : ℂ) • A) ((Matrix.isUnit_iff_isUnit_det P).mpr hP)
  · have hle : t ≤ 0 := not_lt.mp ht
    simp [cpow_of_nonpos hle]

/-- Multiplicativity in the base: for `0 < s` and `0 < t`, `cpow (s * t) A = cpow s A * cpow t A`.
-/
theorem cpow_mul_of_pos {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (A : Matrix ι ι ℂ) :
    cpow (s * t) A = cpow s A * cpow t A := by
  rw [cpow_of_pos (mul_pos hs ht), cpow_of_pos hs, cpow_of_pos ht,
    Real.log_mul hs.ne' ht.ne', Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl A).smul_left _ |>.smul_right _)

/-- Entrywise evaluation of `Matrix.cpow` on a diagonal matrix for `0 < t`. -/
@[simp]
theorem cpow_diagonal {t : ℝ} (ht : 0 < t) (d : ι → ℂ) :
    cpow t (diagonal d) = diagonal (fun i ↦ (t : ℂ) ^ (d i)) := by
  rw [cpow_of_pos ht, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1; ext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le,
    mul_comm]

/-- `t ↦ Matrix.cpow t A` is continuous on `(0, ∞)`. -/
theorem continuousOn_cpow (A : Matrix ι ι ℂ) :
    ContinuousOn (fun t : ℝ ↦ cpow t A) (Set.Ioi 0) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ NormedSpace.exp ((Real.log t : ℂ) • A)) (Set.Ioi 0) :=
    (continuous_exp_smul A).continuousOn.comp
      (Real.continuousOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne')
      fun _ _ ↦ Set.mem_univ _
  exact hcont.congr fun _ hx ↦ cpow_of_pos (Set.mem_Ioi.mp hx) A

/-- Derivative of `t ↦ Matrix.cpow t A` at any `x > 0`:
$\frac{\mathrm{d}}{\mathrm{d}x} x^A = x^{-1} A x^A$. -/
theorem hasDerivAt_cpow (A : Matrix ι ι ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ cpow t A) (x⁻¹ • (A * cpow x A)) x := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
  have hexp0 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (A * NormedSpace.exp (Real.log x • A)) (Real.log x) :=
    hasDerivAt_exp_smul_const' A (Real.log x)
  have hexp : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (Real.log t • A))
      (x⁻¹ • (A * NormedSpace.exp (Real.log x • A))) x := hexp0.scomp x hlog
  have heq : (fun t : ℝ ↦ cpow t A) =ᶠ[𝓝 x]
      fun t : ℝ ↦ NormedSpace.exp (Real.log t • A) := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [cpow_of_pos (Set.mem_Ioi.mp ht), Complex.coe_smul]
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [cpow_of_pos hx, Complex.coe_smul]

section CPowNormBounds

open scoped Matrix.Norms.L2Operator

/-- Schur norm bound for `Matrix.cpow t A` on `0 < t ≤ 1`:
`‖t^A‖ ≤ t ^ β(A) * ∑ k < |ι|, (‖A‖ * √|ι| * (-log t))^k / k!`. -/
theorem l2_opNorm_cpow_le_of_le_one (A : Matrix ι ι ℂ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖cpow t A‖ ≤
      t ^ A.spectralLowerRe *
        ∑ k ∈ Finset.range (Fintype.card ι),
          (‖A‖ * Real.sqrt (Fintype.card ι) * (-Real.log t)) ^ k / (k.factorial : ℝ) := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have habs : |Real.log t| = -Real.log t := abs_of_nonpos hlog
  rw [cpow_of_pos ht0]
  have h := l2_opNorm_exp_smul_ofReal_le A (Real.log t)
  rw [habs] at h
  refine h.trans_eq ?_
  congr 1
  by_cases h0 : 0 ≤ Real.log t
  · have hlog0 : Real.log t = 0 := le_antisymm hlog h0
    have ht_eq : t = 1 := (Real.log_eq_zero.mp hlog0).resolve_left ht0.ne' |>.resolve_right
      (by linarith)
    simp [ht_eq]
  · rw [ite_eq_right h0]
    exact (Real.rpow_def_of_pos ht0 _).symm

/-- Schur norm bound for `Matrix.cpow t A` on `1 ≤ t`:
`‖t^A‖ ≤ t ^ α(A) * ∑ k < |ι|, (‖A‖ * √|ι| * log t)^k / k!`. -/
theorem l2_opNorm_cpow_le_of_one_le (A : Matrix ι ι ℂ) {t : ℝ} (ht1 : 1 ≤ t) :
    ‖cpow t A‖ ≤
      t ^ A.spectralUpperRe *
        ∑ k ∈ Finset.range (Fintype.card ι),
          (‖A‖ * Real.sqrt (Fintype.card ι) * Real.log t) ^ k / (k.factorial : ℝ) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht1
  rw [cpow_of_pos ht0]
  have h := l2_opNorm_exp_smul_le A hlog
  refine h.trans_eq ?_
  congr 1
  exact (Real.rpow_def_of_pos ht0 _).symm

/-- Unified Schur norm bound for `Matrix.cpow t A` for any `t > 0`. -/
theorem l2_opNorm_cpow_le (A : Matrix ι ι ℂ) {t : ℝ} (ht0 : 0 < t) :
    ‖cpow t A‖ ≤
      (if t ≤ 1 then t ^ A.spectralLowerRe else t ^ A.spectralUpperRe) *
        ∑ k ∈ Finset.range (Fintype.card ι),
          (‖A‖ * Real.sqrt (Fintype.card ι) * |Real.log t|) ^ k / (k.factorial : ℝ) := by
  by_cases ht1 : t ≤ 1
  · rw [ite_eq_left ht1, abs_of_nonpos (Real.log_nonpos ht0.le ht1)]
    exact l2_opNorm_cpow_le_of_le_one A ht0 ht1
  · rw [ite_eq_right ht1, abs_of_nonneg (Real.log_nonneg (le_of_not_ge ht1))]
    exact l2_opNorm_cpow_le_of_one_le A (le_of_not_ge ht1)

end CPowNormBounds

end MatrixCPow

/-! ### 4. Concrete `Fin 2` Non-Normal Positive-Stable Witness -/

section Witness

/-- Concrete `2 × 2` upper-triangular shear `[[2, 1], [0, 1]]` that is positive stable with
spectrum `{1, 2}` yet non-normal. -/
def schurExpNonNormalWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (2 : ℂ) else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 1 else 0

/-- Definitional unfolding of `Matrix.schurExpNonNormalWitness`. -/
theorem schurExpNonNormalWitness_def :
    schurExpNonNormalWitness =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (2 : ℂ)
        else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [schurExpNonNormalWitness]

/-- Entrywise evaluation of `Matrix.schurExpNonNormalWitness`. -/
@[simp]
theorem schurExpNonNormalWitness_apply (i j : Fin 2) :
    schurExpNonNormalWitness i j =
      if i = 0 ∧ j = 0 then (2 : ℂ)
      else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then 1 else 0 := by
  rw [schurExpNonNormalWitness_def, Matrix.of_apply]

/-- `Matrix.schurExpNonNormalWitness` is positive stable, non-normal, has `spectralLowerRe = 1`,
and `spectralUpperRe = 2`. -/
theorem schurExpNonNormalWitness_props :
    schurExpNonNormalWitness.IsPositiveStable ∧
      ¬ IsStarNormal schurExpNonNormalWitness ∧
      schurExpNonNormalWitness.spectralLowerRe = 1 ∧
      schurExpNonNormalWitness.spectralUpperRe = 2 := by
  let M := schurExpNonNormalWitness
  have hspec : spectrum ℂ M = {(1 : ℂ), 2} := by
    ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
      Matrix.eval_charpoly (M := M)]
    have hdet : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det = (z - 2) * (z - 1) := by
      rw [Matrix.det_fin_two]
      simp [M]
    have hsc : Matrix.scalar (Fin 2) z = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hsc, hdet, mul_eq_zero, sub_eq_zero, sub_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_comm]
  have hpos : M.IsPositiveStable := by
    intro z hz
    rw [hspec, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num
  have hnot_norm : ¬ IsStarNormal M := by
    intro h
    have heq := congrFun (congrFun (star_comm_self' M) 0) 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at heq
    simp [M, star_apply] at heq
  have himg : Complex.re '' spectrum ℂ M = {(1 : ℝ), 2} := by
    rw [hspec]
    ext x
    simp
  have hlow : M.spectralLowerRe = 1 := by
    rw [spectralLowerRe_def, himg, csInf_pair]
    norm_num
  have hupp : M.spectralUpperRe = 2 := by
    rw [spectralUpperRe_def, himg, csSup_pair]
    norm_num
  exact ⟨hpos, hnot_norm, hlow, hupp⟩

end Witness

end Matrix
