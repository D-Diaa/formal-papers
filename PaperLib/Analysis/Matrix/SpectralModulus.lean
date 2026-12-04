/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Matrix Spectral Modulus, Positive-Definite Extremes, and Exponential Stability

For real square matrices $M \in M_{n \times n}(\mathbb{R})$, this module develops the maximal and
minimal eigenvalue moduli
$\rho_{\max}(M) = \max_{\lambda \in \sigma(M)} |\lambda|$ and
$\rho_{\min}(M) = \min_{\lambda \in \sigma(M)} |\lambda|$ (defaulting to $0$ on an empty index
type), their identification with the extreme Hermitian eigenvalues on positive semidefinite and
positive definite matrices, and the spectral mapping formula for matrix exponentials linking
Hurwitz stability to discrete-time spectral contraction.

## Main declarations

- `Matrix.maxEigenvalueModulus`, `Matrix.maxEigenvalueModulus_def`,
  `Matrix.maxEigenvalueModulus_nonneg`, `Matrix.norm_le_maxEigenvalueModulus`,
  `Matrix.maxEigenvalueModulus_le_iff`,
  `Matrix.exists_mem_spectrum_norm_eq_maxEigenvalueModulus`,
  `Matrix.maxEigenvalueModulus_le_l2_opNorm`, `Matrix.maxEigenvalueModulus_smul`,
  `Matrix.maxEigenvalueModulus_transpose`.
- `Matrix.minEigenvalueModulus`, `Matrix.minEigenvalueModulus_def`,
  `Matrix.minEigenvalueModulus_nonneg`, `Matrix.minEigenvalueModulus_le_norm`,
  `Matrix.le_minEigenvalueModulus_iff`,
  `Matrix.exists_mem_spectrum_norm_eq_minEigenvalueModulus`,
  `Matrix.minEigenvalueModulus_le_maxEigenvalueModulus`, `Matrix.minEigenvalueModulus_smul`,
  `Matrix.minEigenvalueModulus_transpose`.
- `Matrix.PosSemidef.maxEigenvalueModulus_eq_maxEigenvalue`,
  `Matrix.PosSemidef.minEigenvalueModulus_eq_minEigenvalue`,
  `Matrix.PosSemidef.maxEigenvalueModulus_eq_l2_opNorm`,
  `Matrix.PosDef.minEigenvalueModulus_pos`, `Matrix.PosDef.maxEigenvalueModulus_pos`,
  `Matrix.PosDef.maxEigenvalueModulus_inv`, `Matrix.PosDef.minEigenvalueModulus_inv`,
  `Matrix.PosDef.minEigenvalueModulus_mul_dotProduct_le`,
  `Matrix.PosDef.dotProduct_le_maxEigenvalueModulus_mul`.
- `Matrix.mem_spectrum_exp_iff`, `Matrix.maxEigenvalueModulus_exp_smul`,
  `Matrix.maxEigenvalueModulus_exp`, `Matrix.log_maxEigenvalueModulus_exp`,
  `Matrix.isHurwitzStable_iff_maxEigenvalueModulus_exp_lt_one`,
  `Matrix.isHurwitzStable_iff_forall_pos_maxEigenvalueModulus_exp_smul_lt_one`,
  `Matrix.isHurwitzStable_iff_neg_log_maxEigenvalueModulus_exp_pos`.
- Concrete `Fin 2` witnesses `Matrix.maxEigenvalueModulus_diag_neg_two_neg_one`,
  `Matrix.isHurwitzStable_diag_neg_two_neg_one`,
  `Matrix.not_isHurwitzStable_diag_neg_one_one`, and
  `Matrix.posDef_diag_two_four_inv_moduli`.
-/

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-! ### Private spectral helpers -/

section PrivateHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_le_l2_opNorm_of_mem_spectrum {M : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M.toComplex) : ‖z‖ ≤ ‖M‖ := by
  have hne : Nonempty n := not_isEmpty_iff.mp fun _ ↦
    Set.notMem_empty z (spectrum.of_subsingleton (R := ℂ) M.toComplex ▸ hz)
  have : Nontrivial (EuclideanSpace ℂ n) := by
    obtain ⟨i₀⟩ := hne
    exact ⟨⟨0, EuclideanSpace.single i₀ (1 : ℂ), fun h ↦ (zero_ne_one : (0 : ℂ) ≠ 1) <| by
      simpa using congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp i₀) h⟩⟩
  have hzT : z ∈ spectrum ℂ (toEuclideanCLM (𝕜 := ℂ) M.toComplex) := by
    change z ∈ spectrum ℂ ((toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv M.toComplex)
    rwa [AlgEquiv.spectrum_eq]
  have hle : ‖z‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) M.toComplex‖ :=
    spectrum.norm_le_norm_of_mem hzT
  rwa [l2_opNorm_toEuclideanCLM, l2_opNorm_toComplex] at hle

private lemma bddAbove_norm_image_spectrum (M : Matrix n n ℝ) :
    BddAbove (norm '' spectrum ℂ M.toComplex) :=
  ⟨‖M‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_l2_opNorm_of_mem_spectrum hz⟩

private lemma bddBelow_norm_image_spectrum (M : Matrix n n ℝ) :
    BddBelow (norm '' spectrum ℂ M.toComplex) :=
  ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩

private lemma isCompact_spectrum_toComplex [Nonempty n] (M : Matrix n n ℝ) :
    IsCompact (spectrum ℂ M.toComplex) := by
  have : Nontrivial (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    exact ⟨⟨0, 1, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) <| by
      simpa using congrArg (fun T ↦ (T (EuclideanSpace.single i₀ 1)).ofLp i₀) h.symm⟩⟩
  exact spectrum.isCompact M.toComplex

private lemma spectrum_toComplex_transpose (M : Matrix n n ℝ) :
    spectrum ℂ Mᵀ.toComplex = spectrum ℂ M.toComplex := by
  ext z
  rw [mem_spectrum_toComplex_iff_aeval_eq_zero, mem_spectrum_toComplex_iff_aeval_eq_zero,
    Matrix.charpoly_transpose]

private lemma spectrum_toComplex_smul_real [Nonempty n] (c : ℝ) (M : Matrix n n ℝ) :
    spectrum ℂ (c • M).toComplex = ((c : ℂ) * ·) '' spectrum ℂ M.toComplex := by
  ext z
  have hsmul : (c • M).toComplex = (c : ℂ) • M.toComplex := by
    simpa using toComplex_smul_real (𝕜 := ℝ) c M
  rw [hsmul]
  rcases eq_or_ne c 0 with rfl | hc
  · have : Nontrivial (Matrix n n ℂ) := inferInstance
    simp only [Complex.ofReal_zero, zero_smul, spectrum.zero_eq, Set.mem_singleton_iff,
      Set.mem_image, zero_mul]
    constructor
    · rintro rfl
      obtain ⟨w, hw⟩ := nonempty_spectrum_toComplex M
      exact ⟨w, hw, rfl⟩
    · rintro ⟨_, _, rfl⟩; rfl
  · let u : ℂˣ := Units.mk0 (c : ℂ) (Complex.ofReal_ne_zero.mpr hc)
    have hu : (u : ℂ) = (c : ℂ) := rfl
    constructor
    · intro hz
      refine ⟨(c : ℂ)⁻¹ * z, ?_, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc) z⟩
      have h := (spectrum.smul_mem_smul_iff (a := M.toComplex) (s := (c : ℂ)⁻¹ * z) (r := u)).mp
      rw [Units.smul_def, Units.smul_def, hu, smul_eq_mul,
        mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc)] at h
      exact h hz
    · rintro ⟨w, hw, rfl⟩
      have h := (spectrum.smul_mem_smul_iff (a := M.toComplex) (s := w) (r := u)).mpr hw
      simpa [Units.smul_def, hu] using h

private lemma spectrum_toComplex_of_isHermitian {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    spectrum ℂ M.toComplex = Complex.ofReal '' Set.range hM.eigenvalues := by
  ext z
  rw [mem_spectrum_toComplex_iff_aeval_eq_zero, hM.charpoly_eq, map_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma norm_image_spectrum_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    norm '' spectrum ℂ M.toComplex = Set.range hM.isHermitian.eigenvalues := by
  rw [spectrum_toComplex_of_isHermitian hM.isHermitian, Set.image_image]
  ext r
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Complex.norm_real,
    Real.norm_eq_abs]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (abs_of_nonneg (hM.eigenvalues_nonneg i)).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, abs_of_nonneg (hM.eigenvalues_nonneg i)⟩

end PrivateHelpers

/-! ### Maximal Eigenvalue Modulus -/

section MaxEigenvalueModulus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **maximal eigenvalue modulus** (spectral radius)
$\rho_{\max}(M) = \sup_{\lambda \in \sigma(M)} |\lambda|$ of a real square matrix
`M : Matrix n n ℝ`, evaluating to `0` when the spectrum is empty. -/
noncomputable def maxEigenvalueModulus (M : Matrix n n ℝ) : ℝ :=
  @ite _ (spectrum ℂ M.toComplex).Nonempty (Classical.propDecidable _)
    (sSup (norm '' spectrum ℂ M.toComplex)) 0

/-- Definitional expansion of `Matrix.maxEigenvalueModulus`. -/
theorem maxEigenvalueModulus_def (M : Matrix n n ℝ) :
    M.maxEigenvalueModulus =
      @ite _ (spectrum ℂ M.toComplex).Nonempty (Classical.propDecidable _)
        (sSup (norm '' spectrum ℂ M.toComplex)) 0 := by
  rfl

@[simp]
theorem maxEigenvalueModulus_of_isEmpty [IsEmpty n] (M : Matrix n n ℝ) :
    M.maxEigenvalueModulus = 0 := by
  rw [maxEigenvalueModulus_def]
  simp

/-- The maximal eigenvalue modulus is always nonnegative. -/
theorem maxEigenvalueModulus_nonneg (M : Matrix n n ℝ) : 0 ≤ M.maxEigenvalueModulus := by
  rw [maxEigenvalueModulus_def]
  split_ifs with hne
  · obtain ⟨z, hz⟩ := hne
    exact (norm_nonneg z).trans
      (le_csSup (bddAbove_norm_image_spectrum M) (Set.mem_image_of_mem norm hz))
  · exact le_rfl

/-- Every complex eigenvalue of `M` has modulus at most `M.maxEigenvalueModulus`. -/
theorem norm_le_maxEigenvalueModulus {M : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M.toComplex) : ‖z‖ ≤ M.maxEigenvalueModulus := by
  classical
  rw [maxEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hz⟩ h]
  exact le_csSup (bddAbove_norm_image_spectrum M) (Set.mem_image_of_mem norm hz)

/-- Characterization of upper bounds on `M.maxEigenvalueModulus` for `0 ≤ r`. -/
theorem maxEigenvalueModulus_le_iff {M : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r) :
    M.maxEigenvalueModulus ≤ r ↔ ∀ z ∈ spectrum ℂ M.toComplex, ‖z‖ ≤ r := by
  refine ⟨fun h z hz ↦ (norm_le_maxEigenvalueModulus hz).trans h, fun h ↦ ?_⟩
  rw [maxEigenvalueModulus_def]
  split_ifs with hne
  · exact csSup_le (hne.image norm) fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ h z hz
  · exact hr

/-- On a nonempty index type, `M.maxEigenvalueModulus` is attained at an eigenvalue of `M`. -/
theorem exists_mem_spectrum_norm_eq_maxEigenvalueModulus [Nonempty n] (M : Matrix n n ℝ) :
    ∃ z ∈ spectrum ℂ M.toComplex, ‖z‖ = M.maxEigenvalueModulus := by
  classical
  have hcomp : IsCompact (norm '' spectrum ℂ M.toComplex) :=
    (isCompact_spectrum_toComplex M).image continuous_norm
  have hne : (spectrum ℂ M.toComplex).Nonempty := nonempty_spectrum_toComplex M
  obtain ⟨z, hz, hnorm⟩ := hcomp.sSup_mem (hne.image norm)
  exact ⟨z, hz, by rw [maxEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h, hnorm]⟩

/-- The maximal eigenvalue modulus is bounded above by the Euclidean operator norm. -/
theorem maxEigenvalueModulus_le_l2_opNorm (M : Matrix n n ℝ) :
    M.maxEigenvalueModulus ≤ ‖M‖ :=
  (maxEigenvalueModulus_le_iff (norm_nonneg M)).mpr fun _ hz ↦
    norm_le_l2_opNorm_of_mem_spectrum hz

@[simp]
theorem maxEigenvalueModulus_zero : (0 : Matrix n n ℝ).maxEigenvalueModulus = 0 := by
  refine le_antisymm ?_ (maxEigenvalueModulus_nonneg _)
  refine (maxEigenvalueModulus_le_iff le_rfl).mpr fun z hz ↦ ?_
  rcases isEmpty_or_nonempty n with _ | _
  · exact (Set.notMem_empty z
      (spectrum.of_subsingleton (R := ℂ) (0 : Matrix n n ℝ).toComplex ▸ hz)).elim
  · have : Nontrivial (Matrix n n ℂ) := inferInstance
    rw [toComplex_zero, spectrum.zero_eq, Set.mem_singleton_iff] at hz
    simp [hz]

@[simp]
theorem maxEigenvalueModulus_one [Nonempty n] : (1 : Matrix n n ℝ).maxEigenvalueModulus = 1 := by
  classical
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have h1 : spectrum ℂ (1 : Matrix n n ℝ).toComplex = {1} := by
    rw [toComplex_one, spectrum.one_eq]
  rw [maxEigenvalueModulus_def]
  have hne : (spectrum ℂ (1 : Matrix n n ℝ).toComplex).Nonempty := by rw [h1]; exact ⟨1, rfl⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, h1]
  simp

/-- Positive homogeneity of the maximal eigenvalue modulus under real scalar multiplication. -/
theorem maxEigenvalueModulus_smul (c : ℝ) (M : Matrix n n ℝ) :
    (c • M).maxEigenvalueModulus = |c| * M.maxEigenvalueModulus := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · refine le_antisymm ?_ ?_
    · refine (maxEigenvalueModulus_le_iff
        (mul_nonneg (abs_nonneg c) (maxEigenvalueModulus_nonneg M))).mpr fun w hw ↦ ?_
      rw [spectrum_toComplex_smul_real] at hw
      rcases hw with ⟨z, hz, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_maxEigenvalueModulus hz) (abs_nonneg c)
    · obtain ⟨z, hz, hzEq⟩ := exists_mem_spectrum_norm_eq_maxEigenvalueModulus M
      have hw : (c : ℂ) * z ∈ spectrum ℂ (c • M).toComplex := by
        rw [spectrum_toComplex_smul_real]
        exact ⟨z, hz, rfl⟩
      have hle := norm_le_maxEigenvalueModulus hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hzEq] at hle
      exact hle

@[simp]
theorem maxEigenvalueModulus_transpose (M : Matrix n n ℝ) :
    Mᵀ.maxEigenvalueModulus = M.maxEigenvalueModulus := by
  rw [maxEigenvalueModulus_def, maxEigenvalueModulus_def]
  exact congrArg
    (fun S : Set ℂ ↦ @ite _ S.Nonempty (Classical.propDecidable _) (sSup (norm '' S)) 0)
    (spectrum_toComplex_transpose M)

end MaxEigenvalueModulus

/-! ### Minimal Eigenvalue Modulus -/

section MinEigenvalueModulus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The **minimal eigenvalue modulus**
$\rho_{\min}(M) = \inf_{\lambda \in \sigma(M)} |\lambda|$ of a real square matrix
`M : Matrix n n ℝ`, evaluating to `0` when the spectrum is empty. -/
noncomputable def minEigenvalueModulus (M : Matrix n n ℝ) : ℝ :=
  @ite _ (spectrum ℂ M.toComplex).Nonempty (Classical.propDecidable _)
    (sInf (norm '' spectrum ℂ M.toComplex)) 0

/-- Definitional expansion of `Matrix.minEigenvalueModulus`. -/
theorem minEigenvalueModulus_def (M : Matrix n n ℝ) :
    M.minEigenvalueModulus =
      @ite _ (spectrum ℂ M.toComplex).Nonempty (Classical.propDecidable _)
        (sInf (norm '' spectrum ℂ M.toComplex)) 0 := by
  rfl

@[simp]
theorem minEigenvalueModulus_of_isEmpty [IsEmpty n] (M : Matrix n n ℝ) :
    M.minEigenvalueModulus = 0 := by
  rw [minEigenvalueModulus_def]
  simp

/-- The minimal eigenvalue modulus is always nonnegative. -/
theorem minEigenvalueModulus_nonneg (M : Matrix n n ℝ) : 0 ≤ M.minEigenvalueModulus := by
  rw [minEigenvalueModulus_def]
  split_ifs with hne
  · exact le_csInf (hne.image norm) fun _ ⟨z, _, hzEq⟩ ↦ hzEq ▸ norm_nonneg z
  · exact le_rfl

/-- `M.minEigenvalueModulus` is a lower bound on the modulus of every eigenvalue of `M`. -/
theorem minEigenvalueModulus_le_norm {M : Matrix n n ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M.toComplex) : M.minEigenvalueModulus ≤ ‖z‖ := by
  classical
  rw [minEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hz⟩ h]
  exact csInf_le (bddBelow_norm_image_spectrum M) (Set.mem_image_of_mem norm hz)

/-- Characterization of lower bounds on `M.minEigenvalueModulus` on a nonempty index type. -/
theorem le_minEigenvalueModulus_iff [Nonempty n] {M : Matrix n n ℝ} {r : ℝ} :
    r ≤ M.minEigenvalueModulus ↔ ∀ z ∈ spectrum ℂ M.toComplex, r ≤ ‖z‖ := by
  classical
  refine ⟨fun h z hz ↦ h.trans (minEigenvalueModulus_le_norm hz), fun h ↦ ?_⟩
  have hne : (spectrum ℂ M.toComplex).Nonempty := nonempty_spectrum_toComplex M
  rw [minEigenvalueModulus_def, ite_eq_left_iff.mpr fun h' ↦ absurd hne h']
  exact le_csInf (hne.image norm) fun _ ⟨z, hz, hzEq⟩ ↦ hzEq ▸ h z hz

/-- On a nonempty index type, `M.minEigenvalueModulus` is attained at an eigenvalue of `M`. -/
theorem exists_mem_spectrum_norm_eq_minEigenvalueModulus [Nonempty n] (M : Matrix n n ℝ) :
    ∃ z ∈ spectrum ℂ M.toComplex, ‖z‖ = M.minEigenvalueModulus := by
  classical
  have hcomp : IsCompact (norm '' spectrum ℂ M.toComplex) :=
    (isCompact_spectrum_toComplex M).image continuous_norm
  have hne : (spectrum ℂ M.toComplex).Nonempty := nonempty_spectrum_toComplex M
  obtain ⟨z, hz, hnorm⟩ := hcomp.sInf_mem (hne.image norm)
  exact ⟨z, hz, by rw [minEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h, hnorm]⟩

/-- The minimal eigenvalue modulus does not exceed the maximal eigenvalue modulus. -/
theorem minEigenvalueModulus_le_maxEigenvalueModulus [Nonempty n] (M : Matrix n n ℝ) :
    M.minEigenvalueModulus ≤ M.maxEigenvalueModulus := by
  obtain ⟨z, hz, _⟩ := exists_mem_spectrum_norm_eq_minEigenvalueModulus M
  exact (minEigenvalueModulus_le_norm hz).trans (norm_le_maxEigenvalueModulus hz)

@[simp]
theorem minEigenvalueModulus_zero : (0 : Matrix n n ℝ).minEigenvalueModulus = 0 := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact minEigenvalueModulus_of_isEmpty _
  · exact le_antisymm
      ((minEigenvalueModulus_le_maxEigenvalueModulus _).trans (by simp))
      (minEigenvalueModulus_nonneg _)

@[simp]
theorem minEigenvalueModulus_one [Nonempty n] : (1 : Matrix n n ℝ).minEigenvalueModulus = 1 := by
  classical
  have : Nontrivial (Matrix n n ℂ) := inferInstance
  have h1 : spectrum ℂ (1 : Matrix n n ℝ).toComplex = {1} := by
    rw [toComplex_one, spectrum.one_eq]
  rw [minEigenvalueModulus_def]
  have hne : (spectrum ℂ (1 : Matrix n n ℝ).toComplex).Nonempty := by rw [h1]; exact ⟨1, rfl⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h, h1]
  simp

/-- Positive homogeneity of the minimal eigenvalue modulus under real scalar multiplication. -/
theorem minEigenvalueModulus_smul (c : ℝ) (M : Matrix n n ℝ) :
    (c • M).minEigenvalueModulus = |c| * M.minEigenvalueModulus := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨z, hz, hzEq⟩ := exists_mem_spectrum_norm_eq_minEigenvalueModulus M
      have hw : (c : ℂ) * z ∈ spectrum ℂ (c • M).toComplex := by
        rw [spectrum_toComplex_smul_real]
        exact ⟨z, hz, rfl⟩
      have hle := minEigenvalueModulus_le_norm hw
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hzEq] at hle
      exact hle
    · refine le_minEigenvalueModulus_iff.mpr fun w hw ↦ ?_
      rw [spectrum_toComplex_smul_real] at hw
      rcases hw with ⟨z, hz, rfl⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (minEigenvalueModulus_le_norm hz) (abs_nonneg c)

@[simp]
theorem minEigenvalueModulus_transpose (M : Matrix n n ℝ) :
    Mᵀ.minEigenvalueModulus = M.minEigenvalueModulus := by
  rw [minEigenvalueModulus_def, minEigenvalueModulus_def]
  exact congrArg
    (fun S : Set ℂ ↦ @ite _ S.Nonempty (Classical.propDecidable _) (sInf (norm '' S)) 0)
    (spectrum_toComplex_transpose M)

end MinEigenvalueModulus

/-! ### Positive Semidefinite and Positive Definite Specializations -/

section PosDefSpecializations

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- For a real positive semidefinite matrix, `maxEigenvalueModulus` agrees with the largest
Hermitian eigenvalue. -/
theorem PosSemidef.maxEigenvalueModulus_eq_maxEigenvalue {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : M.maxEigenvalueModulus = hM.isHermitian.maxEigenvalue := by
  classical
  have hne : (spectrum ℂ M.toComplex).Nonempty := nonempty_spectrum_toComplex M
  rw [maxEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h,
    norm_image_spectrum_of_posSemidef hM, ← hM.isHermitian.maxEigenvalue_eq_sSup_range]

/-- For a real positive semidefinite matrix, `minEigenvalueModulus` agrees with the smallest
Hermitian eigenvalue. -/
theorem PosSemidef.minEigenvalueModulus_eq_minEigenvalue {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : M.minEigenvalueModulus = hM.isHermitian.minEigenvalue := by
  classical
  have hne : (spectrum ℂ M.toComplex).Nonempty := nonempty_spectrum_toComplex M
  rw [minEigenvalueModulus_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h,
    norm_image_spectrum_of_posSemidef hM, ← hM.isHermitian.minEigenvalue_eq_sInf_range]

/-- For a real positive semidefinite matrix, `maxEigenvalueModulus` equals the Euclidean operator
norm. -/
theorem PosSemidef.maxEigenvalueModulus_eq_l2_opNorm {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : M.maxEigenvalueModulus = ‖M‖ := by
  rw [hM.maxEigenvalueModulus_eq_maxEigenvalue, hM.l2_opNorm_eq_maxEigenvalue]

/-- A real positive definite matrix has strictly positive minimal eigenvalue modulus. -/
theorem PosDef.minEigenvalueModulus_pos {M : Matrix n n ℝ} (hM : M.PosDef) :
    0 < M.minEigenvalueModulus := by
  rw [hM.posSemidef.minEigenvalueModulus_eq_minEigenvalue]
  exact hM.minEigenvalue_pos

/-- A real positive definite matrix has strictly positive maximal eigenvalue modulus. -/
theorem PosDef.maxEigenvalueModulus_pos {M : Matrix n n ℝ} (hM : M.PosDef) :
    0 < M.maxEigenvalueModulus :=
  hM.minEigenvalueModulus_pos.trans_le (minEigenvalueModulus_le_maxEigenvalueModulus M)

/-- The maximal eigenvalue modulus of the inverse of a positive definite matrix is the reciprocal
of its minimal eigenvalue modulus. -/
theorem PosDef.maxEigenvalueModulus_inv {M : Matrix n n ℝ} (hM : M.PosDef) :
    M⁻¹.maxEigenvalueModulus = M.minEigenvalueModulus⁻¹ := by
  rw [hM.inv.posSemidef.maxEigenvalueModulus_eq_maxEigenvalue,
    hM.posSemidef.minEigenvalueModulus_eq_minEigenvalue, hM.maxEigenvalue_inv]

/-- The minimal eigenvalue modulus of the inverse of a positive definite matrix is the reciprocal
of its maximal eigenvalue modulus. -/
theorem PosDef.minEigenvalueModulus_inv {M : Matrix n n ℝ} (hM : M.PosDef) :
    M⁻¹.minEigenvalueModulus = M.maxEigenvalueModulus⁻¹ := by
  rw [hM.inv.posSemidef.minEigenvalueModulus_eq_minEigenvalue,
    hM.posSemidef.maxEigenvalueModulus_eq_maxEigenvalue, hM.minEigenvalue_inv]

/-- Lower Rayleigh-quotient bound for a real positive definite matrix via `minEigenvalueModulus`. -/
theorem PosDef.minEigenvalueModulus_mul_dotProduct_le {M : Matrix n n ℝ} (hM : M.PosDef)
    (x : n → ℝ) : M.minEigenvalueModulus * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
  rw [hM.posSemidef.minEigenvalueModulus_eq_minEigenvalue]
  exact hM.isHermitian.minEigenvalue_mul_dotProduct_le x

/-- Upper Rayleigh-quotient bound for a real positive definite matrix via `maxEigenvalueModulus`. -/
theorem PosDef.dotProduct_le_maxEigenvalueModulus_mul {M : Matrix n n ℝ} (hM : M.PosDef)
    (x : n → ℝ) : x ⬝ᵥ M *ᵥ x ≤ M.maxEigenvalueModulus * (x ⬝ᵥ x) := by
  rw [hM.posSemidef.maxEigenvalueModulus_eq_maxEigenvalue]
  exact hM.isHermitian.dotProduct_le_maxEigenvalue_mul x

end PosDefSpecializations

/-! ### Matrix Exponential Spectral Mapping and Hurwitz Margin -/

section ExponentialSpectralMapping

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Spectral mapping theorem for the complex matrix exponential**: the eigenvalues of `exp A`
are precisely `Complex.exp z` for `z ∈ spectrum ℂ A`. -/
theorem mem_spectrum_exp_iff (A : Matrix n n ℂ) (w : ℂ) :
    w ∈ spectrum ℂ (NormedSpace.exp A) ↔ ∃ z ∈ spectrum ℂ A, w = Complex.exp z := by
  let e : Matrix n n ℂ ≃ₐ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    (toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    .restrictScalars ℚ ℂ _
  have h1 : spectrum ℂ (NormedSpace.exp A) = spectrum ℂ (NormedSpace.exp (e A)) := by
    have he : e (NormedSpace.exp A) = NormedSpace.exp (e A) :=
      toEuclideanCLM_exp_rclike (𝕜 := ℂ) A
    rw [← AlgEquiv.spectrum_eq e (NormedSpace.exp A), he]
  have h2 : spectrum ℂ (NormedSpace.exp (e A)) = NormedSpace.exp '' spectrum ℂ (e A) :=
    ContinuousLinearMap.spectrum_exp (e A)
  rw [h1, h2, AlgEquiv.spectrum_eq e A, ← Complex.exp_eq_exp_ℂ]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩

/-- For `0 ≤ t`, the maximal eigenvalue modulus of `exp (t • M)` equals
`Real.exp (t * M.spectralAbscissa)`. -/
theorem maxEigenvalueModulus_exp_smul [Nonempty n] (M : Matrix n n ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • M)).maxEigenvalueModulus = Real.exp (t * M.spectralAbscissa) := by
  have hspec : ∀ w : ℂ, w ∈ spectrum ℂ (NormedSpace.exp (t • M)).toComplex ↔
      ∃ z ∈ spectrum ℂ M.toComplex, w = Complex.exp ((t : ℂ) * z) := by
    intro w
    rw [toComplex_exp, mem_spectrum_exp_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [spectrum_toComplex_smul_real] at hu
      rcases hu with ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(t : ℂ) * z, ?_, rfl⟩
      rw [spectrum_toComplex_smul_real]
      exact ⟨z, hz, rfl⟩
  have hnorm_exp : ∀ z : ℂ, ‖Complex.exp ((t : ℂ) * z)‖ = Real.exp (t * z.re) := fun z ↦ by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine le_antisymm ?_ ?_
  · refine (maxEigenvalueModulus_le_iff (Real.exp_pos _).le).mpr fun w hw ↦ ?_
    rcases (hspec w).mp hw with ⟨z, hz, rfl⟩
    rw [hnorm_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (re_le_spectralAbscissa hz) ht)
  · obtain ⟨z, hz, hzre⟩ := exists_mem_spectrum_re_eq_spectralAbscissa M
    have hw : Complex.exp ((t : ℂ) * z) ∈ spectrum ℂ (NormedSpace.exp (t • M)).toComplex :=
      (hspec _).mpr ⟨z, hz, rfl⟩
    have hle := norm_le_maxEigenvalueModulus hw
    rwa [hnorm_exp, hzre] at hle

/-- The maximal eigenvalue modulus of `exp M` equals `Real.exp M.spectralAbscissa`. -/
theorem maxEigenvalueModulus_exp [Nonempty n] (M : Matrix n n ℝ) :
    (NormedSpace.exp M).maxEigenvalueModulus = Real.exp M.spectralAbscissa := by
  simpa using maxEigenvalueModulus_exp_smul M zero_le_one

/-- The logarithm of the maximal eigenvalue modulus of `exp M` recovers `M.spectralAbscissa`. -/
theorem log_maxEigenvalueModulus_exp [Nonempty n] (M : Matrix n n ℝ) :
    Real.log (NormedSpace.exp M).maxEigenvalueModulus = M.spectralAbscissa := by
  rw [maxEigenvalueModulus_exp, Real.log_exp]

/-- A real square matrix on a nonempty index type is Hurwitz-stable iff `exp M` has maximal
eigenvalue modulus strictly less than `1`. -/
theorem isHurwitzStable_iff_maxEigenvalueModulus_exp_lt_one [Nonempty n] (M : Matrix n n ℝ) :
    M.IsHurwitzStable ↔ (NormedSpace.exp M).maxEigenvalueModulus < 1 := by
  rw [isHurwitzStable_iff_spectralAbscissa_lt_zero, maxEigenvalueModulus_exp, Real.exp_lt_one_iff]

/-- Hurwitz stability is equivalent to strict spectral contraction of `exp (t • M)` for every
positive time `t > 0`. -/
theorem isHurwitzStable_iff_forall_pos_maxEigenvalueModulus_exp_smul_lt_one [Nonempty n]
    (M : Matrix n n ℝ) :
    M.IsHurwitzStable ↔ ∀ t : ℝ, 0 < t → (NormedSpace.exp (t • M)).maxEigenvalueModulus < 1 := by
  constructor
  · intro hM t ht
    rw [maxEigenvalueModulus_exp_smul M ht.le, Real.exp_lt_one_iff]
    exact mul_neg_of_pos_of_neg ht ((isHurwitzStable_iff_spectralAbscissa_lt_zero M).mp hM)
  · intro h
    rw [isHurwitzStable_iff_maxEigenvalueModulus_exp_lt_one]
    simpa using h 1 zero_lt_one

/-- Hurwitz stability is equivalent to positivity of the exponential spectral margin
`-Real.log (NormedSpace.exp M).maxEigenvalueModulus`. -/
theorem isHurwitzStable_iff_neg_log_maxEigenvalueModulus_exp_pos [Nonempty n] (M : Matrix n n ℝ) :
    M.IsHurwitzStable ↔ 0 < -Real.log (NormedSpace.exp M).maxEigenvalueModulus := by
  rw [isHurwitzStable_iff_spectralAbscissa_lt_zero, log_maxEigenvalueModulus_exp, neg_pos]

end ExponentialSpectralMapping

/-! ### Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

private lemma spectrum_toComplex_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    spectrum ℂ (Matrix.diagonal d).toComplex = Complex.ofReal '' Set.range d := by
  ext z
  rw [mem_spectrum_toComplex_iff_aeval_eq_zero, Matrix.charpoly_diagonal, map_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

private lemma spectrum_toComplex_diagonal_fin_two (a b : ℝ) :
    spectrum ℂ (Matrix.diagonal (![a, b] : Fin 2 → ℝ)).toComplex = {(a : ℂ), (b : ℂ)} := by
  rw [spectrum_toComplex_diagonal]
  ext z
  simp only [Set.mem_image, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, rfl⟩

/-- Concrete Hurwitz-stable `2 × 2` diagonal witness `diag(-2, -1)` with maximal eigenvalue
modulus `2` and minimal eigenvalue modulus `1`. -/
theorem maxEigenvalueModulus_diag_neg_two_neg_one :
    (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).maxEigenvalueModulus = 2 ∧
      (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).minEigenvalueModulus = 1 := by
  have hspec := spectrum_toComplex_diagonal_fin_two (-2) (-1)
  constructor
  · refine le_antisymm ?_ ?_
    · refine (maxEigenvalueModulus_le_iff (by norm_num)).mpr fun z hz ↦ ?_
      rw [hspec] at hz
      rcases hz with rfl | rfl <;> norm_num
    · have hmem : ((-2 : ℝ) : ℂ) ∈
          spectrum ℂ (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).toComplex := by
        rw [hspec]; simp
      have hle := norm_le_maxEigenvalueModulus hmem
      norm_num at hle
      exact hle
  · refine le_antisymm ?_ ?_
    · have hmem : ((-1 : ℝ) : ℂ) ∈
          spectrum ℂ (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).toComplex := by
        rw [hspec]; simp
      have hle := minEigenvalueModulus_le_norm hmem
      norm_num at hle
      exact hle
    · refine le_minEigenvalueModulus_iff.mpr fun z hz ↦ ?_
      rw [hspec] at hz
      rcases hz with rfl | rfl <;> norm_num

/-- `diag(-2, -1)` is Hurwitz-stable and its exponential has maximal eigenvalue modulus
`Real.exp (-1) < 1`. -/
theorem isHurwitzStable_diag_neg_two_neg_one :
    (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).IsHurwitzStable ∧
      (NormedSpace.exp (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ))).maxEigenvalueModulus < 1 := by
  have hspec := spectrum_toComplex_diagonal_fin_two (-2) (-1)
  have hhurw : (Matrix.diagonal (![-2, -1] : Fin 2 → ℝ)).IsHurwitzStable := by
    rw [isHurwitzStable_iff_spectralAbscissa_lt_zero, spectralAbscissa_lt_iff_forall_re_lt]
    intro z hz
    rw [hspec] at hz
    rcases hz with rfl | rfl <;> norm_num
  exact ⟨hhurw, (isHurwitzStable_iff_maxEigenvalueModulus_exp_lt_one _).mp hhurw⟩

/-- Negative witness: `diag(-1, 1)` is not Hurwitz-stable and its exponential has maximal
eigenvalue modulus at least `1`. -/
theorem not_isHurwitzStable_diag_neg_one_one :
    ¬(Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)).IsHurwitzStable ∧
      1 ≤ (NormedSpace.exp (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ))).maxEigenvalueModulus := by
  have hspec := spectrum_toComplex_diagonal_fin_two (-1) 1
  have hnot : ¬(Matrix.diagonal (![-1, 1] : Fin 2 → ℝ)).IsHurwitzStable := by
    rw [isHurwitzStable_iff_spectralAbscissa_lt_zero, spectralAbscissa_lt_iff_forall_re_lt]
    push Not
    refine ⟨((1 : ℝ) : ℂ), by rw [hspec]; simp, by norm_num⟩
  have hge : 1 ≤ (NormedSpace.exp (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ))).maxEigenvalueModulus :=
    not_lt.mp (mt (isHurwitzStable_iff_maxEigenvalueModulus_exp_lt_one _).mpr hnot)
  exact ⟨hnot, hge⟩

/-- Positive-definite `2 × 2` witness `diag(2, 4)` illustrating `PosDef.maxEigenvalueModulus_inv`
and `PosDef.minEigenvalueModulus_inv`. -/
theorem posDef_diag_two_four_inv_moduli :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
    M.PosDef ∧ M.maxEigenvalueModulus = 4 ∧ M.minEigenvalueModulus = 2 ∧
      M⁻¹.maxEigenvalueModulus = 2⁻¹ ∧ M⁻¹.minEigenvalueModulus = 4⁻¹ := by
  intro M
  have hpd : M.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hspec := spectrum_toComplex_diagonal_fin_two 2 4
  have hmax : M.maxEigenvalueModulus = 4 := by
    refine le_antisymm ?_ ?_
    · refine (maxEigenvalueModulus_le_iff (by norm_num)).mpr fun z hz ↦ ?_
      rw [hspec] at hz
      rcases hz with rfl | rfl <;> norm_num
    · have hmem : ((4 : ℝ) : ℂ) ∈ spectrum ℂ M.toComplex := by rw [hspec]; simp
      have hle := norm_le_maxEigenvalueModulus hmem
      norm_num at hle
      exact hle
  have hmin : M.minEigenvalueModulus = 2 := by
    refine le_antisymm ?_ ?_
    · have hmem : ((2 : ℝ) : ℂ) ∈ spectrum ℂ M.toComplex := by rw [hspec]; simp
      have hle := minEigenvalueModulus_le_norm hmem
      norm_num at hle
      exact hle
    · refine le_minEigenvalueModulus_iff.mpr fun z hz ↦ ?_
      rw [hspec] at hz
      rcases hz with rfl | rfl <;> norm_num
  exact ⟨hpd, hmax, hmin, by rw [hpd.maxEigenvalueModulus_inv, hmin],
    by rw [hpd.minEigenvalueModulus_inv, hmax]⟩

end ConcreteWitnesses

end Matrix
