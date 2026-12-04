/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.HoffmanWielandt
public import TauCeti.Analysis.Matrix.SpectralMeasure.Wasserstein

import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Asymptotically Equivalent Matrix Families and Gray's Theorem

This module develops the normalized Frobenius norm, asymptotic equivalence of square matrix
families, Gray's eigenvalue distribution theorem, spectral cluster approximation from approximate
eigenvectors, and a sharpness counterexample showing that uniform Euclidean operator-norm
boundedness cannot be dropped for unbounded test functions.

## Main declarations

* `Matrix.normalizedFrobeniusNorm`: the normalized Frobenius norm
  `|A| = ((card n)⁻¹ ∑ i j, ‖A i j‖²) ^ (1 / 2)` on `Matrix n n 𝕜`.
* `Matrix.IsAsymptoticallyEquivalent`: two families `A, B : (i : ι) → Matrix (n i) (n i) 𝕜`
  along a filter `l` have uniformly bounded Euclidean operator norms and
  `normalizedFrobeniusNorm (A i - B i) → 0`.
* `Matrix.tendsto_wassersteinEDist_spectralMeasure_of_isAsymptoticallyEquivalent`: convergence of
  quadratic Wasserstein distance between empirical spectral measures.
* `Matrix.tendsto_integral_spectralMeasure_sub_of_isAsymptoticallyEquivalent`: **Gray's theorem**,
  showing `∫ f dL_{A i} - ∫ f dL_{B i} → 0` for every continuous `f : ℝ → ℝ`.
* `Matrix.exists_eigenvalue_cluster_approx`, `Matrix.exists_real_eigenvalue_cluster_approx`:
  an approximate eigenvector `u` (`‖A u - μ u‖ < min ε (ε * δ)`) yields a nonempty spectral
  cluster `I = {i | |λᵢ - μ| < ε}` and an eigenvector expansion within `δ` (both complex
  Hermitian and real-symmetric matrices).
* `Matrix.exists_not_tendsto_integral_spectralMeasure_of_unbounded_l2_opNorm`: sharpness
  counterexample for `f(x) = x ^ 3` when the uniform operator-norm bound is omitted.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Matrix

/-! ### 1. Normalized Frobenius Norm -/

section NormalizedFrobenius

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The normalized Frobenius norm `|A| = ((card n)⁻¹ ∑ i j, ‖A i j‖ ^ 2) ^ (1 / 2)` on
`Matrix n n 𝕜`. Defined directly from matrix entries to avoid norm-instance diamonds between
`Matrix.Norms.Frobenius` and `Matrix.Norms.L2Operator`. -/
def normalizedFrobeniusNorm (A : Matrix n n 𝕜) : ℝ :=
  Real.sqrt ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2)

/-- Definitional unfolding of `Matrix.normalizedFrobeniusNorm`. -/
theorem normalizedFrobeniusNorm_def (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm A =
      Real.sqrt ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
  rfl

/-- The normalized Frobenius norm is nonnegative. -/
theorem normalizedFrobeniusNorm_nonneg (A : Matrix n n 𝕜) :
    0 ≤ normalizedFrobeniusNorm A :=
  Real.sqrt_nonneg _

/-- The squared normalized Frobenius norm equals the averaged sum of squared entry norms. -/
theorem normalizedFrobeniusNorm_sq_eq (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm A ^ 2 =
      (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [normalizedFrobeniusNorm_def, Real.sq_sqrt]
  positivity

@[simp]
theorem normalizedFrobeniusNorm_zero :
    normalizedFrobeniusNorm (0 : Matrix n n 𝕜) = 0 := by
  simp [normalizedFrobeniusNorm_def]

@[simp]
theorem normalizedFrobeniusNorm_neg (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (-A) = normalizedFrobeniusNorm A := by
  simp [normalizedFrobeniusNorm_def]

/-- Symmetry of the normalized Frobenius distance. -/
theorem normalizedFrobeniusNorm_sub_comm (A B : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (A - B) = normalizedFrobeniusNorm (B - A) := by
  rw [← neg_sub B A, normalizedFrobeniusNorm_neg]

@[simp]
theorem normalizedFrobeniusNorm_smul (c : 𝕜) (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (c • A) = ‖c‖ * normalizedFrobeniusNorm A := by
  rw [normalizedFrobeniusNorm_def, normalizedFrobeniusNorm_def,
    ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  calc (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖(c • A) i j‖ ^ 2
      = (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖c‖ ^ 2 * ‖A i j‖ ^ 2 := by
        refine congrArg ((Fintype.card n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖c * A i j‖ ^ 2 = ‖c‖ ^ 2 * ‖A i j‖ ^ 2
        rw [norm_mul, mul_pow]
    _ = (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ‖c‖ ^ 2 * ∑ j : n, ‖A i j‖ ^ 2 := by
        refine congrArg ((Fintype.card n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [← Finset.mul_sum]
    _ = ‖c‖ ^ 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
        rw [← Finset.mul_sum]
        ring

@[simp]
theorem normalizedFrobeniusNorm_conjTranspose (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm Aᴴ = normalizedFrobeniusNorm A := by
  rw [normalizedFrobeniusNorm_def, normalizedFrobeniusNorm_def]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Comparison with Mathlib's scoped Frobenius norm `‖·‖_F`: `|A| = ‖A‖_F / √(card n)`. -/
theorem normalizedFrobeniusNorm_eq_frobenius_div_sqrt (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm A =
      @Norm.norm (Matrix n n 𝕜) frobeniusNormedAddCommGroup.toNorm A /
        Real.sqrt (Fintype.card n : ℝ) := by
  let _inst : NormedAddCommGroup (Matrix n n 𝕜) := frobeniusNormedAddCommGroup
  have hnorm : @Norm.norm (Matrix n n 𝕜) frobeniusNormedAddCommGroup.toNorm A =
      Real.sqrt (∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [normalizedFrobeniusNorm_def, hnorm, div_eq_inv_mul,
    ← Real.sqrt_inv (Fintype.card n : ℝ), ← Real.sqrt_mul (by positivity)]

/-- Triangle inequality for the normalized Frobenius norm. -/
theorem normalizedFrobeniusNorm_add_le (A B : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (A + B) ≤
      normalizedFrobeniusNorm A + normalizedFrobeniusNorm B := by
  rcases isEmpty_or_nonempty n with hne | hne
  · simp [normalizedFrobeniusNorm_def]
  · let _inst : NormedAddCommGroup (Matrix n n 𝕜) := frobeniusNormedAddCommGroup
    have hcard : (0 : ℝ) < Real.sqrt (Fintype.card n : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    rw [normalizedFrobeniusNorm_eq_frobenius_div_sqrt,
      normalizedFrobeniusNorm_eq_frobenius_div_sqrt,
      normalizedFrobeniusNorm_eq_frobenius_div_sqrt, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le A B) hcard.le

/-- The normalized trace is bounded by the normalized Frobenius norm:
`|(card n)⁻¹ tr A| ≤ |A|`. -/
theorem norm_normalized_trace_le_normalizedFrobeniusNorm (A : Matrix n n 𝕜) :
    ‖((Fintype.card n : ℕ) : 𝕜)⁻¹ * A.trace‖ ≤ normalizedFrobeniusNorm A := by
  rcases isEmpty_or_nonempty n with hne | hne
  · simp [Fintype.card_eq_zero, normalizedFrobeniusNorm_nonneg]
  · have hpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    rw [norm_mul, norm_inv, RCLike.norm_natCast]
    refine (sq_le_sq₀ (by positivity) (normalizedFrobeniusNorm_nonneg A)).mp ?_
    rw [mul_pow, normalizedFrobeniusNorm_sq_eq]
    have htr : ‖A.trace‖ ^ 2 ≤ (Fintype.card n : ℝ) * ∑ i : n, ‖A i i‖ ^ 2 := by
      calc ‖A.trace‖ ^ 2
          = ‖∑ i : n, A i i‖ ^ 2 := rfl
        _ ≤ (∑ i : n, ‖A i i‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (Fintype.card n : ℝ) * ∑ i : n, ‖A i i‖ ^ 2 := by
            simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset n))
              (f := fun i ↦ ‖A i i‖)
    have hdiag : ∑ i : n, ‖A i i‖ ^ 2 ≤ ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A i j‖) (Finset.mem_univ i)
    calc ((Fintype.card n : ℝ)⁻¹) ^ 2 * ‖A.trace‖ ^ 2
        ≤ ((Fintype.card n : ℝ)⁻¹) ^ 2 *
            ((Fintype.card n : ℝ) * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2) := by
          gcongr
          exact htr.trans (mul_le_mul_of_nonneg_left hdiag hpos.le)
      _ = (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖A i j‖ ^ 2 := by
          field_simp

section L2OpBounds

variable [DecidableEq n]

open scoped Matrix.Norms.L2Operator

private lemma sum_col_norm_sq_le_l2_opNorm_sq_local (A : Matrix n n 𝕜) (j : n) :
    ∑ i : n, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have heq : ∑ i : n, ‖A i j‖ ^ 2 =
      ‖(EuclideanSpace.equiv n 𝕜).symm (A *ᵥ PiLp.single 2 j (1 : 𝕜))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_single]
  rw [heq]
  have hle := A.l2_opNorm_mulVec (PiLp.single 2 j (1 : 𝕜))
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- The normalized Frobenius norm is at most the Euclidean operator norm: `|A| ≤ ‖A‖_op`. -/
theorem normalizedFrobeniusNorm_le_l2_opNorm (A : Matrix n n 𝕜) :
    normalizedFrobeniusNorm A ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty n with hne | hne
  · simp [Fintype.card_eq_zero, normalizedFrobeniusNorm_def, norm_nonneg]
  · refine (sq_le_sq₀ (normalizedFrobeniusNorm_nonneg A) (norm_nonneg A)).mp ?_
    rw [normalizedFrobeniusNorm_sq_eq, Finset.sum_comm]
    have hsum : ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
      calc ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2
          ≤ ∑ _j : n, ‖A‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sum_col_norm_sq_le_l2_opNorm_sq_local A j
        _ = (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card n : ℝ)⁻¹ * ∑ j : n, ∑ i : n, ‖A i j‖ ^ 2
        ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card n : ℝ) * ‖A‖ ^ 2) := by gcongr
      _ = ‖A‖ ^ 2 := by field_simp

/-- Submultiplicative bound `|A * B| ≤ ‖A‖_op * |B|`. -/
theorem normalizedFrobeniusNorm_mul_le_l2_opNorm_left (A B : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (A * B) ≤ ‖A‖ * normalizedFrobeniusNorm B := by
  refine (sq_le_sq₀ (normalizedFrobeniusNorm_nonneg _)
    (mul_nonneg (norm_nonneg A) (normalizedFrobeniusNorm_nonneg B))).mp ?_
  rw [mul_pow, normalizedFrobeniusNorm_sq_eq, normalizedFrobeniusNorm_sq_eq]
  have hcol (j : n) : ∑ i : n, ‖(A * B) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i : n, ‖B i j‖ ^ 2 := by
    let v : EuclideanSpace 𝕜 n := (EuclideanSpace.equiv n 𝕜).symm (fun i ↦ B i j)
    have hv_sq : ‖v‖ ^ 2 = ∑ i : n, ‖B i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    have hAv_sq : ∑ i : n, ‖(A * B) i j‖ ^ 2 =
        ‖(EuclideanSpace.equiv n 𝕜).symm (A *ᵥ v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hAv_sq, ← hv_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec v) 2
  calc (Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖(A * B) i j‖ ^ 2
      = (Fintype.card n : ℝ)⁻¹ * ∑ j : n, ∑ i : n, ‖(A * B) i j‖ ^ 2 := by rw [Finset.sum_comm]
    _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ j : n, (‖A‖ ^ 2 * ∑ i : n, ‖B i j‖ ^ 2) := by
        gcongr with j _
        exact hcol j
    _ = ‖A‖ ^ 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ i : n, ∑ j : n, ‖B i j‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        ring

/-- Submultiplicative bound `|A * B| ≤ |A| * ‖B‖_op`. -/
theorem normalizedFrobeniusNorm_mul_le_l2_opNorm_right (A B : Matrix n n 𝕜) :
    normalizedFrobeniusNorm (A * B) ≤ normalizedFrobeniusNorm A * ‖B‖ := by
  have h := normalizedFrobeniusNorm_mul_le_l2_opNorm_left Bᴴ Aᴴ
  rw [← conjTranspose_mul, normalizedFrobeniusNorm_conjTranspose,
    l2_opNorm_conjTranspose, normalizedFrobeniusNorm_conjTranspose, mul_comm] at h
  exact h

end L2OpBounds

end NormalizedFrobenius

/-! ### 2. Asymptotic Equivalence and Gray's Theorem -/

section AsymptoticEquivalence

open scoped Matrix.Norms.L2Operator

/-- Two families of square matrices `A, B : (i : ι) → Matrix (n i) (n i) 𝕜` are
**asymptotically equivalent** along a filter `l` if their Euclidean operator norms are eventually
uniformly bounded and `normalizedFrobeniusNorm (A i - B i) → 0` along `l`. -/
def IsAsymptoticallyEquivalent {ι 𝕜 : Type*} (l : Filter ι) [RCLike 𝕜]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (A B : (i : ι) → Matrix (n i) (n i) 𝕜) : Prop :=
  (∃ K : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ K ∧ ‖B i‖ ≤ K) ∧
    Tendsto (fun i ↦ normalizedFrobeniusNorm (A i - B i)) l (𝓝 0)

/-- Characterization of `Matrix.IsAsymptoticallyEquivalent`. -/
theorem isAsymptoticallyEquivalent_iff {ι 𝕜 : Type*} (l : Filter ι) [RCLike 𝕜]
    {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (A B : (i : ι) → Matrix (n i) (n i) 𝕜) :
    IsAsymptoticallyEquivalent l A B ↔
      (∃ K : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ K ∧ ‖B i‖ ≤ K) ∧
        Tendsto (fun i ↦ normalizedFrobeniusNorm (A i - B i)) l (𝓝 0) :=
  Iff.rfl

variable {ι 𝕜 : Type*} {l : Filter ι} [RCLike 𝕜]
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

/-- Reflexivity of asymptotic equivalence for uniformly operator-norm bounded families. -/
theorem IsAsymptoticallyEquivalent.refl {A : (i : ι) → Matrix (n i) (n i) 𝕜}
    (hbd : ∃ K : ℝ, ∀ᶠ i in l, ‖A i‖ ≤ K) :
    IsAsymptoticallyEquivalent l A A := by
  obtain ⟨K, hK⟩ := hbd
  exact ⟨⟨K, hK.mono fun i hi ↦ ⟨hi, hi⟩⟩, by simp [tendsto_const_nhds]⟩

/-- Symmetry of asymptotic equivalence. -/
theorem IsAsymptoticallyEquivalent.symm {A B : (i : ι) → Matrix (n i) (n i) 𝕜}
    (h : IsAsymptoticallyEquivalent l A B) :
    IsAsymptoticallyEquivalent l B A := by
  rcases h with ⟨⟨K, hK⟩, ht⟩
  refine ⟨⟨K, hK.mono fun i hi ↦ ⟨hi.2, hi.1⟩⟩, ?_⟩
  simpa only [normalizedFrobeniusNorm_sub_comm] using ht

/-- Transitivity of asymptotic equivalence. -/
theorem IsAsymptoticallyEquivalent.trans {A B C : (i : ι) → Matrix (n i) (n i) 𝕜}
    (hAB : IsAsymptoticallyEquivalent l A B) (hBC : IsAsymptoticallyEquivalent l B C) :
    IsAsymptoticallyEquivalent l A C := by
  rcases hAB with ⟨⟨K₁, hK₁⟩, ht₁⟩
  rcases hBC with ⟨⟨K₂, hK₂⟩, ht₂⟩
  refine ⟨⟨max K₁ K₂, (hK₁.and hK₂).mono fun i hi ↦
    ⟨hi.1.1.trans (le_max_left _ _), hi.2.2.trans (le_max_right _ _)⟩⟩, ?_⟩
  refine squeeze_zero (fun i ↦ normalizedFrobeniusNorm_nonneg _) (fun i ↦ ?_)
    (by simpa using ht₁.add ht₂)
  simpa only [sub_add_sub_cancel] using normalizedFrobeniusNorm_add_le (A i - B i) (B i - C i)

/-- Asymptotic equivalence is preserved under addition. -/
theorem IsAsymptoticallyEquivalent.add {A₁ B₁ A₂ B₂ : (i : ι) → Matrix (n i) (n i) 𝕜}
    (h₁ : IsAsymptoticallyEquivalent l A₁ B₁) (h₂ : IsAsymptoticallyEquivalent l A₂ B₂) :
    IsAsymptoticallyEquivalent l (fun i ↦ A₁ i + A₂ i) (fun i ↦ B₁ i + B₂ i) := by
  rcases h₁ with ⟨⟨K₁, hK₁⟩, ht₁⟩
  rcases h₂ with ⟨⟨K₂, hK₂⟩, ht₂⟩
  refine ⟨⟨K₁ + K₂, (hK₁.and hK₂).mono fun i hi ↦
    ⟨(norm_add_le _ _).trans (add_le_add hi.1.1 hi.2.1),
      (norm_add_le _ _).trans (add_le_add hi.1.2 hi.2.2)⟩⟩, ?_⟩
  refine squeeze_zero (fun i ↦ normalizedFrobeniusNorm_nonneg _) (fun i ↦ ?_)
    (by simpa using ht₁.add ht₂)
  rw [add_sub_add_comm]
  exact normalizedFrobeniusNorm_add_le (A₁ i - B₁ i) (A₂ i - B₂ i)

/-- Asymptotic equivalence is preserved under matrix multiplication. -/
theorem IsAsymptoticallyEquivalent.mul {A₁ B₁ A₂ B₂ : (i : ι) → Matrix (n i) (n i) 𝕜}
    (h₁ : IsAsymptoticallyEquivalent l A₁ B₁) (h₂ : IsAsymptoticallyEquivalent l A₂ B₂) :
    IsAsymptoticallyEquivalent l (fun i ↦ A₁ i * A₂ i) (fun i ↦ B₁ i * B₂ i) := by
  rcases h₁ with ⟨⟨K₁, hK₁⟩, ht₁⟩
  rcases h₂ with ⟨⟨K₂, hK₂⟩, ht₂⟩
  let K := max K₁ 0 * max K₂ 0
  refine ⟨⟨K, (hK₁.and hK₂).mono fun i hi ↦ ⟨?_, ?_⟩⟩, ?_⟩
  · exact (l2_opNorm_mul (A₁ i) (A₂ i)).trans
      (mul_le_mul (hi.1.1.trans (le_max_left _ _)) (hi.2.1.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  · exact (l2_opNorm_mul (B₁ i) (B₂ i)).trans
      (mul_le_mul (hi.1.2.trans (le_max_left _ _)) (hi.2.2.trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _))
  · have hbound : ∀ᶠ i in l, normalizedFrobeniusNorm (A₁ i * A₂ i - B₁ i * B₂ i) ≤
        max K₁ 0 * normalizedFrobeniusNorm (A₂ i - B₂ i) +
          normalizedFrobeniusNorm (A₁ i - B₁ i) * max K₂ 0 := by
      filter_upwards [hK₁, hK₂] with i hi₁ hi₂
      have hsplit : A₁ i * A₂ i - B₁ i * B₂ i =
          A₁ i * (A₂ i - B₂ i) + (A₁ i - B₁ i) * B₂ i := by
        simp [mul_sub, sub_mul]
      rw [hsplit]
      refine (normalizedFrobeniusNorm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (normalizedFrobeniusNorm_mul_le_l2_opNorm_left _ _).trans
          (mul_le_mul_of_nonneg_right (hi₁.1.trans (le_max_left _ _))
            (normalizedFrobeniusNorm_nonneg _))
      · exact (normalizedFrobeniusNorm_mul_le_l2_opNorm_right _ _).trans
          (mul_le_mul_of_nonneg_left (hi₂.2.trans (le_max_left _ _))
            (normalizedFrobeniusNorm_nonneg _))
    have ht_rhs : Tendsto (fun i ↦ max K₁ 0 * normalizedFrobeniusNorm (A₂ i - B₂ i) +
        normalizedFrobeniusNorm (A₁ i - B₁ i) * max K₂ 0) l (𝓝 0) := by
      simpa using (ht₂.const_mul (max K₁ 0)).add (ht₁.mul_const (max K₂ 0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs
      (Eventually.of_forall fun i ↦ normalizedFrobeniusNorm_nonneg _) hbound

/-- Asymptotic equivalence is preserved under matrix powers `k : ℕ`. -/
theorem IsAsymptoticallyEquivalent.pow {A B : (i : ι) → Matrix (n i) (n i) 𝕜}
    (h : IsAsymptoticallyEquivalent l A B) (k : ℕ) :
    IsAsymptoticallyEquivalent l (fun i ↦ A i ^ k) (fun i ↦ B i ^ k) := by
  induction k with
  | zero =>
    refine ⟨⟨1, Eventually.of_forall fun i ↦ ⟨l2_opNorm_one_le, l2_opNorm_one_le⟩⟩, ?_⟩
    simp [tendsto_const_nhds]
  | succ k ih =>
    simpa only [pow_succ'] using h.mul ih

/-- Normalized traces of powers of asymptotically equivalent matrices have difference tending to
zero. -/
theorem tendsto_normalized_trace_pow_sub_of_isAsymptoticallyEquivalent
    {A B : (i : ι) → Matrix (n i) (n i) 𝕜}
    (h : IsAsymptoticallyEquivalent l A B) (k : ℕ) :
    Tendsto (fun i ↦ ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (A i ^ k).trace -
        ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (B i ^ k).trace) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (h.pow k).2
  have htr : ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (A i ^ k).trace -
        ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (B i ^ k).trace =
      ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (A i ^ k - B i ^ k).trace := by
    rw [trace_sub, mul_sub]
  rw [htr]
  exact norm_normalized_trace_le_normalizedFrobeniusNorm (A i ^ k - B i ^ k)

/-- **Wasserstein convergence for asymptotically equivalent Hermitian matrices**: the quadratic
Wasserstein distance between their empirical spectral measures converges to zero. -/
theorem tendsto_wassersteinEDist_spectralMeasure_of_isAsymptoticallyEquivalent
    [∀ i, Nonempty (n i)] {A B : (i : ι) → Matrix (n i) (n i) 𝕜}
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (h : IsAsymptoticallyEquivalent l A B) :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist 2
        ((A i).spectralMeasure (hA i) : Measure ℝ)
        ((B i).spectralMeasure (hB i) : Measure ℝ)) l (𝓝 0) := by
  have h0 : Tendsto (fun i ↦ ENNReal.ofReal (normalizedFrobeniusNorm (A i - B i))) l (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ bot_le) (fun i ↦ ?_)
  have hw := wassersteinEDist_two_spectralMeasure_le (A i) (B i) (hA i) (hB i)
  rwa [← normalizedFrobeniusNorm_eq_frobenius_div_sqrt] at hw

private lemma abs_eigenvalues_le_l2_opNorm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) (j : m) :
    |hA.eigenvalues j| ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues j

private lemma norm_integral_poly_sub_integral_le_of_bound {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) {K : ℝ} (hAK : ‖A‖ ≤ K)
    {f : ℝ → ℝ} {P : Polynomial ℝ} {ε : ℝ}
    (hP : ∀ x ∈ Set.Icc (-K) K, |P.eval x - f x| < ε) :
    |∫ x, f x ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ x, P.eval x ∂(A.spectralMeasure hA : Measure ℝ)| ≤ ε := by
  rw [integral_spectralMeasure, integral_spectralMeasure, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul]
  have hcard : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  rw [abs_inv, abs_of_pos hcard]
  have hsum : |∑ j : m, (f (hA.eigenvalues j) - P.eval (hA.eigenvalues j))| ≤
      (Fintype.card m : ℝ) * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j : m, |f (hA.eigenvalues j) - P.eval (hA.eigenvalues j)|
        ≤ ∑ _j : m, ε := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmem : hA.eigenvalues j ∈ Set.Icc (-K) K :=
            abs_le.mp ((abs_eigenvalues_le_l2_opNorm hA j).trans hAK)
          rw [abs_sub_comm]
          exact (hP _ hmem).le
      _ = (Fintype.card m : ℝ) * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (Fintype.card m : ℝ)⁻¹ *
        |∑ j : m, (f (hA.eigenvalues j) - P.eval (hA.eigenvalues j))|
      ≤ (Fintype.card m : ℝ)⁻¹ * ((Fintype.card m : ℝ) * ε) := by gcongr
    _ = ε := by field_simp

private lemma integral_poly_spectralMeasure_eq_sum {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) (P : Polynomial ℝ) :
    ∫ x, P.eval x ∂(A.spectralMeasure hA : Measure ℝ) =
      ∑ k ∈ P.support, P.coeff k * (((Fintype.card m : ℕ) : ℝ)⁻¹ * RCLike.re (A ^ k).trace) := by
  rw [integral_spectralMeasure, smul_eq_mul]
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_pow_spectralMeasure A hA k, integral_spectralMeasure, smul_eq_mul]
  simp only [← Finset.mul_sum]
  ring

/-- **Gray's theorem**: if two families of Hermitian matrices are asymptotically equivalent along
`l`, then for every continuous `f : ℝ → ℝ`, the difference of integrals of `f` against their
empirical spectral measures tends to zero. -/
theorem tendsto_integral_spectralMeasure_sub_of_isAsymptoticallyEquivalent [∀ i, Nonempty (n i)]
    {A B : (i : ι) → Matrix (n i) (n i) 𝕜}
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (h : IsAsymptoticallyEquivalent l A B) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦
        ∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
        ∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := h.1
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-K) K f hf.continuousOn (ε / 3)
    (by positivity)
  have hpoly : Tendsto (fun i ↦
      ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
      ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)) l (𝓝 0) := by
    have hcoeff (k : ℕ) : Tendsto (fun i ↦
        P.coeff k * (((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((A i ^ k).trace) -
          ((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((B i ^ k).trace))) l (𝓝 0) := by
      have ht := RCLike.continuous_re.continuousAt.tendsto.comp
        (tendsto_normalized_trace_pow_sub_of_isAsymptoticallyEquivalent h k)
      have hrew : (RCLike.re ∘ fun i ↦ ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (A i ^ k).trace -
          ((Fintype.card (n i) : ℕ) : 𝕜)⁻¹ * (B i ^ k).trace) =
          (fun i ↦ ((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((A i ^ k).trace) -
            ((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((B i ^ k).trace)) := by
        ext i
        simp only [Function.comp_apply, map_sub]
        have h1 : (((Fintype.card (n i) : ℕ) : 𝕜)⁻¹) =
            ((((Fintype.card (n i) : ℕ) : ℝ)⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
        rw [h1, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
      rw [hrew, map_zero] at ht
      simpa using ht.const_mul (P.coeff k)
    have hsum : Tendsto (fun i ↦ ∑ k ∈ P.support,
        P.coeff k * (((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((A i ^ k).trace) -
          ((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((B i ^ k).trace))) l (𝓝 0) := by
      have hfin : ∀ s : Finset ℕ, Tendsto (fun i ↦ ∑ k ∈ s,
          P.coeff k * (((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((A i ^ k).trace) -
            ((Fintype.card (n i) : ℕ) : ℝ)⁻¹ * RCLike.re ((B i ^ k).trace))) l (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [tendsto_const_nhds]
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (hcoeff a).add ih
      exact hfin P.support
    refine hsum.congr fun i ↦ ?_
    rw [integral_poly_spectralMeasure_eq_sum (hA i) P,
      integral_poly_spectralMeasure_eq_sum (hB i) P, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hpoly_ev : ∀ᶠ i in l,
      |∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
        ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)| < ε / 3 := by
    filter_upwards [(Metric.tendsto_nhds.mp hpoly) (ε / 3) (by positivity)] with i hi
    simpa only [Real.dist_eq, sub_zero] using hi
  filter_upwards [hK, hpoly_ev] with i hiK hip
  have h1 := norm_integral_poly_sub_integral_le_of_bound (hA i) hiK.1 hP
  have h2 := norm_integral_poly_sub_integral_le_of_bound (hB i) hiK.2 hP
  rw [Real.dist_eq, sub_zero]
  have htri : ∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
        ∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ) =
      (∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
        ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ)) +
      (∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
        ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)) -
      (∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ) -
        ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)) := by
    ring
  rw [htri]
  calc |(∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
          ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ)) +
        (∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
          ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)) -
        (∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ) -
          ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ))|
      ≤ |∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
          ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ)| +
        |∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
          ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)| +
        |∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ) -
          ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)| := by
          have := abs_sub ((∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
              ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ)) +
            (∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
              ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ)))
            (∫ x, f x ∂((B i).spectralMeasure (hB i) : Measure ℝ) -
              ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ))
          linarith [abs_add_le
            (∫ x, f x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
              ∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ))
            (∫ x, P.eval x ∂((A i).spectralMeasure (hA i) : Measure ℝ) -
              ∫ x, P.eval x ∂((B i).spectralMeasure (hB i) : Measure ℝ))]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end AsymptoticEquivalence

/-! ### 3. Spectral Cluster Approximation and Sharpness Counterexample -/

section SpectralCluster

open scoped ComplexConjugate InnerProductSpace

private lemma norm_sq_sum_smul_orthonormalBasis {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (a : m → ℂ) :
    ‖∑ i : m, a i • b i‖ ^ 2 = ∑ i : m, ‖a i‖ ^ 2 := by
  classical
  let x : EuclideanSpace ℂ m := ∑ i : m, a i • b i
  have hsq := (b.sum_sq_norm_inner_right x).symm
  refine hsq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hcoeff : ⟪b i, x⟫_ℂ = a i := by
    simp only [x, inner_sum, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · simp [b.orthonormal.1 i]
    · intro j _ hj
      simp [b.orthonormal.2 hj.symm]
    · intro hi; exact (hi (Finset.mem_univ _)).elim
  rw [hcoeff]

private lemma exists_orthonormalBasis_cluster_approx {m : Type*} [Fintype m]
    (b : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (ev : m → ℝ)
    (T : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m)
    (hTb : ∀ i : m, T (b i) = (ev i : ℂ) • b i)
    (μ : ℝ) (u : EuclideanSpace ℂ m) (hu : ‖u‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hres₁ : ‖T u - (μ : ℂ) • u‖ < ε) (hres₂ : ‖T u - (μ : ℂ) • u‖ < ε * δ) :
    let I : Finset m := Finset.univ.filter fun i ↦ |ev i - μ| < ε
    I.Nonempty ∧ ∃ c : m → ℂ, ‖u - ∑ i ∈ I, c i • b i‖ < δ := by
  classical
  let I : Finset m := Finset.univ.filter fun i ↦ |ev i - μ| < ε
  let c : m → ℂ := fun i ↦ ⟪b i, u⟫_ℂ
  have hu_repr : u = ∑ i : m, c i • b i := (b.sum_repr' u).symm
  have hTu_repr : T u = ∑ i : m, ((ev i : ℂ) * c i) • b i := by
    calc T u
        = T (∑ i : m, c i • b i) := by rw [← hu_repr]
      _ = ∑ i : m, c i • T (b i) := by simp [map_sum, map_smul]
      _ = ∑ i : m, ((ev i : ℂ) * c i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hTb i, smul_smul, mul_comm]
  have hdiff : T u - (μ : ℂ) • u =
      ∑ i : m, (((ev i - μ : ℝ) : ℂ) * c i) • b i := by
    rw [hTu_repr]
    conv_lhs => rhs; rw [hu_repr]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul, ← mul_sub_right_distrib, Complex.ofReal_sub]
  have hres_sq : ‖T u - (μ : ℂ) • u‖ ^ 2 =
      ∑ i : m, (ev i - μ) ^ 2 * ‖c i‖ ^ 2 := by
    rw [hdiff, norm_sq_sum_smul_orthonormalBasis b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hrem_repr : u - ∑ i ∈ I, c i • b i =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(|ev i - μ| < ε)), c i • b i := by
    rw [hu_repr, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i ↦ |ev i - μ| < ε) (fun i ↦ c i • b i)]
    simp [I]
  have hrem_sq : ‖u - ∑ i ∈ I, c i • b i‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(|ev i - μ| < ε)), ‖c i‖ ^ 2 := by
    rw [hrem_repr]
    have hexp : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(|ev i - μ| < ε)), c i • b i =
        ∑ i : m, (if ¬(|ev i - μ| < ε) then c i else 0) • b i := by
      simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
    rw [hexp, norm_sq_sum_smul_orthonormalBasis b]
    have hite (i : m) : ‖if ¬(|ev i - μ| < ε) then c i else 0‖ ^ 2 =
        if ¬(|ev i - μ| < ε) then ‖c i‖ ^ 2 else 0 := by
      split_ifs <;> simp
    simp_rw [hite, ← Finset.sum_filter]
  have heps_rem : ε ^ 2 * ‖u - ∑ i ∈ I, c i • b i‖ ^ 2 ≤ ‖T u - (μ : ℂ) • u‖ ^ 2 := by
    rw [hrem_sq, hres_sq, Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(|ev i - μ| < ε)), ε ^ 2 * ‖c i‖ ^ 2
        ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ ¬(|ev i - μ| < ε)),
            (ev i - μ) ^ 2 * ‖c i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hge : ε ≤ |ev i - μ| := not_lt.mp (Finset.mem_filter.mp hi).2
          have hsq : ε ^ 2 ≤ (ev i - μ) ^ 2 := by
            simpa only [sq_abs] using pow_le_pow_left₀ hε.le hge 2
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ ≤ ∑ i : m, (ev i - μ) ^ 2 * ‖c i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hrem_lt_one : ‖u - ∑ i ∈ I, c i • b i‖ < 1 := by
    refine (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hsq1 : ‖T u - (μ : ℂ) • u‖ ^ 2 < ε ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr hres₁
    nlinarith [sq_pos_of_pos hε]
  have hrem_lt_delta : ‖u - ∑ i ∈ I, c i • b i‖ < δ := by
    refine (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp ?_
    have hsq2 : ‖T u - (μ : ℂ) • u‖ ^ 2 < (ε * δ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg hε.le hδ.le)).mpr hres₂
    nlinarith [sq_pos_of_pos hε]
  dsimp only
  refine ⟨?_, ⟨c, hrem_lt_delta⟩⟩
  by_contra hI
  rw [Finset.not_nonempty_iff_eq_empty] at hI
  change I = ∅ at hI
  rw [hI, Finset.sum_empty, sub_zero, hu] at hrem_lt_one
  exact lt_irrefl 1 hrem_lt_one

/-- **Spectral cluster approximation**: if `u` is a unit vector and `‖A u - μ u‖ < ε` with
`‖A u - μ u‖ < ε * δ` (`ε > 0`, `δ > 0`), then the spectral cluster
`I = {i | |hA.eigenvalues i - μ| < ε}` is nonempty and `u` is approximated within `δ` by a
linear combination of the corresponding orthonormal eigenvectors `hA.eigenvectorBasis i`. -/
theorem exists_eigenvalue_cluster_approx {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (μ : ℝ) (u : EuclideanSpace ℂ m)
    (hu : ‖u‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hres₁ : ‖A.toEuclideanLin u - (μ : ℂ) • u‖ < ε)
    (hres₂ : ‖A.toEuclideanLin u - (μ : ℂ) • u‖ < ε * δ) :
    let I : Finset m := Finset.univ.filter fun i ↦ |hA.eigenvalues i - μ| < ε
    I.Nonempty ∧ ∃ c : m → ℂ,
      ‖u - ∑ i ∈ I, c i • hA.eigenvectorBasis i‖ < δ := by
  refine exists_orthonormalBasis_cluster_approx hA.eigenvectorBasis hA.eigenvalues
    A.toEuclideanLin (fun i ↦ ?_) μ u hu hε hδ hres₁ hres₂
  apply WithLp.ofLp_injective 2
  simpa [toLpLin_apply, Complex.real_smul] using hA.mulVec_eigenvectorBasis i

/-- **Real-symmetric spectral cluster approximation**: if `A : Matrix m m ℝ` is real symmetric
(`A.IsHermitian`), `u : EuclideanSpace ℂ m` is a complex unit vector (`‖u‖ = 1`), and
`‖(A.map Complex.ofReal).toEuclideanLin u - (μ : ℂ) • u‖ < min ε (ε * δ)` (`ε > 0`, `δ > 0`),
then `I = {i | |hA.eigenvalues i - μ| < ε}` is nonempty and `u` lies within distance `δ` of the
complex span of complexified eigenvectors `{hA.eigenvectorBasis i | i ∈ I}`. -/
theorem exists_real_eigenvalue_cluster_approx {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) (μ : ℝ) (u : EuclideanSpace ℂ m)
    (hu : ‖u‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hres : ‖(A.map Complex.ofReal).toEuclideanLin u - (μ : ℂ) • u‖ < min ε (ε * δ)) :
    let I : Finset m := Finset.univ.filter fun i ↦ |hA.eigenvalues i - μ| < ε
    I.Nonempty ∧ ∃ c : m → ℂ,
      ‖u - ∑ i ∈ I, c i • (EuclideanSpace.equiv m ℂ).symm
        (fun j ↦ ((hA.eigenvectorBasis i).ofLp j : ℂ))‖ < δ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exfalso
    have hu0 : u = 0 := Subsingleton.elim _ _
    simp [hu0] at hu
  · let v : m → EuclideanSpace ℂ m := fun i ↦
      (EuclideanSpace.equiv m ℂ).symm (fun j ↦ ((hA.eigenvectorBasis i).ofLp j : ℂ))
    have hv_apply (i j : m) : (v i).ofLp j = ((hA.eigenvectorBasis i).ofLp j : ℂ) := rfl
    have hv_ortho : Orthonormal ℂ v := by
      refine ⟨fun i ↦ ?_, fun {i k} hik ↦ ?_⟩
      · have hsq : ‖v i‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [hv_apply]
          have h1 : ∑ j : m, ‖((hA.eigenvectorBasis i).ofLp j : ℂ)‖ ^ 2 =
              ‖hA.eigenvectorBasis i‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Complex.norm_real]
          rw [h1, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
        nlinarith [norm_nonneg (v i)]
      · change ⟪v i, v k⟫_ℂ = 0
        have hinner : ⟪v i, v k⟫_ℂ =
            ((⟪hA.eigenvectorBasis i, hA.eigenvectorBasis k⟫_ℝ : ℝ) : ℂ) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, hv_apply,
            Complex.conj_ofReal, RCLike.conj_to_real, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [hinner, hA.eigenvectorBasis.orthonormal.2 hik, Complex.ofReal_zero]
    let b0 := basisOfOrthonormalOfCardEqFinrank hv_ortho (finrank_euclideanSpace.symm)
    have hb0 : (b0 : m → EuclideanSpace ℂ m) = v :=
      coe_basisOfOrthonormalOfCardEqFinrank hv_ortho (finrank_euclideanSpace.symm)
    let bC : OrthonormalBasis m ℂ (EuclideanSpace ℂ m) :=
      b0.toOrthonormalBasis (hb0.symm ▸ hv_ortho)
    have hbC : ∀ i : m, bC i = v i := fun i ↦ by
      rw [Module.Basis.coe_toOrthonormalBasis, hb0]
    have hTb (i : m) : (A.map Complex.ofReal).toEuclideanLin (bC i) =
        (hA.eigenvalues i : ℂ) • bC i := by
      rw [hbC i]
      apply WithLp.ofLp_injective 2
      ext j
      have hmul := congr_fun (hA.mulVec_eigenvectorBasis i) j
      simp only [toLpLin_apply, mulVec, dotProduct, map_apply, hv_apply,
        PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] at hmul ⊢
      calc ∑ k : m, (A j k : ℂ) * ((hA.eigenvectorBasis i).ofLp k : ℂ)
          = ((∑ k : m, A j k * (hA.eigenvectorBasis i).ofLp k : ℝ) : ℂ) := by push_cast; rfl
        _ = ((hA.eigenvalues i * (hA.eigenvectorBasis i).ofLp j : ℝ) : ℂ) := by rw [hmul]
        _ = (hA.eigenvalues i : ℂ) * ((hA.eigenvectorBasis i).ofLp j : ℂ) := by push_cast; rfl
    rcases lt_min_iff.mp hres with ⟨hres₁, hres₂⟩
    have hmain := exists_orthonormalBasis_cluster_approx bC hA.eigenvalues
      (A.map Complex.ofReal).toEuclideanLin hTb μ u hu hε hδ hres₁ hres₂
    simpa only [hbC] using hmain

/-- Sharpness counterexample for Gray's theorem: without a uniform operator-norm bound, two
Hermitian matrix families with `normalizedFrobeniusNorm (A r - B r) → 0` can fail to have
convergent spectral integrals against continuous unbounded test functions such as `f(x) = x ^ 3`.
-/
theorem exists_not_tendsto_integral_spectralMeasure_of_unbounded_l2_opNorm :
    ∃ (n : ℕ → Type) (_ : ∀ r, Fintype (n r)) (_ : ∀ r, DecidableEq (n r))
      (_ : ∀ r, Nonempty (n r)) (A B : (r : ℕ) → Matrix (n r) (n r) ℂ)
      (hA : ∀ r, (A r).IsHermitian) (hB : ∀ r, (B r).IsHermitian),
      Tendsto (fun r ↦ normalizedFrobeniusNorm (A r - B r)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun r ↦
          ∫ x, x ^ 3 ∂((A r).spectralMeasure (hA r) : Measure ℝ) -
          ∫ x, x ^ 3 ∂((B r).spectralMeasure (hB r) : Measure ℝ)) atTop (𝓝 0) := by
  let n : ℕ → Type := fun r ↦ Fin (r + 1)
  let A : (r : ℕ) → Matrix (n r) (n r) ℂ := fun _ ↦ 0
  let B : (r : ℕ) → Matrix (n r) (n r) ℂ := fun r ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then ((((r + 1 : ℝ)) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) else 0
  have hA : ∀ r, (A r).IsHermitian := fun _ ↦ isHermitian_zero
  have hB : ∀ r, (B r).IsHermitian := fun r ↦ by
    ext i j
    simp only [conjTranspose_apply, B, of_apply]
    split_ifs with h₁ h₂ h₂
    · simp [Complex.conj_ofReal]
    · tauto
    · tauto
    · simp
  refine ⟨n, inferInstance, inferInstance, inferInstance, A, B, hA, hB, ?_, ?_⟩
  · have hnorm (r : ℕ) : normalizedFrobeniusNorm (A r - B r) = (r + 1 : ℝ) ^ (-(1 : ℝ) / 6) := by
      have hpos : (0 : ℝ) < r + 1 := by positivity
      rw [zero_sub, normalizedFrobeniusNorm_neg, normalizedFrobeniusNorm_def, Fintype.card_fin]
      have hsum : ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), ‖B r i j‖ ^ 2 =
          ((r + 1 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp [B, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
          · intro j _ hj; simp [B, hj]
          · intro hj; exact (hj (Finset.mem_univ _)).elim
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [B, hi]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      rw [hsum, Nat.cast_add, Nat.cast_one]
      have hcomb : (r + 1 : ℝ)⁻¹ * ((r + 1 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 =
          (r + 1 : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast ((r + 1 : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hpos.le,
          ← Real.rpow_neg_one, ← Real.rpow_add hpos]
        norm_num
      rw [hcomb, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
      norm_num
    simp_rw [hnorm]
    have hpow := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)
    have hr : Tendsto (fun r : ℕ ↦ (r : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hcomp := hpow.comp hr
    simpa only [Function.comp_def, neg_div] using hcomp
  · have hintA (r : ℕ) : ∫ x, x ^ 3 ∂((A r).spectralMeasure (hA r) : Measure ℝ) = 0 := by
      rw [integral_pow_spectralMeasure]
      simp [A]
    have hintB (r : ℕ) : ∫ x, x ^ 3 ∂((B r).spectralMeasure (hB r) : Measure ℝ) = 1 := by
      rw [integral_pow_spectralMeasure, Fintype.card_fin]
      have hBpow (k : ℕ) (hk : 1 ≤ k) : B r ^ k =
          Matrix.of fun i j ↦
            if i = 0 ∧ j = 0 then ((((r + 1 : ℝ)) ^ ((k : ℝ) / 3) : ℝ) : ℂ) else 0 := by
        induction k, hk using Nat.le_induction with
        | base => simp [B]
        | succ k hk ih =>
          rw [pow_succ, ih]
          ext i j
          rw [Matrix.mul_apply]
          by_cases h0 : i = 0 ∧ j = 0
          · rcases h0 with ⟨rfl, rfl⟩
            rw [Finset.sum_eq_single (0 : Fin (r + 1))]
            · have hpos : (0 : ℝ) < r + 1 := by positivity
              simp only [of_apply, and_self, ↓reduceIte, B]
              rw [← Complex.ofReal_mul, ← Real.rpow_add hpos]
              congr 2
              push_cast
              ring
            · intro l _ hl; simp [hl, B]
            · intro hl; exact (hl (Finset.mem_univ _)).elim
          · simp only [of_apply, h0, ↓reduceIte]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            have h0' : i ≠ 0 ∨ j ≠ 0 := not_and_or.mp h0
            rcases h0' with hi | hj
            · simp [hi, B]
            · by_cases hl : l = 0 <;> simp [hl, hj, B]
      rw [hBpow 3 (by norm_num), trace]
      have hdiag : ∑ i : Fin (r + 1), (Matrix.of (fun i j : Fin (r + 1) ↦
          if i = 0 ∧ j = 0 then ((((r + 1 : ℝ)) ^ ((3 : ℝ) / 3) : ℝ) : ℂ) else 0)) i i =
          (r + 1 : ℂ) := by
        rw [Finset.sum_eq_single (0 : Fin (r + 1))]
        · norm_num
        · intro i _ hi; simp [hi]
        · intro hi; exact (hi (Finset.mem_univ _)).elim
      simp only [diag_apply]
      erw [hdiag]
      have hpos : (0 : ℝ) < r + 1 := by positivity
      simp [hpos.ne']
    have hconst : (fun r : ℕ ↦
        ∫ x, x ^ 3 ∂((A r).spectralMeasure (hA r) : Measure ℝ) -
        ∫ x, x ^ 3 ∂((B r).spectralMeasure (hB r) : Measure ℝ)) = fun _ ↦ (-1 : ℝ) := by
      ext r
      rw [hintA r, hintB r]
      ring
    rw [hconst]
    intro hlim
    have h0 : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at h0

end SpectralCluster

end Matrix

end
