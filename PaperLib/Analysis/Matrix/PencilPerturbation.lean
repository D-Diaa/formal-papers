/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSchur
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.WeylInequalities
import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Matrix Pencil Perturbation Theory: Stewart–Elsner and Elsner–Sun Bounds

Quantitative generalized eigenvalue and subspace perturbation theory for complex matrix pencils:
1. `Matrix.pencilPairNorm`, `Matrix.pencilCrawfordNumber`, `Matrix.pencilSpectralVariation`,
   unitary invariance, regularity positivity, and QZ diagonal lower bound.
2. Stewart–Elsner bounds (`Matrix.exists_chordalDist_le_stewartElsner`,
   `Matrix.pencilSpectralVariation_le_stewartElsner`, swapped and `Fin 1` bounds).
3. Block-row Grassmann metric (`Matrix.pencilRowMatrix`, `Matrix.pencilRangeProj`,
   `Matrix.pencilSubspaceDist`) and Elsner–Sun subspace and diagonalizable perturbation bounds.
4. Explicit `Fin 2` examples (`Matrix.stewartElsner_strict_witness_fin_two`,
   `Matrix.elsnerSun_unitary_witness_fin_two`).
-/

@[expose] public section

noncomputable section

namespace Matrix

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

/-! ### Private Algebraic and Singular-Value Helpers -/

section Helpers

private lemma norm_mul_sub_mul_le_sqrt {a b c d : ℂ} :
    ‖b * c - a * d‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) * Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have hcs : (‖b‖ * ‖c‖ + ‖a‖ * ‖d‖) ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    nlinarith [sq_nonneg (‖b‖ * ‖d‖ - ‖a‖ * ‖c‖)]
  refine ((norm_sub_le _ _).trans (by rw [norm_mul, norm_mul])).trans
    ((sq_le_sq₀ (by positivity) (by positivity)).mp ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; exact hcs

private lemma norm_mul_add_mul_le_sqrt {a b c d : ℂ} :
    ‖a * c + b * d‖ ≤ Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) * Real.sqrt (‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  simpa only [sub_neg_eq_add, neg_mul, norm_neg, add_comm (‖b‖ ^ 2) (‖a‖ ^ 2)] using
    norm_mul_sub_mul_le_sqrt (a := -b) (b := a) (c := c) (d := d)

private lemma minSingularValue_unitary_pair {m : Type*} [Fintype m] [DecidableEq m]
    {U V : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (hV : V ∈ unitaryGroup m ℂ)
    (M : Matrix m m ℂ) : (U * M * V).minSingularValue = M.minSingularValue := by
  let eU := UnitaryGroup.toLinearIsometryEquiv ⟨U, hU⟩
  let eV := UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩
  have hlin : (U * M * V).toEuclideanLin = (eU : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) ∘ₗ
      M.toEuclideanLin ∘ₗ (eV : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ m) := by
    refine LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
    change (U * M * V) *ᵥ x.ofLp = (eU (WithLp.toLp 2 (M *ᵥ (eV x).ofLp))).ofLp
    rw [congrArg WithLp.ofLp (UnitaryGroup.toLinearIsometryEquiv_apply ⟨U, hU⟩ _),
      congrArg WithLp.ofLp (UnitaryGroup.toLinearIsometryEquiv_apply ⟨V, hV⟩ x),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  rw [minSingularValue_def, minSingularValue_def, hlin,
    LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma norm_det_eq_one_of_mem_unitary {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) : ‖U.det‖ = 1 := by
  have h1 : U.det * star U.det = 1 := (det_of_mem_unitary hU).2
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
  have h2 : ‖U.det‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_pow, Complex.ofReal_one] using h1)
  nlinarith [norm_nonneg U.det]

private lemma prod_norm_sq_pos_of_ne_zero {a b : ℂ} (h : (a, b) ≠ (0, 0)) :
    0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  by_contra hle; push Not at hle
  exact h (Prod.ext
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])))
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]))))

private lemma exists_unit_pair_smul {a b : ℂ} (h : (a, b) ≠ (0, 0)) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
      ‖((r⁻¹ : ℝ) : ℂ) * a‖ ^ 2 + ‖((r⁻¹ : ℝ) : ℂ) * b‖ ^ 2 = 1 := by
  have hsq := prod_norm_sq_pos_of_ne_zero h; let r := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq
  have hr2 : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt hsq.le
  refine ⟨r, hr_pos, hr2, ?_⟩
  rw [norm_mul, norm_mul, show ‖((r⁻¹ : ℝ) : ℂ)‖ = r⁻¹ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)],
    mul_pow, mul_pow, ← mul_add, ← hr2, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hr_pos).ne']

private lemma l2_opNorm_mul_conjTranspose_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) : ‖A * Aᴴ‖ = ‖A‖ ^ 2 := by
  rw [sq, ← l2_opNorm_conjTranspose A]
  simpa only [conjTranspose_conjTranspose] using l2_opNorm_conjTranspose_mul_self Aᴴ

private lemma l2_opNorm_one {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m] :
    ‖(1 : Matrix m m ℂ)‖ = 1 := by
  rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
  have h := norm_le_pi_norm (fun _ : m ↦ (1 : ℂ)) (Classical.arbitrary m); rwa [norm_one] at h

end Helpers

/-! ### 1. Pencil Pair Norm, Crawford Number, and Spectral Variation -/

section PencilNormAndCrawford

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The Euclidean pencil pair norm `√(‖A‖² + ‖B‖²)` of `(A, B)` in the `ℓ²` operator norm. -/
def pencilPairNorm (A B : Matrix m m ℂ) : ℝ := Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2)

/-- Definitional unfolding of `Matrix.pencilPairNorm`. -/
lemma pencilPairNorm_def (A B : Matrix m m ℂ) :
    pencilPairNorm A B = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := rfl

/-- Nonnegativity of `Matrix.pencilPairNorm`. -/
theorem pencilPairNorm_nonneg (A B : Matrix m m ℂ) : 0 ≤ pencilPairNorm A B := Real.sqrt_nonneg _

/-- Symmetry `pencilPairNorm A B = pencilPairNorm B A`. -/
theorem pencilPairNorm_comm (A B : Matrix m m ℂ) : pencilPairNorm A B = pencilPairNorm B A := by
  simp only [pencilPairNorm, add_comm]

/-- The pair norm of `(0, 0)` vanishes. -/
@[simp, grind =] theorem pencilPairNorm_zero_zero :
    pencilPairNorm (0 : Matrix m m ℂ) 0 = 0 := by simp [pencilPairNorm]

/-- Negation invariance `pencilPairNorm (-A) (-B) = pencilPairNorm A B`. -/
@[simp, grind =] theorem pencilPairNorm_neg (A B : Matrix m m ℂ) :
    pencilPairNorm (-A) (-B) = pencilPairNorm A B := by simp [pencilPairNorm]

/-- Upper bound `‖A‖ ≤ pencilPairNorm A B`. -/
theorem l2_opNorm_le_pencilPairNorm_left (A B : Matrix m m ℂ) : ‖A‖ ≤ pencilPairNorm A B := by
  rw [show ‖A‖ = Real.sqrt (‖A‖ ^ 2) from (Real.sqrt_sq (norm_nonneg A)).symm, pencilPairNorm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Upper bound `‖B‖ ≤ pencilPairNorm A B`. -/
theorem l2_opNorm_le_pencilPairNorm_right (A B : Matrix m m ℂ) : ‖B‖ ≤ pencilPairNorm A B := by
  rw [pencilPairNorm_comm]; exact l2_opNorm_le_pencilPairNorm_left B A

/-- For any normalized direction `‖α‖² + ‖β‖² = 1`, `‖β • A - α • B‖ ≤ pencilPairNorm A B`. -/
theorem l2_opNorm_sub_le_pencilPairNorm {A B : Matrix m m ℂ} {α β : ℂ}
    (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : ‖β • A - α • B‖ ≤ pencilPairNorm A B := by
  have hcs : (‖β‖ * ‖A‖ + ‖α‖ * ‖B‖) ^ 2 ≤ (‖α‖ ^ 2 + ‖β‖ ^ 2) * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
    nlinarith [sq_nonneg (‖β‖ * ‖B‖ - ‖α‖ * ‖A‖)]
  rw [h, one_mul] at hcs
  refine ((norm_sub_le _ _).trans (by rw [norm_smul, norm_smul])).trans
    ((sq_le_sq₀ (by positivity) (pencilPairNorm_nonneg A B)).mp ?_)
  rw [pencilPairNorm_def, Real.sq_sqrt (by positivity)]; exact hcs

/-- Unitary equivalence `(Qᴴ * A * Z, Qᴴ * B * Z)` preserves `Matrix.pencilPairNorm`. -/
theorem pencilPairNorm_unitary_pair {A B Q Z : Matrix m m ℂ}
    (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ) :
    pencilPairNorm (Qᴴ * A * Z) (Qᴴ * B * Z) = pencilPairNorm A B := by
  have hQH : Qᴴ ∈ unitaryGroup m ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hQ
  have hnorm (M : Matrix m m ℂ) : ‖Qᴴ * M * Z‖ = ‖M‖ := by
    change ‖((⟨Qᴴ, hQH⟩ : unitary (Matrix m m ℂ)) : Matrix m m ℂ) * M *
      ((⟨Z, hZ⟩ : unitary (Matrix m m ℂ)) : Matrix m m ℂ)‖ = ‖M‖
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [pencilPairNorm_def, hnorm A, hnorm B, pencilPairNorm_def]

/-- The Crawford number `γ(A, B) = sup_{‖α‖² + ‖β‖² = 1} σ_min(β • A - α • B)` of `(A, B)`. -/
def pencilCrawfordNumber (A B : Matrix m m ℂ) : ℝ :=
  sSup { r : ℝ | ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧ r = (β • A - α • B).minSingularValue }

/-- Definitional unfolding of `Matrix.pencilCrawfordNumber`. -/
lemma pencilCrawfordNumber_def (A B : Matrix m m ℂ) : pencilCrawfordNumber A B =
    sSup { r : ℝ | ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      r = (β • A - α • B).minSingularValue } := rfl

private lemma pencilCrawfordSet_nonempty (A B : Matrix m m ℂ) :
    { r : ℝ | ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      r = (β • A - α • B).minSingularValue }.Nonempty :=
  ⟨A.minSingularValue, 0, 1, by simp, by simp⟩

private lemma pencilCrawfordSet_bddAbove (A B : Matrix m m ℂ) :
    BddAbove { r : ℝ | ∃ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      r = (β • A - α • B).minSingularValue } :=
  ⟨pencilPairNorm A B, fun _ ⟨_, _, hnorm, hr⟩ ↦
    hr ▸ (minSingularValue_le_opNorm _).trans (l2_opNorm_sub_le_pencilPairNorm hnorm)⟩

/-- Nonnegativity of `Matrix.pencilCrawfordNumber`. -/
theorem pencilCrawfordNumber_nonneg (A B : Matrix m m ℂ) : 0 ≤ pencilCrawfordNumber A B :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ minSingularValue_nonneg _

/-- The Crawford number is bounded above by the Euclidean pencil pair norm. -/
theorem pencilCrawfordNumber_le_pencilPairNorm (A B : Matrix m m ℂ) :
    pencilCrawfordNumber A B ≤ pencilPairNorm A B :=
  csSup_le (pencilCrawfordSet_nonempty A B) fun _ ⟨_, _, hnorm, hr⟩ ↦
    hr ▸ (minSingularValue_le_opNorm _).trans (l2_opNorm_sub_le_pencilPairNorm hnorm)

/-- Lower bound `A.minSingularValue ≤ pencilCrawfordNumber A B`. -/
theorem minSingularValue_le_pencilCrawfordNumber_left (A B : Matrix m m ℂ) :
    A.minSingularValue ≤ pencilCrawfordNumber A B :=
  le_csSup (pencilCrawfordSet_bddAbove A B) ⟨0, 1, by simp, by simp⟩

/-- Lower bound `B.minSingularValue ≤ pencilCrawfordNumber A B`. -/
theorem minSingularValue_le_pencilCrawfordNumber_right (A B : Matrix m m ℂ) :
    B.minSingularValue ≤ pencilCrawfordNumber A B :=
  le_csSup (pencilCrawfordSet_bddAbove A B) ⟨-1, 0, by simp, by simp⟩

/-- Unitary equivalence `(Qᴴ * A * Z, Qᴴ * B * Z)` preserves `Matrix.pencilCrawfordNumber`. -/
theorem pencilCrawfordNumber_unitary_pair {A B Q Z : Matrix m m ℂ}
    (hQ : Q ∈ unitaryGroup m ℂ) (hZ : Z ∈ unitaryGroup m ℂ) :
    pencilCrawfordNumber (Qᴴ * A * Z) (Qᴴ * B * Z) = pencilCrawfordNumber A B := by
  have hQH : Qᴴ ∈ unitaryGroup m ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hQ
  have hset (α β : ℂ) : (β • (Qᴴ * A * Z) - α • (Qᴴ * B * Z)).minSingularValue =
      (β • A - α • B).minSingularValue := by
    rw [show β • (Qᴴ * A * Z) - α • (Qᴴ * B * Z) = Qᴴ * (β • A - α • B) * Z by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul], minSingularValue_unitary_pair hQH hZ]
  simp only [pencilCrawfordNumber_def, hset]

/-- For a regular pencil `(A, B)` on a nonempty index set, `0 < pencilCrawfordNumber A B`. -/
theorem pencilCrawfordNumber_pos_of_isRegularPencil [Nonempty m] {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : 0 < pencilCrawfordNumber A B := by
  obtain ⟨α₀, β₀, hdet⟩ := isRegularPencil_iff.mp hreg
  have hne : (α₀, β₀) ≠ (0, 0) := fun hzero ↦ by
    rw [Prod.mk.injEq] at hzero
    rw [show β₀ • A - α₀ • B = 0 by rw [hzero.1, hzero.2, zero_smul, zero_smul, sub_zero],
      det_zero] at hdet; exact hdet rfl
  obtain ⟨r, hr_pos, _, hnorm⟩ := exists_unit_pair_smul hne
  let α := ((r⁻¹ : ℝ) : ℂ) * α₀; let β := ((r⁻¹ : ℝ) : ℂ) * β₀
  have hunit : IsUnit (β • A - α • B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      show β • A - α • B = ((r⁻¹ : ℝ) : ℂ) • (β₀ • A - α₀ • B) by simp [α, β, smul_sub, smul_smul],
      det_smul, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')), hdet⟩
  exact ((minSingularValue_pos_iff _).mpr ⟨‹Nonempty m›, fun x y hxy ↦ WithLp.ofLp_injective 2
    ((mulVec_injective_iff_isUnit.mpr hunit) (congrArg WithLp.ofLp hxy))⟩).trans_le
    (le_csSup (pencilCrawfordSet_bddAbove A B) ⟨α, β, hnorm, rfl⟩)

/-- Positivity of `Matrix.pencilPairNorm A B` for a regular pencil on a nonempty index set. -/
theorem pencilPairNorm_pos_of_isRegularPencil [Nonempty m] {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : 0 < pencilPairNorm A B :=
  (pencilCrawfordNumber_pos_of_isRegularPencil hreg).trans_le
    (pencilCrawfordNumber_le_pencilPairNorm A B)

/-- **QZ diagonal lower bound for the Crawford number**: if `Q, Z ∈ unitaryGroup (Fin n) ℂ`
put `(A, B)` into upper-triangular QZ form `(Qᴴ * A * Z, Qᴴ * B * Z)`, then
`pencilCrawfordNumber A B ≤ √(‖(Qᴴ * A * Z) j j‖² + ‖(Qᴴ * B * Z) j j‖²)`. -/
theorem pencilCrawfordNumber_le_sqrt_norm_sq_diag_of_unitary_pair_isUpperTriangular {n : ℕ}
    {A B Q Z : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hZ : Z ∈ unitaryGroup (Fin n) ℂ) (hTA : (Qᴴ * A * Z).IsUpperTriangular)
    (hTB : (Qᴴ * B * Z).IsUpperTriangular) (j : Fin n) :
    pencilCrawfordNumber A B ≤
      Real.sqrt (‖(Qᴴ * A * Z) j j‖ ^ 2 + ‖(Qᴴ * B * Z) j j‖ ^ 2) := by
  have hQH : Qᴴ ∈ unitaryGroup (Fin n) ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hQ
  refine csSup_le (pencilCrawfordSet_nonempty A B) ?_; rintro _ ⟨α, β, hnorm, rfl⟩
  let M : Matrix (Fin n) (Fin n) ℂ := β • (Qᴴ * A * Z) - α • (Qᴴ * B * Z)
  have hM_tri : M.IsUpperTriangular := fun a b hab ↦ by
    change β * (Qᴴ * A * Z) a b - α * (Qᴴ * B * Z) a b = 0
    rw [hTA hab, hTB hab, mul_zero, mul_zero, sub_zero]
  rw [← minSingularValue_unitary_pair hQH hZ,
    show Qᴴ * (β • A - α • B) * Z = M by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul], minSingularValue_def, Fintype.card_fin]
  refine (singularValues_last_le_norm_diag_of_isUpperTriangular hM_tri j).trans ?_
  change ‖β * (Qᴴ * A * Z) j j - α * (Qᴴ * B * Z) j j‖ ≤ _
  simpa only [hnorm, Real.sqrt_one, one_mul] using
    norm_mul_sub_mul_le_sqrt (a := α) (b := β) (c := (Qᴴ * A * Z) j j) (d := (Qᴴ * B * Z) j j)

end PencilNormAndCrawford

section SpectralVariation

variable {m : Type*} [Fintype m]

/-- The spectral variation `sv_{(A, B)}(C, D)` of `(C, D)` relative to `(A, B)`. -/
def pencilSpectralVariation (A B C D : Matrix m m ℂ) : ℝ :=
  sSup { r : ℝ | ∃ γ δ : ℂ, IsGenEigenvalue C D γ δ ∧
    r = sInf { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) } }

/-- Definitional unfolding of `Matrix.pencilSpectralVariation`. -/
lemma pencilSpectralVariation_def (A B C D : Matrix m m ℂ) : pencilSpectralVariation A B C D =
    sSup { r : ℝ | ∃ γ δ : ℂ, IsGenEigenvalue C D γ δ ∧
      r = sInf { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) } } :=
  rfl

private lemma sInf_chordalDist_nonneg (A B : Matrix m m ℂ) (γ δ : ℂ) :
    0 ≤ sInf { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) } :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hd⟩ ↦ hd ▸ chordalDist_nonneg _ _

private lemma sInf_chordalDist_le_one (A B : Matrix m m ℂ) (γ δ : ℂ) :
    sInf { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) } ≤ 1 := by
  let S : Set ℝ := { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) }
  change sInf S ≤ 1; rcases S.eq_empty_or_nonempty with hS | ⟨d₀, hd₀⟩
  · rw [hS, Real.sInf_empty]; exact zero_le_one
  · have hbdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, hd⟩ ↦ hd ▸ chordalDist_nonneg _ _⟩
    obtain ⟨α, β, hαβ, rfl⟩ := hd₀
    exact (csInf_le hbdd ⟨α, β, hαβ, rfl⟩).trans (chordalDist_le_one _ _)

/-- Nonnegativity of `Matrix.pencilSpectralVariation`. -/
theorem pencilSpectralVariation_nonneg (A B C D : Matrix m m ℂ) :
    0 ≤ pencilSpectralVariation A B C D :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sInf_chordalDist_nonneg A B _ _

/-- Unit upper bound `pencilSpectralVariation A B C D ≤ 1`. -/
theorem pencilSpectralVariation_le_one (A B C D : Matrix m m ℂ) :
    pencilSpectralVariation A B C D ≤ 1 :=
  Real.sSup_le (fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sInf_chordalDist_le_one A B _ _) zero_le_one

/-- Self-variation `pencilSpectralVariation A B A B = 0`. -/
@[simp, grind =] theorem pencilSpectralVariation_self_eq_zero (A B : Matrix m m ℂ) :
    pencilSpectralVariation A B A B = 0 := by
  refine le_antisymm ?_ (pencilSpectralVariation_nonneg A B A B)
  refine Real.sSup_le (fun r ⟨γ, δ, hγδ, hr⟩ ↦ ?_) le_rfl; rw [hr]
  have hbdd : BddBelow { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
      d = chordalDist (α, β) (γ, δ) } := ⟨0, fun _ hm ↦ by
        rcases hm with ⟨_, _, _, rfl⟩; exact chordalDist_nonneg _ _⟩
  exact csInf_le hbdd ⟨γ, δ, hγδ, (chordalDist_self _).symm⟩

/-- Each generalized eigenvalue `(γ, δ)` of `(C, D)` has nearest distance to `Λ(A, B)` at most
`pencilSpectralVariation A B C D`. -/
theorem sInf_chordalDist_le_pencilSpectralVariation {A B C D : Matrix m m ℂ} {γ δ : ℂ}
    (hγδ : IsGenEigenvalue C D γ δ) :
    sInf { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ d = chordalDist (α, β) (γ, δ) } ≤
      pencilSpectralVariation A B C D :=
  le_csSup ⟨1, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ sInf_chordalDist_le_one A B _ _⟩ ⟨γ, δ, hγδ, rfl⟩

/-- Bounding `pencilSpectralVariation A B C D` by a uniform nonnegative pointwise approximation
bound `b`. -/
theorem pencilSpectralVariation_le_of_forall {A B C D : Matrix m m ℂ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ γ δ : ℂ, IsGenEigenvalue C D γ δ →
      ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ chordalDist (α, β) (γ, δ) ≤ b) :
    pencilSpectralVariation A B C D ≤ b := by
  refine Real.sSup_le (fun r ⟨γ, δ, hγδ, hr⟩ ↦ ?_) hb
  obtain ⟨α, β, hαβ, hcd⟩ := h γ δ hγδ; rw [hr]
  have hbdd : BddBelow { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
      d = chordalDist (α, β) (γ, δ) } := ⟨0, fun _ hm ↦ by
        rcases hm with ⟨_, _, _, rfl⟩; exact chordalDist_nonneg _ _⟩
  exact (csInf_le hbdd ⟨α, β, hαβ, rfl⟩).trans hcd

end SpectralVariation

/-! ### 2. Stewart–Elsner Generalized Eigenvalue Perturbation Theorem -/

section StewartElsner

private lemma prod_singularValues_le_minSingularValue_mul_pow {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℂ) : ‖M.det‖ ≤ M.minSingularValue * ‖M‖ ^ (n - 1) := by
  let k_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [← prod_singularValues_eq_norm_det M, ← Finset.mul_prod_erase Finset.univ
    (fun i : Fin n ↦ (toEuclideanLin M).singularValues i) (Finset.mem_univ k_last),
    show (toEuclideanLin M).singularValues k_last = M.minSingularValue by
      rw [minSingularValue_def, Fintype.card_fin]]
  refine mul_le_mul_of_nonneg_left ?_ (minSingularValue_nonneg _)
  calc (∏ i ∈ Finset.univ.erase k_last, (toEuclideanLin M).singularValues i)
      ≤ ∏ _i ∈ Finset.univ.erase k_last, ‖M‖ :=
        Finset.prod_le_prod₀ (fun i _ ↦ (toEuclideanLin M).singularValues_nonneg i) fun i _ ↦ by
          rw [l2_opNorm_eq_singularValues_zero]
          exact (toEuclideanLin M).singularValues_antitone (Nat.zero_le _)
    _ = ‖M‖ ^ (n - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k_last), Finset.card_fin]

/-- **Stewart–Elsner generalized eigenvalue perturbation theorem**: for a regular pencil `(A, B)`
on `Fin m` (`m ≠ 0`) and perturbations `(E, F)`, every generalized eigenvalue `(γ, δ)` of
`(A + E, B + F)` lies within `(‖(A,B)‖/γ(A,B)) * (‖(E,F)‖/‖(A,B)‖)^(1/m)` of some `(α, β)`. -/
theorem exists_chordalDist_le_stewartElsner {m : ℕ} [NeZero m]
    {A B E F : Matrix (Fin m) (Fin m) ℂ} (hreg : IsRegularPencil A B)
    {γ δ : ℂ} (hγδ : IsGenEigenvalue (A + E) (B + F) γ δ) :
    ∃ α β : ℂ, IsGenEigenvalue A B α β ∧ chordalDist (α, β) (γ, δ) ≤
      (pencilPairNorm A B / pencilCrawfordNumber A B) *
        (pencilPairNorm E F / pencilPairNorm A B) ^ (1 / (m : ℝ)) := by
  obtain ⟨hγδ_ne, x, hx_ne, hvec⟩ := isGenEigenvalue_iff.mp hγδ
  obtain ⟨r, hr_pos, _, hnorm0⟩ := exists_unit_pair_smul hγδ_ne
  let γ₀ := ((r⁻¹ : ℝ) : ℂ) * γ; let δ₀ := ((r⁻¹ : ℝ) : ℂ) * δ
  have hmin_le : (δ₀ • A - γ₀ • B).minSingularValue ≤ pencilPairNorm E F := by
    let v : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 x
    have hv_eq : (δ₀ • A - γ₀ • B).toEuclideanLin v = -(δ₀ • E - γ₀ • F).toEuclideanLin v := by
      refine WithLp.ofLp_injective 2 (eq_neg_of_add_eq_zero_left ?_)
      change (δ₀ • A - γ₀ • B) *ᵥ x + (δ₀ • E - γ₀ • F) *ᵥ x = 0
      rw [← add_mulVec, show (δ₀ • A - γ₀ • B) + (δ₀ • E - γ₀ • F) =
          δ₀ • (A + E) - γ₀ • (B + F) by rw [smul_add, smul_add]; abel,
        sub_mulVec, smul_mulVec, smul_mulVec, show δ₀ • (A + E) *ᵥ x - γ₀ • (B + F) *ᵥ x =
          ((r⁻¹ : ℝ) : ℂ) • (δ • (A + E) *ᵥ x - γ • (B + F) *ᵥ x) by
          simp [γ₀, δ₀, smul_sub, smul_smul], hvec, sub_self, smul_zero]
    have hup : ‖(δ₀ • A - γ₀ • B).toEuclideanLin v‖ ≤ pencilPairNorm E F * ‖v‖ := by
      rw [hv_eq, norm_neg]; exact ((δ₀ • E - γ₀ • F).l2_opNorm_mulVec v).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_sub_le_pencilPairNorm hnorm0) (norm_nonneg v))
    exact le_of_mul_le_mul_right (((δ₀ • A - γ₀ • B).minSingularValue_mul_norm_le v).trans hup)
      (norm_pos_iff.mpr fun h ↦ hx_ne (congrArg WithLp.ofLp h))
  obtain ⟨Q, hQ, Z, hZ, hTA, hTB⟩ := exists_unitary_pair_isUpperTriangular hreg
  have hZH : Zᴴ ∈ unitaryGroup (Fin m) ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hZ
  have hdet_prod : ‖(δ₀ • A - γ₀ • B).det‖ =
      ∏ j : Fin m, ‖δ₀ * (Qᴴ * A * Z) j j - γ₀ * (Qᴴ * B * Z) j j‖ := by
    rw [det_smul_sub_smul_eq_of_unitary_pair_isUpperTriangular hQ hZ hTA hTB γ₀ δ₀, norm_mul,
      norm_mul, norm_det_eq_one_of_mem_unitary hQ, norm_det_eq_one_of_mem_unitary hZH, mul_one,
      one_mul, norm_prod]
  let f : Fin m → ℝ := fun j ↦ ‖δ₀ * (Qᴴ * A * Z) j j - γ₀ * (Qᴴ * B * Z) j j‖
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hp_pos := pencilPairNorm_pos_of_isRegularPencil hreg
  have hγ_pos := pencilCrawfordNumber_pos_of_isRegularPencil hreg
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hpow_le : (f j₀) ^ m ≤
      (pencilPairNorm E F / pencilPairNorm A B) * (pencilPairNorm A B) ^ m := by
    have h1 : (f j₀) ^ m ≤ pencilPairNorm E F * (pencilPairNorm A B) ^ (m - 1) := calc
      (f j₀) ^ m = ∏ _j : Fin m, f j₀ := by simp
      _ ≤ ∏ j : Fin m, f j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hj₀ j (Finset.mem_univ j)
      _ = ‖(δ₀ • A - γ₀ • B).det‖ := hdet_prod.symm
      _ ≤ (δ₀ • A - γ₀ • B).minSingularValue * ‖δ₀ • A - γ₀ • B‖ ^ (m - 1) :=
          prod_singularValues_le_minSingularValue_mul_pow _
      _ ≤ pencilPairNorm E F * (pencilPairNorm A B) ^ (m - 1) := mul_le_mul hmin_le
          (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_sub_le_pencilPairNorm hnorm0) _)
          (pow_nonneg (norm_nonneg _) _) (pencilPairNorm_nonneg E F)
    refine h1.trans_eq ?_
    calc pencilPairNorm E F * pencilPairNorm A B ^ (m - 1)
        = (pencilPairNorm E F / pencilPairNorm A B * pencilPairNorm A B) *
            pencilPairNorm A B ^ (m - 1) := by rw [div_mul_cancel₀ _ hp_pos.ne']
      _ = (pencilPairNorm E F / pencilPairNorm A B) *
            (pencilPairNorm A B ^ (m - 1) * pencilPairNorm A B) := by ring
      _ = (pencilPairNorm E F / pencilPairNorm A B) * pencilPairNorm A B ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (NeZero.pos m)]
  rw [← Real.rpow_natCast (f j₀) m, ← Real.rpow_natCast (pencilPairNorm A B) m] at hpow_le
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le
    (by positivity : 0 ≤ 1 / (m : ℝ))
  rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hm_pos.ne',
    Real.mul_rpow (div_nonneg (pencilPairNorm_nonneg E F) hp_pos.le) (Real.rpow_nonneg hp_pos.le _),
    Real.rpow_rpow_inv hp_pos.le hm_pos.ne', ← one_div] at hrpow
  refine ⟨(Qᴴ * A * Z) j₀ j₀, (Qᴴ * B * Z) j₀ j₀,
    isGenEigenvalue_diag_of_unitary_pair_isUpperTriangular hreg hQ hZ hTA hTB j₀, ?_⟩
  rw [← chordalDist_smul_right (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')),
    show (((r⁻¹ : ℝ) : ℂ) • (γ, δ)) = (γ₀, δ₀) from rfl, chordalDist_def, hnorm0, Real.sqrt_one,
    mul_one, show ‖(Qᴴ * A * Z) j₀ j₀ * δ₀ - γ₀ * (Qᴴ * B * Z) j₀ j₀‖ = f j₀ by
      simp only [f, mul_comm ((Qᴴ * A * Z) j₀ j₀) δ₀]]
  calc f j₀ / Real.sqrt (‖(Qᴴ * A * Z) j₀ j₀‖ ^ 2 + ‖(Qᴴ * B * Z) j₀ j₀‖ ^ 2)
      ≤ f j₀ / pencilCrawfordNumber A B := div_le_div_of_nonneg_left (norm_nonneg _) hγ_pos
        (pencilCrawfordNumber_le_sqrt_norm_sq_diag_of_unitary_pair_isUpperTriangular
          hQ hZ hTA hTB j₀)
    _ ≤ ((pencilPairNorm E F / pencilPairNorm A B) ^ (1 / (m : ℝ)) * pencilPairNorm A B) /
          pencilCrawfordNumber A B := div_le_div_of_nonneg_right hrpow hγ_pos.le
    _ = (pencilPairNorm A B / pencilCrawfordNumber A B) *
          (pencilPairNorm E F / pencilPairNorm A B) ^ (1 / (m : ℝ)) := by ring

/-- Spectral-variation form of the Stewart–Elsner theorem. -/
theorem pencilSpectralVariation_le_stewartElsner {m : ℕ} [NeZero m]
    {A B : Matrix (Fin m) (Fin m) ℂ} (hreg : IsRegularPencil A B) (E F : Matrix (Fin m) (Fin m) ℂ) :
    pencilSpectralVariation A B (A + E) (B + F) ≤
      (pencilPairNorm A B / pencilCrawfordNumber A B) *
        (pencilPairNorm E F / pencilPairNorm A B) ^ (1 / (m : ℝ)) :=
  pencilSpectralVariation_le_of_forall (mul_nonneg
    (div_nonneg (pencilPairNorm_nonneg A B) (pencilCrawfordNumber_nonneg A B))
    (Real.rpow_nonneg (div_nonneg (pencilPairNorm_nonneg E F) (pencilPairNorm_nonneg A B)) _))
    fun _ _ hγδ ↦ exists_chordalDist_le_stewartElsner hreg hγδ

/-- Swapped Stewart–Elsner bound when `(A + E, B + F)` is regular on `Fin m` (`m ≠ 0`). -/
theorem exists_chordalDist_le_stewartElsner_swap {m : ℕ} [NeZero m]
    {A B E F : Matrix (Fin m) (Fin m) ℂ} (hreg : IsRegularPencil (A + E) (B + F))
    {α β : ℂ} (hαβ : IsGenEigenvalue A B α β) :
    ∃ α' β' : ℂ, IsGenEigenvalue (A + E) (B + F) α' β' ∧ chordalDist (α, β) (α', β') ≤
      (pencilPairNorm (A + E) (B + F) / pencilCrawfordNumber (A + E) (B + F)) *
        (pencilPairNorm E F / pencilPairNorm (A + E) (B + F)) ^ (1 / (m : ℝ)) := by
  obtain ⟨α', β', hmem, hle⟩ := exists_chordalDist_le_stewartElsner hreg
    (by simpa only [add_neg_cancel_right] using hαβ :
      IsGenEigenvalue ((A + E) + (-E)) ((B + F) + (-F)) α β)
  rw [pencilPairNorm_neg, chordalDist_comm] at hle; exact ⟨α', β', hmem, hle⟩

/-- On `Fin 1`, the Crawford number coincides with the pencil pair norm. -/
theorem pencilCrawfordNumber_fin_one (A B : Matrix (Fin 1) (Fin 1) ℂ) :
    pencilCrawfordNumber A B = pencilPairNorm A B := by
  refine le_antisymm (pencilCrawfordNumber_le_pencilPairNorm A B) ?_
  have hnorm_eq (M : Matrix (Fin 1) (Fin 1) ℂ) : ‖M‖ = ‖M 0 0‖ := by
    conv_lhs => rw [show M = diagonal (fun _ ↦ M 0 0) by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp, l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl)
      (norm_le_pi_norm _ 0)
  by_cases hzero : (A 0 0, B 0 0) = (0, 0)
  · rw [Prod.mk.injEq] at hzero
    rw [show A = 0 by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hzero.1,
      show B = 0 by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact hzero.2,
      pencilPairNorm_zero_zero]; exact pencilCrawfordNumber_nonneg 0 0
  · obtain ⟨r, hr_pos, hr2, hnorm_r⟩ := exists_unit_pair_smul hzero
    let α := -((r⁻¹ : ℝ) : ℂ) * star (B 0 0); let β := ((r⁻¹ : ℝ) : ℂ) * star (A 0 0)
    have hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
      simpa only [α, β, neg_mul, norm_neg, norm_mul, norm_star, add_comm] using hnorm_r
    have hmem_val : (β • A - α • B).minSingularValue = r := by
      rw [minSingularValue_def, Fintype.card_fin, Nat.sub_self, ← l2_opNorm_eq_singularValues_zero,
        hnorm_eq]
      have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have hentry : (β • A - α • B) 0 0 = (r : ℂ) := by
        change β * A 0 0 - α * B 0 0 = (r : ℂ)
        rw [show β * A 0 0 - α * B 0 0 = ((r⁻¹ : ℝ) : ℂ) *
            (star (A 0 0) * A 0 0 + star (B 0 0) * B 0 0) by dsimp only [α, β]; ring, hsq, hsq]
        have hr_real : r⁻¹ * (‖A 0 0‖ ^ 2 + ‖B 0 0‖ ^ 2) = r := by
          rw [← hr2, sq, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        exact_mod_cast hr_real
      rw [hentry, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    rw [show pencilPairNorm A B = r by
      rw [pencilPairNorm_def, hnorm_eq A, hnorm_eq B, ← hr2, Real.sqrt_sq hr_pos.le], ← hmem_val]
    exact le_csSup (pencilCrawfordSet_bddAbove A B) ⟨α, β, hnorm, rfl⟩

/-- Exact `m = 1` specialization of the Stewart–Elsner bound. -/
theorem chordalDist_le_stewartElsner_fin_one
    {A B E F : Matrix (Fin 1) (Fin 1) ℂ} (hreg : IsRegularPencil A B)
    {γ δ : ℂ} (hγδ : IsGenEigenvalue (A + E) (B + F) γ δ) :
    ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
      chordalDist (α, β) (γ, δ) ≤ pencilPairNorm E F / pencilCrawfordNumber A B := by
  obtain ⟨α, β, hαβ, hle⟩ := exists_chordalDist_le_stewartElsner hreg hγδ
  have hp_pos := pencilPairNorm_pos_of_isRegularPencil hreg
  refine ⟨α, β, hαβ, hle.trans_eq ?_⟩; rw [Nat.cast_one, div_one, Real.rpow_one]
  field_simp [hp_pos.ne']

end StewartElsner

/-! ### 3. Block-Row Pencil Grassmann Metric and Elsner–Sun Theorems -/

section BlockRowGrassmann

variable {m : Type*}

/-- The `m × (m ⊕ m)` block-row matrix `Z = [A, B]` associated with a matrix pencil `(A, B)`. -/
def pencilRowMatrix (A B : Matrix m m ℂ) : Matrix m (m ⊕ m) ℂ := Matrix.fromCols A B

/-- Definitional unfolding of `Matrix.pencilRowMatrix`. -/
lemma pencilRowMatrix_def (A B : Matrix m m ℂ) : pencilRowMatrix A B = Matrix.fromCols A B := rfl

/-- Left matrix multiplication distributes over `Matrix.pencilRowMatrix`. -/
theorem mul_pencilRowMatrix [Fintype m] (S A B : Matrix m m ℂ) :
    S * pencilRowMatrix A B = pencilRowMatrix (S * A) (S * B) := Matrix.mul_fromCols S A B

/-- Difference of two block-row matrices `pencilRowMatrix A B - pencilRowMatrix C D`. -/
theorem pencilRowMatrix_sub (A B C D : Matrix m m ℂ) :
    pencilRowMatrix A B - pencilRowMatrix C D = pencilRowMatrix (A - C) (B - D) := by
  ext i (j | j) <;> rfl

/-- Gram product `[A, B] * [A, B]ᴴ = A * Aᴴ + B * Bᴴ`. -/
theorem pencilRowMatrix_mul_conjTranspose [Fintype m] (A B : Matrix m m ℂ) :
    pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ = A * Aᴴ + B * Bᴴ := by
  rw [pencilRowMatrix_def, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]

/-- Operator-norm bound `‖pencilRowMatrix A B‖ ≤ pencilPairNorm A B`. -/
theorem l2_opNorm_pencilRowMatrix_le [Fintype m] [DecidableEq m] (A B : Matrix m m ℂ) :
    ‖pencilRowMatrix A B‖ ≤ pencilPairNorm A B := by
  have hsq : ‖pencilRowMatrix A B‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := calc
    ‖pencilRowMatrix A B‖ ^ 2 = ‖pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ‖ :=
        (l2_opNorm_mul_conjTranspose_self _).symm
    _ = ‖A * Aᴴ + B * Bᴴ‖ := by rw [pencilRowMatrix_mul_conjTranspose]
    _ ≤ ‖A * Aᴴ‖ + ‖B * Bᴴ‖ := norm_add_le _ _
    _ = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
        rw [l2_opNorm_mul_conjTranspose_self A, l2_opNorm_mul_conjTranspose_self B]
  refine (sq_le_sq₀ (norm_nonneg _) (pencilPairNorm_nonneg A B)).mp ?_
  rw [pencilPairNorm_def, Real.sq_sqrt (by positivity)]; exact hsq

variable [Fintype m]

/-- The orthogonal projector `Z⁺ * Z : Matrix (m ⊕ m) (m ⊕ m) ℂ` onto `(ker Z)ᗮ`. -/
def pencilRangeProj (A B : Matrix m m ℂ) : Matrix (m ⊕ m) (m ⊕ m) ℂ :=
  (pencilRowMatrix A B).pinv * pencilRowMatrix A B

/-- Definitional unfolding of `Matrix.pencilRangeProj`. -/
lemma pencilRangeProj_def (A B : Matrix m m ℂ) :
    pencilRangeProj A B = (pencilRowMatrix A B).pinv * pencilRowMatrix A B := rfl

/-- `Matrix.pencilRangeProj A B` is Hermitian. -/
theorem isHermitian_pencilRangeProj (A B : Matrix m m ℂ) : (pencilRangeProj A B).IsHermitian :=
  isHermitian_pinv_mul (pencilRowMatrix A B)

/-- Idempotence `pencilRangeProj A B * pencilRangeProj A B = pencilRangeProj A B`. -/
theorem pencilRangeProj_mul_self (A B : Matrix m m ℂ) :
    pencilRangeProj A B * pencilRangeProj A B = pencilRangeProj A B := by
  rw [pencilRangeProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc (pencilRowMatrix A B),
    mul_pinv_mul_self]

/-- Under `toEuclideanCLM`, `Matrix.pencilRangeProj A B` is `(ker Z)ᗮ.starProjection`. -/
theorem toEuclideanCLM_pencilRangeProj [DecidableEq m] (A B : Matrix m m ℂ) :
    toEuclideanCLM (n := m ⊕ m) (𝕜 := ℂ) (pencilRangeProj A B) =
      (LinearMap.ker (pencilRowMatrix A B).toEuclideanLin)ᗮ.starProjection := by
  ext x
  have h1 : (pencilRangeProj A B).toEuclideanLin = (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ).toEuclideanLin -
      (pencilRowMatrix A B).nullSpaceProj.toEuclideanLin := by
    rw [← map_sub, pencilRangeProj_def, nullSpaceProj_def, sub_sub_cancel]
  rw [toEuclideanCLM_apply, h1, LinearMap.sub_apply,
    toEuclideanLin_nullSpaceProj_eq_starProjection_ker, Submodule.starProjection_orthogonal',
    sub_apply, one_apply_eq_self, ContinuousLinearMap.coe_coe,
    show (1 : Matrix (m ⊕ m) (m ⊕ m) ℂ).toEuclideanLin x = x from
      WithLp.ofLp_injective 2 (by simp [toLpLin_one])]

/-- Left multiplication by an invertible matrix `S` preserves `Matrix.pencilRangeProj`. -/
theorem pencilRangeProj_conj_left_unit [DecidableEq m] {S A B : Matrix m m ℂ} (hS : IsUnit S) :
    pencilRangeProj (S * A) (S * B) = pencilRangeProj A B := by
  rw [pencilRangeProj_def, ← mul_pencilRowMatrix, pinv_mul_of_isUnit_left hS, pencilRangeProj_def]

/-- The block-row Grassmann subspace distance `‖pencilRangeProj A B - pencilRangeProj C D‖`. -/
def pencilSubspaceDist [DecidableEq m] (A B C D : Matrix m m ℂ) : ℝ :=
  ‖pencilRangeProj A B - pencilRangeProj C D‖

/-- Definitional unfolding of `Matrix.pencilSubspaceDist`. -/
lemma pencilSubspaceDist_def [DecidableEq m] (A B C D : Matrix m m ℂ) :
    pencilSubspaceDist A B C D = ‖pencilRangeProj A B - pencilRangeProj C D‖ := rfl

section SubspaceDistProps

variable [DecidableEq m]

/-- Nonnegativity of `Matrix.pencilSubspaceDist`. -/
theorem pencilSubspaceDist_nonneg (A B C D : Matrix m m ℂ) : 0 ≤ pencilSubspaceDist A B C D :=
  norm_nonneg _

/-- Symmetry `pencilSubspaceDist A B C D = pencilSubspaceDist C D A B`. -/
theorem pencilSubspaceDist_comm (A B C D : Matrix m m ℂ) :
    pencilSubspaceDist A B C D = pencilSubspaceDist C D A B := norm_sub_rev _ _

/-- Self-distance `pencilSubspaceDist A B A B = 0`. -/
@[simp, grind =] theorem pencilSubspaceDist_self (A B : Matrix m m ℂ) :
    pencilSubspaceDist A B A B = 0 := by simp [pencilSubspaceDist]

/-- Unit upper bound `pencilSubspaceDist A B C D ≤ 1`. -/
theorem pencilSubspaceDist_le_one (A B C D : Matrix m m ℂ) : pencilSubspaceDist A B C D ≤ 1 := by
  rw [pencilSubspaceDist_def, ← l2_opNorm_toEuclideanCLM, map_sub,
    toEuclideanCLM_pencilRangeProj, toEuclideanCLM_pencilRangeProj, ← Submodule.projectionGap_def]
  exact Submodule.projectionGap_le_one _ _

/-- Triangle inequality for `Matrix.pencilSubspaceDist`. -/
theorem pencilSubspaceDist_triangle (A B C D E F : Matrix m m ℂ) :
    pencilSubspaceDist A B E F ≤ pencilSubspaceDist A B C D + pencilSubspaceDist C D E F :=
  norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Invariance of `Matrix.pencilSubspaceDist` under left invertible scaling of the first pencil. -/
theorem pencilSubspaceDist_conj_left_unit {S : Matrix m m ℂ} (hS : IsUnit S)
    (A B C D : Matrix m m ℂ) :
    pencilSubspaceDist (S * A) (S * B) C D = pencilSubspaceDist A B C D := by
  rw [pencilSubspaceDist_def, pencilRangeProj_conj_left_unit hS, pencilSubspaceDist_def]

end SubspaceDistProps

end BlockRowGrassmann

section ElsnerSunRegularity

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a regular pencil `(A, B)`, `(pencilRowMatrix A B).vecMul` is injective. -/
theorem vecMul_injective_pencilRowMatrix_of_isRegularPencil {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : Function.Injective (pencilRowMatrix A B).vecMul := by
  obtain ⟨α, β, hunit⟩ := isRegularPencil_iff_exists_isUnit.mp hreg
  intro y₁ y₂ hy; dsimp only at hy
  have hy_elim : Sum.elim ((y₁ - y₂) ᵥ* A) ((y₁ - y₂) ᵥ* B) = 0 := by
    simpa only [pencilRowMatrix_def, vecMul_fromCols] using
      show (y₁ - y₂) ᵥ* pencilRowMatrix A B = 0 by rw [sub_vecMul, hy, sub_self]
  have hyA : (y₁ - y₂) ᵥ* A = 0 := funext fun j ↦ congrFun hy_elim (Sum.inl j)
  have hyB : (y₁ - y₂) ᵥ* B = 0 := funext fun j ↦ congrFun hy_elim (Sum.inr j)
  have hyM : (y₁ - y₂) ᵥ* (β • A - α • B) = 0 := by
    rw [vecMul_sub, vecMul_smul, vecMul_smul, hyA, hyB, smul_zero, smul_zero, sub_zero]
  exact sub_eq_zero.mp ((vecMul_injective_iff_isUnit.mpr hunit) (hyM.trans (zero_vecMul _).symm))

/-- Invertibility of the block-row Gram matrix `Z * Zᴴ` for a regular pencil `(A, B)`. -/
theorem isUnit_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : IsUnit (pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ) :=
  (isUnit_self_mul_conjTranspose_iff_vecMul_injective _).mpr
    (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg)

/-- Positive definiteness of the block-row Gram matrix `Z * Zᴴ` for a regular pencil `(A, B)`. -/
theorem posDef_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : (pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ).PosDef := by
  have hpsd := posSemidef_self_mul_conjTranspose (pencilRowMatrix A B)
  have hdet_pos : 0 < (pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ).det := lt_of_le_of_ne
    hpsd.det_nonneg (Ne.symm ((isUnit_iff_isUnit_det _).mp
      (isUnit_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil hreg)).ne_zero)
  exact hpsd.isHermitian.posDef_iff_eigenvalues_pos.mpr fun i ↦
    lt_of_le_of_ne (hpsd.eigenvalues_nonneg i) fun hi ↦ hdet_pos.ne' <| by
      rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Right-inverse identity `Z * Z⁺ = 1` for the block-row matrix `Z = [A, B]` of a regular
pencil `(A, B)`. -/
theorem pencilRowMatrix_mul_pinv_of_isRegularPencil {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) : pencilRowMatrix A B * (pencilRowMatrix A B).pinv = 1 := by
  have hunit := isUnit_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil hreg
  rw [pinv_eq_of_vecMul_injective (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg),
    ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hunit)]

omit [DecidableEq m] in
private lemma finrank_orthogonal_ker_eq_card_of_vecMul_injective {n : Type*} [Fintype n]
    [DecidableEq n] {W : Matrix m n ℂ} (hinj : Function.Injective W.vecMul) :
    Module.finrank ℂ (LinearMap.ker W.toEuclideanLin)ᗮ = Fintype.card m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker W.toEuclideanLin
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker W.toEuclideanLin)
  rw [← W.rank_eq_finrank_range_toEuclideanLin,
    (Matrix.rank_eq_card_iff_vecMul_injective W).mpr hinj] at h1
  omega

/-- Dimension `(ker Z)ᗮ` equals `Fintype.card m` for a regular pencil `(A, B)`. -/
theorem finrank_orthogonal_ker_pencilRowMatrix_of_isRegularPencil {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) :
    Module.finrank ℂ (LinearMap.ker (pencilRowMatrix A B).toEuclideanLin)ᗮ = Fintype.card m :=
  finrank_orthogonal_ker_eq_card_of_vecMul_injective
    (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg)

private lemma l2_opNorm_pinv_sq_eq_inv {A B : Matrix m m ℂ} (hreg : IsRegularPencil A B) :
    ‖(pencilRowMatrix A B).pinv‖ ^ 2 = ‖(pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ)⁻¹‖ := by
  let Z := pencilRowMatrix A B
  have hG_pd := posDef_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil hreg
  have hgram : Z.pinvᴴ * Z.pinv = (Z * Zᴴ)⁻¹ := by
    rw [pinv_eq_of_vecMul_injective (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg),
      conjTranspose_mul, conjTranspose_conjTranspose, hG_pd.inv.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc Z, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG_pd.isUnit),
      Matrix.mul_one]
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, hgram]

/-- Norm identity `‖(Z * Zᴴ)⁻¹/²‖ = ‖Z⁺‖` for a regular pencil `(A, B)`. -/
theorem l2_opNorm_cfcSqrt_inv_pencilRowMatrix_eq {A B : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) :
    ‖CFC.sqrt (pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ)⁻¹‖ =
      ‖(pencilRowMatrix A B).pinv‖ := by
  let Z := pencilRowMatrix A B
  have hGinv_pd := (posDef_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil hreg).inv
  have hS_sq : ‖CFC.sqrt (Z * Zᴴ)⁻¹‖ ^ 2 = ‖(Z * Zᴴ)⁻¹‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ hGinv_pd.posSemidef.nonneg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hS_sq.trans (l2_opNorm_pinv_sq_eq_inv hreg).symm)

/-- Identity `‖Z⁺‖ = (Z.minPosSingularValue)⁻¹` for a regular pencil `(A, B)`. -/
theorem l2_opNorm_pinv_pencilRowMatrix_eq {A B : Matrix m m ℂ} (hreg : IsRegularPencil A B) :
    ‖(pencilRowMatrix A B).pinv‖ = ((pencilRowMatrix A B).minPosSingularValue)⁻¹ := by
  let Z := pencilRowMatrix A B
  rcases isEmpty_or_nonempty m with hm | hm
  · have hZ : Z = 0 := Subsingleton.elim _ _; change ‖Z.pinv‖ = Z.minPosSingularValue⁻¹; simp [hZ]
  have hG_pd := posDef_pencilRowMatrix_mul_conjTranspose_of_isRegularPencil hreg
  have hG_unit : IsUnit (Z * Zᴴ).det := (isUnit_iff_isUnit_det _).mp hG_pd.isUnit
  have hinj_ZH : Function.Injective Zᴴ.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 <| (isUnit_conjTranspose_mul_self_iff_mulVec_injective Zᴴ).mp
      (by simpa only [conjTranspose_conjTranspose] using hG_pd.isUnit) (congrArg WithLp.ofLp hxy)
  have hσ_eq : Z.minPosSingularValue = Zᴴ.minSingularValue := by
    rw [minPosSingularValue_def, minSingularValue_def,
      (Matrix.rank_eq_card_iff_vecMul_injective Z).mpr
        (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg),
      ← LinearMap.singularValues_adjoint Z.toEuclideanLin,
      ← toEuclideanLin_conjTranspose_eq_adjoint]
  have hσ_pos : 0 < Zᴴ.minSingularValue := (minSingularValue_pos_iff _).mpr ⟨hm, hinj_ZH⟩
  have hle : ‖(Z * Zᴴ)⁻¹‖ ≤ (Zᴴ.minSingularValue ^ 2)⁻¹ := by
    rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    set u := (Z * Zᴴ)⁻¹.toEuclideanLin y
    have hZZH : Z.toEuclideanLin (Zᴴ.toEuclideanLin u) = y := WithLp.ofLp_injective 2 <| by
      change Z *ᵥ (Zᴴ *ᵥ ((Z * Zᴴ)⁻¹ *ᵥ y.ofLp)) = y.ofLp
      rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hG_unit, one_mulVec]
    have hnorm_ZHu : ‖Zᴴ.toEuclideanLin u‖ ^ 2 = RCLike.re ⟪u, y⟫_ℂ := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose, hZZH]
    have hsq_le := (Zᴴ.sq_minSingularValue_mul_norm_sq_le u).trans
      (hnorm_ZHu ▸ re_inner_le_norm u y)
    change ‖u‖ ≤ (Zᴴ.minSingularValue ^ 2)⁻¹ * ‖y‖
    rcases eq_or_ne u 0 with hu0 | hu_ne
    · rw [hu0, norm_zero]; positivity
    · exact (le_inv_mul_iff₀ (sq_pos_of_pos hσ_pos)).mpr <| le_of_mul_le_mul_right
        (calc (Zᴴ.minSingularValue ^ 2 * ‖u‖) * ‖u‖ = Zᴴ.minSingularValue ^ 2 * ‖u‖ ^ 2 := by ring
          _ ≤ ‖u‖ * ‖y‖ := hsq_le
          _ = ‖y‖ * ‖u‖ := mul_comm _ _) (norm_pos_iff.mpr hu_ne)
  have hge : (Zᴴ.minSingularValue ^ 2)⁻¹ ≤ ‖(Z * Zᴴ)⁻¹‖ := by
    let k_last : Fin (Module.finrank ℂ (EuclideanSpace ℂ m)) := ⟨Fintype.card m - 1,
      by rw [finrank_euclideanSpace]; exact Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let v := Zᴴ.toEuclideanLin.rightSingularBasis k_last
    have hv_norm : ‖v‖ = 1 := Zᴴ.toEuclideanLin.rightSingularBasis.norm_eq_one k_last
    have heig : (Z * Zᴴ).toEuclideanLin v = ((Zᴴ.minSingularValue ^ 2 : ℝ) : ℂ) • v := by
      have hcomp : (Z * Zᴴ).toEuclideanLin =
          LinearMap.adjoint Zᴴ.toEuclideanLin ∘ₗ Zᴴ.toEuclideanLin := by
        ext x i; rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_conjTranspose]
        change ((Z * Zᴴ) *ᵥ x.ofLp) i = (Z *ᵥ (Zᴴ *ᵥ x.ofLp)) i; rw [mulVec_mulVec]
      rw [hcomp, Zᴴ.toEuclideanLin.adjoint_comp_self_rightSingularBasis k_last,
        minSingularValue_def]; rfl
    have hinv_v : (Z * Zᴴ)⁻¹.toEuclideanLin (((Zᴴ.minSingularValue ^ 2 : ℝ) : ℂ) • v) = v := by
      rw [← heig]; exact WithLp.ofLp_injective 2 <| by
        change (Z * Zᴴ)⁻¹ *ᵥ ((Z * Zᴴ) *ᵥ v.ofLp) = v.ofLp
        rw [mulVec_mulVec, nonsing_inv_mul _ hG_unit, one_mulVec]
    have hnorm_v := congrArg norm hinv_v
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      hv_norm] at hnorm_v
    have hbound : ‖(Z * Zᴴ)⁻¹.toEuclideanLin v‖ ≤ ‖(Z * Zᴴ)⁻¹‖ := by
      simpa only [toEuclideanCLM_apply, hv_norm, mul_one, ← l2_opNorm_toEuclideanCLM] using
        (toEuclideanCLM (𝕜 := ℂ) (Z * Zᴴ)⁻¹).le_opNorm v
    simpa only [mul_one] using (inv_mul_le_iff₀ (sq_pos_of_pos hσ_pos)).mpr
      (hnorm_v.symm.le.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _)))
  have hnorm_eq : ‖Z.pinv‖ ^ 2 = (Z.minPosSingularValue⁻¹) ^ 2 := by
    rw [l2_opNorm_pinv_sq_eq_inv hreg, le_antisymm hle hge, hσ_eq, inv_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr Z.minPosSingularValue_nonneg)).mp hnorm_eq

/-- **Elsner–Sun subspace perturbation bound (pseudoinverse form)**: bounds
`pencilSubspaceDist A B C D` by `‖(pencilRowMatrix A B).pinv‖ * ‖Z - W‖`. -/
theorem pencilSubspaceDist_le_opNorm_pinv_mul {A B : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (C D : Matrix m m ℂ) : pencilSubspaceDist A B C D ≤
      ‖(pencilRowMatrix A B).pinv‖ * ‖pencilRowMatrix A B - pencilRowMatrix C D‖ := by
  let Z := pencilRowMatrix A B; let W := pencilRowMatrix C D
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 : pencilRangeProj A B = pencilRangeProj C D := Subsingleton.elim _ _
    simp only [pencilSubspaceDist_def, h0, sub_self, norm_zero]; positivity
  by_cases hbig : 1 ≤ ‖Z.pinv‖ * ‖Z - W‖
  · exact (pencilSubspaceDist_le_one A B C D).trans hbig
  · push Not at hbig
    have hsub_lt : ‖(1 : Matrix m m ℂ) - W * Z.pinv‖ <
        ‖((1⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ)‖⁻¹ := by
      rw [inv_one, Units.val_one, l2_opNorm_one, inv_one, show (1 : Matrix m m ℂ) - W * Z.pinv =
        (Z - W) * Z.pinv by rw [Matrix.sub_mul, pencilRowMatrix_mul_pinv_of_isRegularPencil hreg]]
      exact (l2_opNorm_mul _ _).trans_lt (by simpa only [mul_comm] using hbig)
    have hWZ_unit : IsUnit (W * Z.pinv) :=
      ((1 : (Matrix m m ℂ)ˣ).ofNearby (W * Z.pinv) (by rwa [norm_sub_rev])).isUnit
    have hW_inj : Function.Injective W.vecMul := fun y₁ y₂ hy ↦ by
      dsimp only at hy; refine sub_eq_zero.mp ((vecMul_injective_iff_isUnit.mpr hWZ_unit) ?_)
      change (y₁ - y₂) ᵥ* (W * Z.pinv) = 0 ᵥ* (W * Z.pinv)
      rw [← vecMul_vecMul, sub_vecMul, hy, sub_self, zero_vecMul, zero_vecMul]
    let V := (LinearMap.ker Z.toEuclideanLin)ᗮ; let U := (LinearMap.ker W.toEuclideanLin)ᗮ
    have hgap : pencilSubspaceDist A B C D = Submodule.directedProjectionGap V U := by
      rw [pencilSubspaceDist_def, ← l2_opNorm_toEuclideanCLM, map_sub,
        toEuclideanCLM_pencilRangeProj, toEuclideanCLM_pencilRangeProj,
        ← Submodule.projectionGap_def]
      exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq V U
        ((finrank_orthogonal_ker_pencilRowMatrix_of_isRegularPencil hreg).trans
          (finrank_orthogonal_ker_eq_card_of_vecMul_injective hW_inj).symm)
    rw [hgap, Submodule.directedProjectionGap_def,
      Submodule.norm_starProjection_comp_starProjection_comm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    set w := Uᗮ.starProjection x
    have hw_ker : W *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp <| LinearMap.mem_ker.mp <| by
      have hw_mem : w ∈ Uᗮ := Uᗮ.starProjection_apply_mem x
      simpa only [U, Submodule.orthogonal_orthogonal] using hw_mem
    have hPVw : V.starProjection w = Z.pinv.toEuclideanLin ((Z - W).toEuclideanLin w) := by
      rw [← toEuclideanCLM_pencilRangeProj, toEuclideanCLM_apply, pencilRangeProj_def]
      exact WithLp.ofLp_injective 2 <| by
        change (Z.pinv * Z) *ᵥ w.ofLp = Z.pinv *ᵥ ((Z - W) *ᵥ w.ofLp)
        rw [sub_mulVec, hw_ker, sub_zero, mulVec_mulVec]
    rw [ContinuousLinearMap.comp_apply, hPVw]
    have h1 : ‖Z.pinv.toEuclideanLin ((Z - W).toEuclideanLin w)‖ ≤
        ‖Z.pinv‖ * ‖(Z - W).toEuclideanLin w‖ := by
      rw [l2_opNorm_def]; exact (Z.pinv.toEuclideanLin.toContinuousLinearMap).le_opNorm _
    have h2 : ‖(Z - W).toEuclideanLin w‖ ≤ ‖Z - W‖ * ‖w‖ := by
      rw [l2_opNorm_def]; exact ((Z - W).toEuclideanLin.toContinuousLinearMap).le_opNorm _
    calc ‖Z.pinv.toEuclideanLin ((Z - W).toEuclideanLin w)‖
        ≤ ‖Z.pinv‖ * (‖Z - W‖ * ‖w‖) := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ ‖Z.pinv‖ * (‖Z - W‖ * ‖x‖) := by gcongr; exact Uᗮ.norm_starProjection_apply_le x
      _ = (‖Z.pinv‖ * ‖Z - W‖) * ‖x‖ := by ring

/-- **Elsner–Sun subspace perturbation bound (inverse-square-root form)**: bounds
`pencilSubspaceDist A B C D` by `‖CFC.sqrt (Z * Zᴴ)⁻¹‖ * ‖Z - W‖`. -/
theorem pencilSubspaceDist_le_opNorm_inv_sqrt_mul {A B : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (C D : Matrix m m ℂ) : pencilSubspaceDist A B C D ≤
      ‖CFC.sqrt (pencilRowMatrix A B * (pencilRowMatrix A B)ᴴ)⁻¹‖ *
        ‖pencilRowMatrix A B - pencilRowMatrix C D‖ := by
  rw [l2_opNorm_cfcSqrt_inv_pencilRowMatrix_eq hreg]
  exact pencilSubspaceDist_le_opNorm_pinv_mul hreg C D

/-- Each diagonal entry pair `((S * A * T) j j, (S * B * T) j j)` of a simultaneous
diagonalization of a regular pencil `(A, B)` is a generalized eigenvalue of `(A, B)`. -/
theorem isGenEigenvalue_diag_of_isUnit_isDiag {A B S T : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (hS : IsUnit S) (hT : IsUnit T) (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag)
    (j : m) : IsGenEigenvalue A B ((S * A * T) j j) ((S * B * T) j j) := by
  obtain ⟨α₀, β₀, hdet⟩ := isRegularPencil_iff.mp ((isRegularPencil_equiv hS hT).mpr hreg)
  have hne : ((S * A * T) j j, (S * B * T) j j) ≠ (0, 0) := fun h0 ↦ by
    rw [Prod.mk.injEq] at h0; refine hdet (det_eq_zero_of_column_eq_zero j fun i ↦ ?_)
    rcases eq_or_ne i j with rfl | hij
    · change β₀ * (S * A * T) i i - α₀ * (S * B * T) i i = 0
      rw [h0.1, h0.2, mul_zero, mul_zero, sub_zero]
    · change β₀ * (S * A * T) i j - α₀ * (S * B * T) i j = 0
      rw [hDA hij, hDB hij, mul_zero, mul_zero, sub_zero]
  rw [← isGenEigenvalue_equiv hS hT, isGenEigenvalue_iff]
  refine ⟨hne, Pi.single j 1, fun h ↦ by simpa using congrFun h j, ?_⟩
  ext i; simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply]
  rcases eq_or_ne i j with rfl | hij
  · exact mul_comm _ _
  · rw [hDA hij, hDB hij, mul_zero, mul_zero]

/-- **Elsner–Sun diagonalizable perturbation bound (diagonal-index form)**: locates an index `j`
whose diagonal pair approximates `(γ, δ)` within `‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D`. -/
theorem exists_diag_chordalDist_le_elsnerSun {A B S T : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (hS : IsUnit S) (hT : IsUnit T) (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag)
    {C D : Matrix m m ℂ} {γ δ : ℂ} (hγδ : IsGenEigenvalue C D γ δ) :
    ∃ j : m, chordalDist ((S * A * T) j j, (S * B * T) j j) (γ, δ) ≤
      ‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D := by
  obtain ⟨hγδ_ne, x, hx_ne, hvec⟩ := isGenEigenvalue_iff.mp hγδ
  let Z := pencilRowMatrix A B; let W := pencilRowMatrix C D
  let w₀ : m ⊕ m → ℂ := Sum.elim (δ • x) (-(γ • x)); let w := WithLp.toLp 2 w₀
  have hPUw : toEuclideanCLM (n := m ⊕ m) (𝕜 := ℂ) (pencilRangeProj C D) w = 0 :=
    WithLp.ofLp_injective 2 <| by
      have hWw : W *ᵥ w₀ = 0 := by
        rw [show W = Matrix.fromCols C D from rfl, fromCols_mulVec_sumElim, mulVec_smul,
          mulVec_neg, mulVec_smul, hvec, add_neg_cancel]
      change (W.pinv * W) *ᵥ w₀ = 0; rw [← mulVec_mulVec, hWw, mulVec_zero]
  let z := w - toEuclideanCLM (n := m ⊕ m) (𝕜 := ℂ) (pencilRangeProj A B) w
  let z₁ : m → ℂ := fun i ↦ z.ofLp (Sum.inl i); let z₂ : m → ℂ := fun i ↦ z.ofLp (Sum.inr i)
  have hz₁₂ : A *ᵥ z₁ + B *ᵥ z₂ = 0 := by
    have hz_ker : Z *ᵥ z.ofLp = 0 := by
      rw [show z.ofLp = (1 - Z.pinv * Z) *ᵥ w₀ by
          rw [sub_mulVec, one_mulVec]; simp [z, w, pencilRangeProj_def, Z],
        mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        pencilRowMatrix_mul_pinv_of_isRegularPencil hreg, Matrix.one_mul, sub_self, zero_mulVec]
    rwa [show z.ofLp = Sum.elim z₁ z₂ by ext (i | i) <;> rfl,
      show Z = Matrix.fromCols A B from rfl, fromCols_mulVec_sumElim] at hz_ker
  have hwz_norm : ‖w - z‖ ≤ pencilSubspaceDist A B C D * ‖w‖ := by
    let Pdiff := toEuclideanCLM (n := m ⊕ m) (𝕜 := ℂ) (pencilRangeProj A B - pencilRangeProj C D)
    have hsub : w - z = Pdiff w := by
      dsimp only [Pdiff]; rw [map_sub, sub_apply, hPUw, sub_zero]; simp [z]
    calc ‖w - z‖ = ‖Pdiff w‖ := congrArg norm hsub
      _ ≤ ‖Pdiff‖ * ‖w‖ := Pdiff.le_opNorm w
      _ = pencilSubspaceDist A B C D * ‖w‖ := by rw [l2_opNorm_toEuclideanCLM]; rfl
  have hw_sq : ‖w‖ ^ 2 = (‖γ‖ ^ 2 + ‖δ‖ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
      show (∑ i : m, ‖w (Sum.inl i)‖ ^ 2) = ‖δ‖ ^ 2 * ∑ i : m, ‖x i‖ ^ 2 by
        simp [w, w₀, mul_pow, Finset.mul_sum],
      show (∑ i : m, ‖w (Sum.inr i)‖ ^ 2) = ‖γ‖ ^ 2 * ∑ i : m, ‖x i‖ ^ 2 by
        simp [w, w₀, mul_pow, Finset.mul_sum]]; ring
  have hTdet : IsUnit T.det := (isUnit_iff_isUnit_det T).mp hT
  let y := T⁻¹ *ᵥ x; let u₁ := T⁻¹ *ᵥ z₁; let u₂ := T⁻¹ *ᵥ z₂
  have hx_Ty : x = T *ᵥ y := by rw [mulVec_mulVec, mul_nonsing_inv T hTdet, one_mulVec]
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by rw [hx_Ty, hy0, mulVec_zero])
  have hD_rel (j : m) : (S * A * T) j j * u₁ j + (S * B * T) j j * u₂ j = 0 := by
    have hS0 : (S * A * T) *ᵥ u₁ + (S * B * T) *ᵥ u₂ = 0 := by
      have hT1 : T *ᵥ u₁ = z₁ := by rw [mulVec_mulVec, mul_nonsing_inv T hTdet, one_mulVec]
      have hT2 : T *ᵥ u₂ = z₂ := by rw [mulVec_mulVec, mul_nonsing_inv T hTdet, one_mulVec]
      calc (S * A * T) *ᵥ u₁ + (S * B * T) *ᵥ u₂
          = S *ᵥ (A *ᵥ (T *ᵥ u₁)) + S *ᵥ (B *ᵥ (T *ᵥ u₂)) := by
              simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = S *ᵥ (A *ᵥ z₁ + B *ᵥ z₂) := by rw [hT1, hT2, mulVec_add]
        _ = 0 := by rw [hz₁₂, mulVec_zero]
    have hrow {M : Matrix m m ℂ} (hM : M.IsDiag) (v : m → ℂ) : (M *ᵥ v) j = M j j * v j := by
      rw [mulVec, dotProduct, Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [hM hkj.symm, zero_mul]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    have hj := congrFun hS0 j; rwa [Pi.add_apply, Pi.zero_apply, hrow hDA u₁, hrow hDB u₂] at hj
  let Cconst := (‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D) ^ 2 * (‖γ‖ ^ 2 + ‖δ‖ ^ 2)
  have hnorm_sum_le :
      (∑ j : m, (‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2)) ≤ ∑ j : m, Cconst * ‖y j‖ ^ 2 := by
    let e₁ := WithLp.toLp 2 (δ • x - z₁); let e₂ := WithLp.toLp 2 (-γ • x - z₂)
    have he_sum : ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 = ‖w - z‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      · simp [e₁, w, w₀, z₁]
      · simp [e₂, w, w₀, z₂]
    have hlhs_eq : (∑ j : m, (‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2)) =
        ‖toEuclideanCLM (𝕜 := ℂ) T⁻¹ e₁‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) T⁻¹ e₂‖ ^ 2 := by
      rw [Finset.sum_add_distrib, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
      · change ‖δ * (T⁻¹ *ᵥ x) j - (T⁻¹ *ᵥ z₁) j‖ ^ 2 = ‖(T⁻¹ *ᵥ (δ • x - z₁)) j‖ ^ 2
        rw [mulVec_sub, mulVec_smul]; rfl
      · change ‖-γ * (T⁻¹ *ᵥ x) j - (T⁻¹ *ᵥ z₂) j‖ ^ 2 = ‖(T⁻¹ *ᵥ (-γ • x - z₂)) j‖ ^ 2
        rw [mulVec_sub, mulVec_smul]; rfl
    have hTinv1 := pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℂ) T⁻¹).le_opNorm e₁) 2
    have hTinv2 := pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℂ) T⁻¹).le_opNorm e₂) 2
    have hx_le : ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 := by
      have hxT := pow_le_pow_left₀ (norm_nonneg _)
        ((toEuclideanCLM (𝕜 := ℂ) T).le_opNorm (WithLp.toLp 2 y)) 2
      have hx_eq : toEuclideanCLM (𝕜 := ℂ) T (WithLp.toLp 2 y) = WithLp.toLp 2 x := by
        rw [toEuclideanCLM_toLp, ← hx_Ty]
      rwa [hx_eq, mul_pow, l2_opNorm_toEuclideanCLM] at hxT
    rw [mul_pow, l2_opNorm_toEuclideanCLM] at hTinv1 hTinv2
    calc (∑ j : m, (‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2))
        = ‖toEuclideanCLM (𝕜 := ℂ) T⁻¹ e₁‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) T⁻¹ e₂‖ ^ 2 := hlhs_eq
      _ ≤ ‖T⁻¹‖ ^ 2 * ‖e₁‖ ^ 2 + ‖T⁻¹‖ ^ 2 * ‖e₂‖ ^ 2 := add_le_add hTinv1 hTinv2
      _ = ‖T⁻¹‖ ^ 2 * ‖w - z‖ ^ 2 := by rw [← mul_add, he_sum]
      _ ≤ ‖T⁻¹‖ ^ 2 * (pencilSubspaceDist A B C D * ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hwz_norm 2) (sq_nonneg _)
      _ = ‖T⁻¹‖ ^ 2 * pencilSubspaceDist A B C D ^ 2 *
            ((‖γ‖ ^ 2 + ‖δ‖ ^ 2) * ‖WithLp.toLp 2 x‖ ^ 2) := by rw [mul_pow, hw_sq]; ring
      _ ≤ ‖T⁻¹‖ ^ 2 * pencilSubspaceDist A B C D ^ 2 *
            ((‖γ‖ ^ 2 + ‖δ‖ ^ 2) * (‖T‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2)) := by gcongr
      _ = ∑ j : m, Cconst * ‖y j‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, ← Finset.mul_sum]; dsimp only [Cconst]; ring
  have hex_j : ∃ j : m, y j ≠ 0 ∧
      ‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2 ≤ Cconst * ‖y j‖ ^ 2 := by
    by_contra hnot; push Not at hnot; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy_ne
    have hlt := Finset.sum_lt_sum (f := fun j ↦ Cconst * ‖y j‖ ^ 2)
      (g := fun j ↦ ‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2) (fun j _ ↦ by
        rcases eq_or_ne (y j) 0 with hy0 | hyj
        · rw [hy0, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
        · exact (hnot j hyj).le) ⟨j₀, Finset.mem_univ j₀, hnot j₀ hj₀⟩
    exact hlt.not_ge hnorm_sum_le
  obtain ⟨j, hyj_ne, hj_le⟩ := hex_j; refine ⟨j, ?_⟩
  let α := (S * A * T) j j; let β := (S * B * T) j j
  have hαβ_ne :=
    (isGenEigenvalue_iff.mp (isGenEigenvalue_diag_of_isUnit_isDiag hreg hS hT hDA hDB j)).1
  have hcs : ‖α * δ - γ * β‖ * ‖y j‖ ≤ Real.sqrt (‖α‖ ^ 2 + ‖β‖ ^ 2) *
      Real.sqrt (‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2) := by
    rw [← norm_mul, show (α * δ - γ * β) * y j = α * (δ * y j - u₁ j) + β * (-γ * y j - u₂ j) by
      calc (α * δ - γ * β) * y j = (α * δ - γ * β) * y j - (α * u₁ j + β * u₂ j) := by
            rw [hD_rel j, sub_zero]
        _ = α * (δ * y j - u₁ j) + β * (-γ * y j - u₂ j) := by ring]
    exact norm_mul_add_mul_le_sqrt
  have hnn : 0 ≤ ‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D * ‖y j‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pencilSubspaceDist_nonneg A B C D)) (norm_nonneg _)
  have hsqrt_le : Real.sqrt (‖δ * y j - u₁ j‖ ^ 2 + ‖-γ * y j - u₂ j‖ ^ 2) ≤
      (‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D) * Real.sqrt (‖γ‖ ^ 2 + ‖δ‖ ^ 2) * ‖y j‖ := by
    refine (Real.sqrt_le_sqrt hj_le).trans_eq ?_
    rw [show Cconst * ‖y j‖ ^ 2 = (‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D * ‖y j‖) ^ 2 *
        (‖γ‖ ^ 2 + ‖δ‖ ^ 2) by dsimp only [Cconst]; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
    ring
  rw [chordalDist_def]
  exact (div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr (prod_norm_sq_pos_of_ne_zero hαβ_ne))
    (Real.sqrt_pos.mpr (prod_norm_sq_pos_of_ne_zero hγδ_ne)))).mpr <| le_of_mul_le_mul_right
    (hcs.trans ((mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)).trans_eq (by ring)))
    (norm_pos_iff.mpr hyj_ne)

/-- **Elsner–Sun generalized eigenvalue perturbation theorem**: for a regular pencil `(A, B)`
diagonalized by invertible `S, T`, every generalized eigenvalue `(γ, δ)` of `(C, D)` lies within
`‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D` of some generalized eigenvalue `(α, β)` of `(A, B)`. -/
theorem exists_chordalDist_le_elsnerSun {A B S T : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (hS : IsUnit S) (hT : IsUnit T) (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag)
    {C D : Matrix m m ℂ} {γ δ : ℂ} (hγδ : IsGenEigenvalue C D γ δ) :
    ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
      chordalDist (α, β) (γ, δ) ≤ ‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D := by
  obtain ⟨j, hj⟩ := exists_diag_chordalDist_le_elsnerSun hreg hS hT hDA hDB hγδ
  exact ⟨(S * A * T) j j, (S * B * T) j j,
    isGenEigenvalue_diag_of_isUnit_isDiag hreg hS hT hDA hDB j, hj⟩

/-- Spectral-variation form of the Elsner–Sun diagonalizable perturbation bound. -/
theorem pencilSpectralVariation_le_elsnerSun {A B S T : Matrix m m ℂ} (hreg : IsRegularPencil A B)
    (hS : IsUnit S) (hT : IsUnit T) (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag)
    (C D : Matrix m m ℂ) :
    pencilSpectralVariation A B C D ≤ ‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D :=
  pencilSpectralVariation_le_of_forall (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (pencilSubspaceDist_nonneg A B C D)) fun _ _ hγδ ↦
      exists_chordalDist_le_elsnerSun hreg hS hT hDA hDB hγδ

/-- Any unitary matrix `U` on a nonempty index set has `ℓ²` operator norm `1`. -/
theorem l2_opNorm_of_mem_unitaryGroup [Nonempty m] {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) :
    ‖U‖ = 1 := calc
  ‖U‖ = ‖((⟨U, hU⟩ : unitary (Matrix m m ℂ)) : Matrix m m ℂ) * (1 : Matrix m m ℂ)‖ := by
        rw [Matrix.mul_one]
  _ = ‖(1 : Matrix m m ℂ)‖ := CStarRing.norm_coe_unitary_mul ⟨U, hU⟩ 1
  _ = 1 := l2_opNorm_one

/-- Any unitary matrix `T` on a nonempty index set has condition number `‖T‖ * ‖T⁻¹‖ = 1`. -/
theorem l2_opNorm_mul_l2_opNorm_inv_of_mem_unitaryGroup [Nonempty m] {T : Matrix m m ℂ}
    (hT : T ∈ unitaryGroup m ℂ) : ‖T‖ * ‖T⁻¹‖ = 1 := by
  have hinv : T⁻¹ = Tᴴ := Matrix.inv_eq_left_inv
    (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hT)
  rw [hinv, l2_opNorm_conjTranspose, l2_opNorm_of_mem_unitaryGroup hT, one_mul]

/-- Unitary-right-equivalence specialization of the Elsner–Sun bound (pointwise form). -/
theorem exists_chordalDist_le_elsnerSun_of_mem_unitaryGroup {A B S T : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) (hS : IsUnit S) (hT : T ∈ unitaryGroup m ℂ)
    (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag)
    {C D : Matrix m m ℂ} {γ δ : ℂ} (hγδ : IsGenEigenvalue C D γ δ) :
    ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
      chordalDist (α, β) (γ, δ) ≤ pencilSubspaceDist A B C D := by
  obtain ⟨_, x, hx_ne, _⟩ := isGenEigenvalue_iff.mp hγδ; obtain ⟨i₀, _⟩ := Function.ne_iff.mp hx_ne
  let _ : Nonempty m := ⟨i₀⟩
  obtain ⟨α, β, hαβ, hle⟩ := exists_chordalDist_le_elsnerSun (T := T) hreg hS
    ⟨Unitary.toUnits ⟨T, hT⟩, rfl⟩ hDA hDB hγδ
  exact ⟨α, β, hαβ, by rwa [l2_opNorm_mul_l2_opNorm_inv_of_mem_unitaryGroup hT, one_mul] at hle⟩

/-- Unitary-right-equivalence specialization of the Elsner–Sun bound (spectral-variation form). -/
theorem pencilSpectralVariation_le_elsnerSun_of_mem_unitaryGroup {A B S T : Matrix m m ℂ}
    (hreg : IsRegularPencil A B) (hS : IsUnit S) (hT : T ∈ unitaryGroup m ℂ)
    (hDA : (S * A * T).IsDiag) (hDB : (S * B * T).IsDiag) (C D : Matrix m m ℂ) :
    pencilSpectralVariation A B C D ≤ pencilSubspaceDist A B C D :=
  pencilSpectralVariation_le_of_forall (pencilSubspaceDist_nonneg A B C D) fun _ _ hγδ ↦
    exists_chordalDist_le_elsnerSun_of_mem_unitaryGroup hreg hS hT hDA hDB hγδ

end ElsnerSunRegularity

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma minSingularValue_diag_fin_two (a b : ℂ) :
    (diagonal ![a, b]).minSingularValue = min ‖a‖ ‖b‖ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  have hsv : (toEuclideanLin (diagonal ![a, b])).singularValues 1 = min ‖a‖ ‖b‖ := by
    rcases le_total ‖b‖ ‖a‖ with hba | hab
    · have h := Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.refl (Fin 2))
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
      rw [← toEuclideanLin_eq_toLin_orthonormal] at h; simpa [min_eq_right hba] using h
    · have h := Matrix.singularValues_toLin_diagonal e ![a, b] (Equiv.swap 0 1)
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) 1
      rw [← toEuclideanLin_eq_toLin_orthonormal] at h; simpa [min_eq_left hab] using h
  simpa only [minSingularValue_def, Fintype.card_fin] using hsv

private lemma l2_opNorm_diag_fin_two (a b : ℂ) : ‖diagonal ![a, b]‖ = max ‖a‖ ‖b‖ := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
    fin_cases i <;> simp) (max_le ?_ ?_)
  · simpa using norm_le_pi_norm (![a, b]) 0
  · simpa using norm_le_pi_norm (![a, b]) 1

private lemma isRegularPencil_diag_fin_two :
    IsRegularPencil (diagonal ![(1 : ℂ), 0]) (diagonal ![(0 : ℂ), 1]) :=
  isRegularPencil_iff.mpr ⟨-1, 1, by
    rw [show (1 : ℂ) • diagonal ![(1 : ℂ), 0] - (-1 : ℂ) • diagonal ![(0 : ℂ), 1] = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp, det_one]; exact one_ne_zero⟩

private lemma pencilSpectralVariation_equiv {m : Type*} [Fintype m] [DecidableEq m]
    {A B C D S T : Matrix m m ℂ} (hS : IsUnit S) (hT : IsUnit T) :
    pencilSpectralVariation (S * A * T) (S * B * T) (S * C * T) (S * D * T) =
      pencilSpectralVariation A B C D := by
  simp only [pencilSpectralVariation_def, isGenEigenvalue_equiv hS hT]

private lemma spectralVariation_diag_witness_fin_two :
    pencilSpectralVariation (diagonal ![(1 : ℂ), 0]) (diagonal ![(0 : ℂ), 1])
      (diagonal ![(1 : ℂ), 0]) (diagonal ![(1 / 4 : ℂ), 1]) = 1 / Real.sqrt 17 := by
  set A := diagonal ![(1 : ℂ), 0]; set B := diagonal ![(0 : ℂ), 1]
  set C := diagonal ![(1 : ℂ), 0]; set D := diagonal ![(1 / 4 : ℂ), 1]
  have hAB_eig (α β : ℂ) : IsGenEigenvalue A B α β ↔ (α, β) ≠ (0, 0) ∧ (α = 0 ∨ β = 0) := by
    rw [isGenEigenvalue_iff_det_eq_zero, show β • A - α • B = diagonal ![β, -α] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B], det_diagonal, Fin.prod_univ_two]
    simp [mul_eq_zero, or_comm]
  have hCD_eig (γ δ : ℂ) : IsGenEigenvalue C D γ δ ↔
      (γ, δ) ≠ (0, 0) ∧ (δ = γ * (1 / 4 : ℂ) ∨ γ = 0) := by
    rw [isGenEigenvalue_iff_det_eq_zero,
      show δ • C - γ • D = diagonal ![δ - γ * (1 / 4 : ℂ), -γ] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [C, D],
      det_diagonal, Fin.prod_univ_two]; simp [mul_eq_zero, sub_eq_zero]
  have hcd10 : chordalDist ((1 : ℂ), (0 : ℂ)) (4, 1) = 1 / Real.sqrt 17 := by
    rw [chordalDist_def, show Real.sqrt (‖(4 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = Real.sqrt 17 by
      congr 1; norm_num, show ‖(1 : ℂ) * 1 - 4 * 0‖ = 1 by norm_num,
      show Real.sqrt (‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2) = 1 by norm_num, one_mul]
  have hcd01 : chordalDist ((0 : ℂ), (1 : ℂ)) (4, 1) = 4 / Real.sqrt 17 := by
    rw [chordalDist_def, show Real.sqrt (‖(4 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = Real.sqrt 17 by
      congr 1; norm_num, show ‖(0 : ℂ) * 1 - 4 * 1‖ = 4 by norm_num,
      show Real.sqrt (‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) = 1 by norm_num, one_mul]
  refine le_antisymm ?_ ?_
  · refine pencilSpectralVariation_le_of_forall (by positivity) fun γ δ hγδ ↦ ?_
    obtain ⟨hγδ_ne, hδ | hγ0⟩ := (hCD_eig γ δ).mp hγδ
    · refine ⟨1, 0, (hAB_eig 1 0).mpr ⟨by simp, Or.inr rfl⟩, ?_⟩
      have hγ_ne : γ ≠ 0 := fun h0 ↦ hγδ_ne (Prod.ext h0 (by rw [hδ, h0, zero_mul]))
      rw [show (γ, δ) = γ • ((1 : ℂ), (1 / 4 : ℂ)) by ext <;> simp [hδ],
        chordalDist_smul_right hγ_ne, ← chordalDist_smul_right (by norm_num : (4 : ℂ) ≠ 0),
        show (4 : ℂ) • ((1 : ℂ), (1 / 4 : ℂ)) = (4, 1) by ext <;> norm_num, hcd10]
    · refine ⟨0, 1, (hAB_eig 0 1).mpr ⟨by simp, Or.inl rfl⟩, ?_⟩
      rw [show (γ, δ) = δ • ((0 : ℂ), (1 : ℂ)) by ext <;> simp [hγ0],
        chordalDist_smul_right fun h0 ↦ hγδ_ne (Prod.ext hγ0 h0), chordalDist_self]; positivity
  · have hmem : 1 / Real.sqrt 17 ∈ { d : ℝ | ∃ α β : ℂ, IsGenEigenvalue A B α β ∧
        d = chordalDist (α, β) (4, 1) } :=
      ⟨1, 0, (hAB_eig 1 0).mpr ⟨by simp, Or.inr rfl⟩, hcd10.symm⟩
    refine le_trans (le_csInf ⟨1 / Real.sqrt 17, hmem⟩ ?_)
      (sInf_chordalDist_le_pencilSpectralVariation
        ((hCD_eig 4 1).mpr ⟨by simp, Or.inl (by norm_num)⟩))
    rintro _ ⟨α, β, hαβ, rfl⟩
    obtain ⟨hαβ_ne, hα0 | hβ0⟩ := (hAB_eig α β).mp hαβ
    · rw [show (α, β) = β • ((0 : ℂ), (1 : ℂ)) by ext <;> simp [hα0],
        chordalDist_smul_left fun h0 ↦ hαβ_ne (Prod.ext hα0 h0), hcd01]
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    · rw [show (α, β) = α • ((1 : ℂ), (0 : ℂ)) by ext <;> simp [hβ0],
        chordalDist_smul_left fun h0 ↦ hαβ_ne (Prod.ext h0 hβ0), hcd10]

/-- **Concrete strict Stewart–Elsner and Crawford witness on `Fin 2`**. -/
theorem stewartElsner_strict_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
    let E : Matrix (Fin 2) (Fin 2) ℂ := 0
    let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 (1 / 4)
    IsRegularPencil A B ∧ pencilPairNorm A B = Real.sqrt 2 ∧
      pencilCrawfordNumber A B = 1 / Real.sqrt 2 ∧ 0 < pencilCrawfordNumber A B ∧
      pencilCrawfordNumber A B < pencilPairNorm A B ∧ pencilPairNorm E F = 1 / 4 ∧
      pencilSpectralVariation A B (A + E) (B + F) = 1 / Real.sqrt 17 ∧
      0 < pencilSpectralVariation A B (A + E) (B + F) ∧
      pencilSpectralVariation A B (A + E) (B + F) <
        (pencilPairNorm A B / pencilCrawfordNumber A B) *
          (pencilPairNorm E F / pencilPairNorm A B) ^ (1 / (2 : ℝ)) := by
  intro A B E F
  have hpp_AB : pencilPairNorm A B = Real.sqrt 2 := by
    rw [pencilPairNorm_def, show A = diagonal ![(1 : ℂ), 0] from rfl,
      show B = diagonal ![(0 : ℂ), 1] from rfl, l2_opNorm_diag_fin_two, l2_opNorm_diag_fin_two]
    norm_num
  have hnormF : ‖F‖ = 1 / 4 := by
    rw [show F = diagonal ![(1 / 4 : ℂ), 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [F],
      l2_opNorm_diag_fin_two]; norm_num
  have hpp_EF : pencilPairNorm E F = 1 / 4 := by
    rw [pencilPairNorm_def, show E = 0 from rfl, norm_zero, zero_pow two_ne_zero, zero_add,
      hnormF, Real.sqrt_sq (by norm_num)]
  have hγ_eq : pencilCrawfordNumber A B = 1 / Real.sqrt 2 := by
    refine le_antisymm (csSup_le (pencilCrawfordSet_nonempty A B) ?_) ?_
    · rintro _ ⟨α, β, hnorm, rfl⟩
      rw [show β • A - α • B = diagonal ![β, -α] by ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B], minSingularValue_diag_fin_two, norm_neg]
      have hsq : 2 * (min ‖β‖ ‖α‖) ^ 2 ≤ 1 := by
        rw [← hnorm]; rcases le_total ‖β‖ ‖α‖ with h | h
        · rw [min_eq_left h]; linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
        · rw [min_eq_right h]; linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; linarith
    · let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      have hs : ‖s‖ = 1 / Real.sqrt 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hnorm : ‖s‖ ^ 2 + ‖s‖ ^ 2 = 1 := by
        rw [hs, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hmin : (s • A - s • B).minSingularValue = 1 / Real.sqrt 2 := by
        rw [show s • A - s • B = diagonal ![s, -s] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [A, B], minSingularValue_diag_fin_two,
          norm_neg, min_self, hs]
      rw [← hmin]; exact le_csSup (pencilCrawfordSet_bddAbove A B) ⟨s, s, hnorm, rfl⟩
  have hsv_eq : pencilSpectralVariation A B (A + E) (B + F) = 1 / Real.sqrt 17 := by
    rw [show A + E = diagonal ![(1 : ℂ), 0] by simp [A, E], show B + F = diagonal ![(1 / 4 : ℂ), 1]
      by ext i j; fin_cases i <;> fin_cases j <;> simp [B, F]]
    exact spectralVariation_diag_witness_fin_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt_rhs : 1 / Real.sqrt 17 <
      (Real.sqrt 2 / (1 / Real.sqrt 2)) * ((1 / 4) / Real.sqrt 2) ^ (1 / (2 : ℝ)) := by
    rw [show Real.sqrt 2 / (1 / Real.sqrt 2) = 2 by
      rw [div_div_eq_mul_div, div_one, Real.mul_self_sqrt (by norm_num)],
      show ((1 / 4 : ℝ) / Real.sqrt 2) ^ (1 / (2 : ℝ)) = Real.sqrt (1 / (4 * Real.sqrt 2)) by
        rw [← Real.sqrt_eq_rpow, div_div]]
    nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_mul (by norm_num),
      show (2 : ℝ) ^ 2 * (1 / (4 * Real.sqrt 2)) = 1 / Real.sqrt 2 by ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    refine one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hsqrt2_pos)
      (Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) ?_)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨isRegularPencil_diag_fin_two, hpp_AB, hγ_eq,
    by rw [hγ_eq]; exact div_pos one_pos hsqrt2_pos, ?_, hpp_EF, hsv_eq,
    by rw [hsv_eq]; exact div_pos one_pos (Real.sqrt_pos.mpr (by norm_num)),
    by rwa [hsv_eq, hpp_AB, hγ_eq, hpp_EF]⟩
  rw [hγ_eq, hpp_AB, div_lt_iff₀ hsqrt2_pos, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- **Concrete unitary Elsner–Sun equality witness on `Fin 2`**. -/
theorem elsnerSun_unitary_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := A
    let D : Matrix (Fin 2) (Fin 2) ℂ := B + Matrix.single 0 1 (1 / 4)
    let S : Matrix (Fin 2) (Fin 2) ℂ := 1
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    IsRegularPencil A B ∧ T ∈ unitaryGroup (Fin 2) ℂ ∧ T ≠ 1 ∧ ‖T‖ * ‖T⁻¹‖ = 1 ∧
      (S * A * T).IsDiag ∧ (S * B * T).IsDiag ∧
      pencilSpectralVariation A B C D = 1 / Real.sqrt 17 ∧
      pencilSubspaceDist A B C D = 1 / Real.sqrt 17 ∧
      0 < pencilSpectralVariation A B C D ∧
      pencilSpectralVariation A B C D = ‖T‖ * ‖T⁻¹‖ * pencilSubspaceDist A B C D ∧
      pencilSubspaceDist A B C D < 1 := by
  intro A B C D S T
  have hT_mem : T ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_ne : T ≠ 1 := fun h ↦ by simpa [T] using congrFun (congrFun h 0) 1
  have hT_sq : T * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_unit : IsUnit T := ⟨⟨T, T, hT_sq, hT_sq⟩, rfl⟩
  have hSAT : S * A * T = diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, A, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hSBT : S * B * T = diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, B, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hSDT : S * D * T = diagonal ![(1 / 4 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, D, B, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hreg : IsRegularPencil A B := by
    rw [← isRegularPencil_equiv (isUnit_one : IsUnit S) hT_unit, hSAT, hSBT]
    exact isRegularPencil_diag_fin_two
  have hsv_eq : pencilSpectralVariation A B C D = 1 / Real.sqrt 17 := by
    rw [← pencilSpectralVariation_equiv (isUnit_one : IsUnit S) hT_unit,
      show S * C * T = S * A * T from rfl, hSAT, hSBT, hSDT]
    exact spectralVariation_diag_witness_fin_two
  let Z := pencilRowMatrix A B; let W := pencilRowMatrix C D
  have hZZ : Z * Zᴴ = 1 := by
    rw [pencilRowMatrix_mul_conjTranspose]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hWW : W * Wᴴ = diagonal ![(17 / 16 : ℂ), 1] := by
    rw [pencilRowMatrix_mul_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, D, A, B, Matrix.mul_apply]; norm_num
  have hZ_pinv : Z.pinv = Zᴴ := by
    rw [pinv_eq_of_vecMul_injective (vecMul_injective_pencilRowMatrix_of_isRegularPencil hreg),
      hZZ, inv_one, Matrix.mul_one]
  have hW_pinv : W.pinv = Wᴴ * diagonal ![(16 / 17 : ℂ), 1] := by
    have hW_inj : Function.Injective W.vecMul := by
      rw [← isUnit_self_mul_conjTranspose_iff_vecMul_injective, hWW, isUnit_iff_isUnit_det,
        det_diagonal, Fin.prod_univ_two]; simp
    have hWW_inv : (W * Wᴴ)⁻¹ = diagonal ![(16 / 17 : ℂ), 1] := Matrix.inv_eq_right_inv <| by
      rw [hWW, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [pinv_eq_of_vecMul_injective hW_inj, hWW_inv]
  have hPA : pencilRangeProj A B = fromBlocks (Matrix.single 1 1 1) 0 0 (Matrix.single 0 0 1) := by
    rw [pencilRangeProj_def, show pencilRowMatrix A B = Z from rfl, hZ_pinv,
      show Zᴴ = fromRows Aᴴ Bᴴ from conjTranspose_fromCols_eq_fromRows_conjTranspose A B,
      show Z = fromCols A B from rfl, fromRows_mul_fromCols]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hPC : pencilRangeProj C D = fromBlocks (Matrix.single 1 1 (16 / 17))
      (Matrix.single 1 1 (4 / 17)) (Matrix.single 1 1 (4 / 17))
      (Matrix.single 0 0 1 + Matrix.single 1 1 (1 / 17)) := by
    have hWH : Wᴴ = fromRows Cᴴ Dᴴ := conjTranspose_fromCols_eq_fromRows_conjTranspose C D
    rw [pencilRangeProj_def, show pencilRowMatrix C D = W from rfl, hW_pinv, Matrix.mul_assoc, hWH,
      show W = fromCols C D from rfl, Matrix.mul_fromCols, fromRows_mul_fromCols]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [C, D, A, B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := pencilRangeProj A B - pencilRangeProj C D
  have hM_eq : M = fromBlocks (Matrix.single 1 1 (1 / 17)) (Matrix.single 1 1 (-(4 / 17)))
      (Matrix.single 1 1 (-(4 / 17))) (Matrix.single 1 1 (-(1 / 17))) := by
    change pencilRangeProj A B - pencilRangeProj C D = _
    rw [hPA, hPC, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp; norm_num
  have hM_sq : M * M = (1 / 17 : ℂ) • diagonal (Sum.elim ![0, 1] ![0, 1]) := by
    rw [hM_eq, fromBlocks_multiply]
    have hsm (a b : ℂ) : Matrix.single (1 : Fin 2) (1 : Fin 2) a *
        Matrix.single (1 : Fin 2) (1 : Fin 2) b = Matrix.single 1 1 (a * b) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    simp only [hsm]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hM_norm_sq : ‖M‖ ^ 2 = 1 / 17 := by
    have hM_herm : M.IsHermitian :=
      (isHermitian_pencilRangeProj A B).sub (isHermitian_pencilRangeProj C D)
    rw [sq, ← l2_opNorm_conjTranspose_mul_self M, hM_herm.eq, hM_sq, norm_smul, l2_opNorm_diagonal]
    have hdiag1 : ‖Sum.elim (![(0 : ℂ), 1]) (![(0 : ℂ), 1])‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ by
        rcases k with k | k <;> fin_cases k <;> simp)
        (by simpa using norm_le_pi_norm (Sum.elim (![(0 : ℂ), 1]) (![(0 : ℂ), 1])) (Sum.inl 1))
    rw [hdiag1, mul_one, Complex.norm_div, norm_one, Complex.norm_ofNat]
  have hdist_eq : pencilSubspaceDist A B C D = 1 / Real.sqrt 17 :=
    (sq_eq_sq₀ (pencilSubspaceDist_nonneg A B C D) (by positivity)).mp <| by
      change ‖M‖ ^ 2 = (1 / Real.sqrt 17) ^ 2
      rw [hM_norm_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hT_norm : ‖T‖ * ‖T⁻¹‖ = 1 := l2_opNorm_mul_l2_opNorm_inv_of_mem_unitaryGroup hT_mem
  have hlt_one : (1 : ℝ) / Real.sqrt 17 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨hreg, hT_mem, hT_ne, hT_norm, fun i j hij ↦ by rw [hSAT]; exact diagonal_apply_ne _ hij,
    fun i j hij ↦ by rw [hSBT]; exact diagonal_apply_ne _ hij, hsv_eq, hdist_eq,
    by rw [hsv_eq]; positivity, by rw [hsv_eq, hdist_eq, hT_norm, one_mul], by rwa [hdist_eq]⟩

end Witnesses

end Matrix
