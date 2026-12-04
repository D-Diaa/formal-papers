/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.WassersteinDRO.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadratic-Bilinear Forms, Moment Inheritance, and Orthogonal PSD Diagonalizations

Foundational definitions and integrability infrastructure for quadratic-bilinear objectives over
2-Wasserstein ambiguity balls:

1. **General `p`-moment inheritance**:
   `Optimization.hasFiniteMoment_of_mem_wassersteinAmbiguityBall` and
   `Optimization.hasFiniteMoment_of_mem_wassersteinAmbiguityBall_finiteProbMeasure`.
2. **Euclidean matrix operators and `W₂` integrability**: `Optimization.matrixToEuclideanLin`,
   `Optimization.quadBilinForm`, growth bounds, and
   `Optimization.integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall`.
3. **Orthogonal PSD diagonalization**: `Optimization.IsOrthDiagPSD`,
   `Optimization.topDiagEntry`, norm/inner-product preservation under orthogonal coordinate
   changes, and diagonalized evaluation of `Optimization.quadBilinForm`.

## Main declarations

- `Optimization.hasFiniteMoment_of_mem_wassersteinAmbiguityBall`,
  `Optimization.hasFiniteMoment_of_mem_wassersteinAmbiguityBall_finiteProbMeasure`.
- `Optimization.matrixToEuclideanLin`, `Optimization.matrixToEuclideanLin_def`,
  `Optimization.matrixToEuclideanLin_apply`, `Optimization.matrixToEuclideanLin_one`,
  `Optimization.matrixToEuclideanLin_mul`, `Optimization.inner_matrixToEuclideanLin_right`.
- `Optimization.quadBilinForm`, `Optimization.quadBilinForm_def`,
  `Optimization.quadBilinForm_apply`, `Optimization.continuous_quadBilinForm`,
  `Optimization.measurable_quadBilinForm`, `Optimization.norm_quadBilinForm_le`,
  `Optimization.integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall`,
  `Optimization.integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall_finiteProbMeasure`.
- `Optimization.IsOrthDiagPSD`, `Optimization.isOrthDiagPSD_def`,
  `Optimization.isOrthDiagPSD_iff`, `Optimization.IsOrthDiagPSD.mul_transpose_self`,
  `Optimization.IsOrthDiagPSD.inner_orth_eq`, `Optimization.IsOrthDiagPSD.norm_sq_orth_eq`,
  `Optimization.IsOrthDiagPSD.norm_sq_orth_transpose_eq`,
  `Optimization.IsOrthDiagPSD.norm_sq_orth_shift`,
  `Optimization.IsOrthDiagPSD.quadBilinForm_orth_eq`, `Optimization.topDiagEntry`,
  `Optimization.topDiagEntry_def`, `Optimization.topDiagEntry_of_pos`,
  `Optimization.topDiagEntry_zero`, `Optimization.IsOrthDiagPSD.topDiagEntry_nonneg`,
  `Optimization.IsOrthDiagPSD.diag_le_topDiagEntry`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Optimization

/-! ### 1. General `p`-moment inheritance on Wasserstein ambiguity balls -/

section MomentInheritance

/-- Every probability measure in a `p`-Wasserstein ambiguity ball centered at a probability measure
`μ₀` with finite `p`-moment inherits a finite `p`-moment. -/
theorem hasFiniteMoment_of_mem_wassersteinAmbiguityBall {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ]
    {p : ℝ≥0∞} {S : Set Ξ} {μ₀ : Measure Ξ}
    [IsProbabilityMeasure μ₀] (hμ₀ : TauCeti.HasFiniteMoment p μ₀) {ε : ℝ} {Q : Measure Ξ}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S μ₀ ε) :
    TauCeti.HasFiniteMoment p Q := by
  have : IsProbabilityMeasure Q := hQ.1
  refine (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ₀).2 ?_
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hQ.2.2

/-- Specialization of `Optimization.hasFiniteMoment_of_mem_wassersteinAmbiguityBall` to
`finiteProbMeasure ξHat w` (`IsWeightVec w`). -/
theorem hasFiniteMoment_of_mem_wassersteinAmbiguityBall_finiteProbMeasure
    {κ Ξ : Type*} [Fintype κ] [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    [SecondCountableTopology Ξ] [OpensMeasurableSpace Ξ]
    {p : ℝ≥0∞} {S : Set Ξ} {ξHat : κ → Ξ}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ} {Q : Measure Ξ}
    (hQ : Q ∈ ChanceConstrained.wassersteinAmbiguityBall p S (finiteProbMeasure ξHat w) ε) :
    TauCeti.HasFiniteMoment p Q := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  exact hasFiniteMoment_of_mem_wassersteinAmbiguityBall
    (hw.hasFiniteMoment_finiteProbMeasure ξHat p) hQ

end MomentInheritance

/-! ### 2. Euclidean matrix operators, quadratic-bilinear forms, and `W₂` integrability -/

section QuadBilinForm

/-- Continuous linear map on `EuclideanSpace ℝ` wrapping Mathlib's `Matrix.toEuclideanLin`. -/
@[expose] def matrixToEuclideanLin {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  let _ := Classical.decEq κ
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Definitional unfolding of `Optimization.matrixToEuclideanLin`. -/
theorem matrixToEuclideanLin_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matrixToEuclideanLin M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl

/-- Pointwise evaluation of `Optimization.matrixToEuclideanLin`. -/
@[simp, grind =]
theorem matrixToEuclideanLin_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    matrixToEuclideanLin M x = WithLp.toLp 2 (M *ᵥ WithLp.ofLp x) := rfl

/-- Identity matrix acts as the identity on `EuclideanSpace ℝ ι`. -/
theorem matrixToEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : matrixToEuclideanLin (1 : Matrix ι ι ℝ) x = x := by ext i; simp

/-- Composition of `Optimization.matrixToEuclideanLin` matches matrix multiplication. -/
theorem matrixToEuclideanLin_mul {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) :
    matrixToEuclideanLin (A * B) x = matrixToEuclideanLin A (matrixToEuclideanLin B x) := by
  ext i; simp [Matrix.mulVec_mulVec]

/-- Transpose adjointness of `Optimization.matrixToEuclideanLin` with respect to `inner ℝ`. -/
theorem inner_matrixToEuclideanLin_right {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    inner ℝ x (matrixToEuclideanLin M y) = inner ℝ (matrixToEuclideanLin Mᵀ x) y := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matrixToEuclideanLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic-bilinear objective `ξ ↦ ⟪ξ, Q ξ⟫ + ⟪b, ξ⟫` on `EuclideanSpace ℝ ι`. -/
@[expose] def quadBilinForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ ξ (matrixToEuclideanLin Q ξ) + inner ℝ b ξ

/-- Definitional unfolding of `Optimization.quadBilinForm`. -/
theorem quadBilinForm_def {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ : EuclideanSpace ℝ ι) :
    quadBilinForm Q b ξ = inner ℝ ξ (matrixToEuclideanLin Q ξ) + inner ℝ b ξ := rfl

/-- Pointwise evaluation of `Optimization.quadBilinForm`. -/
@[simp, grind =]
theorem quadBilinForm_apply {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ : EuclideanSpace ℝ ι) :
    quadBilinForm Q b ξ = inner ℝ ξ (matrixToEuclideanLin Q ξ) + inner ℝ b ξ := rfl

/-- Continuity of `Optimization.quadBilinForm Q b`. -/
@[continuity, fun_prop]
theorem continuous_quadBilinForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) : Continuous (quadBilinForm Q b) := by
  change Continuous fun ξ ↦ inner ℝ ξ (matrixToEuclideanLin Q ξ) + inner ℝ b ξ
  fun_prop

/-- Borel measurability of `Optimization.quadBilinForm Q b`. -/
@[fun_prop]
theorem measurable_quadBilinForm {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι) : Measurable (quadBilinForm Q b) :=
  (continuous_quadBilinForm Q b).measurable

/-- Global quadratic growth bound
`‖quadBilinForm Q b ξ‖ ≤ ‖b‖ + (‖matrixToEuclideanLin Q‖ + ‖b‖) * ‖ξ‖ ^ 2`. -/
theorem norm_quadBilinForm_le {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (b ξ : EuclideanSpace ℝ ι) :
    ‖quadBilinForm Q b ξ‖ ≤ ‖b‖ + (‖matrixToEuclideanLin Q‖ + ‖b‖) * ‖ξ‖ ^ 2 := by
  have h1 : ‖inner ℝ ξ (matrixToEuclideanLin Q ξ)‖ ≤ ‖matrixToEuclideanLin Q‖ * ‖ξ‖ ^ 2 :=
    calc ‖inner ℝ ξ (matrixToEuclideanLin Q ξ)‖
        ≤ ‖ξ‖ * ‖matrixToEuclideanLin Q ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖matrixToEuclideanLin Q‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ((matrixToEuclideanLin Q).le_opNorm ξ) (norm_nonneg _)
      _ = ‖matrixToEuclideanLin Q‖ * ‖ξ‖ ^ 2 := by ring
  have h2 : ‖inner ℝ b ξ‖ ≤ ‖b‖ * (1 + ‖ξ‖ ^ 2) :=
    (norm_inner_le_norm b ξ).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖ξ‖ - 1)]) (norm_nonneg b))
  rw [quadBilinForm_apply]
  exact (norm_add_le (inner ℝ ξ (matrixToEuclideanLin Q ξ)) (inner ℝ b ξ)).trans (by linarith)

/-- Every probability measure in a 2-Wasserstein ambiguity ball centered at a probability measure
with finite second moment integrates `Optimization.quadBilinForm Q b`. -/
theorem integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι) {S : Set (EuclideanSpace ℝ ι)}
    {μ₀ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ₀]
    (hμ₀ : TauCeti.HasFiniteMoment 2 μ₀) {ε : ℝ}
    {Qmeas : Measure (EuclideanSpace ℝ ι)}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S μ₀ ε) :
    Integrable (quadBilinForm Q b) Qmeas := by
  have : IsProbabilityMeasure Qmeas := hQ.1
  refine ((integrable_const ‖b‖).add
    (((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1
      (hasFiniteMoment_of_mem_wassersteinAmbiguityBall hμ₀ hQ).memLp_id).const_mul
      (‖matrixToEuclideanLin Q‖ + ‖b‖))).mono'
    (continuous_quadBilinForm Q b).aestronglyMeasurable
    (ae_of_all Qmeas fun ξ ↦ norm_quadBilinForm_le Q b ξ)

/-- Specialization of `Optimization.integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall` to
`finiteProbMeasure ξHat w` (`IsWeightVec w`). -/
theorem integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall_finiteProbMeasure
    {κ ι : Type*} [Fintype κ] [Fintype ι] (Q : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    {S : Set (EuclideanSpace ℝ ι)} {ξHat : κ → EuclideanSpace ℝ ι}
    {w : κ → ℝ} (hw : IsWeightVec w) {ε : ℝ}
    {Qmeas : Measure (EuclideanSpace ℝ ι)}
    (hQ : Qmeas ∈ ChanceConstrained.wassersteinAmbiguityBall 2 S (finiteProbMeasure ξHat w) ε) :
    Integrable (quadBilinForm Q b) Qmeas := by
  have : IsProbabilityMeasure (finiteProbMeasure ξHat w) :=
    isProbabilityMeasure_finiteProbMeasure ξHat hw
  exact integrable_quadBilinForm_of_mem_wassersteinAmbiguityBall Q b
    (hw.hasFiniteMoment_finiteProbMeasure ξHat 2) hQ

end QuadBilinForm

/-! ### 3. Orthogonal PSD diagonalization and eigenvalue bounds -/

section OrthDiagPSD

/-- Orthogonal PSD diagonalization `Q = Lᵀ * D * L` with `Lᵀ * L = 1`, diagonal `D`,
`0 ≤ D r r`, and decreasing diagonal order `Antitone (fun r ↦ D r r)`. -/
@[expose] def IsOrthDiagPSD {m : ℕ} (Q L D : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  Lᵀ * L = 1 ∧ Matrix.IsDiag D ∧ (∀ r, 0 ≤ D r r) ∧ Antitone (fun r ↦ D r r) ∧ Q = Lᵀ * D * L

/-- Definitional unfolding of `Optimization.IsOrthDiagPSD`. -/
theorem isOrthDiagPSD_def {m : ℕ} (Q L D : Matrix (Fin m) (Fin m) ℝ) :
    IsOrthDiagPSD Q L D = (Lᵀ * L = 1 ∧ Matrix.IsDiag D ∧ (∀ r, 0 ≤ D r r) ∧
      Antitone (fun r ↦ D r r) ∧ Q = Lᵀ * D * L) := rfl

/-- Characterization of `Optimization.IsOrthDiagPSD`. -/
theorem isOrthDiagPSD_iff {m : ℕ} (Q L D : Matrix (Fin m) (Fin m) ℝ) :
    IsOrthDiagPSD Q L D ↔ Lᵀ * L = 1 ∧ Matrix.IsDiag D ∧ (∀ r, 0 ≤ D r r) ∧
      Antitone (fun r ↦ D r r) ∧ Q = Lᵀ * D * L := Iff.rfl

/-- Right-orthogonality `L * Lᵀ = 1` deduced from `Lᵀ * L = 1` on square matrices. -/
theorem IsOrthDiagPSD.mul_transpose_self {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) : L * Lᵀ = 1 := by
  let _ := Matrix.detInvertibleOfLeftInverse L Lᵀ hOrth.1
  have hunit : IsUnit L.det := isUnit_of_invertible L.det
  rw [show Lᵀ = L⁻¹ by
    rw [← Matrix.one_mul L⁻¹, ← hOrth.1, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv L hunit, Matrix.mul_one]]
  exact Matrix.mul_nonsing_inv L hunit

/-- Orthogonality of `L` preserves the Euclidean inner product. -/
theorem IsOrthDiagPSD.inner_orth_eq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (x y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (matrixToEuclideanLin L x) (matrixToEuclideanLin L y) = inner ℝ x y := by
  rw [inner_matrixToEuclideanLin_right, ← matrixToEuclideanLin_mul, hOrth.1,
    matrixToEuclideanLin_one]

/-- Orthogonality of `L` preserves squared Euclidean norms. -/
theorem IsOrthDiagPSD.norm_sq_orth_eq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (x : EuclideanSpace ℝ (Fin m)) :
    ‖matrixToEuclideanLin L x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq] using
    hOrth.inner_orth_eq x x

/-- Orthogonality of `Lᵀ` preserves squared Euclidean norms. -/
theorem IsOrthDiagPSD.norm_sq_orth_transpose_eq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (x : EuclideanSpace ℝ (Fin m)) :
    ‖matrixToEuclideanLin Lᵀ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← hOrth.norm_sq_orth_eq (matrixToEuclideanLin Lᵀ x), ← matrixToEuclideanLin_mul,
    hOrth.mul_transpose_self, matrixToEuclideanLin_one]

/-- Squared Euclidean norm of an orthogonal perturbation `Lᵀ u` around `ξ₀`. -/
theorem IsOrthDiagPSD.norm_sq_orth_shift {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (ξ₀ : EuclideanSpace ℝ (Fin m)) (u : Fin m → ℝ) :
    ‖(ξ₀ + matrixToEuclideanLin Lᵀ (WithLp.toLp 2 u)) - ξ₀‖ ^ 2 = ∑ r, u r ^ 2 := by
  rw [add_sub_cancel_left, hOrth.norm_sq_orth_transpose_eq, EuclideanSpace.real_norm_sq_eq]

/-- Diagonalized coordinate expansion of `Optimization.quadBilinForm` under
`Optimization.IsOrthDiagPSD Q L D`. -/
theorem IsOrthDiagPSD.quadBilinForm_orth_eq {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (b ξ : EuclideanSpace ℝ (Fin m)) :
    quadBilinForm Q b ξ =
      ∑ r, (D r r * (matrixToEuclideanLin L ξ r) ^ 2 +
        matrixToEuclideanLin L b r * matrixToEuclideanLin L ξ r) := by
  rw [quadBilinForm_apply, hOrth.2.2.2.2, matrixToEuclideanLin_mul, matrixToEuclideanLin_mul,
    inner_matrixToEuclideanLin_right, Matrix.transpose_transpose, ← hOrth.inner_orth_eq b ξ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show (matrixToEuclideanLin D (matrixToEuclideanLin L ξ)) r =
      D r r * matrixToEuclideanLin L ξ r by
    rw [matrixToEuclideanLin_apply, ← Matrix.IsDiag.diagonal_diag hOrth.2.1]
    simp [Matrix.mulVec_diagonal]]
  ring

/-- Top-left diagonal entry `D 0 0` of `D : Matrix (Fin m) (Fin m) ℝ` (`0` when `m = 0`). Under
`Optimization.IsOrthDiagPSD Q L D`, `topDiagEntry D` equals the largest diagonal entry (and hence
largest eigenvalue) of `D` and `Q`. -/
@[expose] def topDiagEntry {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  if h : 0 < m then D ⟨0, h⟩ ⟨0, h⟩ else 0

/-- Definitional unfolding of `Optimization.topDiagEntry`. -/
theorem topDiagEntry_def {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) :
    topDiagEntry D = if h : 0 < m then D ⟨0, h⟩ ⟨0, h⟩ else 0 := rfl

/-- Evaluation of `Optimization.topDiagEntry` when `0 < m`. -/
@[simp, grind =]
theorem topDiagEntry_of_pos {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) :
    topDiagEntry D = D ⟨0, hm⟩ ⟨0, hm⟩ := dite_eq_left hm

/-- Evaluation of `Optimization.topDiagEntry` on `Fin 0`. -/
@[simp, grind =]
theorem topDiagEntry_zero (D : Matrix (Fin 0) (Fin 0) ℝ) :
    topDiagEntry D = 0 := dite_eq_right (lt_irrefl 0)

/-- Under `Optimization.IsOrthDiagPSD Q L D`, `0 ≤ topDiagEntry D`. -/
theorem IsOrthDiagPSD.topDiagEntry_nonneg {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) : 0 ≤ topDiagEntry D := by
  by_cases hm : 0 < m
  · exact (topDiagEntry_of_pos D hm).symm ▸ hOrth.2.2.1 ⟨0, hm⟩
  · simp [topDiagEntry_def, hm]

/-- Under `Optimization.IsOrthDiagPSD Q L D`, `D r r ≤ topDiagEntry D` for every `r`. -/
theorem IsOrthDiagPSD.diag_le_topDiagEntry {m : ℕ} {Q L D : Matrix (Fin m) (Fin m) ℝ}
    (hOrth : IsOrthDiagPSD Q L D) (r : Fin m) : D r r ≤ topDiagEntry D := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ Fin.elim0 (h ▸ r))
  have : NeZero m := ⟨hm.ne'⟩
  exact (topDiagEntry_of_pos D hm).symm ▸ hOrth.2.2.2.1 (Fin.zero_le r)

end OrthDiagPSD

end Optimization
