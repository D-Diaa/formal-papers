module

public import PaperLib.Optimization.Control.RationalTransferMatrix.Eval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Feedback Interconnections and Homotopy Stability Continuation in $\mathcal{RH}_\infty$

Closed-loop internal stability theory and imaginary-axis homotopy continuation for proper
complex Hurwitz-stable real rational transfer matrices (`Matrix.IsRHInfty`, `Matrix.RHInfty`),
building on `PaperLib.Optimization.Control.RationalTransferMatrix.Proper` and
`PaperLib.Optimization.Control.RationalTransferMatrix.Eval`:

1. **Units and matrix inversion in $\mathcal{RH}_\infty^{n \times n}$**:
   Cramer-adjugate and frequency-domain characterizations of matrices `M` in `Matrix.IsRHInfty`
   with `IsUnit M ∧ M⁻¹.IsRHInfty`, together with unit characterizations for the square ring
   `Matrix.RHInfty n n`.
2. **Gang-of-Four negative-feedback interconnection (`Matrix.feedbackInterconnection`)**:
   Closed-loop block transfer matrix on `m ⊕ p` for plant `G : Matrix m p (RatFunc ℝ)` and
   controller `H : Matrix p m (RatFunc ℝ)`, block projection `@[simp]` lemmas, well-posedness
   symmetry (`Matrix.isUnit_one_add_mul_comm_iff`), push-through and Woodbury sensitivity
   identities, two-sided block inverse equations, and internal stability equivalences in terms of
   `(1 + H * G)⁻¹.IsRHInfty`, determinant units in $\mathcal{RH}_\infty$, and nonsingularity of
   `1 + G(s) H(s)` on `{s : ℂ | 0 ≤ s.re}` and at `∞`.
3. **Homotopy stability continuation**:
   Imaginary-axis zero-exclusion continuation via root-locus continuity
   (`Polynomial.continuous_maxRootRe`) and connectedness of `Set.Icc (0 : ℝ) 1`, yielding
   return-difference continuation (`IsRHInfty.homotopy_isUnit_and_inv_isRHInfty_of_imagAxis`),
   affine homotopy continuation from any $\mathcal{RH}_\infty$-invertible baseline
   (`IsRHInfty.affine_homotopy_isUnit_and_inv_isRHInfty_of_imagAxis`), and feedback homotopy
   continuation (`IsRHInfty.homotopy_wellPosed_and_isRHInfty_of_imagAxis` and
   `IsRHInfty.homotopy_det_ne_zero_of_imagAxis`).
4. **Non-vacuity and sharpness witnesses**:
   Coupled `2 × 2` MIMO feedback stability witness in `Matrix.RHInfty (Fin 2) (Fin 2)`, a
   well-posed `1 × 1` boundary instability witness when imaginary-axis nonvanishing fails at a
   single frequency, and an ill-posed `1 × 1` totalized-inverse boundary witness.

## Main declarations

* `Matrix.IsRHInfty.isUnit_and_inv_isRHInfty_iff_det`,
  `Matrix.IsRHInfty.isUnit_and_inv_isRHInfty_iff_eval`, `Matrix.RHInfty.isUnit_iff`,
  `Matrix.RHInfty.isUnit_iff_det`, `Matrix.RHInfty.isUnit_iff_eval`.
* `Matrix.feedbackInterconnection`, `Matrix.feedbackInterconnection_def`,
  `Matrix.isUnit_one_add_mul_comm_iff`, `Matrix.mul_one_add_mul_inv_eq`,
  `Matrix.one_sub_mul_inv_mul_eq_inv`, `Matrix.fromBlocks_mul_feedbackInterconnection`,
  `Matrix.feedbackInterconnection_mul_fromBlocks`, `Matrix.fromBlocks_feedback_inv`.
* `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff_inv`,
  `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff_det`,
  `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff`,
  `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff_eval_real`,
  `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff_of_isUnit`,
  `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_of_det_ne_zero`.
* `Matrix.IsRHInfty.homotopy_isUnit_and_inv_isRHInfty_of_imagAxis`,
  `Matrix.IsRHInfty.affine_homotopy_isUnit_and_inv_isRHInfty_of_imagAxis`,
  `Matrix.IsRHInfty.homotopy_wellPosed_and_isRHInfty_of_imagAxis`,
  `Matrix.IsRHInfty.homotopy_det_ne_zero_of_imagAxis`.
* `Matrix.exists_fin_two_feedbackInterconnection_witness`,
  `Matrix.exists_wellPosed_not_feedbackInterconnection_isRHInfty`,
  `Matrix.exists_feedbackInterconnection_isRHInfty_not_det_ne_zero`.
-/

public section

open Polynomial

namespace Matrix

/-! ### 1. Units and Matrix Inversion in $\mathcal{RH}_\infty^{n \times n}$ -/

section RHInftyUnits

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_one_add_smul_map_ofReal (τ : ℝ) (A : Matrix n n ℝ) :
    (1 + (τ : ℂ) • A.map (algebraMap ℝ ℂ)).det = ((1 + τ • A).det : ℂ) := by
  have hmap : 1 + (τ : ℂ) • A.map (algebraMap ℝ ℂ) =
      (algebraMap ℝ ℂ).mapMatrix (1 + τ • A) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap]; exact ((algebraMap ℝ ℂ).map_det (1 + τ • A)).symm

private theorem det_one_add_map_ofReal (A : Matrix n n ℝ) :
    (1 + A.map (algebraMap ℝ ℂ)).det = ((1 + A).det : ℂ) := by
  simpa using det_one_add_smul_map_ofReal 1 A

/-- Cramer-adjugate characterization of $\mathcal{RH}_\infty$ invertibility: a square matrix
`M` in `Matrix.IsRHInfty` is nonsingular with `M⁻¹.IsRHInfty` if and only if its determinant
admits a multiplicative inverse in `RatFunc.IsProperRHInfty`. -/
theorem IsRHInfty.isUnit_and_inv_isRHInfty_iff_det {M : Matrix n n (RatFunc ℝ)}
    (hM : M.IsRHInfty) :
    (IsUnit M ∧ M⁻¹.IsRHInfty) ↔
      ∃ s : RatFunc ℝ, s.IsProperRHInfty ∧ M.det * s = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hunit, hMinv⟩
    have hmul : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
    refine ⟨M⁻¹.det, hMinv.det, ?_⟩
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  · rintro ⟨s, hs, hMs⟩
    have hd0 : M.det ≠ 0 := left_ne_zero_of_mul_eq_one hMs
    have hsinv : M.det⁻¹ = s := inv_eq_of_mul_eq_one_right hMs
    have hdinv : M.det⁻¹.IsProperRHInfty := hsinv ▸ hs
    have hMinv_eq : M⁻¹ = M.det⁻¹ • M.adjugate := Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hd0, one_smul])
    refine ⟨(Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hd0), ?_⟩
    rw [hMinv_eq]
    exact (isRHInfty_iff _).mpr fun i j ↦ hdinv.mul (hM.adjugate.apply i j)

/-- Frequency-domain characterization of $\mathcal{RH}_\infty$ matrix invertibility: a square
matrix `M` in `Matrix.IsRHInfty` satisfies `IsUnit M ∧ M⁻¹.IsRHInfty` if and only if `M(s)` is
nonsingular on `{s : ℂ | 0 ≤ s.re}` and `M(∞)` is nonsingular. -/
theorem IsRHInfty.isUnit_and_inv_isRHInfty_iff_eval {M : Matrix n n (RatFunc ℝ)}
    (hM : M.IsRHInfty) :
    (IsUnit M ∧ M⁻¹.IsRHInfty) ↔
      (∀ s : ℂ, 0 ≤ s.re → (M.evalComplex s).det ≠ 0) ∧ M.evalInfty.det ≠ 0 := by
  rw [hM.isUnit_and_inv_isRHInfty_iff_det, hM.det.exists_mul_eq_one_iff_eval,
    IsProperRatFunc.evalInfty_det hM.isProperRatFunc]
  refine and_congr_left' ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [← hM.evalComplex_det hs]
    exact h s hs
  · rw [hM.evalComplex_det hs]
    exact h s hs

/-- Units of the square matrix ring `Matrix.RHInfty n n` are precisely those elements whose
underlying rational matrix is invertible and has inverse in `Matrix.IsRHInfty`. -/
theorem RHInfty.isUnit_iff (A : RHInfty n n) :
    IsUnit A ↔
      IsUnit (A : Matrix n n (RatFunc ℝ)) ∧ (A : Matrix n n (RatFunc ℝ))⁻¹.IsRHInfty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    have hAB : (u.val : Matrix n n (RatFunc ℝ)) * (u.inv : Matrix n n (RatFunc ℝ)) = 1 :=
      congrArg Subtype.val u.val_inv
    have hBA : (u.inv : Matrix n n (RatFunc ℝ)) * (u.val : Matrix n n (RatFunc ℝ)) = 1 :=
      congrArg Subtype.val u.inv_val
    exact ⟨⟨⟨u.val, u.inv, hAB, hBA⟩, rfl⟩, (Matrix.inv_eq_right_inv hAB) ▸ u.inv.isRHInfty⟩
  · rintro ⟨hunit, hinv⟩
    have hdet : IsUnit (A : Matrix n n (RatFunc ℝ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    let B : RHInfty n n := ⟨(A : Matrix n n (RatFunc ℝ))⁻¹, hinv⟩
    exact ⟨⟨A, B, RHInfty.ext (Matrix.mul_nonsing_inv _ hdet),
      RHInfty.ext (Matrix.nonsing_inv_mul _ hdet)⟩, rfl⟩

/-- Determinant characterization of units in `Matrix.RHInfty n n`. -/
theorem RHInfty.isUnit_iff_det (A : RHInfty n n) :
    IsUnit A ↔
      ∃ s : RatFunc ℝ, s.IsProperRHInfty ∧ (A : Matrix n n (RatFunc ℝ)).det * s = 1 :=
  (RHInfty.isUnit_iff A).trans A.isRHInfty.isUnit_and_inv_isRHInfty_iff_det

/-- Frequency-domain characterization of units in `Matrix.RHInfty n n`. -/
theorem RHInfty.isUnit_iff_eval (A : RHInfty n n) :
    IsUnit A ↔
      (∀ s : ℂ, 0 ≤ s.re → ((A : Matrix n n (RatFunc ℝ)).evalComplex s).det ≠ 0) ∧
        (A : Matrix n n (RatFunc ℝ)).evalInfty.det ≠ 0 :=
  (RHInfty.isUnit_iff A).trans A.isRHInfty.isUnit_and_inv_isRHInfty_iff_eval

end RHInftyUnits

/-! ### 2. Gang-of-Four Feedback Interconnection and Internal Stability Equivalence -/

section FeedbackInterconnection

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]

/-- The Gang-of-Four negative-feedback closed-loop transfer matrix on `m ⊕ p` for plant
`G : Matrix m p (RatFunc ℝ)` and feedback controller `H : Matrix p m (RatFunc ℝ)`:
`[[I - G (I + H G)⁻¹ H, -G (I + H G)⁻¹], [(I + H G)⁻¹ H, (I + H G)⁻¹]]`. -/
noncomputable def feedbackInterconnection (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) : Matrix (m ⊕ p) (m ⊕ p) (RatFunc ℝ) :=
  Matrix.fromBlocks (1 - G * (1 + H * G)⁻¹ * H) (-G * (1 + H * G)⁻¹)
    ((1 + H * G)⁻¹ * H) (1 + H * G)⁻¹

/-- Definitional unfolding of `Matrix.feedbackInterconnection`. -/
theorem feedbackInterconnection_def (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) :
    G.feedbackInterconnection H =
      Matrix.fromBlocks (1 - G * (1 + H * G)⁻¹ * H) (-G * (1 + H * G)⁻¹)
        ((1 + H * G)⁻¹ * H) (1 + H * G)⁻¹ := by
  unfold feedbackInterconnection; rfl

@[simp, grind =]
theorem feedbackInterconnection_inl_inl (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) (i j : m) :
    G.feedbackInterconnection H (Sum.inl i) (Sum.inl j) =
      ((1 : Matrix m m (RatFunc ℝ)) - G * ((1 : Matrix p p (RatFunc ℝ)) + H * G)⁻¹ * H) i j := by
  rw [feedbackInterconnection_def, Matrix.fromBlocks_apply₁₁]

@[simp, grind =]
theorem feedbackInterconnection_inl_inr (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) (i : m) (j : p) :
    G.feedbackInterconnection H (Sum.inl i) (Sum.inr j) =
      (-G * ((1 : Matrix p p (RatFunc ℝ)) + H * G)⁻¹) i j := by
  rw [feedbackInterconnection_def, Matrix.fromBlocks_apply₁₂]

@[simp, grind =]
theorem feedbackInterconnection_inr_inl (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) (i : p) (j : m) :
    G.feedbackInterconnection H (Sum.inr i) (Sum.inl j) =
      (((1 : Matrix p p (RatFunc ℝ)) + H * G)⁻¹ * H) i j := by
  rw [feedbackInterconnection_def, Matrix.fromBlocks_apply₂₁]

@[simp, grind =]
theorem feedbackInterconnection_inr_inr (G : Matrix m p (RatFunc ℝ))
    (H : Matrix p m (RatFunc ℝ)) (i j : p) :
    G.feedbackInterconnection H (Sum.inr i) (Sum.inr j) =
      ((1 : Matrix p p (RatFunc ℝ)) + H * G)⁻¹ i j := by
  rw [feedbackInterconnection_def, Matrix.fromBlocks_apply₂₂]

/-- Symmetry of feedback well-posedness across input and output return differences over any
commutative ring, via the Weinstein-Aronszajn determinant identity. -/
theorem isUnit_one_add_mul_comm_iff {R : Type*} [CommRing R]
    (A : Matrix m p R) (B : Matrix p m R) :
    IsUnit (1 + A * B) ↔ IsUnit (1 + B * A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm]

/-- Push-through identity `G (I + H G)⁻¹ = (I + G H)⁻¹ G` under feedback well-posedness. -/
theorem mul_one_add_mul_inv_eq {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hwp : IsUnit (1 + H * G)) :
    G * (1 + H * G)⁻¹ = (1 + G * H)⁻¹ * G := by
  have hdetHG : IsUnit (1 + H * G).det := (Matrix.isUnit_iff_isUnit_det _).mp hwp
  have hdetGH : IsUnit (1 + G * H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_one_add_mul_comm_iff H G).mp hwp)
  have hcomm : (1 + G * H) * G = G * (1 + H * G) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  calc G * (1 + H * G)⁻¹
      = ((1 + G * H)⁻¹ * (1 + G * H)) * (G * (1 + H * G)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdetGH, Matrix.one_mul]
    _ = (1 + G * H)⁻¹ * (((1 + G * H) * G) * (1 + H * G)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (1 + G * H)⁻¹ * (G * ((1 + H * G) * (1 + H * G)⁻¹)) := by rw [hcomm, Matrix.mul_assoc]
    _ = (1 + G * H)⁻¹ * G := by rw [Matrix.mul_nonsing_inv _ hdetHG, Matrix.mul_one]

/-- Woodbury output-sensitivity identity `I - G (I + H G)⁻¹ H = (I + G H)⁻¹` under feedback
well-posedness. -/
theorem one_sub_mul_inv_mul_eq_inv {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hwp : IsUnit (1 + H * G)) :
    1 - G * (1 + H * G)⁻¹ * H = (1 + G * H)⁻¹ := by
  have hdetGH : IsUnit (1 + G * H).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_one_add_mul_comm_iff H G).mp hwp)
  calc 1 - G * (1 + H * G)⁻¹ * H
      = (1 + G * H)⁻¹ * (1 + G * H) - (1 + G * H)⁻¹ * (G * H) := by
        rw [mul_one_add_mul_inv_eq hwp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetGH]
    _ = (1 + G * H)⁻¹ * ((1 + G * H) - G * H) := (Matrix.mul_sub _ _ _).symm
    _ = (1 + G * H)⁻¹ := by rw [add_sub_cancel_right, Matrix.mul_one]

/-- Left inverse identity for the Gang-of-Four feedback interconnection under well-posedness. -/
theorem fromBlocks_mul_feedbackInterconnection {G : Matrix m p (RatFunc ℝ)}
    {H : Matrix p m (RatFunc ℝ)} (hwp : IsUnit (1 + H * G)) :
    Matrix.fromBlocks 1 G (-H) 1 * G.feedbackInterconnection H = 1 := by
  set W : Matrix p p (RatFunc ℝ) := (1 + H * G)⁻¹
  have hmul : (1 + H * G) * W = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hwp)
  have hHGW : (H * G) * W = 1 - W := by
    calc (H * G) * W = ((1 + H * G) - 1) * W := by rw [add_sub_cancel_left]
      _ = (1 + H * G) * W - 1 * W := Matrix.sub_mul _ _ _
      _ = 1 - W := by rw [hmul, Matrix.one_mul]
  rw [feedbackInterconnection_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp [Matrix.mul_assoc]
  · simp
  · rw [Matrix.one_mul]
    calc (-H) * (1 - G * W * H) + W * H
        = -H + ((H * G) * W) * H + W * H := by
          simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = -H + (1 - W) * H + W * H := by rw [hHGW]
      _ = 0 := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
  · rw [Matrix.one_mul]
    calc (-H) * (-G * W) + W = (H * G) * W + W := by simp [Matrix.mul_assoc]
      _ = (1 - W) + W := by rw [hHGW]
      _ = 1 := sub_add_cancel 1 W

/-- Right inverse identity for the Gang-of-Four feedback interconnection under well-posedness. -/
theorem feedbackInterconnection_mul_fromBlocks {G : Matrix m p (RatFunc ℝ)}
    {H : Matrix p m (RatFunc ℝ)} (hwp : IsUnit (1 + H * G)) :
    G.feedbackInterconnection H * Matrix.fromBlocks 1 G (-H) 1 = 1 := by
  set W : Matrix p p (RatFunc ℝ) := (1 + H * G)⁻¹
  have hmul : W * (1 + H * G) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hwp)
  have hWHG : W * (H * G) = 1 - W := by
    calc W * (H * G) = W * ((1 + H * G) - 1) := by rw [add_sub_cancel_left]
      _ = W * (1 + H * G) - W * 1 := Matrix.mul_sub _ _ _
      _ = 1 - W := by rw [hmul, Matrix.mul_one]
  rw [feedbackInterconnection_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · simp [Matrix.mul_assoc]
  · rw [Matrix.mul_one]
    calc (1 - G * W * H) * G + (-G * W)
        = G - G * (W * (H * G)) - G * W := by
          simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc]; abel
      _ = G - G * (1 - W) - G * W := by rw [hWHG]
      _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one]; abel
  · simp
  · rw [Matrix.mul_one]
    calc (W * H) * G + W = W * (H * G) + W := by simp [Matrix.mul_assoc]
      _ = (1 - W) + W := by rw [hWHG]
      _ = 1 := sub_add_cancel 1 W

/-- Under well-posedness, the inverse of the open-loop feedback block operator
`Matrix.fromBlocks 1 G (-H) 1` is `G.feedbackInterconnection H`. -/
theorem fromBlocks_feedback_inv {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hwp : IsUnit (1 + H * G)) :
    (Matrix.fromBlocks 1 G (-H) 1)⁻¹ = G.feedbackInterconnection H :=
  Matrix.inv_eq_right_inv (fromBlocks_mul_feedbackInterconnection hwp)

/-- For plant `G` and controller `H` in `Matrix.IsRHInfty`, the Gang-of-Four closed-loop matrix
belongs to `Matrix.IsRHInfty` if and only if the input sensitivity `(1 + H * G)⁻¹` belongs to
`Matrix.IsRHInfty`. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_iff_inv
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (G.feedbackInterconnection H).IsRHInfty ↔ (1 + H * G)⁻¹.IsRHInfty := by
  refine ⟨fun hfb ↦ (isRHInfty_iff _).mpr fun i j ↦ ?_, fun hinv ↦ ?_⟩
  · simpa using hfb.apply (Sum.inr i) (Sum.inr j)
  · rw [feedbackInterconnection_def]
    exact IsRHInfty.fromBlocks (isRHInfty_one.sub ((hG.mul hinv).mul hH))
      (hG.neg.mul hinv) (hinv.mul hH) hinv

/-- Determinant-unit characterization of well-posedness and internal stability for a negative
feedback loop in `Matrix.IsRHInfty`. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_iff_det
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (IsUnit (1 + H * G) ∧ (G.feedbackInterconnection H).IsRHInfty) ↔
      ∃ s : RatFunc ℝ, s.IsProperRHInfty ∧ (1 + H * G).det * s = 1 := by
  rw [hG.feedbackInterconnection_isRHInfty_iff_inv hH]
  exact (isRHInfty_one.add (hH.mul hG)).isUnit_and_inv_isRHInfty_iff_det

/-- **Internal Feedback Stability Equivalence (Real Feedthrough Form)**:
For `G : Matrix m p (RatFunc ℝ)` and `H : Matrix p m (RatFunc ℝ)` in `Matrix.IsRHInfty`, the
negative-feedback interconnection is well-posed and internally stable if and only if
`1 + G(s) H(s)` is nonsingular on `{s : ℂ | 0 ≤ s.re}` and `1 + G(∞) H(∞)` is nonsingular. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_iff_eval_real
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (IsUnit (1 + H * G) ∧ (G.feedbackInterconnection H).IsRHInfty) ↔
      (∀ s : ℂ, 0 ≤ s.re → (1 + G.evalComplex s * H.evalComplex s).det ≠ 0) ∧
        (1 + G.evalInfty * H.evalInfty).det ≠ 0 := by
  set M' : Matrix m m (RatFunc ℝ) := 1 + G * H
  have hM' : M'.IsRHInfty := isRHInfty_one.add (hG.mul hH)
  rw [hG.feedbackInterconnection_isRHInfty_iff_det hH, Matrix.det_one_add_mul_comm H G,
    hM'.det.exists_mul_eq_one_iff_eval, IsProperRatFunc.evalInfty_det hM'.isProperRatFunc,
    IsProperRatFunc.evalInfty_add isRHInfty_one.isProperRatFunc
      (hG.isProperRatFunc.mul hH.isProperRatFunc),
    evalInfty_one, IsProperRatFunc.evalInfty_mul hG.isProperRatFunc hH.isProperRatFunc]
  refine and_congr_left' (forall_congr' fun s ↦ imp_congr_right fun hs ↦ ?_)
  rw [hM'.evalComplex_det hs, isRHInfty_one.evalComplex_add (hG.mul hH) hs, evalComplex_one,
    hG.evalComplex_mul hH hs]

/-- **Internal Feedback Stability Equivalence (Complexified Feedthrough Form)**:
For `G : Matrix m p (RatFunc ℝ)` and `H : Matrix p m (RatFunc ℝ)` in `Matrix.IsRHInfty`, the
negative-feedback interconnection is well-posed (`IsUnit (1 + H * G)`) and internally stable
(`(G.feedbackInterconnection H).IsRHInfty`) if and only if `1 + G(s) H(s)` is nonsingular on
the closed right half-plane `{s : ℂ | 0 ≤ s.re}` and `1 + G(∞) H(∞)` is nonsingular over `ℂ`. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_iff
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) :
    (IsUnit (1 + H * G) ∧ (G.feedbackInterconnection H).IsRHInfty) ↔
      (∀ s : ℂ, 0 ≤ s.re → (1 + G.evalComplex s * H.evalComplex s).det ≠ 0) ∧
        (1 + (G.evalInfty * H.evalInfty).map (algebraMap ℝ ℂ)).det ≠ 0 := by
  rw [hG.feedbackInterconnection_isRHInfty_iff_eval_real hH, det_one_add_map_ofReal,
    Complex.ofReal_ne_zero]

/-- Well-posed specialization of `Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff`. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_iff_of_isUnit
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty) (hwp : IsUnit (1 + H * G)) :
    (G.feedbackInterconnection H).IsRHInfty ↔
      (∀ s : ℂ, 0 ≤ s.re → (1 + G.evalComplex s * H.evalComplex s).det ≠ 0) ∧
        (1 + (G.evalInfty * H.evalInfty).map (algebraMap ℝ ℂ)).det ≠ 0 := by
  simpa [hwp] using hG.feedbackInterconnection_isRHInfty_iff hH

/-- Sufficiency direction of internal feedback stability: well-posedness and closed-loop
$\mathcal{RH}_\infty$ stability follow from nonsingularity on `{s : ℂ | 0 ≤ s.re}` and at `∞`. -/
theorem IsRHInfty.feedbackInterconnection_isRHInfty_of_det_ne_zero
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty)
    (hC : ∀ s : ℂ, 0 ≤ s.re → (1 + G.evalComplex s * H.evalComplex s).det ≠ 0)
    (hInf : (1 + (G.evalInfty * H.evalInfty).map (algebraMap ℝ ℂ)).det ≠ 0) :
    (G.feedbackInterconnection H).IsRHInfty :=
  ((hG.feedbackInterconnection_isRHInfty_iff hH).mpr ⟨hC, hInf⟩).2

end FeedbackInterconnection

/-! ### 3. Homotopy Stability Continuation -/

section HomotopyContinuation

private theorem natDegree_prod_le {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∏ i ∈ s, f i).natDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem coeff_prod_eq_of_natDegree_le {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R[X]) (d : ℕ) (hf : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∏ i ∈ s, f i).coeff (s.card * d) = ∏ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.succ_mul, add_comm,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hf a (Finset.mem_insert_self a t))
        (natDegree_prod_le t f d fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem continuous_coeff_prod {ι : Type*} (s : Finset ι) (F : ℝ → ι → ℝ[X])
    (hF : ∀ i ∈ s, ∀ k : ℕ, Continuous fun τ : ℝ ↦ (F τ i).coeff k) (k : ℕ) :
    Continuous fun τ : ℝ ↦ (∏ i ∈ s, F τ i).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    have hmul : (fun τ : ℝ ↦ (∏ i ∈ insert a t, F τ i).coeff k) =
        fun τ : ℝ ↦ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          (F τ a).coeff p.1 * (∏ i ∈ t, F τ i).coeff p.2 := by
      ext τ
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hmul]
    exact continuous_finsetSum _ fun p _ ↦
      (hF a (Finset.mem_insert_self a t) p.1).mul
        (ih (fun i hi m ↦ hF i (Finset.mem_insert_of_mem hi) m) p.2)

private theorem eq_C_mul_monicCoeffPoly_of_natDegree_le {P : ℂ[X]} {n : ℕ}
    (hdeg : P.natDegree ≤ n) (hcn : P.coeff n ≠ 0) :
    P = Polynomial.C (P.coeff n) *
      Polynomial.monicCoeffPoly (fun i : Fin n ↦ P.coeff i.1 / P.coeff n) := by
  ext k
  rw [Polynomial.coeff_C_mul]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [Polynomial.coeff_monicCoeffPoly_of_lt _ hk, mul_div_cancel₀ _ hcn]
  · rw [Polynomial.coeff_monicCoeffPoly_self, mul_one]
  · have h1 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)
    have h2 : (Polynomial.monicCoeffPoly (fun i : Fin n ↦ P.coeff i.1 / P.coeff n)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_monicCoeffPoly _).le.trans_lt hk)
    rw [h1, h2, mul_zero]

private theorem hurwitzStable_at_one_of_Icc_homotopy (D : ℝ → ℝ[X]) (M : ℕ)
    (hdeg : ∀ τ : ℝ, (D τ).natDegree ≤ M)
    (hcont : ∀ k : ℕ, Continuous fun τ : ℝ ↦ (D τ).coeff k)
    (h0 : ((D 0).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable)
    (hM_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (D τ).coeff M ≠ 0)
    (himag : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ,
      ((D τ).map (algebraMap ℝ ℂ)).eval (Complex.I * ω) ≠ 0) :
    ((D 1).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
  cases hM : M with
  | zero =>
    subst hM
    have hdeg0 : ((D 1).map (algebraMap ℝ ℂ)).natDegree = 0 :=
      Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans (hdeg 1))
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.isComplexHurwitzStable_C_iff]
    simpa using Complex.ofReal_ne_zero.mpr (hM_ne 1 (Set.right_mem_Icc.mpr zero_le_one))
  | succ m =>
    let I := Set.Icc (0 : ℝ) 1
    let _ : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
    let aI : I → Fin (m + 1) → ℂ := fun τ k ↦
      ((D τ.1).coeff k.1 : ℂ) / ((D τ.1).coeff (m + 1) : ℂ)
    have haI_cont : Continuous aI := continuous_pi fun k ↦
      (Complex.continuous_ofReal.comp ((hcont k.1).comp continuous_subtype_val)).div
        (Complex.continuous_ofReal.comp ((hcont (m + 1)).comp continuous_subtype_val))
        fun τ ↦ Complex.ofReal_ne_zero.mpr (hM ▸ hM_ne τ.1 τ.2)
    have hD_eq : ∀ τ : I, (D τ.1).map (algebraMap ℝ ℂ) =
        Polynomial.C ((D τ.1).coeff (m + 1) : ℂ) * Polynomial.monicCoeffPoly (aI τ) :=
      fun τ ↦ by
        have hcn : ((D τ.1).map (algebraMap ℝ ℂ)).coeff (m + 1) ≠ 0 := by
          rw [Polynomial.coeff_map]; exact Complex.ofReal_ne_zero.mpr (hM ▸ hM_ne τ.1 τ.2)
        simpa [aI, Polynomial.coeff_map] using eq_C_mul_monicCoeffPoly_of_natDegree_le
          (Polynomial.natDegree_map_le.trans (hM ▸ hdeg τ.1)) hcn
    have hstab_iff : ∀ τ : I, (Polynomial.monicCoeffPoly (aI τ)).IsComplexHurwitzStable ↔
        ((D τ.1).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := fun τ ↦ by
      rw [hD_eq τ, Polynomial.isComplexHurwitzStable_C_mul_iff
        (Complex.ofReal_ne_zero.mpr (hM ▸ hM_ne τ.1 τ.2))]
    let U : Set I := {τ : I | (Polynomial.monicCoeffPoly (aI τ)).IsComplexHurwitzStable}
    let V : Set I := {τ : I | 0 < Polynomial.maxRootRe m (aI τ)}
    have hU_open : IsOpen U :=
      (Polynomial.isOpen_setOf_isComplexHurwitzStable_monicCoeffPoly (m + 1)).preimage haI_cont
    have hV_open : IsOpen V :=
      isOpen_Ioi.preimage ((Polynomial.continuous_maxRootRe m).comp haI_cont)
    have hUV_disj : Disjoint U V := Set.disjoint_left.mpr fun τ hτU hτV ↦ not_lt_of_gt hτV
      ((Polynomial.isComplexHurwitzStable_monicCoeffPoly_iff_maxRootRe_neg m (aI τ)).mp hτU)
    have hUV_cover : (Set.univ : Set I) ⊆ U ∪ V := fun τ _ ↦ by
      rcases lt_trichotomy (Polynomial.maxRootRe m (aI τ)) 0 with hlt | heq | hgt
      · exact Or.inl
          ((Polynomial.isComplexHurwitzStable_monicCoeffPoly_iff_maxRootRe_neg m (aI τ)).mpr hlt)
      · exfalso
        obtain ⟨z₀, hz₀_root, hz₀_re⟩ := Polynomial.exists_isRoot_re_eq_maxRootRe m (aI τ)
        have hz₀_eq : z₀ = Complex.I * (z₀.im : ℂ) :=
          Complex.ext (by simp [hz₀_re, heq]) (by simp)
        exact himag τ.1 τ.2 z₀.im (by
          rw [hD_eq τ, Polynomial.eval_mul, ← hz₀_eq, hz₀_root.eq_zero, mul_zero])
      · exact Or.inr hgt
    let τ₀ : I := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    let τ₁ : I := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    exact (hstab_iff τ₁).mp (isPreconnected_univ.subset_left_of_subset_union hU_open hV_open
      hUV_disj hUV_cover ⟨τ₀, Set.mem_univ _, (hstab_iff τ₀).mpr h0⟩ (Set.mem_univ τ₁))

/-- **Return-Difference Homotopy Continuation**:
If `L : Matrix n n (RatFunc ℝ)` lies in `Matrix.IsRHInfty`, and along `τ ∈ (0, 1]` the scaled
return difference `1 + τ L(i ω)` is nonsingular at every imaginary-axis frequency `ω : ℝ` and
`1 + τ L(∞)` is nonsingular at infinity, then `1 + L` is invertible with `(1 + L)⁻¹` in
`Matrix.IsRHInfty`. -/
theorem IsRHInfty.homotopy_isUnit_and_inv_isRHInfty_of_imagAxis {n : Type*} [Fintype n]
    [DecidableEq n] {L : Matrix n n (RatFunc ℝ)} (hL : L.IsRHInfty)
    (hHom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ, (1 + (τ : ℂ) • L.evalComplex (Complex.I * ω)).det ≠ 0) ∧
      (1 + (τ : ℂ) • (L.evalInfty.map (algebraMap ℝ ℂ))).det ≠ 0) :
    IsUnit (1 + L) ∧ (1 + L)⁻¹.IsRHInfty := by
  have hIcc : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∀ ω : ℝ, (1 + (τ : ℂ) • L.evalComplex (Complex.I * ω)).det ≠ 0) ∧
      (1 + (τ : ℂ) • (L.evalInfty.map (algebraMap ℝ ℂ))).det ≠ 0 := by
    intro τ hτ; by_cases h0 : τ = 0
    · subst h0; simp
    · exact hHom τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hτ.2⟩
  set Q : ℝ[X] := ∏ i : n, ∏ j : n, (L i j).denom
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦
    Polynomial.monic_prod_of_monic Finset.univ _ fun j _ ↦ RatFunc.monic_denom (L i j)
  have hQ_ne : Q ≠ 0 := hQ_monic.ne_zero
  have hQ_lead : Q.leadingCoeff = 1 := hQ_monic.leadingCoeff
  have hQ_stab : (Q.map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
    have hmul : ∀ {x y : ℂ[X]}, x.IsComplexHurwitzStable → y.IsComplexHurwitzStable →
        (x * y).IsComplexHurwitzStable := fun h1 h2 ↦
      Polynomial.isComplexHurwitzStable_mul_iff.mpr ⟨h1, h2⟩
    rw [Polynomial.map_prod]
    refine RatFunc.finset_prod_closed Polynomial.isComplexHurwitzStable_one hmul Finset.univ _
      fun i _ ↦ ?_
    rw [Polynomial.map_prod]
    exact RatFunc.finset_prod_closed Polynomial.isComplexHurwitzStable_one hmul Finset.univ _
      fun j _ ↦ (hL.apply i j).isComplexHurwitzStable_denom
  have hQ_dvd : ∀ i j : n, (L i j).denom ∣ Q := fun i j ↦
    dvd_trans (Finset.dvd_prod_of_mem (fun b ↦ (L i b).denom) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun a ↦ ∏ b : n, (L a b).denom) (Finset.mem_univ i))
  let N : n → n → ℝ[X] := fun i j ↦ (L i j).num * (Q / (L i j).denom)
  have hN_mul : ∀ i j : n, (L i j).denom * (Q / (L i j).denom) = Q := fun i j ↦
    EuclideanDomain.mul_div_cancel' (RatFunc.denom_ne_zero (L i j)) (hQ_dvd i j)
  have hN_eq : ∀ i j : n,
      algebraMap ℝ[X] (RatFunc ℝ) (N i j) / algebraMap ℝ[X] (RatFunc ℝ) Q = L i j := fun i j ↦ by
    have hq_ne : Q / (L i j).denom ≠ 0 := right_ne_zero_of_mul ((hN_mul i j).symm ▸ hQ_ne)
    have hQ_eq : algebraMap ℝ[X] (RatFunc ℝ) Q = algebraMap ℝ[X] (RatFunc ℝ) (L i j).denom *
        algebraMap ℝ[X] (RatFunc ℝ) (Q / (L i j).denom) := by rw [← map_mul, hN_mul i j]
    dsimp [N]; rw [hQ_eq, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hq_ne),
      RatFunc.num_div_denom]
  have hN_deg : ∀ i j : n, (N i j).natDegree ≤ Q.natDegree := fun i j ↦ by
    have hq_ne : Q / (L i j).denom ≠ 0 := right_ne_zero_of_mul ((hN_mul i j).symm ▸ hQ_ne)
    have hdeg_add : (L i j).denom.natDegree + (Q / (L i j).denom).natDegree = Q.natDegree := by
      rw [← Polynomial.natDegree_mul (RatFunc.denom_ne_zero (L i j)) hq_ne, hN_mul i j]
    have hprop :=
      (PaperLib.RatFunc.isProper_iff_natDegree_le (L i j)).mp (hL.apply i j).isProper
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hN_coeff : ∀ i j : n, (N i j).coeff Q.natDegree = L.evalInfty i j := fun i j ↦ by
    have hinf := RatFunc.evalInfty_div_of_natDegree_le hQ_ne (hN_deg i j)
    rw [hQ_lead, div_one, hN_eq i j] at hinf; rw [evalInfty_apply, hinf]
  let A : ℝ → Matrix n n ℝ[X] := fun τ ↦
    Matrix.of fun i j ↦ (if i = j then Q else 0) + Polynomial.C τ * N i j
  have hA_apply : ∀ τ i j, A τ i j = (if i = j then Q else 0) + Polynomial.C τ * N i j :=
    fun _ _ _ ↦ rfl
  let D : ℝ → ℝ[X] := fun τ ↦ (A τ).det
  have hD_apply : ∀ τ, D τ = ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ k : n, A τ (σ k) k := fun τ ↦ by
    change (A τ).det = _; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ]
  set d : ℕ := Fintype.card n
  set M : ℕ := d * Q.natDegree
  have hA_deg : ∀ τ i j, (A τ i j).natDegree ≤ Q.natDegree := fun τ i j ↦ by
    rw [hA_apply]; exact (Polynomial.natDegree_add_le _ _).trans (max_le
      (by by_cases h : i = j <;> simp [h])
      ((Polynomial.natDegree_C_mul_le _ _).trans (hN_deg i j)))
  have hD_deg : ∀ τ : ℝ, (D τ).natDegree ≤ M := fun τ ↦ by
    rw [hD_apply]; refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦
      (Polynomial.natDegree_smul_le _ _).trans ?_)
    simpa [d, M] using natDegree_prod_le Finset.univ (fun k : n ↦ A τ (σ k) k) Q.natDegree
      fun k _ ↦ hA_deg τ (σ k) k
  have hD_coeff_M : ∀ τ : ℝ, (D τ).coeff M = (1 + τ • L.evalInfty).det := fun τ ↦ by
    rw [hD_apply, Polynomial.finsetSum_coeff, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul]; congr 1
    have hprod : (∏ k : n, A τ (σ k) k).coeff M =
        ∏ k : n, (A τ (σ k) k).coeff Q.natDegree := by
      simpa [d, M] using coeff_prod_eq_of_natDegree_le Finset.univ (fun k : n ↦ A τ (σ k) k)
        Q.natDegree fun k _ ↦ hA_deg τ (σ k) k
    rw [hprod]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [hA_apply, Polynomial.coeff_add, Polynomial.coeff_C_mul, hN_coeff]
    by_cases hk : σ k = k <;> simp [hk, hQ_lead]
  have hD_coeff_cont : ∀ k : ℕ, Continuous fun τ : ℝ ↦ (D τ).coeff k := fun k ↦ by
    have hrew : (fun τ : ℝ ↦ (D τ).coeff k) = fun τ : ℝ ↦
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ j : n, A τ (σ j) j).coeff k := by
      ext τ; rw [hD_apply, Polynomial.finsetSum_coeff]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [hrew]; refine continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_coeff_prod Finset.univ (fun τ j ↦ A τ (σ j) j) (fun j _ m ↦ ?_) k)
    simp only [A, Matrix.of_apply, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hD_eval : ∀ (τ : ℝ) {s : ℂ}, 0 ≤ s.re →
      ((D τ).map (algebraMap ℝ ℂ)).eval s =
        ((Q.map (algebraMap ℝ ℂ)).eval s) ^ d *
          (1 + (τ : ℂ) • L.evalComplex s).det := fun τ s hs ↦ by
    let evHom : ℝ[X] →+* ℂ :=
      (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))
    set q : ℂ := evHom Q
    have hq_ne : q ≠ 0 := (Polynomial.isComplexHurwitzStable_iff_forall.mp hQ_stab) s hs
    have hev_det : ((D τ).map (algebraMap ℝ ℂ)).eval s = ((A τ).map evHom).det :=
      evHom.map_det (A τ)
    have hmat : (A τ).map evHom = q • (1 + (τ : ℂ) • L.evalComplex s) := by
      ext i j
      have hL_ev : (L i j).evalComplex s = evHom (N i j) / q := by
        rw [← hN_eq i j, RatFunc.evalComplex_div_of_eval_ne_zero (N i j) hq_ne]; rfl
      simp only [Matrix.map_apply, hA_apply, map_add, map_mul, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul, evalComplex_apply, hL_ev,
        (by simp [evHom] : evHom (Polynomial.C τ) = (τ : ℂ))]
      by_cases hij : i = j
      · rw [(by simp [hij, q] : evHom (if i = j then Q else 0) = q)]
        simp [hij, Matrix.one_apply]; field_simp [hq_ne]
      · rw [(by simp [hij] : evHom (if i = j then Q else 0) = 0)]
        simp [hij]; field_simp [hq_ne]
    rw [hev_det, hmat, Matrix.det_smul]; rfl
  have hD0_stab : ((D 0).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable := by
    have hA0 : A 0 = Matrix.diagonal (fun _ : n ↦ Q) := by
      ext i j; rw [hA_apply]; by_cases h : i = j <;> simp [h]
    have hD0 : D 0 = Q ^ d := by
      change (A 0).det = Q ^ d; rw [hA0, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    rw [hD0, Polynomial.map_pow]
    by_cases hd0 : d = 0
    · rw [hd0, pow_zero]; exact Polynomial.isComplexHurwitzStable_one
    · exact (Polynomial.isComplexHurwitzStable_pow_iff hd0).mpr hQ_stab
  have hDM_ne : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (D τ).coeff M ≠ 0 := fun τ hτ h0 ↦
    (hIcc τ hτ).2 (by rw [det_one_add_smul_map_ofReal, ← hD_coeff_M τ, h0]; simp)
  have hD_imag : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ ω : ℝ,
      ((D τ).map (algebraMap ℝ ℂ)).eval (Complex.I * ω) ≠ 0 := fun τ hτ ω ↦ by
    rw [hD_eval τ (by simp : 0 ≤ (Complex.I * (ω : ℂ)).re)]
    exact mul_ne_zero
      (pow_ne_zero _ ((Polynomial.isComplexHurwitzStable_iff_forall.mp hQ_stab) _ (by simp)))
      ((hIcc τ hτ).1 ω)
  have hD1_stab : ((D 1).map (algebraMap ℝ ℂ)).IsComplexHurwitzStable :=
    hurwitzStable_at_one_of_Icc_homotopy D M hD_deg hD_coeff_cont hD0_stab hDM_ne hD_imag
  have hC : ∀ s : ℂ, 0 ≤ s.re → ((1 + L).evalComplex s).det ≠ 0 := fun s hs ↦ by
    have hev_ne : ((D 1).map (algebraMap ℝ ℂ)).eval s ≠ 0 :=
      (Polynomial.isComplexHurwitzStable_iff_forall.mp hD1_stab) s hs
    rw [hD_eval 1 hs] at hev_ne
    rw [isRHInfty_one.evalComplex_add hL hs, evalComplex_one]
    simpa using right_ne_zero_of_mul hev_ne
  have hInf : (1 + L).evalInfty.det ≠ 0 := by
    rw [IsProperRatFunc.evalInfty_add isRHInfty_one.isProperRatFunc hL.isProperRatFunc,
      evalInfty_one]
    have h1 := (hIcc 1 (Set.right_mem_Icc.mpr zero_le_one)).2
    rw [Complex.ofReal_one, one_smul, det_one_add_map_ofReal] at h1
    exact Complex.ofReal_ne_zero.mp h1
  exact (isRHInfty_one.add hL).isUnit_and_inv_isRHInfty_iff_eval.mpr ⟨hC, hInf⟩

/-- **Affine Homotopy Stability Continuation from an $\mathcal{RH}_\infty$-Invertible Baseline**:
If `M₀, M₁ : Matrix n n (RatFunc ℝ)` belong to `Matrix.IsRHInfty`, `M₀` is invertible with
`M₀⁻¹.IsRHInfty`, and the affine path `(1 - τ) M₀ + τ M₁` is nonsingular on the imaginary axis
and at `∞` for all `τ ∈ (0, 1]`, then `M₁` is invertible with `M₁⁻¹.IsRHInfty`. -/
theorem IsRHInfty.affine_homotopy_isUnit_and_inv_isRHInfty_of_imagAxis {n : Type*} [Fintype n]
    [DecidableEq n] {M₀ M₁ : Matrix n n (RatFunc ℝ)} (hM₀ : M₀.IsRHInfty) (hM₁ : M₁.IsRHInfty)
    (h0_unit : IsUnit M₀) (h0_inv : M₀⁻¹.IsRHInfty)
    (hHom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ,
        (((1 - (τ : ℂ)) • M₀.evalComplex (Complex.I * ω) +
          (τ : ℂ) • M₁.evalComplex (Complex.I * ω))).det ≠ 0) ∧
      (((1 - τ) • M₀.evalInfty + τ • M₁.evalInfty)).det ≠ 0) :
    IsUnit M₁ ∧ M₁⁻¹.IsRHInfty := by
  set L : Matrix n n (RatFunc ℝ) := M₀⁻¹ * (M₁ - M₀)
  have hL : L.IsRHInfty := h0_inv.mul (hM₁.sub hM₀)
  have hdet₀ : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp h0_unit
  have hM₀_mul : M₀ * M₀⁻¹ = 1 := Matrix.mul_nonsing_inv M₀ hdet₀
  have hM₀_inv_mul : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ hdet₀
  have hL_hom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ, (1 + (τ : ℂ) • L.evalComplex (Complex.I * ω)).det ≠ 0) ∧
      (1 + (τ : ℂ) • (L.evalInfty.map (algebraMap ℝ ℂ))).det ≠ 0 := by
    intro τ hτ
    refine ⟨fun ω ↦ ?_, ?_⟩
    · set s : ℂ := Complex.I * ω
      have hs : 0 ≤ s.re := by simp [s]
      have hmul_s : M₀.evalComplex s * M₀⁻¹.evalComplex s = 1 := by
        rw [← hM₀.evalComplex_mul h0_inv hs, hM₀_mul, evalComplex_one]
      have hL_s : L.evalComplex s =
          M₀⁻¹.evalComplex s * (M₁.evalComplex s - M₀.evalComplex s) := by
        rw [h0_inv.evalComplex_mul (hM₁.sub hM₀) hs, hM₁.evalComplex_sub hM₀ hs]
      have hfac : M₀.evalComplex s * (1 + (τ : ℂ) • L.evalComplex s) =
          (1 - (τ : ℂ)) • M₀.evalComplex s + (τ : ℂ) • M₁.evalComplex s := by
        rw [hL_s, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hmul_s,
          Matrix.one_mul, smul_sub, sub_smul, one_smul]
        abel
      have hdet_ne := (hHom τ hτ).1 ω
      rw [← hfac, Matrix.det_mul] at hdet_ne
      exact right_ne_zero_of_mul hdet_ne
    · have hmul_inf : M₀.evalInfty * M₀⁻¹.evalInfty = 1 := by
        rw [← IsProperRatFunc.evalInfty_mul hM₀.isProperRatFunc h0_inv.isProperRatFunc,
          hM₀_mul, evalInfty_one]
      have hL_inf : L.evalInfty = M₀⁻¹.evalInfty * (M₁.evalInfty - M₀.evalInfty) := by
        rw [IsProperRatFunc.evalInfty_mul h0_inv.isProperRatFunc (hM₁.sub hM₀).isProperRatFunc,
          IsProperRatFunc.evalInfty_sub hM₁.isProperRatFunc hM₀.isProperRatFunc]
      have hfac : M₀.evalInfty * (1 + τ • L.evalInfty) =
          (1 - τ) • M₀.evalInfty + τ • M₁.evalInfty := by
        rw [hL_inf, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
          hmul_inf, Matrix.one_mul, smul_sub, sub_smul, one_smul]
        abel
      have hdet_ne := (hHom τ hτ).2
      rw [← hfac, Matrix.det_mul] at hdet_ne
      rw [det_one_add_smul_map_ofReal]
      exact Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hdet_ne)
  obtain ⟨h1L_unit, h1L_inv⟩ := hL.homotopy_isUnit_and_inv_isRHInfty_of_imagAxis hL_hom
  have hM₁_eq : M₁ = M₀ * (1 + L) := by
    calc M₁ = M₀ + (M₀ * M₀⁻¹) * (M₁ - M₀) := by rw [hM₀_mul, Matrix.one_mul, add_sub_cancel]
      _ = M₀ * (1 + L) := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have hunit₁ : IsUnit M₁ := hM₁_eq ▸ h0_unit.mul h1L_unit
  have hinv₁_eq : M₁⁻¹ = (1 + L)⁻¹ * M₀⁻¹ := Matrix.inv_eq_left_inv (by
    rw [hM₁_eq, Matrix.mul_assoc, ← Matrix.mul_assoc M₀⁻¹, hM₀_inv_mul, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1L_unit)])
  exact ⟨hunit₁, hinv₁_eq ▸ h1L_inv.mul h0_inv⟩

/-- **Homotopy Stability Continuation Lemma (Well-Posedness + $\mathcal{RH}_\infty$)**:
If `G : Matrix m p (RatFunc ℝ)` and `H : Matrix p m (RatFunc ℝ)` lie in `Matrix.IsRHInfty`, and
along the homotopy `τ ∈ (0, 1]` the loop return difference `1 + τ G(i ω) H(i ω)` is nonsingular
at every imaginary-axis frequency `ω : ℝ` and `1 + τ G(∞) H(∞)` is nonsingular at infinity,
then `1 + H * G` is invertible and `G.feedbackInterconnection H` lies in `Matrix.IsRHInfty`. -/
theorem IsRHInfty.homotopy_wellPosed_and_isRHInfty_of_imagAxis {m p : Type*} [Fintype m]
    [DecidableEq m] [Fintype p] [DecidableEq p]
    {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty)
    (hHom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ,
        (1 + ((τ : ℂ) • (G.evalComplex (Complex.I * ω) *
          H.evalComplex (Complex.I * ω)))).det ≠ 0) ∧
      (1 + ((τ : ℂ) • ((G.evalInfty * H.evalInfty).map (algebraMap ℝ ℂ)))).det ≠ 0) :
    IsUnit (1 + H * G) ∧ (G.feedbackInterconnection H).IsRHInfty := by
  have hGH : (G * H).IsRHInfty := hG.mul hH
  have hGH_hom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ, (1 + (τ : ℂ) • (G * H).evalComplex (Complex.I * ω)).det ≠ 0) ∧
      (1 + (τ : ℂ) • ((G * H).evalInfty.map (algebraMap ℝ ℂ))).det ≠ 0 := by
    intro τ hτ
    refine ⟨fun ω ↦ ?_, ?_⟩
    · rw [hG.evalComplex_mul hH (by simp : 0 ≤ (Complex.I * (ω : ℂ)).re)]
      exact (hHom τ hτ).1 ω
    · rw [IsProperRatFunc.evalInfty_mul hG.isProperRatFunc hH.isProperRatFunc]
      exact (hHom τ hτ).2
  have h1GH := hGH.homotopy_isUnit_and_inv_isRHInfty_of_imagAxis hGH_hom
  obtain ⟨hC_GH, hInf_GH⟩ := (isRHInfty_one.add hGH).isUnit_and_inv_isRHInfty_iff_eval.mp h1GH
  refine (hG.feedbackInterconnection_isRHInfty_iff_eval_real hH).mpr ⟨fun s hs ↦ ?_, ?_⟩
  · have h := hC_GH s hs
    rw [isRHInfty_one.evalComplex_add hGH hs, evalComplex_one,
      hG.evalComplex_mul hH hs] at h
    exact h
  · rw [IsProperRatFunc.evalInfty_add isRHInfty_one.isProperRatFunc hGH.isProperRatFunc,
      evalInfty_one,
      IsProperRatFunc.evalInfty_mul hG.isProperRatFunc hH.isProperRatFunc] at hInf_GH
    exact hInf_GH

/-- **Homotopy Stability Continuation Lemma**:
If `G : Matrix m p (RatFunc ℝ)` and `H : Matrix p m (RatFunc ℝ)` lie in `Matrix.IsRHInfty`, and
along `τ ∈ (0, 1]` the loop return difference `1 + τ G(i ω) H(i ω)` is nonsingular for all
`ω : ℝ` and `1 + τ G(∞) H(∞)` is nonsingular at infinity, then `G.feedbackInterconnection H`
lies in `Matrix.IsRHInfty`. -/
theorem IsRHInfty.homotopy_det_ne_zero_of_imagAxis {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] {G : Matrix m p (RatFunc ℝ)} {H : Matrix p m (RatFunc ℝ)}
    (hG : G.IsRHInfty) (hH : H.IsRHInfty)
    (hHom : ∀ τ ∈ Set.Ioc (0 : ℝ) 1,
      (∀ ω : ℝ,
        (1 + ((τ : ℂ) • (G.evalComplex (Complex.I * ω) *
          H.evalComplex (Complex.I * ω)))).det ≠ 0) ∧
      (1 + ((τ : ℂ) • ((G.evalInfty * H.evalInfty).map (algebraMap ℝ ℂ)))).det ≠ 0) :
    (G.feedbackInterconnection H).IsRHInfty :=
  (hG.homotopy_wellPosed_and_isRHInfty_of_imagAxis hH hHom).2

end HomotopyContinuation

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section BenchmarkWitnesses

private lemma isProperRHInfty_inv_X_add_pos {a : ℝ} (ha : 0 < a) :
    ((RatFunc.X + RatFunc.C a)⁻¹ : RatFunc ℝ).IsProperRHInfty := by
  rw [← one_div, show (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C a) = algebraMap ℝ[X] (RatFunc ℝ) 1 /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C a) from by simp]
  refine RatFunc.isProperRHInfty_div (by simp) ?_
  rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap,
    Polynomial.isComplexHurwitzStable_X_add_C_iff]
  exact ha

private lemma evalInfty_inv_X_add_pos (a : ℝ) :
    ((RatFunc.X + RatFunc.C a)⁻¹ : RatFunc ℝ).evalInfty = 0 := by
  rw [← one_div, show (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C a) = algebraMap ℝ[X] (RatFunc ℝ) 1 /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C a) from by simp,
    RatFunc.evalInfty_div_of_natDegree_le (Polynomial.X_add_C_ne_zero a) (by simp),
    Polynomial.natDegree_X_add_C]
  simp [Polynomial.coeff_one]

private lemma evalComplex_inv_X_add_imag (a : ℝ) (ha : 0 < a) (ω : ℝ) :
    ((RatFunc.X + RatFunc.C a)⁻¹ : RatFunc ℝ).evalComplex (Complex.I * ω) =
      (Complex.I * ω + (a : ℂ))⁻¹ := by
  have hq : ((Polynomial.X + Polynomial.C a).map (algebraMap ℝ ℂ)).eval (Complex.I * ω) ≠ 0 :=
    fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith
  rw [← one_div, show (1 : RatFunc ℝ) / (RatFunc.X + RatFunc.C a) = algebraMap ℝ[X] (RatFunc ℝ) 1 /
    algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C a) from by simp,
    RatFunc.evalComplex_div_of_eval_ne_zero 1 hq]
  simp [add_comm]

private lemma one_add_tau_inv_prod_ne_zero (a b τ ω : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) :
    (1 : ℂ) + (τ : ℂ) * ((Complex.I * ω + a)⁻¹ * (Complex.I * ω + b)⁻¹) ≠ 0 := by
  have hza : Complex.I * (ω : ℂ) + a ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hzb : Complex.I * (ω : ℂ) + b ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  intro h
  have hmul : (Complex.I * (ω : ℂ) + a) * (Complex.I * (ω : ℂ) + b) + τ = 0 := by
    calc (Complex.I * (ω : ℂ) + a) * (Complex.I * (ω : ℂ) + b) + τ
        = (Complex.I * (ω : ℂ) + a) * (Complex.I * (ω : ℂ) + b) *
            ((1 : ℂ) + (τ : ℂ) * ((Complex.I * ω + a)⁻¹ * (Complex.I * ω + b)⁻¹)) := by
          field_simp [hza, hzb]
      _ = 0 := by rw [h, mul_zero]
  have hω : ω = 0 := (mul_eq_zero.mp (by
    have him := congrArg Complex.im hmul; simp at him; linarith : (a + b) * ω = 0)).resolve_left
    (by linarith)
  have hre : a * b - ω ^ 2 + τ = 0 := by
    have hre' := congrArg Complex.re hmul; simp at hre'; linarith
  rw [hω] at hre; nlinarith

/-- Positive coupled `2 × 2` MIMO witness in `Matrix.RHInfty (Fin 2) (Fin 2)` whose negative
feedback interconnection is certified well-posed and internally stable via
`Matrix.IsRHInfty.homotopy_wellPosed_and_isRHInfty_of_imagAxis`. -/
theorem exists_fin_two_feedbackInterconnection_witness :
    ∃ G H : RHInfty (Fin 2) (Fin 2),
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)) 0 1 ≠ 0 ∧
      (G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)).evalInfty = 0 ∧
      IsUnit (1 + (H : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)) * G) ∧
      ((G : Matrix (Fin 2) (Fin 2) (RatFunc ℝ)).feedbackInterconnection H).IsRHInfty := by
  let g₁₁ : RatFunc ℝ := (RatFunc.X + RatFunc.C 2)⁻¹
  let g₁₂ : RatFunc ℝ := (RatFunc.X + RatFunc.C 3)⁻¹
  let g₂₂ : RatFunc ℝ := (RatFunc.X + RatFunc.C 4)⁻¹
  let h₁₁ : RatFunc ℝ := (RatFunc.X + RatFunc.C 5)⁻¹
  let h₂₂ : RatFunc ℝ := (RatFunc.X + RatFunc.C 6)⁻¹
  let G₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) := Matrix.of ![![g₁₁, g₁₂], ![0, g₂₂]]
  let H₀ : Matrix (Fin 2) (Fin 2) (RatFunc ℝ) := Matrix.of ![![h₁₁, 0], ![0, h₂₂]]
  have hG₀ : G₀.IsRHInfty := (isRHInfty_iff G₀).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact isProperRHInfty_inv_X_add_pos (by norm_num)
      | exact RatFunc.isProperRHInfty_zero
  have hH₀ : H₀.IsRHInfty := (isRHInfty_iff H₀).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact isProperRHInfty_inv_X_add_pos (by norm_num)
      | exact RatFunc.isProperRHInfty_zero
  have hGinf : G₀.evalInfty = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G₀, g₁₁, g₁₂, g₂₂, evalInfty_inv_X_add_pos]
  have hHinf : H₀.evalInfty = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H₀, h₁₁, h₂₂, evalInfty_inv_X_add_pos]
  have hg₁₂_ne : G₀ 0 1 ≠ 0 := by
    intro h
    have hev := congrArg (fun r : RatFunc ℝ ↦ r.evalComplex 0) h
    change g₁₂.evalComplex 0 = (0 : RatFunc ℝ).evalComplex 0 at hev
    have h0 := evalComplex_inv_X_add_imag 3 (by norm_num) 0
    simp only [Complex.ofReal_zero, mul_zero, zero_add] at h0
    rw [show g₁₂ = (RatFunc.X + RatFunc.C 3)⁻¹ from rfl, h0, RatFunc.evalComplex_zero] at hev
    norm_num at hev
  have hhom := hG₀.homotopy_wellPosed_and_isRHInfty_of_imagAxis hH₀ fun τ hτ ↦
    ⟨fun ω ↦ ?_, by simp [hGinf, hHinf]⟩
  · exact ⟨⟨G₀, hG₀⟩, ⟨H₀, hH₀⟩, hg₁₂_ne, hGinf, hhom.1, hhom.2⟩
  · rw [Matrix.det_fin_two]
    have h10 : (G₀.evalComplex (Complex.I * ω) * H₀.evalComplex (Complex.I * ω)) 1 0 = 0 := by
      simp [G₀, H₀, Matrix.mul_apply]
    have h00 : (G₀.evalComplex (Complex.I * ω) * H₀.evalComplex (Complex.I * ω)) 0 0 =
        (Complex.I * ω + 2)⁻¹ * (Complex.I * ω + 5)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [G₀, H₀, g₁₁, h₁₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        evalComplex_apply, RatFunc.evalComplex_zero, mul_zero, add_zero]
      rw [evalComplex_inv_X_add_imag 2 (by norm_num), evalComplex_inv_X_add_imag 5 (by norm_num)]
      norm_num
    have h11 : (G₀.evalComplex (Complex.I * ω) * H₀.evalComplex (Complex.I * ω)) 1 1 =
        (Complex.I * ω + 4)⁻¹ * (Complex.I * ω + 6)⁻¹ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [G₀, H₀, g₂₂, h₂₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        evalComplex_apply, RatFunc.evalComplex_zero, zero_mul, zero_add]
      rw [evalComplex_inv_X_add_imag 4 (by norm_num), evalComplex_inv_X_add_imag 6 (by norm_num)]
      norm_num
    have h01_ne : ((0 : Fin 2) = 1) = False := by decide
    have h10_ne : ((1 : Fin 2) = 0) = False := by decide
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, h01_ne, h10_ne,
      Matrix.smul_apply, smul_eq_mul, h10, mul_zero, add_zero, sub_zero, h00, h11]
    exact mul_ne_zero
      (one_add_tau_inv_prod_ne_zero 2 5 τ ω (by norm_num) (by norm_num) hτ.1)
      (one_add_tau_inv_prod_ne_zero 4 6 τ ω (by norm_num) (by norm_num) hτ.1)

/-- Well-posed boundary instability witness on `Fin 1`: for `G = [[-(X + 1)⁻¹]]` and `H = 1`,
both `G` and `H` lie in `Matrix.IsRHInfty`, the loop is well-posed (`IsUnit (1 + H * G)`), and
`1 + G(∞) H(∞) = 1` is nonsingular, yet `1 + G(0) H(0) = 0` vanishes at `ω = 0` and the closed
loop fails to lie in `Matrix.IsRHInfty`. -/
theorem exists_wellPosed_not_feedbackInterconnection_isRHInfty :
    ∃ G H : Matrix (Fin 1) (Fin 1) (RatFunc ℝ),
      G.IsRHInfty ∧ H.IsRHInfty ∧ IsUnit (1 + H * G) ∧
      (1 + G.evalInfty * H.evalInfty).det ≠ 0 ∧
      (1 + G.evalComplex 0 * H.evalComplex 0).det = 0 ∧
      ¬ (G.feedbackInterconnection H).IsRHInfty := by
  let g : RatFunc ℝ := -((RatFunc.X + RatFunc.C 1)⁻¹)
  let G : Matrix (Fin 1) (Fin 1) (RatFunc ℝ) := Matrix.of ![![g]]
  let H : Matrix (Fin 1) (Fin 1) (RatFunc ℝ) := 1
  have hg : g.IsProperRHInfty := (isProperRHInfty_inv_X_add_pos (by norm_num)).neg
  have hG : G.IsRHInfty := (isRHInfty_iff G).mpr fun i j ↦ by
    fin_cases i; fin_cases j; exact hg
  have hH : H.IsRHInfty := isRHInfty_one
  have hXp1_ne : RatFunc.X + RatFunc.C (1 : ℝ) ≠ 0 := by
    rw [show RatFunc.X + RatFunc.C (1 : ℝ) =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X + Polynomial.C 1) from by simp]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero 1)
  have h1g_eq : (1 : RatFunc ℝ) + g = RatFunc.X / (RatFunc.X + RatFunc.C 1) := by
    dsimp [g]; field_simp [hXp1_ne]; simp
  have h1g_ne : (1 : RatFunc ℝ) + g ≠ 0 := by
    rw [h1g_eq]; exact div_ne_zero RatFunc.X_ne_zero hXp1_ne
  have hwp : IsUnit (1 + H * G) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    have h00 : (1 + H * G) 0 0 = 1 + g := by simp [G, H]
    rw [h00]; exact isUnit_iff_ne_zero.mpr h1g_ne
  have hg_inf : g.evalInfty = 0 := by
    rw [show g = -((RatFunc.X + RatFunc.C 1)⁻¹) from rfl, RatFunc.evalInfty_neg,
      evalInfty_inv_X_add_pos, neg_zero]
  have hGinf : G.evalInfty = 0 := by ext i j; fin_cases i; fin_cases j; simp [G, hg_inf]
  have hdet0 : (1 + G.evalComplex 0 * H.evalComplex 0).det = 0 := by
    rw [Matrix.det_fin_one]
    have hg0 : g.evalComplex 0 = -1 := by
      have h := evalComplex_inv_X_add_imag 1 (by norm_num) 0
      simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.ofReal_one, inv_one] at h
      rw [show g = -((RatFunc.X + RatFunc.C 1)⁻¹) from rfl, RatFunc.evalComplex_neg, h]
    simp [G, H, hg0]
  have hnot_fb : ¬ (G.feedbackInterconnection H).IsRHInfty := fun hfb ↦
    ((hG.feedbackInterconnection_isRHInfty_iff_eval_real hH).mp ⟨hwp, hfb⟩).1 0 (by simp) hdet0
  exact ⟨G, H, hG, hH, hwp, by simp [hGinf, H], hdet0, hnot_fb⟩

/-- Totalized matrix-inverse boundary witness on `Fin 1`: for `G = 1` and `H = -1`, both `G` and
`H` belong to `Matrix.IsRHInfty` and `(G.feedbackInterconnection H).IsRHInfty` holds via
Mathlib's totalized `0⁻¹ = 0`, whereas `1 + G(0) H(0) = 0` is singular (showing why
`IsUnit (1 + H * G)` is required in the forward direction of
`Matrix.IsRHInfty.feedbackInterconnection_isRHInfty_iff`). -/
theorem exists_feedbackInterconnection_isRHInfty_not_det_ne_zero :
    ∃ G H : Matrix (Fin 1) (Fin 1) (RatFunc ℝ),
      G.IsRHInfty ∧ H.IsRHInfty ∧ (G.feedbackInterconnection H).IsRHInfty ∧
        (1 + G.evalComplex 0 * H.evalComplex 0).det = 0 := by
  refine ⟨1, -1, isRHInfty_one, isRHInfty_one.neg, ?_, by simp⟩
  have h10 : (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) + (-1) * 1 = 0 := by simp
  rw [feedbackInterconnection_def, h10, Matrix.inv_zero]
  refine IsRHInfty.fromBlocks ?_ ?_ ?_ isRHInfty_zero <;> simp

end BenchmarkWitnesses

end Matrix
