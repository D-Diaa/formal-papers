module

public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Norm

/-!
# Entrywise Residual Scales, Ward Sums, and Derivative Bounds

Under standard Lean axioms, analytic scaffolding for the entrywise `2p`-th moment local semicircle
law:
explicit moment scales and constants (`entryMomScale`, `entryMomWeight`, `entryMomConst`),
elementary rank-2 basis helpers, Ward resolvent sum bounds, the product test functions
`resFactor`/`resPowQ`/`resMulQ`, and their uniform derivative bounds.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexERB (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Scales, Constants, and Elementary Basis / Combinatorial Helpers -/
section EntryMomHelpers

/-- Entrywise moment scale `Ψ_ent` appearing in the `2p`-th moment bound for `entryResidual`. -/
def entryMomScale (N : ℕ) (η M0 I0 Cz : ℝ) : ℝ :=
  (Cz + M0) * M0 ^ 2 * (Real.sqrt (I0 / ((N : ℝ) * η)) + M0 / Real.sqrt N)

theorem entryMomScale_def (N : ℕ) (η M0 I0 Cz : ℝ) :
    entryMomScale N η M0 I0 Cz =
      (Cz + M0) * M0 ^ 2 * (Real.sqrt (I0 / ((N : ℝ) * η)) + M0 / Real.sqrt N) := by rfl

theorem entryMomScale_nonneg (N : ℕ) {η M0 I0 Cz : ℝ} (hM0 : 0 ≤ M0) (hCz : 0 ≤ Cz) :
    0 ≤ entryMomScale N η M0 I0 Cz := by
  rw [entryMomScale_def]
  exact mul_nonneg (mul_nonneg (add_nonneg hCz hM0) (sq_nonneg M0))
    (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hM0 (Real.sqrt_nonneg _)))

/-- Total absorption weight `W_ent(p, c₂, μ)` for the `2p`-th entrywise moment closure. -/
def entryMomWeight (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  1 + 4 * (2 * p : ℝ) + (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) +
    3 * ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ)

theorem entryMomWeight_def (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) :
    entryMomWeight p c₂ μ =
      1 + 4 * (2 * p : ℝ) + (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) +
        3 * ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
          momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ) := by rfl

theorem one_le_entryMomWeight (p : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    1 ≤ entryMomWeight p c₂ μ := by
  rw [entryMomWeight_def]
  have hsum : 0 ≤ ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
      (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl) (by positivity)
  have h1 : (0 : ℝ) ≤ (c₂ + 1) * (1 + 4 * (2 * p : ℝ)) := by positivity
  linarith [show (0 : ℝ) ≤ 4 * (2 * p : ℝ) by positivity]

/-- Explicit dimension-free constant in the `2p`-th entrywise residual moment bound. -/
def entryMomConst (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) : ℝ :=
  let L := 4 * p + 4
  let W := entryMomWeight p c₂ μ
  2 * (W * (2 * W) ^ (2 * p) +
    3 * (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) * 8 ^ (2 * p) *
      4 ^ (6 * p + 4) * cumulantRemConst L μ +
    2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) +
    3 * 2 ^ (4 * p) * ∑ ℓ ∈ Finset.Ico 2 L,
      momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ))

theorem entryMomConst_def (p : ℕ) (c₂ : ℝ) (μ : ℕ → ℝ) :
    entryMomConst p c₂ μ =
      let L := 4 * p + 4
      let W := entryMomWeight p c₂ μ
      2 * (W * (2 * W) ^ (2 * p) +
        3 * (2 * p : ℝ) ^ L * (L.factorial : ℝ) * 4 ^ L * 2 ^ (2 * p) * 8 ^ (2 * p) *
          4 ^ (6 * p + 4) * cumulantRemConst L μ +
        2 ^ (4 * p + 2) * (1 + (2 * p : ℝ)) * (1 + c₂) +
        3 * 2 ^ (4 * p) * ∑ ℓ ∈ Finset.Ico 2 L,
          momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ)) := by rfl

theorem entryMomConst_nonneg (p : ℕ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂) {μ : ℕ → ℝ} (hμ : ∀ r, 0 ≤ μ r) :
    0 ≤ entryMomConst p c₂ μ := by
  rw [entryMomConst_def]
  have hW : 0 ≤ entryMomWeight p c₂ μ := (zero_le_one).trans (one_le_entryMomWeight p hc₂ hμ)
  have hrem := cumulantRemConst_nonneg (4 * p + 4) hμ
  have hsum : 0 ≤ ∑ ℓ ∈ Finset.Ico 2 (4 * p + 4),
      momentCumulantBound μ (ℓ + 1) * ((8 * p : ℝ) ^ ℓ) :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
      (momentCumulantBound_nonneg (L := ℓ + 1) (fun r _ ↦ hμ r) le_rfl) (by positivity)
  positivity

theorem elem_isHermitian {N : ℕ} {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k) :
    B.IsHermitian := by
  rcases hB with rfl | rfl
  · exact Matrix.isHermitian_symmElementary a k
  · exact Matrix.isHermitian_skewHermitianElementary a k

theorem elem_supp {N : ℕ} {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {u v : Fin N} (hu : u ≠ a ∨ v ≠ k) (hv : u ≠ k ∨ v ≠ a) : B u v = 0 := by
  have h1 : Matrix.single a k (1 : ℂ) u v = 0 := by rcases hu with h | h <;> simp [h.symm]
  have h2 : Matrix.single k a (1 : ℂ) u v = 0 := by rcases hv with h | h <;> simp [h.symm]
  rcases hB with rfl | rfl
  · by_cases hak : a = k
    · subst hak; rcases hu with h | h <;> simp [Matrix.symmElementary_self, h.symm]
    · rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, h1, h2, add_zero]
  · by_cases hak : a = k
    · subst hak; simp [Matrix.skewHermitianElementary_self]
    · rw [Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_apply, Matrix.sub_apply,
        h1, h2, sub_zero, smul_zero]

theorem elem_norm_apply_le_one {N : ℕ} {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k) (u v : Fin N) :
    ‖B u v‖ ≤ 1 := by
  rcases hB with rfl | rfl
  · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans (Matrix.l2_opNorm_symmElementary_le_one a k)
  · exact (Matrix.norm_apply_le_l2_opNorm _ u v).trans
      (Matrix.l2_opNorm_skewHermitianElementary_le_one a k)

theorem mul_inv_sqrt_pow_eq {N : ℕ} (hN : 1 ≤ N) {m r : ℕ} (hm : m = 2 + r) :
    (N : ℝ) * (Real.sqrt N)⁻¹ ^ m = (Real.sqrt N)⁻¹ ^ r := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have h1 : (N : ℝ) * (Real.sqrt N)⁻¹ ^ (2 + r) =
      (Real.sqrt N * (Real.sqrt N)⁻¹) ^ 2 * (Real.sqrt N)⁻¹ ^ r := by
    rw [pow_add, mul_pow, Real.sq_sqrt hNpos.le]; ring
  rw [hm, h1, mul_inv_cancel₀ hsNpos.ne', one_pow, one_mul]

theorem mul_inv_sqrt_pow_le_one {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (hm : 2 ≤ m) :
    (N : ℝ) * (Real.sqrt N)⁻¹ ^ m ≤ 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [mul_inv_sqrt_pow_eq hN (show m = 2 + (m - 2) by omega)]
  exact pow_le_one₀ (inv_nonneg.mpr hsNpos.le)
    (inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; exact_mod_cast hN))

theorem prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    ∏ i ∈ s, (c i).factorial ≤ (∑ i ∈ s, c i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

theorem sum_norm_resolvent_col_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) (b : Fin N) :
    ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ ≤ (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs : (∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖) ^ 2 ≤
      (N : ℝ) * ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ ^ 2 := by
    simpa [Finset.sum_const] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖(A - z • 1)⁻¹ k b‖)
  rw [sum_norm_sq_resolvent_apply_col_eq hA hz b] at hcs
  have hsq : (∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖) ^ 2 ≤
      ((N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)]
    calc (∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖) ^ 2
        ≤ (N : ℝ) * (((A - z • 1)⁻¹ b b).im / z.im) := hcs
      _ ≤ (N : ℝ) * (I0 / z.im) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hI b) hz.le) hNpos.le
      _ = (N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im)) := by field_simp [hNpos.ne', hz.ne']
  exact le_of_sq_le_sq hsq (mul_nonneg hNpos.le (Real.sqrt_nonneg _))

theorem sum_norm_resolvent_row_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) (a : Fin N) :
    ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ≤ (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcs : (∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖) ^ 2 ≤
      (N : ℝ) * ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ^ 2 := by
    simpa [Finset.sum_const] using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖(A - z • 1)⁻¹ a k‖)
  rw [sum_norm_sq_resolvent_apply_eq hA hz a] at hcs
  have hsq : (∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖) ^ 2 ≤
      ((N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)]
    calc (∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖) ^ 2
        ≤ (N : ℝ) * (((A - z • 1)⁻¹ a a).im / z.im) := hcs
      _ ≤ (N : ℝ) * (I0 / z.im) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hI a) hz.le) hNpos.le
      _ = (N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im)) := by field_simp [hNpos.ne', hz.ne']
  exact le_of_sq_le_sq hsq (mul_nonneg hNpos.le (Real.sqrt_nonneg _))

theorem inv_card_mul_sum_norm_G2_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {I0 : ℝ} (hI0 : 0 ≤ I0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) (a : Fin N) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ≤
        (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) ∧
    (N : ℝ)⁻¹ * ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ≤
        (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1sq : (1 : ℝ) ≤ ((N : ℝ) * z.im) ^ 2 := by nlinarith
  have hbound (f : Fin N → ℝ)
      (hf : ∑ k : Fin N, f k ^ 2 ≤ ((A - z • 1)⁻¹ a a).im / z.im ^ 3) :
      (N : ℝ)⁻¹ * ∑ k : Fin N, f k ≤ (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
    have hcs : (∑ k : Fin N, f k) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, f k ^ 2 := by
      simpa [Finset.sum_const] using Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) f
    have hsq : ((N : ℝ)⁻¹ * ∑ k : Fin N, f k) ^ 2 ≤
        ((N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)]
      have hmid : (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (I0 / z.im ^ 3)) =
          ((N : ℝ) * z.im)⁻¹ ^ 2 * ((N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im))) := by
        field_simp [hNpos.ne', hz.ne']
      calc (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, f k) ^ 2
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ k : Fin N, f k ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (((A - z • 1)⁻¹ a a).im / z.im ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hNpos.le) (sq_nonneg _)
        _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * (I0 / z.im ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hI a) (pow_nonneg hz.le 3)) hNpos.le) (sq_nonneg _)
        _ = ((N : ℝ) * z.im)⁻¹ ^ 2 * ((N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im))) := hmid
        _ ≤ 1 * ((N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [inv_pow]; exact inv_le_one_of_one_le₀ h1sq
        _ = (N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im)) := one_mul _
    exact le_of_sq_le_sq hsq (mul_nonneg hNpos.le (Real.sqrt_nonneg _))
  exact ⟨hbound (fun k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖)
      (sum_norm_sq_resolvent_mul_resolvent_col_le hA hz a),
    hbound (fun k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)
      (sum_norm_sq_resolvent_mul_resolvent_row_le hA hz a)⟩

theorem sum_norm_deriv_entryResidual_ward_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {M0 I0 Cz : ℝ} (hM0 : 0 ≤ M0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hCzt : ‖z + normTrace A z‖ ≤ Cz) (a b : Fin N) (B : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ k, k ≠ a →
      B k = Matrix.symmElementary a k ∨ B k = Matrix.skewHermitianElementary a k) :
    ∑ k ∈ Finset.univ.erase a, ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖ ≤
      4 * (Cz + 1) * M0 * (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  let S_w := (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im))
  have h1 := sum_norm_resolvent_col_le hA hN hz hI0 hI b
  have h2 := sum_norm_resolvent_row_le hA hN hz hI0 hI a
  have ⟨h3, h4⟩ := inv_card_mul_sum_norm_G2_le hA hN hz hNη hI0 hI a
  have hstep : ∑ k ∈ Finset.univ.erase a,
      ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖ ≤
      ∑ k ∈ Finset.univ.erase a, (Cz + 1) * M0 * (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ +
        (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
          ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) :=
    Finset.sum_le_sum fun k hk ↦ norm_deriv_entryResidual_ward_le hA hz.ne'
      (Finset.ne_of_mem_erase hk).symm (hB k (Finset.ne_of_mem_erase hk)) hM0 hCz hG hCzt b
  have hsub : ∑ k ∈ Finset.univ.erase a, (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ +
      (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) ≤
      ∑ k : Fin N, (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ +
        (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
          ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
  rw [← Finset.mul_sum] at hstep
  have hsum_univ : ∑ k : Fin N, (‖(A - z • 1)⁻¹ k b‖ + ‖(A - z • 1)⁻¹ a k‖ +
      (N : ℝ)⁻¹ * (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ +
        ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) ≤ 4 * S_w := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  calc ∑ k ∈ Finset.univ.erase a, ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖
      ≤ (Cz + 1) * M0 * ∑ k ∈ Finset.univ.erase a, _ := hstep
    _ ≤ (Cz + 1) * M0 * (4 * S_w) :=
        mul_le_mul_of_nonneg_left (hsub.trans hsum_univ) (by positivity)
    _ = 4 * (Cz + 1) * M0 * (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
        dsimp only [S_w]; ring

theorem sum_norm_resolvent_mul_deriv_entryResidual_ward_le {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (hNη : 1 ≤ (N : ℝ) * z.im) {M0 I0 Cz : ℝ} (hM0 : 0 ≤ M0) (hI0 : 0 ≤ I0) (hCz : 0 ≤ Cz)
    (hG : ∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ M0) (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0)
    (hCzt : ‖z + normTrace A z‖ ≤ Cz) (a b : Fin N) (B : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hB : ∀ k, k ≠ a →
      B k = Matrix.symmElementary a k ∨ B k = Matrix.skewHermitianElementary a k) :
    ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
        ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖ ≤
      4 * (Cz + 1) * M0 * (N : ℝ) * (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1sq : (1 : ℝ) ≤ ((N : ℝ) * z.im) ^ 2 := by nlinarith
  have hIη : 0 ≤ I0 / z.im := div_nonneg hI0 hz.le
  have hGb : ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ ^ 2 ≤ I0 / z.im := by
    rw [sum_norm_sq_resolvent_apply_col_eq hA hz b]
    exact div_le_div_of_nonneg_right (hI b) hz.le
  have hGa : ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ^ 2 ≤ I0 / z.im := by
    rw [sum_norm_sq_resolvent_apply_eq hA hz a]
    exact div_le_div_of_nonneg_right (hI a) hz.le
  have hcs_Iη (f : Fin N → ℝ) (hf : ∑ k : Fin N, f k ^ 2 ≤ I0 / z.im) :
      ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * f k ≤ I0 / z.im := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun k ↦ ‖(A - z • 1)⁻¹ k b‖) f
    have hsq : (∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * f k) ^ 2 ≤ (I0 / z.im) ^ 2 := by
      rw [sq (I0 / z.im)]
      exact hcs.trans (mul_le_mul hGb hf (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hIη)
    exact le_of_sq_le_sq hsq hIη
  have hcs_G2 (f : Fin N → ℝ) (hf : ∑ k : Fin N, f k ^ 2 ≤ I0 / z.im ^ 3) :
      (N : ℝ)⁻¹ * ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * f k ≤ I0 / z.im := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun k ↦ ‖(A - z • 1)⁻¹ k b‖) f
    have hsq : ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * f k) ^ 2 ≤ (I0 / z.im) ^ 2 := by
      rw [mul_pow]
      have hmid : (N : ℝ)⁻¹ ^ 2 * ((I0 / z.im) * (I0 / z.im ^ 3)) =
          ((N : ℝ) * z.im)⁻¹ ^ 2 * (I0 / z.im) ^ 2 := by field_simp [hNpos.ne', hz.ne']
      calc (N : ℝ)⁻¹ ^ 2 * (∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * f k) ^ 2
          ≤ (N : ℝ)⁻¹ ^ 2 * ((∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ ^ 2) * ∑ k : Fin N, f k ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ ≤ (N : ℝ)⁻¹ ^ 2 * ((I0 / z.im) * (I0 / z.im ^ 3)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hGb hf (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hIη) (sq_nonneg _)
        _ = ((N : ℝ) * z.im)⁻¹ ^ 2 * (I0 / z.im) ^ 2 := hmid
        _ ≤ 1 * (I0 / z.im) ^ 2 :=
            mul_le_mul_of_nonneg_right (by rw [inv_pow]; exact inv_le_one_of_one_le₀ h1sq)
              (sq_nonneg _)
        _ = (I0 / z.im) ^ 2 := one_mul _
    exact le_of_sq_le_sq hsq hIη
  have hG2_col : ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ^ 2 ≤ I0 / z.im ^ 3 :=
    (sum_norm_sq_resolvent_mul_resolvent_col_le hA hz a).trans
      (div_le_div_of_nonneg_right (hI a) (pow_nonneg hz.le 3))
  have hG2_row : ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2 ≤ I0 / z.im ^ 3 :=
    (sum_norm_sq_resolvent_mul_resolvent_row_le hA hz a).trans
      (div_le_div_of_nonneg_right (hI a) (pow_nonneg hz.le 3))
  have hstep : ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
      ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖ ≤
      (Cz + 1) * M0 * ∑ k ∈ Finset.univ.erase a,
        (‖(A - z • 1)⁻¹ k b‖ * ‖(A - z • 1)⁻¹ k b‖ +
          ‖(A - z • 1)⁻¹ k b‖ * ‖(A - z • 1)⁻¹ a k‖ +
          (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ k b‖ * ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖) +
          (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ k b‖ * ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hd := norm_deriv_entryResidual_ward_le hA hz.ne' (Finset.ne_of_mem_erase hk).symm
      (hB k (Finset.ne_of_mem_erase hk)) hM0 hCz hG hCzt b
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (by ring)
  have hsub : ∑ k ∈ Finset.univ.erase a,
      (‖(A - z • 1)⁻¹ k b‖ * ‖(A - z • 1)⁻¹ k b‖ +
        ‖(A - z • 1)⁻¹ k b‖ * ‖(A - z • 1)⁻¹ a k‖ +
        (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ k b‖ * ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖) +
        (N : ℝ)⁻¹ * (‖(A - z • 1)⁻¹ k b‖ * ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)) ≤
      4 * (I0 / z.im) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ ↦ by positivity).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have ht1 : ∑ k : Fin N, ‖(A - z • 1)⁻¹ k b‖ * ‖(A - z • 1)⁻¹ k b‖ ≤ I0 / z.im := by
      simpa only [sq] using hGb
    have ht2 := hcs_Iη (fun k ↦ ‖(A - z • 1)⁻¹ a k‖) hGa
    have ht3 := hcs_G2 (fun k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖) hG2_col
    have ht4 := hcs_G2 (fun k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) hG2_row
    linarith
  calc ∑ k ∈ Finset.univ.erase a, ‖(A - z • 1)⁻¹ k b‖ *
          ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B k) z a b) 0‖
      ≤ (Cz + 1) * M0 * (4 * (I0 / z.im)) :=
        hstep.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = 4 * (Cz + 1) * M0 * (N : ℝ) * (I0 / ((N : ℝ) * z.im)) := by
        field_simp [hNpos.ne', hz.ne']

end EntryMomHelpers

/-! ### Section 2: Product Test Function, Smoothness, and Derivative Bounds -/
section EntryProductBounds

variable {N : ℕ}

/-- Individual factor in the `2p`-factor product representation of `G_{kb} Q_{ab}`. -/
def resFactor (z : ℂ) (a b k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if i.1 = 0 then (hermPart Y - z • 1)⁻¹ k b
  else if i.1 < p then entryResidual (hermPart Y) z a b
  else star (entryResidual (hermPart Y) z a b)

theorem resFactor_def (z : ℂ) (a b k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    resFactor z a b k p i Y =
      if i.1 = 0 then (hermPart Y - z • 1)⁻¹ k b
      else if i.1 < p then entryResidual (hermPart Y) z a b
      else star (entryResidual (hermPart Y) z a b) := by rfl

/-- Conjugate power test function `Q_{ab} = R_{ab}^{p-1} (R_{ab}*)^p` for `2p`-th moments. -/
def resPowQ (z : ℂ) (a b : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ i : Fin (2 * p - 1),
    if i.1 + 1 < p then entryResidual (hermPart Y) z a b
    else star (entryResidual (hermPart Y) z a b)

theorem resPowQ_def (z : ℂ) (a b : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    resPowQ z a b p Y =
      ∏ i : Fin (2 * p - 1),
        if i.1 + 1 < p then entryResidual (hermPart Y) z a b
        else star (entryResidual (hermPart Y) z a b) := by rfl

/-- Product test function `G_{kb} * Q_{ab}` fed into the Stein--Cumulant expansion. -/
def resMulQ (z : ℂ) (a b k : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (hermPart Y - z • 1)⁻¹ k b * resPowQ z a b p Y

theorem resMulQ_def (z : ℂ) (a b k : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    resMulQ z a b k p Y = (hermPart Y - z • 1)⁻¹ k b * resPowQ z a b p Y := by rfl

theorem resMulQ_eq_prod {z : ℂ} {a b k : Fin N} {p : ℕ} (hp : 1 ≤ p)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    resMulQ z a b k p Y = ∏ i : Fin (2 * p), resFactor z a b k p i Y := by
  have h2p : 2 * p = (2 * p - 1) + 1 := by omega
  let e : Fin (2 * p) ≃ Fin ((2 * p - 1) + 1) := finCongr h2p
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  simp only [e, finCongr_symm, finCongr_apply, resMulQ_def, resPowQ_def, resFactor_def]
  rfl

theorem entryResidual_mul_resPowQ {z : ℂ} {a b : Fin N} {p : ℕ} (hp : 1 ≤ p)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    entryResidual (hermPart Y) z a b * resPowQ z a b p Y =
      ((‖entryResidual (hermPart Y) z a b‖ ^ (2 * p) : ℝ) : ℂ) := by
  set R := entryResidual (hermPart Y) z a b
  have hcard1 : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p).card = p - 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p) =
        (Finset.univ : Finset (Fin (p - 1))).image (fun j ↦ ⟨j.1, by omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi; exact ⟨⟨i.1, by omega⟩, rfl⟩
      · rintro ⟨j, rfl⟩; have := j.isLt; dsimp only; omega
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simpa using h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ ¬(i.1 + 1 < p)).card = p := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * p - 1)))) (p := fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hQ : resPowQ z a b p Y = R ^ (p - 1) * (star R) ^ p := by
    rw [resPowQ_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p)]
    have hL1 : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p),
        (if i.1 + 1 < p then R else star R) = R := fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p),
        (if i.1 + 1 < p then R else star R) = R ^ (p - 1) := by
      rw [Finset.prod_congr rfl hL1, Finset.prod_const, hcard1]
    have hR1 : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ ¬(i.1 + 1 < p)),
        (if i.1 + 1 < p then R else star R) = star R := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2]
    have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ ¬(i.1 + 1 < p)),
        (if i.1 + 1 < p then R else star R) = (star R) ^ p := by
      rw [Finset.prod_congr rfl hR1, Finset.prod_const, hcard2]
    rw [hL, hR]
  rw [hQ, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp, ← mul_pow, Complex.star_def,
    Complex.mul_conj']
  norm_cast
  rw [← pow_mul]

@[simp] theorem norm_resPowQ {z : ℂ} {a b : Fin N} {p : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    ‖resPowQ z a b p Y‖ = ‖entryResidual (hermPart Y) z a b‖ ^ (2 * p - 1) := by
  rw [resPowQ_def, norm_prod]
  have hcongr : ∀ i : Fin (2 * p - 1),
      ‖if i.1 + 1 < p then entryResidual (hermPart Y) z a b
        else star (entryResidual (hermPart Y) z a b)‖ = ‖entryResidual (hermPart Y) z a b‖ := by
    intro i; split_ifs <;> simp
  rw [Finset.prod_congr rfl fun i _ ↦ hcongr i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem contDiff_resFactor {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (a b k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ resFactor z a b k p i (hermPart Y + t • B)) := by
  have hh (t : ℝ) : hermPart (hermPart Y + t • B) = hermPart Y + t • B :=
    hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [resFactor_def, hh]
  split_ifs
  · simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hB hz k b
  · exact contDiff_entryResidual (isHermitian_hermPart Y) hB hz a b
  · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp
      (contDiff_entryResidual (isHermitian_hermPart Y) hB hz a b)

theorem contDiff_resMulQ {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (a b k : Fin N) {p : ℕ} (hp : 1 ≤ p)
    (Y : Matrix (Fin N) (Fin N) ℂ) (L : ℕ) :
    ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B)) := by
  have heq : (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B)) =
      fun t ↦ ∏ i : Fin (2 * p), resFactor z a b k p i (hermPart Y + t • B) :=
    funext fun t ↦ resMulQ_eq_prod hp _
  rw [heq]
  exact (contDiff_prod fun i _ ↦ contDiff_resFactor hB hz a b k p i Y).of_le
    (by norm_cast; exact le_top)

theorem continuous_iteratedDeriv_resFactor_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b k : Fin N) (p : ℕ)
    (i : Fin (2 * p)) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ resFactor z a b k p i (hermPart Y + t • B)) 0) := by
  have hh (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      hermPart (hermPart Y + t • B) = hermPart Y + t • B :=
    hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [resFactor_def, hh]
  split_ifs
  · exact continuous_iteratedDeriv_resolvent_apply_zero hB hz ℓ k b
  · exact continuous_iteratedDeriv_entryResidual_zero hB hz ℓ a b
  · have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ star (entryResidual (hermPart Y + t • B) z a b)) 0) =
        fun Y ↦ star (iteratedDeriv ℓ
          (fun t : ℝ ↦ entryResidual (hermPart Y + t • B) z a b) 0) :=
      funext fun Y ↦ iteratedDeriv_star
        ((contDiff_entryResidual (isHermitian_hermPart Y) hB hz a b).of_le
          (by norm_cast; exact le_top))
    rw [heq]
    exact Complex.continuous_conj.comp (continuous_iteratedDeriv_entryResidual_zero hB hz ℓ a b)

theorem continuous_iteratedDeriv_resMulQ_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b k : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B)) 0) := by
  have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B)) 0) =
      fun Y ↦ ∑ σ : Fin ℓ → Fin (2 * p),
        ∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ resFactor z a b k p i (hermPart Y + t • B)) 0 := by
    funext Y
    have hprod : (fun t : ℝ ↦ resMulQ z a b k p (hermPart Y + t • B)) =
        fun t ↦ ∏ i : Fin (2 * p), resFactor z a b k p i (hermPart Y + t • B) :=
      funext fun t ↦ resMulQ_eq_prod hp _
    rw [hprod]
    exact iteratedDeriv_finset_prod ℓ (fun i ↦
      (contDiff_resFactor hB hz a b k p i Y).of_le (by norm_cast; exact le_top)) 0
  rw [heq]
  exact continuous_finsetSum Finset.univ fun σ _ ↦ continuous_finsetProd Finset.univ fun i _ ↦
    continuous_iteratedDeriv_resFactor_zero hB hz a b k p i _

theorem norm_iteratedDeriv_resFactor_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {u0 v0 : Fin N} {M Cz : ℝ} (hM : 1 ≤ M) (hCz : 1 ≤ Cz)
    (hsupp : ∀ p q, (p ≠ u0 ∨ q ≠ v0) → (p ≠ v0 ∨ q ≠ u0) → B p q = 0)
    (hB1 : ‖B u0 v0‖ ≤ 1) (hB2 : ‖B v0 u0‖ ≤ 1) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M)
    (hCzt : ‖z + normTrace (A + t • B) z‖ ≤ Cz) (a b k : Fin N) (p : ℕ)
    (i : Fin (2 * p)) (c : ℕ) :
    ‖iteratedDeriv c (fun s : ℝ ↦ resFactor z a b k p i (A + s • B)) t‖ ≤
      (if i.1 = 0 then (c.factorial : ℝ) * 4 ^ c * M ^ (c + 1)
       else 2 * (c.factorial : ℝ) * 4 ^ c * (Cz + M) * M ^ (c + 1)) := by
  have hh (s : ℝ) : hermPart (A + s • B) = A + s • B :=
    hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [resFactor_def, hh]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, ↓reduceIte]
    have h1 := norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA hB hz.ne' (by linarith)
      hsupp hB1 hB2 c t hGt k b
    exact h1.trans (by gcongr; norm_num)
  · simp only [hi0, ↓reduceIte]
    have hR (d : ℕ) : ‖iteratedDeriv d (fun s : ℝ ↦ entryResidual (A + s • B) z a b) t‖ ≤
        2 * (d.factorial : ℝ) * 4 ^ d * (Cz + M) * M ^ (d + 1) := by
      rcases d with _ | m
      · rw [iteratedDeriv_zero, entryResidual_def]
        have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
          by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
        have h2 : ‖(z + normTrace (A + t • B) z) * (A + t • B - z • 1)⁻¹ a b‖ ≤ Cz * M := by
          rw [norm_mul]; exact mul_le_mul hCzt (hGt a b) (norm_nonneg _) (by linarith)
        have h3 : (1 : ℝ) ≤ Cz * M := by nlinarith
        calc ‖(z + normTrace (A + t • B) z) * (A + t • B - z • 1)⁻¹ a b +
                (1 : Matrix (Fin N) (Fin N) ℂ) a b‖
            ≤ Cz * M + 1 := (norm_add_le _ _).trans (add_le_add h2 h1)
          _ ≤ 2 * (Cz + M) * M := by nlinarith
          _ = 2 * ((0 : ℕ).factorial : ℝ) * 4 ^ 0 * (Cz + M) * M ^ (0 + 1) := by simp
      · have hbd := norm_iteratedDeriv_entryResidual_succ_le hA hB hz hNη hM hCz hsupp hB1 hB2
          m t hGt hCzt a b
        have hnn : 0 ≤ ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (Cz + M) * M ^ (m + 2) := by
          positivity
        linarith
    split_ifs
    · exact hR c
    · rw [iteratedDeriv_star ((contDiff_entryResidual hA hB hz.ne' a b).of_le
        (by norm_cast; exact le_top)), norm_star]
      exact hR c

/-- Uniform `ℓ`-th derivative bound for `resMulQ` whenever resolvent entries are bounded by `M`
and `‖z + m_N‖ ≤ Cz`. Used for global integrability, `E_goodᶜ`, and `L`-th remainder bounds. -/
theorem norm_iteratedDeriv_resMulQ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {u0 v0 : Fin N} {M Cz : ℝ} (hM : 1 ≤ M) (hCz : 1 ≤ Cz)
    (hsupp : ∀ p q, (p ≠ u0 ∨ q ≠ v0) → (p ≠ v0 ∨ q ≠ u0) → B p q = 0)
    (hB1 : ‖B u0 v0‖ ≤ 1) (hB2 : ‖B v0 u0‖ ≤ 1) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M)
    (hCzt : ‖z + normTrace (A + t • B) z‖ ≤ Cz) (a b k : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    ‖iteratedDeriv ℓ (fun s : ℝ ↦ resMulQ z a b k p (A + s • B)) t‖ ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) *
        (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
  have hprod : (fun s : ℝ ↦ resMulQ z a b k p (A + s • B)) =
      fun s ↦ ∏ i : Fin (2 * p), resFactor z a b k p i (A + s • B) :=
    funext fun s ↦ resMulQ_eq_prod hp _
  have hcd (i : Fin (2 * p)) :
      ContDiff ℝ (ℓ : ℕ∞) (fun s : ℝ ↦ resFactor z a b k p i (A + s • B)) := by
    simpa only [hermPart_eq_self hA] using
      (contDiff_resFactor hB hz.ne' a b k p i A).of_le (by norm_cast; exact le_top)
  rw [hprod, iteratedDeriv_finset_prod ℓ hcd t]
  have hterm (σ : Fin ℓ → Fin (2 * p)) :
      ‖∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun s : ℝ ↦ resFactor z a b k p i (A + s • B)) t‖ ≤
        (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) * (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
      simp only [c, Finset.card_filter]; rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
    have hfac : (∏ i : Fin (2 * p), ((c i).factorial : ℝ)) ≤ (ℓ.factorial : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast (prod_factorial_le_factorial_sum Finset.univ c).trans_eq (by rw [hsum_c])
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    have hprod_le : ∏ i : Fin (2 * p),
          ‖iteratedDeriv (c i) (fun s : ℝ ↦ resFactor z a b k p i (A + s • B)) t‖ ≤
        ∏ i : Fin (2 * p),
          (if i.1 = 0 then ((c i).factorial : ℝ) * 4 ^ c i * M ^ (c i + 1)
           else 2 * ((c i).factorial : ℝ) * 4 ^ c i * (Cz + M) * M ^ (c i + 1)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
        norm_iteratedDeriv_resFactor_le hA hB hz hNη hM hCz hsupp hB1 hB2 t hGt hCzt a b k p i
          (c i)
    have hsplit : ∏ i : Fin (2 * p),
          (if i.1 = 0 then ((c i).factorial : ℝ) * 4 ^ c i * M ^ (c i + 1)
           else 2 * ((c i).factorial : ℝ) * 4 ^ c i * (Cz + M) * M ^ (c i + 1)) =
        (∏ i : Fin (2 * p), ((c i).factorial : ℝ)) * (∏ i : Fin (2 * p), (4 : ℝ) ^ c i) *
          (∏ i : Fin (2 * p), M ^ (c i + 1)) * (2 * (Cz + M)) ^ (2 * p - 1) := by
      have hite (i : Fin (2 * p)) :
          (if i.1 = 0 then ((c i).factorial : ℝ) * 4 ^ c i * M ^ (c i + 1)
           else 2 * ((c i).factorial : ℝ) * 4 ^ c i * (Cz + M) * M ^ (c i + 1)) =
          (((c i).factorial : ℝ) * (4 : ℝ) ^ c i * M ^ (c i + 1)) *
            (if i = i0 then 1 else 2 * (Cz + M)) := by
        by_cases hi : i = i0
        · subst hi; simp [i0]
        · have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hi, hne, ↓reduceIte]; ring
      simp_rw [hite, Finset.prod_mul_distrib]
      have hcard_ne : (Finset.univ.erase i0 : Finset (Fin (2 * p))).card = 2 * p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hlast : ∏ i : Fin (2 * p), (if i = i0 then (1 : ℝ) else 2 * (Cz + M)) =
          (2 * (Cz + M)) ^ (2 * p - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [↓reduceIte, one_mul]
        have hne_i : ∀ i ∈ Finset.univ.erase i0,
            (if i = i0 then (1 : ℝ) else 2 * (Cz + M)) = 2 * (Cz + M) := fun i hi ↦ by
          simp [Finset.ne_of_mem_erase hi]
        rw [Finset.prod_congr rfl hne_i, Finset.prod_const, hcard_ne]
      rw [hlast]
    have h4 : ∏ i : Fin (2 * p), (4 : ℝ) ^ c i = 4 ^ ℓ := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_c]
    have hMp : ∏ i : Fin (2 * p), M ^ (c i + 1) = M ^ (ℓ + 2 * p) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum_c]
      simp [Finset.sum_const]
    have h2le : (2 : ℝ) ^ (2 * p - 1) ≤ 2 ^ (2 * p) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [norm_prod]
    calc ∏ i : Fin (2 * p),
            ‖iteratedDeriv (c i) (fun s : ℝ ↦ resFactor z a b k p i (A + s • B)) t‖
        ≤ (∏ i : Fin (2 * p), ((c i).factorial : ℝ)) * (4 : ℝ) ^ ℓ * M ^ (ℓ + 2 * p) *
            ((2 : ℝ) ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1)) := by
          rw [← h4, ← hMp, ← mul_pow, ← hsplit]; exact hprod_le
      _ ≤ (ℓ.factorial : ℝ) * (4 : ℝ) ^ ℓ * M ^ (ℓ + 2 * p) *
            ((2 : ℝ) ^ (2 * p) * (Cz + M) ^ (2 * p - 1)) := by gcongr
      _ = (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) * (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
          ring
  calc ‖∑ σ : Fin ℓ → Fin (2 * p), _‖
      ≤ ∑ σ : Fin ℓ → Fin (2 * p), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin ℓ → Fin (2 * p),
          (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) * (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) :=
        Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) *
          (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Uniform global `ℓ`-th derivative bound for `resMulQ` along an elementary rank-2 direction
for `ℓ ≤ 4 * p + 4`. -/
theorem norm_iteratedDeriv_resMulQ_global_le (_hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (hNη : 1 ≤ (N : ℝ) * z.im) {a b k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k)
    {p : ℕ} (hp : 1 ≤ p) {ℓ : ℕ} (hℓ : ℓ ≤ 4 * p + 4) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    ‖iteratedDeriv ℓ (fun s : ℝ ↦ resMulQ z a b k p (hermPart Y + s • B)) t‖ ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) *
        ((‖z‖ + max 1 z.im⁻¹) ^ (2 * p) * (max 1 z.im⁻¹) ^ (6 * p + 4)) := by
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ Cz_gl := by linarith [norm_nonneg z]
  have hBh := elem_isHermitian hB
  have hYt : (hermPart Y + t • B).IsHermitian :=
    (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
  have hG_gl (u v : Fin N) : ‖(hermPart Y + t • B - z • 1)⁻¹ u v‖ ≤ M_gl :=
    (norm_resolvent_apply_le_inv_im hYt hz u v).trans (le_max_right _ _)
  have hCz_gl : ‖z + normTrace (hermPart Y + t • B) z‖ ≤ Cz_gl :=
    (norm_add_le _ _).trans (by
      have := (norm_normTrace_le_inv_im hYt hz).trans (le_max_right 1 z.im⁻¹)
      dsimp only [Cz_gl, M_gl]; linarith)
  have hbd := norm_iteratedDeriv_resMulQ_le (isHermitian_hermPart Y) hBh hz hNη hMgl1 hCzgl1
    (fun _ _ hu hv ↦ elem_supp hB hu hv) (elem_norm_apply_le_one hB a k)
    (elem_norm_apply_le_one hB k a) t hG_gl hCz_gl a b k hp ℓ
  have hCzM : Cz_gl + M_gl ≤ 2 * Cz_gl := by dsimp only [Cz_gl]; linarith [norm_nonneg z]
  have hCz_p : (Cz_gl + M_gl) ^ (2 * p - 1) ≤ 2 ^ (2 * p) * Cz_gl ^ (2 * p) :=
    calc (Cz_gl + M_gl) ^ (2 * p - 1)
        ≤ (2 * Cz_gl) ^ (2 * p - 1) := pow_le_pow_left₀ (by positivity) hCzM _
      _ = 2 ^ (2 * p - 1) * Cz_gl ^ (2 * p - 1) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * p) * Cz_gl ^ (2 * p) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ hCzgl1 (by omega)) (by positivity) (by positivity)
  have hM_p : M_gl ^ (ℓ + 2 * p) ≤ M_gl ^ (6 * p + 4) := pow_le_pow_right₀ hMgl1 (by omega)
  have h2_4 : (2 : ℝ) ^ (2 * p) * 2 ^ (2 * p) = 2 ^ (4 * p) := by rw [← pow_add]; congr 1; omega
  calc ‖iteratedDeriv ℓ _ t‖
      ≤ (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (2 * p) *
          (2 ^ (2 * p) * Cz_gl ^ (2 * p)) * M_gl ^ (6 * p + 4) := hbd.trans (by gcongr)
    _ = (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 2 ^ (4 * p) *
          (Cz_gl ^ (2 * p) * M_gl ^ (6 * p + 4)) := by rw [← h2_4]; ring

/-- Qualitative global bound on `iteratedDeriv ℓ` of `resMulQ` along any Hermitian direction `B`,
used to verify the boundedness hypotheses of the master Stein--Cumulant expansion. -/
theorem exists_bound_iteratedDeriv_resMulQ (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im)
    (a b k : Fin N) {p : ℕ} (hp : 1 ≤ p) (B : Matrix (Fin N) (Fin N) ℂ) (hBh : B.IsHermitian)
    (ℓ : ℕ) :
    ∃ K : ℝ, ∀ Y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ resMulQ z a b k p (hermPart Y + u • B)) t‖ ≤ K := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set M_gl : ℝ := max 1 z.im⁻¹
  set Cz_gl : ℝ := ‖z‖ + M_gl
  have hMgl1 : 1 ≤ M_gl := le_max_left _ _
  have hCzgl1 : 1 ≤ Cz_gl := by linarith [norm_nonneg z]
  have hG_op (m : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (u v : Fin N) :
      ‖iteratedDeriv m (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ u v) t‖ ≤
        (m.factorial : ℝ) * (M_gl * ‖B‖) ^ m * M_gl := by
    have hYt : (hermPart Y + t • B).IsHermitian :=
      (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
    have hshift : (fun s : ℝ ↦ ((hermPart Y + t • B) + s • B - z • 1)⁻¹ u v) =
        fun s ↦ (hermPart Y + (s + t) • B - z • 1)⁻¹ u v :=
      funext fun s ↦ by rw [add_smul, add_assoc, add_comm (s • B) (t • B), ← add_assoc]
    have h0 : iteratedDeriv m (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ u v) t =
        iteratedDeriv m (fun s : ℝ ↦ ((hermPart Y + t • B) + s • B - z • 1)⁻¹ u v) 0 := by
      rw [hshift]
      have h1 := congrFun (iteratedDeriv_comp_add_const m
        (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ u v) t) 0
      simpa using h1.symm
    rw [h0, iteratedDeriv_resolvent_apply_zero hYt hBh hz.ne' m u v, norm_mul, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hGt_im : ‖(hermPart Y + t • B - z • 1)⁻¹‖ ≤ z.im⁻¹ := by
      simpa [abs_of_pos hz] using hYt.l2_opNorm_inv_sub_smul_one_le hz.ne'
    have hGt_op : ‖(hermPart Y + t • B - z • 1)⁻¹‖ ≤ M_gl := hGt_im.trans (le_max_right _ _)
    rcases m with _ | m'
    · simpa using (Matrix.norm_apply_le_l2_opNorm _ u v).trans hGt_op
    · refine (Matrix.norm_apply_le_l2_opNorm _ u v).trans ?_
      calc ‖(hermPart Y + t • B - z • 1)⁻¹ * (B * (hermPart Y + t • B - z • 1)⁻¹) ^ (m' + 1)‖
          ≤ ‖(hermPart Y + t • B - z • 1)⁻¹‖ *
              ‖(B * (hermPart Y + t • B - z • 1)⁻¹) ^ (m' + 1)‖ := norm_mul_le _ _
        _ ≤ M_gl * (‖B‖ * M_gl) ^ (m' + 1) := by
            gcongr
            exact (norm_pow_le' _ (Nat.succ_pos m')).trans
              (pow_le_pow_left₀ (norm_nonneg _) ((norm_mul_le _ _).trans (by gcongr)) _)
        _ = (M_gl * ‖B‖) ^ (m' + 1) * M_gl := by ring
  have hm_op (m : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      ‖iteratedDeriv m (fun s : ℝ ↦ normTrace (hermPart Y + s • B) z) t‖ ≤
        (m.factorial : ℝ) * (M_gl * ‖B‖) ^ m * M_gl := by
    have hcd (u : Fin N) : ContDiff ℝ (m : ℕ∞)
        (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ u u) :=
      (by simpa [Matrix.perturbedResolvent_def] using
        Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hBh hz.ne' u u :
          ContDiff ℝ (⊤ : ℕ∞) _).of_le (by norm_cast; exact le_top)
    have hfn : (fun s : ℝ ↦ normTrace (hermPart Y + s • B) z) =
        fun s ↦ ((N : ℂ)⁻¹) * ∑ u : Fin N, (hermPart Y + s • B - z • 1)⁻¹ u u :=
      funext fun s ↦ by rw [normTrace_def, Matrix.trace]; rfl
    rw [hfn, iteratedDeriv_const_mul ((N : ℂ)⁻¹) (ContDiff.sum fun u _ ↦ hcd u).contDiffAt]
    have hsum_eq : (fun s : ℝ ↦ ∑ u : Fin N, (hermPart Y + s • B - z • 1)⁻¹ u u) =
        ∑ u : Fin N, fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ u u :=
      funext fun s ↦ by simp [Finset.sum_apply]
    rw [hsum_eq, iteratedDeriv_sum (I := Finset.univ) (x := t) (fun u _ ↦ (hcd u).contDiffAt),
      norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ u : Fin N, iteratedDeriv m _ t‖
        ≤ (N : ℝ)⁻¹ * ∑ u : Fin N, ‖iteratedDeriv m _ t‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((m.factorial : ℝ) * (M_gl * ‖B‖) ^ m * M_gl)) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun u _ ↦ hG_op m Y t u u).trans_eq
            (by simp [Finset.sum_const])) (inv_nonneg.mpr hNpos.le)
      _ = (m.factorial : ℝ) * (M_gl * ‖B‖) ^ m * M_gl := by field_simp [hNpos.ne']
  let K_f : ℕ → ℝ := fun c ↦
    (2 : ℝ) ^ c * (c.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c * (2 * Cz_gl * M_gl + M_gl ^ 2)
  have hfac_op (c : ℕ) (i : Fin (2 * p)) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      ‖iteratedDeriv c (fun s : ℝ ↦ resFactor z a b k p i (hermPart Y + s • B)) t‖ ≤ K_f c := by
    have hh (s : ℝ) : hermPart (hermPart Y + s • B) = hermPart Y + s • B :=
      hermPart_eq_self ((isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint])))
    have h1B : M_gl * ‖B‖ ≤ 1 + M_gl * ‖B‖ := by linarith
    have hR_op : ‖iteratedDeriv c (fun s : ℝ ↦ entryResidual (hermPart Y + s • B) z a b) t‖ ≤
        K_f c := by
      rcases c with _ | m
      · rw [iteratedDeriv_zero, entryResidual_def]
        have hYt : (hermPart Y + t • B).IsHermitian :=
          (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
        have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ≤ 1 := by
          by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
        have h2 : ‖(z + normTrace (hermPart Y + t • B) z) *
            (hermPart Y + t • B - z • 1)⁻¹ a b‖ ≤ Cz_gl * M_gl := by
          rw [norm_mul]
          exact mul_le_mul ((norm_add_le _ _).trans (by
            have := (norm_normTrace_le_inv_im hYt hz).trans (le_max_right 1 z.im⁻¹)
            dsimp only [Cz_gl, M_gl]; linarith))
            ((norm_resolvent_apply_le_inv_im hYt hz a b).trans (le_max_right _ _))
            (norm_nonneg _) (by linarith)
        dsimp only [K_f]; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
        have h3 : (1 : ℝ) ≤ Cz_gl * M_gl := by nlinarith
        exact (norm_add_le _ _).trans (by nlinarith [sq_nonneg M_gl])
      · let g0 : ℝ → ℂ := fun s ↦ z + normTrace (hermPart Y + s • B) z
        let g1 : ℝ → ℂ := fun s ↦ (hermPart Y + s • B - z • 1)⁻¹ a b
        have hg0 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g0 :=
          (contDiff_const.add (contDiff_normTrace (isHermitian_hermPart Y) hBh hz.ne')).of_le
            (by norm_cast; exact le_top)
        have hg1_top : ContDiff ℝ (⊤ : ℕ∞) g1 := by
          simpa [Matrix.perturbedResolvent_def] using
            Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hBh hz.ne' a b
        have hg1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) g1 := hg1_top.of_le (by norm_cast; exact le_top)
        have heq : (fun s : ℝ ↦ entryResidual (hermPart Y + s • B) z a b) =
            fun s ↦ g0 s * g1 s + (1 : Matrix (Fin N) (Fin N) ℂ) a b :=
          funext fun s ↦ entryResidual_def _ _ _ _
        rw [heq, iteratedDeriv_add_const_succ _ (hg0.mul hg1).contDiffAt]
        let h : Fin 2 → ℝ → ℂ := ![g0, g1]
        have hp2 : (fun s : ℝ ↦ g0 s * g1 s) = fun s ↦ ∏ r : Fin 2, h r s :=
          funext fun s ↦ by simp [h, Fin.prod_univ_two]
        rw [hp2, iteratedDeriv_finset_prod (m + 1) (fun r ↦ by fin_cases r <;> assumption) t]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ ↦ ((m + 1).factorial : ℝ) *
            (1 + M_gl * ‖B‖) ^ (m + 1) * (2 * Cz_gl * M_gl + M_gl ^ 2)) fun σ _ ↦ ?_).trans ?_
        · rw [Fin.prod_univ_two, norm_mul]
          simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one]
          set c0 := (Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 0).card
          set c1 := (Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 1).card
          have hsum : c0 + c1 = m + 1 := by
            have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun u : Fin (m + 1) ↦ σ u = 0)
            have hn : (Finset.univ.filter fun u : Fin (m + 1) ↦ ¬σ u = 0) =
                Finset.univ.filter fun u : Fin (m + 1) ↦ σ u = 1 := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have := (σ u).isLt; omega
            rw [hn, Finset.card_univ, Fintype.card_fin] at ht; exact ht
          have hfac : (c0.factorial : ℝ) * (c1.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
            have := Nat.factorial_mul_factorial_dvd_factorial_add c0 c1
            rw [hsum] at this; exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) this
          have h1 := hG_op c1 Y t a b
          have h0 : ‖iteratedDeriv c0 g0 t‖ ≤
              (c0.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c0 * (Cz_gl + M_gl) := by
            rcases c0 with _ | k0
            · rw [iteratedDeriv_zero]
              have hYt : (hermPart Y + t • B).IsHermitian :=
                (isHermitian_hermPart Y).add (hBh.smul (by simp [IsSelfAdjoint]))
              have hcz : ‖z + normTrace (hermPart Y + t • B) z‖ ≤ Cz_gl :=
                (norm_add_le _ _).trans (by
                  have := (norm_normTrace_le_inv_im hYt hz).trans (le_max_right 1 z.im⁻¹)
                  dsimp only [Cz_gl, M_gl]; linarith)
              simpa [g0] using hcz.trans (by linarith)
            · rw [iteratedDeriv_const_add_succ z
                ((contDiff_normTrace (isHermitian_hermPart Y) hBh hz.ne').of_le
                  (by norm_cast; exact le_top)).contDiffAt]
              calc ‖iteratedDeriv (k0 + 1) _ t‖
                  ≤ ((k0 + 1).factorial : ℝ) * (M_gl * ‖B‖) ^ (k0 + 1) * M_gl :=
                    hm_op (k0 + 1) Y t
                _ ≤ ((k0 + 1).factorial : ℝ) * (1 + M_gl * ‖B‖) ^ (k0 + 1) * (Cz_gl + M_gl) := by
                    gcongr; linarith
          calc ‖iteratedDeriv c0 g0 t‖ * ‖iteratedDeriv c1 g1 t‖
              ≤ ((c0.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c0 * (Cz_gl + M_gl)) *
                  ((c1.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c1 * M_gl) :=
                mul_le_mul h0 (h1.trans (by gcongr)) (norm_nonneg _) (by positivity)
            _ = ((c0.factorial : ℝ) * (c1.factorial : ℝ)) *
                  ((1 + M_gl * ‖B‖) ^ c0 * (1 + M_gl * ‖B‖) ^ c1) *
                  (Cz_gl * M_gl + M_gl ^ 2) := by ring
            _ ≤ ((m + 1).factorial : ℝ) * (1 + M_gl * ‖B‖) ^ (m + 1) *
                  (2 * Cz_gl * M_gl + M_gl ^ 2) := by
                rw [← pow_add, hsum]; gcongr; linarith [mul_nonneg (by linarith : 0 ≤ Cz_gl)
                  (by linarith : 0 ≤ M_gl)]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          dsimp only [K_f]; ring_nf; exact le_rfl
    simp only [resFactor_def, hh]
    split_ifs
    · calc ‖iteratedDeriv c (fun s : ℝ ↦ (hermPart Y + s • B - z • 1)⁻¹ k b) t‖
          ≤ (c.factorial : ℝ) * (M_gl * ‖B‖) ^ c * M_gl := hG_op c Y t k b
        _ ≤ (2 : ℝ) ^ c * (c.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c *
              (2 * Cz_gl * M_gl + M_gl ^ 2) := by
            have h2c : (1 : ℝ) ≤ (2 : ℝ) ^ c := one_le_pow₀ (by norm_num)
            have hMle : M_gl ≤ 2 * Cz_gl * M_gl + M_gl ^ 2 := by nlinarith
            calc (c.factorial : ℝ) * (M_gl * ‖B‖) ^ c * M_gl
                = 1 * (c.factorial : ℝ) * (M_gl * ‖B‖) ^ c * M_gl := by ring
              _ ≤ (2 : ℝ) ^ c * (c.factorial : ℝ) * (1 + M_gl * ‖B‖) ^ c *
                    (2 * Cz_gl * M_gl + M_gl ^ 2) := by gcongr
    · exact hR_op
    · rw [iteratedDeriv_star ((contDiff_entryResidual (isHermitian_hermPart Y) hBh hz.ne' a b).of_le
        (by norm_cast; exact le_top)), norm_star]
      exact hR_op
  refine ⟨(2 * p : ℝ) ^ ℓ * (K_f ℓ) ^ (2 * p), fun Y t ↦ ?_⟩
  have hprod : (fun u : ℝ ↦ resMulQ z a b k p (hermPart Y + u • B)) =
      fun u ↦ ∏ i : Fin (2 * p), resFactor z a b k p i (hermPart Y + u • B) :=
    funext fun u ↦ resMulQ_eq_prod hp _
  rw [hprod, iteratedDeriv_finset_prod ℓ (fun i ↦
    (contDiff_resFactor hBh hz.ne' a b k p i Y).of_le (by norm_cast; exact le_top)) t]
  refine (norm_sum_le _ _).trans ?_
  have hmono (c : ℕ) (hc : c ≤ ℓ) : K_f c ≤ K_f ℓ := by
    dsimp only [K_f]
    have hfac_m : (c.factorial : ℝ) ≤ (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hc
    gcongr
    · norm_num
    · linarith [mul_nonneg (by linarith : 0 ≤ M_gl) (norm_nonneg B)]
  refine (Finset.sum_le_sum (g := fun _ ↦ (K_f ℓ) ^ (2 * p)) fun σ _ ↦ ?_).trans_eq ?_
  · rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
      (hfac_op _ i Y t).trans (hmono _ ((Finset.card_filter_le _ _).trans_eq
        (Fintype.card_fin ℓ)))).trans_eq (by simp [Finset.prod_const])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]

theorem deriv_resMulQ_eq {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b k : Fin N) (p : ℕ) :
    deriv (fun t : ℝ ↦ resMulQ z a b k p (A + t • B)) 0 =
      deriv (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ k b) 0 * resPowQ z a b p A +
      (A - z • 1)⁻¹ k b * deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) 0 := by
  have hh (t : ℝ) : hermPart (A + t • B) = A + t • B :=
    hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
  have hfn : (fun t : ℝ ↦ resMulQ z a b k p (A + t • B)) =
      fun t ↦ (A + t • B - z • 1)⁻¹ k b * resPowQ z a b p (A + t • B) :=
    funext fun t ↦ by simp only [resMulQ_def, hh]
  have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ (A + t • B - z • 1)⁻¹ k b) 0 :=
    ((by simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply hA hB hz k b :
        ContDiff ℝ (⊤ : ℕ∞) _).differentiable (by simp)).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) 0 := by
    have hcdQ : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) := by
      have heqQ : (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) =
          fun t ↦ ∏ i : Fin (2 * p - 1),
            if i.1 + 1 < p then entryResidual (A + t • B) z a b
            else star (entryResidual (A + t • B) z a b) :=
        funext fun t ↦ by simp only [resPowQ_def, hh]
      rw [heqQ]; refine contDiff_prod fun i _ ↦ ?_; split_ifs
      · exact contDiff_entryResidual hA hB hz a b
      · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp (contDiff_entryResidual hA hB hz a b)
    exact (hcdQ.differentiable (by simp)).differentiableAt
  rw [hfn, deriv_fun_mul hd1 hd2]; simp

theorem norm_deriv_resPowQ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a b : Fin N)
    {p : ℕ} (hp : 1 ≤ p) :
    ‖deriv (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) 0‖ ≤
      (2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2) *
        ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ := by
  have hh (t : ℝ) : hermPart (A + t • B) = A + t • B :=
    hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
  let h : Fin (2 * p - 1) → ℝ → ℂ := fun i t ↦
    if i.1 + 1 < p then entryResidual (A + t • B) z a b
    else star (entryResidual (A + t • B) z a b)
  have hdiff (i : Fin (2 * p - 1)) : DifferentiableAt ℝ (h i) 0 := by
    simp only [h]; split_ifs
    · exact ((contDiff_entryResidual hA hB hz a b).differentiable (by simp)).differentiableAt
    · exact (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp
        (contDiff_entryResidual hA hB hz a b)).differentiable (by simp)).differentiableAt
  have heq : (fun t : ℝ ↦ resPowQ z a b p (A + t • B)) = fun t ↦ ∏ i : Fin (2 * p - 1), h i t :=
    funext fun t ↦ by simp only [resPowQ_def, h, hh]
  rw [heq, deriv_fun_finsetProd fun i _ ↦ hdiff i]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : Fin (2 * p - 1)) :
      ‖(∏ j ∈ Finset.univ.erase i, h j 0) * deriv (h i) 0‖ ≤
        ‖entryResidual A z a b‖ ^ (2 * p - 2) *
          ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ := by
    rw [norm_mul, norm_prod]
    have hprod : ∏ j ∈ Finset.univ.erase i, ‖h j 0‖ = ‖entryResidual A z a b‖ ^ (2 * p - 2) := by
      have hj (j : Fin (2 * p - 1)) : ‖h j 0‖ = ‖entryResidual A z a b‖ := by
        simp only [h, zero_smul, add_zero]; split_ifs <;> simp
      rw [Finset.prod_congr rfl fun j _ ↦ hj j, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        show 2 * p - 1 - 1 = 2 * p - 2 by omega]
    have hdi : ‖deriv (h i) 0‖ = ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ := by
      simp only [h]; split_ifs
      · rfl
      · rw [← iteratedDeriv_one, iteratedDeriv_star ((contDiff_entryResidual hA hB hz a b).of_le
          (by norm_cast)), norm_star, iteratedDeriv_one]
    rw [hprod, hdi]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((2 * p - 1 : ℕ) : ℝ) ≤ (2 * p : ℝ) := by exact_mod_cast Nat.sub_le (2 * p) 1
  calc ((2 * p - 1 : ℕ) : ℝ) * (‖entryResidual A z a b‖ ^ (2 * p - 2) *
          ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖)
      ≤ (2 * p : ℝ) * (‖entryResidual A z a b‖ ^ (2 * p - 2) *
          ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = (2 * p : ℝ) * ‖entryResidual A z a b‖ ^ (2 * p - 2) *
          ‖deriv (fun t : ℝ ↦ entryResidual (A + t • B) z a b) 0‖ := by ring

/-- Indicator-split integral bound: if `‖g ω‖ ≤ h_good ω` on `E_good` and `‖g ω‖ ≤ K_bad`
everywhere, then `‖∫ g‖ ≤ ∫_{E_good} h_good + K_bad * P.real E_goodᶜ`. -/
theorem norm_integral_le_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E_good : Set Ω} (hE : MeasurableSet E_good)
    {g : Ω → ℂ} {h_good : Ω → ℝ} {K_bad : ℝ} (hKb : 0 ≤ K_bad)
    (hh_int : Integrable h_good P) (hh_nn : ∀ ω, 0 ≤ h_good ω)
    (hgood : ∀ ω ∈ E_good, ‖g ω‖ ≤ h_good ω) (hbad : ∀ ω, ‖g ω‖ ≤ K_bad) :
    ‖∫ ω, g ω ∂P‖ ≤ (∫ ω, h_good ω ∂P) + K_bad * P.real E_goodᶜ := by
  by_cases hg : Integrable g P
  · have hpt (ω : Ω) : ‖g ω‖ ≤ h_good ω + E_goodᶜ.indicator (fun _ ↦ K_bad) ω := by
      by_cases hω : ω ∈ E_good
      · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]; exact hgood ω hω
      · rw [Set.indicator_of_mem hω]; linarith [hbad ω, hh_nn ω]
    have h1 := norm_integral_le_integral_norm (μ := P) g
    have h2 := integral_mono hg.norm (hh_int.add ((integrable_const K_bad).indicator hE.compl)) hpt
    dsimp only [Pi.add_apply] at h2
    rw [integral_add hh_int ((integrable_const K_bad).indicator hE.compl),
      integral_indicator_const _ hE.compl, smul_eq_mul, mul_comm] at h2
    exact h1.trans h2
  · rw [integral_undef hg, norm_zero]
    exact add_nonneg (integral_nonneg hh_nn) (mul_nonneg hKb measureReal_nonneg)

end EntryProductBounds

end ProbabilityTheory
