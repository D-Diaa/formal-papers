module

public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.Monoid

/-!
# Averaged Semicircle Residual Test-Function and Good-Event Bounds

Helper module for `LocalSemicircleAvg`: defines the averaged moment scale `avgMomScale`,
the product test functions `avgFactor` / `avgPowQ` / `avgMulQ`, their smoothness, continuity,
arbitrary-direction and rank-2 derivative bounds, good-event Ward absorption lemmas for all
cumulant orders (`ℓ = 1`, `ℓ = 2`, `ℓ ≥ 3`, diagonal and off-diagonal), and indicator-split
integrability helpers.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory Set Topology TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Nat NNReal

/-- Real normed algebra structure on complex square matrices via the `L^2` operator norm. -/
local instance instNormedAlgebraRealMatrixComplexARB (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### Section 1: Scale and Elementary Ward / Algebraic Helpers -/
section AvgScaleHelpers

/-- Averaged moment scale `Ψ_avg` appearing in the `2p`-th moment bound for `avgResidual`. -/
def avgMomScale (N : ℕ) (η M0 B0 I0 Cz : ℝ) : ℝ :=
  let a := (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)
  let b := M0 / Real.sqrt N
  M0 ^ 2 * (Real.sqrt (B0 * I0) / ((N : ℝ) * η) + Cz * M0 ^ 2 / (N : ℝ) +
    (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) +
    Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) +
    b * Real.sqrt a +
    Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)))

theorem avgMomScale_def (N : ℕ) (η M0 B0 I0 Cz : ℝ) :
    avgMomScale N η M0 B0 I0 Cz =
      let a := (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)
      let b := M0 / Real.sqrt N
      M0 ^ 2 * (Real.sqrt (B0 * I0) / ((N : ℝ) * η) + Cz * M0 ^ 2 / (N : ℝ) +
        (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) +
        Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) +
        b * Real.sqrt a +
        Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a))) := by rfl

@[simp]
theorem avgMomScale_zero_M0 (N : ℕ) (η B0 I0 Cz : ℝ) :
    avgMomScale N η 0 B0 I0 Cz = 0 := by
  simp [avgMomScale_def]

theorem avgMomScale_nonneg (N : ℕ) {η M0 B0 I0 Cz : ℝ} (hη : 0 ≤ η) (hM0 : 0 ≤ M0)
    (hCz : 0 ≤ Cz) :
    0 ≤ avgMomScale N η M0 B0 I0 Cz := by
  rw [avgMomScale_def]; dsimp only
  have h1 : 0 ≤ Real.sqrt (B0 * I0) / ((N : ℝ) * η) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg N) hη)
  have h2 : 0 ≤ Cz * M0 ^ 2 / (N : ℝ) :=
    div_nonneg (mul_nonneg hCz (sq_nonneg M0)) (Nat.cast_nonneg N)
  have h5 : 0 ≤ M0 / Real.sqrt N * Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)) :=
    mul_nonneg (div_nonneg hM0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h6 : 0 ≤ Real.sqrt (M0 / Real.sqrt N) *
      (Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)) *
        Real.sqrt (Real.sqrt ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)))) := by positivity
  exact mul_nonneg (sq_nonneg M0)
    (by linarith [show 0 ≤ (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) by positivity,
      Real.sqrt_nonneg ((B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η) *
        ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η))))])

lemma prod_factorial_le_factorial_sum {ι : Type*} (s : Finset ι) (c : ι → ℕ) :
    ∏ i ∈ s, (c i).factorial ≤ (∑ i ∈ s, c i).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

/-- Bundles Hermiticity, rank-2 support, and unit entry bounds for `S_{ak}` or `Sk_{ak}`. -/
lemma elem_rankTwo_props {N : ℕ} {a k : Fin N} {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B = Matrix.symmElementary a k ∨ B = Matrix.skewHermitianElementary a k) :
    B.IsHermitian ∧
      (∀ u v, (u ≠ a ∨ v ≠ k) → (u ≠ k ∨ v ≠ a) → B u v = 0) ∧
      ‖B a k‖ ≤ 1 ∧ ‖B k a‖ ≤ 1 := by
  rcases hB with rfl | rfl
  · refine ⟨Matrix.isHermitian_symmElementary a k, ?_,
      (Matrix.norm_apply_le_l2_opNorm _ a k).trans (Matrix.l2_opNorm_symmElementary_le_one a k),
      (Matrix.norm_apply_le_l2_opNorm _ k a).trans (Matrix.l2_opNorm_symmElementary_le_one a k)⟩
    intro u v hu hv
    by_cases hak : a = k
    · subst hak; rcases hu with h | h <;> simp [Matrix.symmElementary_self, h.symm]
    · have h1 : Matrix.single a k (1 : ℂ) u v = 0 := by rcases hu with h | h <;> simp [h.symm]
      have h2 : Matrix.single k a (1 : ℂ) u v = 0 := by rcases hv with h | h <;> simp [h.symm]
      rw [Matrix.symmElementary_of_ne hak, Matrix.add_apply, h1, h2, add_zero]
  · refine ⟨Matrix.isHermitian_skewHermitianElementary a k, ?_,
      (Matrix.norm_apply_le_l2_opNorm _ a k).trans
        (Matrix.l2_opNorm_skewHermitianElementary_le_one a k),
      (Matrix.norm_apply_le_l2_opNorm _ k a).trans
        (Matrix.l2_opNorm_skewHermitianElementary_le_one a k)⟩
    intro u v hu hv
    by_cases hak : a = k
    · subst hak; simp [Matrix.skewHermitianElementary_self]
    · have h1 : Matrix.single a k (1 : ℂ) u v = 0 := by rcases hu with h | h <;> simp [h.symm]
      have h2 : Matrix.single k a (1 : ℂ) u v = 0 := by rcases hv with h | h <;> simp [h.symm]
      rw [Matrix.skewHermitianElementary_of_ne hak, Matrix.smul_apply, Matrix.sub_apply,
        h1, h2, sub_zero, smul_zero]

private lemma sum_sum_norm_sq_resolvent_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ}
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ^ 2 ≤ (N : ℝ) * I0 / z.im := by
  rw [sum_sum_norm_sq_resolvent_apply_eq hA hz]
  refine div_le_div_of_nonneg_right ?_ hz.le
  rw [Matrix.trace, Complex.im_sum]
  exact (Finset.sum_le_sum fun u _ ↦ hI u).trans_eq (by simp [Finset.sum_const])

private lemma sum_sum_norm_sq_G2_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ}
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2 ≤
      (N : ℝ) * I0 / z.im ^ 3 := by
  refine (sum_sum_norm_sq_resolvent_mul_resolvent_le hA hz).trans ?_
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hz.le 3)
  rw [Matrix.trace, Complex.im_sum]
  exact (Finset.sum_le_sum fun u _ ↦ hI u).trans_eq (by simp [Finset.sum_const])

lemma sum_sum_norm_resolvent_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ≤
      (N : ℝ) ^ 2 * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrow (a : Fin N) :
      ∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖ ≤ (N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k ↦ ‖(A - z • 1)⁻¹ a k‖)
    rw [Finset.card_univ, Fintype.card_fin, sum_norm_sq_resolvent_apply_eq hA hz a] at hcs
    have hsq : (∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖) ^ 2 ≤
        ((N : ℝ) * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)]
      calc (∑ k : Fin N, ‖(A - z • 1)⁻¹ a k‖) ^ 2
          ≤ (N : ℝ) * (((A - z • 1)⁻¹ a a).im / z.im) := hcs
        _ ≤ (N : ℝ) * (I0 / z.im) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hI a) hz.le) hNpos.le
        _ = (N : ℝ) ^ 2 * (I0 / ((N : ℝ) * z.im)) := by field_simp [hNpos.ne', hz.ne']
    exact le_of_sq_le_sq hsq (mul_nonneg hNpos.le (Real.sqrt_nonneg _))
  exact (Finset.sum_le_sum fun a _ ↦ hrow a).trans_eq (by simp [Finset.sum_const]; ring)

lemma sum_sum_norm_G2_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hN : 1 ≤ N) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ≤
      ((N : ℝ) ^ 2 / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrow (a : Fin N) :
      ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ≤
        ((N : ℝ) / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im)) := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsq : (∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) ^ 2 ≤
        (((N : ℝ) / z.im) * Real.sqrt (I0 / ((N : ℝ) * z.im))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hI0 (mul_pos hNpos hz).le)]
      calc (∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) ^ 2
          ≤ (N : ℝ) * ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2 := hcs
        _ ≤ (N : ℝ) * (((A - z • 1)⁻¹ a a).im / z.im ^ 3) :=
            mul_le_mul_of_nonneg_left (sum_norm_sq_resolvent_mul_resolvent_row_le hA hz a) hNpos.le
        _ ≤ (N : ℝ) * (I0 / z.im ^ 3) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hI a) (pow_nonneg hz.le 3)) hNpos.le
        _ = ((N : ℝ) / z.im) ^ 2 * (I0 / ((N : ℝ) * z.im)) := by field_simp [hNpos.ne', hz.ne']
    exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hNpos.le hz.le) (Real.sqrt_nonneg _))
  exact (Finset.sum_le_sum fun a _ ↦ hrow a).trans_eq (by simp [Finset.sum_const]; ring)

lemma sum_sum_norm_resolvent_mul_G2_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) {I0 : ℝ} (hI0 : 0 ≤ I0)
    (hI : ∀ u, ((A - z • 1)⁻¹ u u).im ≤ I0) :
    ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ *
        (‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ + ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) ≤
      2 * (N : ℝ) * I0 / z.im ^ 2 := by
  have hGsq : ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2 ≤ (N : ℝ) * I0 / z.im := by
    rw [Finset.sum_comm]; exact sum_sum_norm_sq_resolvent_le hA hz hI
  have hG2_1 : ∑ a : Fin N, ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖ ^ 2 ≤
      (N : ℝ) * I0 / z.im ^ 3 := by
    rw [Finset.sum_comm]; exact sum_sum_norm_sq_G2_le hA hz hI
  have hG2_2 : ∑ a : Fin N, ∑ k : Fin N, ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖ ^ 2 ≤
      (N : ℝ) * I0 / z.im ^ 3 := sum_sum_norm_sq_G2_le hA hz hI
  have hpair (f : Fin N → Fin N → ℝ)
      (hf : ∑ a : Fin N, ∑ k : Fin N, f a k ^ 2 ≤ (N : ℝ) * I0 / z.im ^ 3) :
      ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ * f a k ≤ (N : ℝ) * I0 / z.im ^ 2 := by
    have h1 : ∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ * f a k ≤
        ∑ a : Fin N, Real.sqrt (∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2) *
          Real.sqrt (∑ k : Fin N, f a k ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    have h2 : ∑ a : Fin N, Real.sqrt (∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2) *
          Real.sqrt (∑ k : Fin N, f a k ^ 2) ≤
        Real.sqrt (∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2) *
          Real.sqrt (∑ a : Fin N, ∑ k : Fin N, f a k ^ 2) := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun a : Fin N ↦ Real.sqrt (∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2))
        (fun a : Fin N ↦ Real.sqrt (∑ k : Fin N, f a k ^ 2))
      refine hcs.trans_eq ?_
      congr 2 <;> exact Finset.sum_congr rfl fun a _ ↦
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h3 : Real.sqrt (∑ a : Fin N, ∑ k : Fin N, ‖(A - z • 1)⁻¹ k a‖ ^ 2) *
          Real.sqrt (∑ a : Fin N, ∑ k : Fin N, f a k ^ 2) ≤
        Real.sqrt ((N : ℝ) * I0 / z.im) * Real.sqrt ((N : ℝ) * I0 / z.im ^ 3) :=
      mul_le_mul (Real.sqrt_le_sqrt hGsq) (Real.sqrt_le_sqrt hf)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h4 : Real.sqrt ((N : ℝ) * I0 / z.im) * Real.sqrt ((N : ℝ) * I0 / z.im ^ 3) =
        (N : ℝ) * I0 / z.im ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : ((N : ℝ) * I0 / z.im) * ((N : ℝ) * I0 / z.im ^ 3) =
          ((N : ℝ) * I0 / z.im ^ 2) ^ 2 := by field_simp [hz.ne']
      rw [heq, Real.sqrt_sq (by positivity)]
    exact (h1.trans h2).trans (h3.trans_eq h4)
  have h1 := hpair (fun a k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) k a‖) hG2_1
  have h2 := hpair (fun a k ↦ ‖((A - z • 1)⁻¹ * (A - z • 1)⁻¹) a k‖) hG2_2
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact (add_le_add h1 h2).trans_eq (by ring)

lemma avgMomScale_ge_summands {N : ℕ} {η M0 B0 I0 Cz : ℝ} (hη : 0 < η) (hM0 : 0 ≤ M0)
    (hCz : 0 ≤ Cz) :
    let a := (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)
    let b := M0 / Real.sqrt N
    let Ψ := avgMomScale N η M0 B0 I0 Cz
    M0 ^ 2 * (Real.sqrt (B0 * I0) / ((N : ℝ) * η)) ≤ Ψ ∧
    M0 ^ 2 * (Cz * M0 ^ 2 / (N : ℝ)) ≤ Ψ ∧
    M0 ^ 2 * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η))) ≤ Ψ ∧
    M0 ^ 2 * Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) ≤ Ψ ∧
    M0 ^ 2 * (b * Real.sqrt a) ≤ Ψ ∧
    M0 ^ 2 * (Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a))) ≤ Ψ := by
  intro a b Ψ
  have h1 : 0 ≤ Real.sqrt (B0 * I0) / ((N : ℝ) * η) :=
    div_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg N) hη.le)
  have h2 : 0 ≤ Cz * M0 ^ 2 / (N : ℝ) :=
    div_nonneg (mul_nonneg hCz (sq_nonneg M0)) (Nat.cast_nonneg N)
  have h3 : 0 ≤ (Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)) := by positivity
  have h4 : 0 ≤ Real.sqrt (a * ((Real.sqrt N)⁻¹ * Real.sqrt (I0 / ((N : ℝ) * η)))) :=
    Real.sqrt_nonneg _
  have h5 : 0 ≤ b * Real.sqrt a :=
    mul_nonneg (div_nonneg hM0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have h6 : 0 ≤ Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)) := by positivity
  dsimp only [Ψ]; rw [avgMomScale_def]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0),
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg M0)⟩

/-- Unified scale inequality covering all higher-order cumulant terms (`ℓ ≥ 2` diagonal and
`ℓ ≥ 3` off-diagonal): `M0^2 * b^m * a^j ≤ Ψ_avg^{j + 1}` whenever `2 ≤ m` and `j ≤ m + 1`. -/
lemma scale_b_pow_a_pow_le {N : ℕ} (hN : 1 ≤ N) {η M0 B0 I0 Cz : ℝ} (hη : 0 < η)
    (hM0 : 1 ≤ M0) (hB0 : 0 ≤ B0) (hCz : 1 ≤ Cz) (hM0_sq : M0 ≤ Real.sqrt N)
    (ha_le : (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η) ≤ 1)
    {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m + 1) :
    let a := (B0 + M0 / ((N : ℝ) * η)) / ((N : ℝ) * η)
    let b := M0 / Real.sqrt N
    M0 ^ 2 * b ^ m * a ^ j ≤ (avgMomScale N η M0 B0 I0 Cz) ^ (j + 1) := by
  intro a b
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  have ha_nn : 0 ≤ a := div_nonneg (add_nonneg hB0 (div_nonneg (by linarith) (by positivity)))
    (by positivity)
  have hb_nn : 0 ≤ b := div_nonneg (by linarith) hsNpos.le
  have hb_le : b ≤ 1 := (div_le_one hsNpos).mpr hM0_sq
  set Ψ := avgMomScale N η M0 B0 I0 Cz
  have hΨ_nn : 0 ≤ Ψ := avgMomScale_nonneg N hη.le (by linarith) (by linarith)
  have ⟨_, hΨ2, _, _, hΨ5, hΨ6⟩ := avgMomScale_ge_summands (N := N) (M0 := M0) (B0 := B0)
    (I0 := I0) (Cz := Cz) hη (by linarith) (by linarith)
  have hb2 : b ^ 2 = M0 ^ 2 / (N : ℝ) := by
    dsimp only [b]; rw [div_pow, Real.sq_sqrt hNpos.le]
  have hbm2 : b ^ m ≤ b ^ 2 := pow_le_pow_of_le_one hb_nn hb_le hm
  rcases j with _ | _ | _ | j'
  · rw [pow_zero, mul_one, zero_add, pow_one]
    calc M0 ^ 2 * b ^ m ≤ M0 ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hbm2 (sq_nonneg M0)
      _ = M0 ^ 2 * (M0 ^ 2 / (N : ℝ)) := by rw [hb2]
      _ ≤ M0 ^ 2 * (Cz * M0 ^ 2 / (N : ℝ)) := by
          gcongr; exact le_mul_of_one_le_left (sq_nonneg M0) hCz
      _ ≤ Ψ := hΨ2
  · rw [pow_one]
    have hsq : (M0 ^ 2 * (b * Real.sqrt a)) ^ 2 = M0 ^ 4 * b ^ 2 * a := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ha_nn]; ring
    calc M0 ^ 2 * b ^ m * a ≤ M0 ^ 2 * b ^ 2 * a := by gcongr
      _ ≤ M0 ^ 4 * b ^ 2 * a :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM0 (by norm_num)) (sq_nonneg b)) ha_nn
      _ = (M0 ^ 2 * (b * Real.sqrt a)) ^ 2 := hsq.symm
      _ ≤ Ψ ^ 2 := pow_le_pow_left₀ (by positivity) hΨ5 2
  · have hid : (M0 ^ 2 * (b * Real.sqrt a)) *
        (M0 ^ 2 * (Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)))) ^ 2 =
        M0 ^ 6 * b ^ 2 * a ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hb_nn, Real.sq_sqrt ha_nn,
        Real.sq_sqrt (Real.sqrt_nonneg a)]
      have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_nn
      calc M0 ^ 2 * (b * Real.sqrt a) * ((M0 ^ 2) ^ 2 * (b * (a * Real.sqrt a)))
          = M0 ^ 6 * b ^ 2 * (a * (Real.sqrt a * Real.sqrt a)) := by ring
        _ = M0 ^ 6 * b ^ 2 * a ^ 2 := by rw [hsqa]; ring
    calc M0 ^ 2 * b ^ m * a ^ 2 ≤ M0 ^ 2 * b ^ 2 * a ^ 2 := by gcongr
      _ ≤ M0 ^ 6 * b ^ 2 * a ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM0 (by norm_num)) (sq_nonneg b))
            (sq_nonneg a)
      _ = (M0 ^ 2 * (b * Real.sqrt a)) *
            (M0 ^ 2 * (Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)))) ^ 2 := hid.symm
      _ ≤ Ψ * Ψ ^ 2 := mul_le_mul hΨ5 (pow_le_pow_left₀ (by positivity) hΨ6 2) (by positivity) hΨ_nn
      _ = Ψ ^ 3 := by ring
  · set j := j' + 3
    have hjm1 : j - 1 ≤ m := by omega
    have hsb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg b
    have hsb_le : Real.sqrt b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb_le
    have hq_nn : 0 ≤ Real.sqrt (Real.sqrt a) := Real.sqrt_nonneg _
    have hq_le : Real.sqrt (Real.sqrt a) ≤ 1 := by
      have hsa_le : Real.sqrt a ≤ 1 := by simpa using Real.sqrt_le_sqrt ha_le
      simpa using Real.sqrt_le_sqrt hsa_le
    have hb_step : b ^ m ≤ (Real.sqrt b) ^ (j + 1) := by
      calc b ^ m ≤ b ^ (j - 1) := pow_le_pow_of_le_one hb_nn hb_le hjm1
        _ = ((Real.sqrt b) ^ 2) ^ (j - 1) := by rw [Real.sq_sqrt hb_nn]
        _ = (Real.sqrt b) ^ (2 * (j - 1)) := (pow_mul _ _ _).symm
        _ ≤ (Real.sqrt b) ^ (j + 1) := pow_le_pow_of_le_one hsb_nn hsb_le (by omega)
    have ha_step : a ^ j ≤ (Real.sqrt a * Real.sqrt (Real.sqrt a)) ^ (j + 1) := by
      have ha4 : a = Real.sqrt (Real.sqrt a) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg a),
          Real.sq_sqrt ha_nn]
      have ha3 : Real.sqrt a * Real.sqrt (Real.sqrt a) = Real.sqrt (Real.sqrt a) ^ 3 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt (Real.sqrt_nonneg a)]
      calc a ^ j = (Real.sqrt (Real.sqrt a) ^ 4) ^ j := by rw [← ha4]
        _ = Real.sqrt (Real.sqrt a) ^ (4 * j) := (pow_mul _ _ _).symm
        _ ≤ Real.sqrt (Real.sqrt a) ^ (3 * (j + 1)) :=
            pow_le_pow_of_le_one hq_nn hq_le (by omega)
        _ = (Real.sqrt (Real.sqrt a) ^ 3) ^ (j + 1) := pow_mul _ _ _
        _ = (Real.sqrt a * Real.sqrt (Real.sqrt a)) ^ (j + 1) := by rw [← ha3]
    have hM_step : M0 ^ 2 ≤ (M0 ^ 2) ^ (j + 1) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hM0 (by omega)
    calc M0 ^ 2 * b ^ m * a ^ j
        ≤ (M0 ^ 2) ^ (j + 1) * (Real.sqrt b) ^ (j + 1) *
            (Real.sqrt a * Real.sqrt (Real.sqrt a)) ^ (j + 1) := by gcongr
      _ = (M0 ^ 2 * (Real.sqrt b * (Real.sqrt a * Real.sqrt (Real.sqrt a)))) ^ (j + 1) := by
          rw [mul_pow, mul_pow]; ring
      _ ≤ Ψ ^ (j + 1) := pow_le_pow_left₀ (by positivity) hΨ6 (j + 1)

end AvgScaleHelpers

/-! ### Section 2: Product Test Function, Smoothness, and Uniform Derivative Bounds -/
section AvgTestFunction

variable {N : ℕ}

/-- Single factor in the `2p`-fold product test function `G_{ka} * R̄^{p-1} * (R̄*)^{p}`. -/
def avgFactor (z : ℂ) (a k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  if i.1 = 0 then (hermPart Y - z • 1)⁻¹ k a
  else if i.1 < p then avgResidual (hermPart Y) z
  else star (avgResidual (hermPart Y) z)

theorem avgFactor_def (z : ℂ) (a k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    avgFactor z a k p i Y =
      if i.1 = 0 then (hermPart Y - z • 1)⁻¹ k a
      else if i.1 < p then avgResidual (hermPart Y) z
      else star (avgResidual (hermPart Y) z) := by rfl

/-- The `Q`-power `R̄^{p-1} * (R̄*)^{p}` multiplying `avgResidual` to produce `‖R̄‖^{2p}`. -/
def avgPowQ (z : ℂ) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∏ i : Fin (2 * p - 1),
    if i.1 + 1 < p then avgResidual (hermPart Y) z
    else star (avgResidual (hermPart Y) z)

theorem avgPowQ_def (z : ℂ) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    avgPowQ z p Y = ∏ i : Fin (2 * p - 1),
      if i.1 + 1 < p then avgResidual (hermPart Y) z
      else star (avgResidual (hermPart Y) z) := by rfl

/-- Stein test function `G_{ka}(Y) * Q(Y)` for the averaged semicircle moment closure. -/
def avgMulQ (z : ℂ) (a k : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  (hermPart Y - z • 1)⁻¹ k a * avgPowQ z p Y

theorem avgMulQ_def (z : ℂ) (a k : Fin N) (p : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) :
    avgMulQ z a k p Y = (hermPart Y - z • 1)⁻¹ k a * avgPowQ z p Y := by rfl

lemma avgMulQ_eq_prod {z : ℂ} {a k : Fin N} {p : ℕ} (hp : 1 ≤ p)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    avgMulQ z a k p Y = ∏ i : Fin (2 * p), avgFactor z a k p i Y := by
  have h2p : 2 * p = (2 * p - 1) + 1 := by omega
  let e : Fin (2 * p) ≃ Fin ((2 * p - 1) + 1) := finCongr h2p
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_succ]
  simp only [e, finCongr_symm, finCongr_apply, avgMulQ, avgPowQ, avgFactor, Fin.val_cast,
    Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]

lemma avgResidual_mul_avgPowQ {z : ℂ} {p : ℕ} (hp : 1 ≤ p) (Y : Matrix (Fin N) (Fin N) ℂ) :
    avgResidual (hermPart Y) z * avgPowQ z p Y =
      ((‖avgResidual (hermPart Y) z‖ ^ (2 * p) : ℝ) : ℂ) := by
  set R := avgResidual (hermPart Y) z
  have hcard1 : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p).card = p - 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p) =
        (Finset.univ : Finset (Fin (p - 1))).image (fun j ↦ ⟨j.1, by omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, by omega⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by
        have hlt := j.isLt; subst hj; dsimp; omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by simpa using h)),
      Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.univ.filter fun i : Fin (2 * p - 1) ↦ ¬(i.1 + 1 < p)).card = p := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * p - 1)))) (p := fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p)
    rw [hcard1, Finset.card_univ, Fintype.card_fin] at htot; omega
  have hQ : avgPowQ z p Y = R ^ (p - 1) * (star R) ^ p := by
    rw [avgPowQ, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p)]
    have hL : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ i.1 + 1 < p),
        (if i.1 + 1 < p then R else star R) = R ^ (p - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ R) fun i hi ↦ by
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte], Finset.prod_const, hcard1]
    have hR : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * p - 1) ↦ ¬(i.1 + 1 < p)),
        (if i.1 + 1 < p then R else star R) = (star R) ^ p := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ star R) fun i hi ↦ by
        simp only [(Finset.mem_filter.mp hi).2, ↓reduceIte], Finset.prod_const, hcard2]
    exact congrArg₂ (· * ·) hL hR
  rw [hQ, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp, ← mul_pow, Complex.star_def,
    Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 p]

@[simp]
lemma norm_avgPowQ {z : ℂ} {p : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    ‖avgPowQ z p Y‖ = ‖avgResidual (hermPart Y) z‖ ^ (2 * p - 1) := by
  rw [avgPowQ, norm_prod]
  have hcongr (i : Fin (2 * p - 1)) :
      ‖if i.1 + 1 < p then avgResidual (hermPart Y) z
        else star (avgResidual (hermPart Y) z)‖ = ‖avgResidual (hermPart Y) z‖ := by
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun i _ ↦ hcongr i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

lemma contDiff_avgFactor {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (a k : Fin N) (p : ℕ) (i : Fin (2 * p))
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ avgFactor z a k p i (hermPart Y + t • B)) := by
  have hh (t : ℝ) : hermPart (hermPart Y + t • B) = hermPart Y + t • B :=
    hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [avgFactor, hh]
  split_ifs
  · simpa [Matrix.perturbedResolvent_def] using
      Matrix.contDiff_perturbedResolvent_apply (isHermitian_hermPart Y) hB hz k a
  · exact contDiff_avgResidual (isHermitian_hermPart Y) hB hz
  · exact (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp
      (contDiff_avgResidual (isHermitian_hermPart Y) hB hz)

lemma contDiff_avgMulQ {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (a k : Fin N) {p : ℕ} (hp : 1 ≤ p)
    (Y : Matrix (Fin N) (Fin N) ℂ) (L : ℕ) :
    ContDiff ℝ (L : ℕ∞) (fun t : ℝ ↦ avgMulQ z a k p (hermPart Y + t • B)) := by
  have heq : (fun t : ℝ ↦ avgMulQ z a k p (hermPart Y + t • B)) =
      fun t ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (hermPart Y + t • B) :=
    funext fun t ↦ avgMulQ_eq_prod hp _
  rw [heq]
  exact (contDiff_prod fun i _ ↦ contDiff_avgFactor hB hz a k p i Y).of_le
    (by norm_cast; exact le_top)

private lemma continuous_iteratedDeriv_avgFactor_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a k : Fin N) (p : ℕ)
    (i : Fin (2 * p)) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ avgFactor z a k p i (hermPart Y + t • B)) 0) := by
  have hh (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      hermPart (hermPart Y + t • B) = hermPart Y + t • B :=
    hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [avgFactor, hh]
  split_ifs
  · exact continuous_iteratedDeriv_resolvent_apply_zero hB hz ℓ k a
  · exact continuous_iteratedDeriv_avgResidual_zero hB hz ℓ
  · have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
        iteratedDeriv ℓ (fun t : ℝ ↦ star (avgResidual (hermPart Y + t • B) z)) 0) =
        fun Y ↦ star (iteratedDeriv ℓ
          (fun t : ℝ ↦ avgResidual (hermPart Y + t • B) z) 0) :=
      funext fun Y ↦ iteratedDeriv_star
        ((contDiff_avgResidual (isHermitian_hermPart Y) hB hz).of_le (by norm_cast; exact le_top))
    rw [heq]
    exact Complex.continuous_conj.comp (continuous_iteratedDeriv_avgResidual_zero hB hz ℓ)

lemma continuous_iteratedDeriv_avgMulQ_zero {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a k : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    Continuous (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (hermPart Y + t • B)) 0) := by
  have heq : (fun Y : Matrix (Fin N) (Fin N) ℂ ↦
      iteratedDeriv ℓ (fun t : ℝ ↦ avgMulQ z a k p (hermPart Y + t • B)) 0) =
      fun Y ↦ ∑ σ : Fin ℓ → Fin (2 * p),
        ∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun t : ℝ ↦ avgFactor z a k p i (hermPart Y + t • B)) 0 := by
    funext Y
    have hprod : (fun t : ℝ ↦ avgMulQ z a k p (hermPart Y + t • B)) =
        fun t ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (hermPart Y + t • B) :=
      funext fun t ↦ avgMulQ_eq_prod hp _
    rw [hprod]
    exact iteratedDeriv_finset_prod ℓ (fun i ↦
      (contDiff_avgFactor hB hz a k p i Y).of_le (by norm_cast; exact le_top)) 0
  rw [heq]
  exact continuous_finsetSum Finset.univ fun σ _ ↦ continuous_finsetProd Finset.univ fun i _ ↦
    continuous_iteratedDeriv_avgFactor_zero hB hz a k p i _

/-- Uniform derivative bound on `avgMulQ` along an arbitrary Hermitian direction `B`. -/
lemma exists_bound_iteratedDeriv_avgMulQ {B : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (a k : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    ∃ K, ∀ Y (t : ℝ),
      ‖iteratedDeriv ℓ (fun u : ℝ ↦ avgMulQ z a k p (hermPart Y + u • B)) t‖ ≤ K := by
  let gB (m : ℕ) : ℝ := (m.factorial : ℝ) * ‖B‖ ^ m * |z.im|⁻¹ ^ (m + 1)
  have htr_bd (m : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      ‖iteratedDeriv m (fun s : ℝ ↦ normTrace (hermPart Y + s • B) z) t‖ ≤ gB m := by
    have heq : (fun s : ℝ ↦ normTrace (hermPart Y + s • B) z) =
        Matrix.perturbedResolventTrace (hermPart Y) B z := funext fun s ↦ by
      simp [normTrace_def, Matrix.perturbedResolventTrace_def, Matrix.perturbedResolvent_def]
    rw [heq]
    exact Matrix.norm_iteratedDeriv_perturbedResolventTrace_le (isHermitian_hermPart Y) hB hz m t
  let cR (m : ℕ) : ℝ :=
    (∑ σ : Fin m → Fin 2, gB (Finset.univ.filter fun u ↦ σ u = 0).card *
      gB (Finset.univ.filter fun u ↦ σ u = 1).card) + ‖z‖ * gB m + (if m = 0 then 1 else 0)
  have hR_bd (m : ℕ) (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
      ‖iteratedDeriv m (fun s : ℝ ↦ avgResidual (hermPart Y + s • B) z) t‖ ≤ cR m := by
    let mt : ℝ → ℂ := fun s ↦ normTrace (hermPart Y + s • B) z
    have hmt : ContDiff ℝ (m : ℕ∞) mt :=
      (contDiff_normTrace (isHermitian_hermPart Y) hB hz).of_le (by norm_cast; exact le_top)
    have hfn : (fun s : ℝ ↦ avgResidual (hermPart Y + s • B) z) =
        fun s ↦ (mt s * mt s + z * mt s) + (1 : ℂ) := funext fun s ↦ avgResidual_def _ _
    rw [hfn]
    have h1 := iteratedDeriv_add (n := m) (x := t) (f := fun s ↦ mt s * mt s + z * mt s)
      (g := fun _ : ℝ ↦ (1 : ℂ)) ((hmt.mul hmt).add (contDiff_const.mul hmt)).contDiffAt
      contDiffAt_const
    have h2 := iteratedDeriv_add (n := m) (x := t) (f := fun s ↦ mt s * mt s)
      (g := fun s ↦ z * mt s) (hmt.mul hmt).contDiffAt (contDiff_const.mul hmt).contDiffAt
    change ‖iteratedDeriv m ((fun s ↦ mt s * mt s + z * mt s) + fun _ ↦ (1 : ℂ)) t‖ ≤ cR m
    rw [h1]
    change ‖iteratedDeriv m ((fun s ↦ mt s * mt s) + fun s ↦ z * mt s) t +
      iteratedDeriv m (fun _ : ℝ ↦ (1 : ℂ)) t‖ ≤ cR m
    rw [h2, iteratedDeriv_const_mul z hmt.contDiffAt]
    have hprod : iteratedDeriv m (fun s ↦ mt s * mt s) t =
        ∑ σ : Fin m → Fin 2,
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 0).card mt t *
          iteratedDeriv (Finset.univ.filter fun u ↦ σ u = 1).card mt t := by
      let h : Fin 2 → ℝ → ℂ := ![mt, mt]
      have hpr : (fun s ↦ mt s * mt s) = fun s ↦ ∏ r : Fin 2, h r s :=
        funext fun s ↦ by simp [h, Fin.prod_univ_two]
      rw [hpr, iteratedDeriv_finset_prod m (fun r ↦ by fin_cases r <;> exact hmt) t]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp [h, Fin.prod_univ_two]
    have hconst_n : ‖iteratedDeriv m (fun _ : ℝ ↦ (1 : ℂ)) t‖ ≤ if m = 0 then 1 else 0 := by
      rcases m with _ | m' <;> simp [iteratedDeriv_const]
    refine (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hconst_n)
    · rw [hprod]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (htr_bd _ Y t) (htr_bd _ Y t) (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (htr_bd m Y t) (norm_nonneg z)
  let cF (i : Fin (2 * p)) (m : ℕ) : ℝ := if i.1 = 0 then gB m else cR m
  refine ⟨∑ σ : Fin ℓ → Fin (2 * p),
      ∏ i : Fin (2 * p), cF i (Finset.univ.filter fun u ↦ σ u = i).card, fun Y t ↦ ?_⟩
  have hprod : (fun s : ℝ ↦ avgMulQ z a k p (hermPart Y + s • B)) =
      fun s ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (hermPart Y + s • B) :=
    funext fun s ↦ avgMulQ_eq_prod hp _
  rw [hprod, iteratedDeriv_finset_prod ℓ (fun i ↦
    (contDiff_avgFactor hB hz a k p i Y).of_le (by norm_cast; exact le_top)) t]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have hh (s : ℝ) : hermPart (hermPart Y + s • B) = hermPart Y + s • B :=
    hermPart_eq_self ((isHermitian_hermPart Y).add (hB.smul (by simp [IsSelfAdjoint])))
  simp only [avgFactor, hh, cF]
  split_ifs with hi0
  · simpa [gB, Matrix.perturbedResolvent_def, inv_pow] using
      Matrix.norm_iteratedDeriv_perturbedResolvent_apply_le (isHermitian_hermPart Y) hB hz _ t k a
  · exact hR_bd _ Y t
  · rw [iteratedDeriv_star ((contDiff_avgResidual (isHermitian_hermPart Y) hB hz).of_le
      (by norm_cast; exact le_top)), norm_star]
    exact hR_bd _ Y t

/-- Uniform `ℓ`-th derivative bound for `avgMulQ` along a unit rank-2 Hermitian `B`. -/
lemma norm_iteratedDeriv_avgMulQ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    {u0 v0 : Fin N} {M Cz : ℝ} (hM : 1 ≤ M) (hCz : ‖z‖ ≤ Cz)
    (hsupp : ∀ p q, (p ≠ u0 ∨ q ≠ v0) → (p ≠ v0 ∨ q ≠ u0) → B p q = 0)
    (hB1 : ‖B u0 v0‖ ≤ 1) (hB2 : ‖B v0 u0‖ ≤ 1) (t : ℝ)
    (hGt : ∀ p q, ‖(A + t • B - z • 1)⁻¹ p q‖ ≤ M) (a k : Fin N) {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    ‖iteratedDeriv ℓ (fun s : ℝ ↦ avgMulQ z a k p (A + s • B)) t‖ ≤
      (2 * p : ℝ) ^ ℓ * (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p - 1) *
        (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
  have hCz_nn : 0 ≤ Cz := (norm_nonneg z).trans hCz
  have hprod : (fun s : ℝ ↦ avgMulQ z a k p (A + s • B)) =
      fun s ↦ ∏ i : Fin (2 * p), avgFactor z a k p i (A + s • B) :=
    funext fun s ↦ avgMulQ_eq_prod hp _
  have hcd (i : Fin (2 * p)) :
      ContDiff ℝ (ℓ : ℕ∞) (fun s : ℝ ↦ avgFactor z a k p i (A + s • B)) := by
    simpa only [hermPart_eq_self hA] using
      (contDiff_avgFactor hB hz.ne' a k p i A).of_le (by norm_cast; exact le_top)
  have hR_bd (d : ℕ) :
      ‖iteratedDeriv d (fun s : ℝ ↦ avgResidual (A + s • B) z) t‖ ≤
        6 * (d.factorial : ℝ) * 4 ^ d * (Cz + M) * M ^ (d + 1) := by
    have hm_le : ‖normTrace (A + t • B) z‖ ≤ M :=
      norm_normTrace_le_of_entry_bound (by linarith) hGt
    rcases d with _ | m
    · rw [iteratedDeriv_zero, avgResidual_def]
      have h1 : ‖normTrace (A + t • B) z * normTrace (A + t • B) z‖ ≤ M * M := by
        rw [norm_mul]; exact mul_le_mul hm_le hm_le (norm_nonneg _) (by linarith)
      have h2 : ‖z * normTrace (A + t • B) z‖ ≤ Cz * M := by
        rw [norm_mul]; exact mul_le_mul hCz hm_le (norm_nonneg _) hCz_nn
      calc ‖normTrace (A + t • B) z * normTrace (A + t • B) z + z * normTrace (A + t • B) z + 1‖
          ≤ ‖normTrace (A + t • B) z * normTrace (A + t • B) z‖ +
              ‖z * normTrace (A + t • B) z‖ + ‖(1 : ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ M * M + Cz * M + 1 := by rw [norm_one]; linarith
        _ ≤ 6 * ((0 : ℕ).factorial : ℝ) * 4 ^ 0 * (Cz + M) * M ^ (0 + 1) := by simp; nlinarith
    · have hB0t : ‖2 * normTrace (A + t • B) z + z‖ ≤ 2 * M + Cz := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hCz)
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
      have hbd := norm_iteratedDeriv_avgResidual_succ_le hA hB hz hNη hM (by linarith)
        hsupp hB1 hB2 m t hGt hB0t
      have hdiv1 : M / ((N : ℝ) * z.im) ≤ M := div_le_self (by linarith) hNη
      have hdiv2 : 2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) *
          (2 * M + Cz + M / ((N : ℝ) * z.im)) * M ^ (m + 1) / ((N : ℝ) * z.im) ≤
          2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (2 * M + Cz + M) * M ^ (m + 1) := by
        refine (div_le_self (by positivity) hNη).trans ?_; gcongr
      have hM_up : M ^ (m + 1) ≤ M ^ (m + 2) := pow_le_pow_right₀ hM (by omega)
      have h3 : 2 * M + Cz + M ≤ 3 * (Cz + M) := by linarith
      calc ‖iteratedDeriv (m + 1) (fun s : ℝ ↦ avgResidual (A + s • B) z) t‖
          ≤ 2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (2 * M + Cz + M) * M ^ (m + 1) :=
            hbd.trans hdiv2
        _ ≤ 2 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (3 * (Cz + M)) * M ^ (m + 2) := by gcongr
        _ = 6 * ((m + 1).factorial : ℝ) * 4 ^ (m + 1) * (Cz + M) * M ^ (m + 1 + 1) := by ring
  have hfac_bd (i : Fin (2 * p)) (c : ℕ) :
      ‖iteratedDeriv c (fun s : ℝ ↦ avgFactor z a k p i (A + s • B)) t‖ ≤
        (if i.1 = 0 then (c.factorial : ℝ) * 4 ^ c * M ^ (c + 1)
         else 6 * (c.factorial : ℝ) * 4 ^ c * (Cz + M) * M ^ (c + 1)) := by
    have hh (s : ℝ) : hermPart (A + s • B) = A + s • B :=
      hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
    simp only [avgFactor, hh]
    split_ifs with hi0
    · exact (norm_iteratedDeriv_resolvent_apply_le_of_entry_bound hA hB hz.ne' (by linarith)
        hsupp hB1 hB2 c t hGt k a).trans (by gcongr; norm_num)
    · exact hR_bd c
    · rw [iteratedDeriv_star ((contDiff_avgResidual hA hB hz.ne').of_le
        (by norm_cast; exact le_top)), norm_star]
      exact hR_bd c
  rw [hprod, iteratedDeriv_finset_prod ℓ hcd t]
  have hterm (σ : Fin ℓ → Fin (2 * p)) :
      ‖∏ i : Fin (2 * p), iteratedDeriv (Finset.univ.filter fun u ↦ σ u = i).card
          (fun s : ℝ ↦ avgFactor z a k p i (A + s • B)) t‖ ≤
        (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) * M ^ (ℓ + 2 * p) := by
    let c : Fin (2 * p) → ℕ := fun i ↦ (Finset.univ.filter fun u : Fin ℓ ↦ σ u = i).card
    have hsum_c : ∑ i : Fin (2 * p), c i = ℓ := by
      have := Finset.card_eq_sum_card_fiberwise (f := σ) (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (2 * p)))) (fun _ _ ↦ Finset.mem_univ _)
      simpa [c] using this.symm
    let i0 : Fin (2 * p) := ⟨0, by omega⟩
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hfac_bd i (c i)).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0,
        (if i.1 = 0 then ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1)
         else 6 * ((c i).factorial : ℝ) * 4 ^ (c i) * (Cz + M) * M ^ (c i + 1)) =
        (6 * (Cz + M)) ^ (2 * p - 1) *
          ∏ i ∈ Finset.univ.erase i0, ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by
        have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
        simp only [hne, ↓reduceIte]; exact show _ = (6 * (Cz + M)) *
          (((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1)) by ring,
        Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hfull := Finset.mul_prod_erase Finset.univ
      (fun i : Fin (2 * p) ↦ ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1))
      (Finset.mem_univ i0)
    have hfac : (∏ i : Fin (2 * p), ((c i).factorial : ℝ)) ≤ (ℓ.factorial : ℝ) := by
      rw [← Nat.cast_prod, ← hsum_c]; exact_mod_cast prod_factorial_le_factorial_sum Finset.univ c
    have h4p : (∏ i : Fin (2 * p), (4 : ℝ) ^ (c i)) = 4 ^ ℓ := by
      rw [Finset.prod_pow_eq_pow_sum, hsum_c]
    have hMp : (∏ i : Fin (2 * p), M ^ (c i + 1)) = M ^ (ℓ + 2 * p) := by
      rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum_c, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    simp only [i0, ↓reduceIte, hrest]
    have hrecomb : ((c i0).factorial : ℝ) * 4 ^ (c i0) * M ^ (c i0 + 1) *
        ((6 * (Cz + M)) ^ (2 * p - 1) *
          ∏ i ∈ Finset.univ.erase i0, ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1)) =
        6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) *
          (∏ i : Fin (2 * p), ((c i).factorial : ℝ)) * 4 ^ ℓ * M ^ (ℓ + 2 * p) := by
      rw [mul_pow, ← h4p, ← hMp]
      calc _ = 6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) *
            (((c i0).factorial : ℝ) * 4 ^ (c i0) * M ^ (c i0 + 1) *
              ∏ i ∈ Finset.univ.erase i0, ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1)) := by
              ring
        _ = 6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) *
            ∏ i : Fin (2 * p), ((c i).factorial : ℝ) * 4 ^ (c i) * M ^ (c i + 1) := by rw [hfull]
        _ = _ := by simp only [Finset.prod_mul_distrib]; ring
    rw [hrecomb]
    calc _ ≤ 6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) * (ℓ.factorial : ℝ) * 4 ^ ℓ *
            M ^ (ℓ + 2 * p) := by gcongr
      _ = _ := by ring
  calc ‖∑ σ : Fin ℓ → Fin (2 * p), _‖
      ≤ ∑ σ : Fin ℓ → Fin (2 * p), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin ℓ → Fin (2 * p),
          (ℓ.factorial : ℝ) * 4 ^ ℓ * 6 ^ (2 * p - 1) * (Cz + M) ^ (2 * p - 1) *
            M ^ (ℓ + 2 * p) := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

lemma norm_deriv_avgPowQ_le {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (p : ℕ) :
    ‖deriv (fun t : ℝ ↦ avgPowQ z p (A + t • B)) 0‖ ≤
      (2 * p : ℝ) * ‖avgResidual A z‖ ^ (2 * p - 2) *
        ‖deriv (fun t : ℝ ↦ avgResidual (A + t • B) z) 0‖ := by
  have hh (t : ℝ) : hermPart (A + t • B) = A + t • B :=
    hermPart_eq_self (hA.add (hB.smul (by simp [IsSelfAdjoint])))
  let qf : Fin (2 * p - 1) → ℝ → ℂ := fun i t ↦
    if i.1 + 1 < p then avgResidual (A + t • B) z else star (avgResidual (A + t • B) z)
  have hcd (i : Fin (2 * p - 1)) : DifferentiableAt ℝ (qf i) 0 := by
    dsimp only [qf]
    split_ifs
    · exact ((contDiff_avgResidual hA hB hz).differentiable (by simp)).differentiableAt
    · exact (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp
        (contDiff_avgResidual hA hB hz)).differentiable (by simp)).differentiableAt
  have heq : (fun t : ℝ ↦ avgPowQ z p (A + t • B)) = fun t ↦ ∏ i : Fin (2 * p - 1), qf i t :=
    funext fun t ↦ by simp only [avgPowQ, hh, qf]
  rw [heq, deriv_fun_finsetProd fun i _ ↦ hcd i]
  refine (norm_sum_le _ _).trans ?_
  have hterm (i : Fin (2 * p - 1)) :
      ‖(∏ j ∈ Finset.univ.erase i, qf j 0) * deriv (qf i) 0‖ ≤
        ‖avgResidual A z‖ ^ (2 * p - 2) * ‖deriv (fun t : ℝ ↦ avgResidual (A + t • B) z) 0‖ := by
    rw [norm_mul, norm_prod]
    have hp1 : ∏ j ∈ Finset.univ.erase i, ‖qf j 0‖ = ‖avgResidual A z‖ ^ (2 * p - 2) := by
      have hcongr (j : Fin (2 * p - 1)) (_ : j ∈ Finset.univ.erase i) :
          ‖qf j 0‖ = ‖avgResidual A z‖ := by
        dsimp only [qf]; simp only [zero_smul, add_zero]; split_ifs <;> simp
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      congr 1
    have hd1 : ‖deriv (qf i) 0‖ = ‖deriv (fun t : ℝ ↦ avgResidual (A + t • B) z) 0‖ := by
      dsimp only [qf]; split_ifs
      · rfl
      · rw [← iteratedDeriv_one, iteratedDeriv_star
          ((contDiff_avgResidual hA hB hz).of_le (by norm_cast)),
          norm_star, iteratedDeriv_one]
    rw [hp1, hd1]
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hle : ((2 * p - 1 : ℕ) : ℝ) ≤ (2 * p : ℝ) := by exact_mod_cast Nat.sub_le (2 * p) 1
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)

end AvgTestFunction

end ProbabilityTheory
