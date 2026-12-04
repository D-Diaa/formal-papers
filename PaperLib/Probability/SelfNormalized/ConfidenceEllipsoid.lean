module

public import PaperLib.Probability.SelfNormalized.EllipticalPotential
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Self-Normalized Confidence Ellipsoids for Regularized Linear Regression

Extends `PaperLib.Probability.SelfNormalized.PredictableDesign` and
`PaperLib.Probability.SelfNormalized.EllipticalPotential` to formalize the anytime-valid and
finite-horizon ridge-regression confidence ellipsoid theorem of Abbasi-Yadkori–Pál–Szepesvári
(2011, Theorem 2) in `EuclideanSpace ℝ ι`:

1. **Primal matrix-induced quadratic form & Loewner duality**:
   `ProbabilityTheory.selfNormPrimalNormSq`, weighted & dual Cauchy–Schwarz inequalities,
   triangle inequalities, and Loewner order reversal
   `ProbabilityTheory.selfNormDesignNormSq_le_of_sub_posSemidef`.
2. **Regularized ridge estimator & exact error decomposition**:
   `ProbabilityTheory.selfNormRidgeTarget`, `ProbabilityTheory.selfNormRidgeEstimate`,
   `ProbabilityTheory.selfNormDesignMatrix_toEuclideanLin_ridgeEstimate_sub`, and deterministic
   ellipsoid and prediction bounds.
3. **Confidence radius & Theorem 2 (confidence ellipsoids)**:
   `ProbabilityTheory.selfNormConfidenceRadius`, universal `1 - δ` good-event bound
   `ProbabilityTheory.one_sub_le_measureReal_forall_selfNormRidge_le`, anytime-valid and
   finite-horizon tail bounds (`ProbabilityTheory.measureReal_exists_selfNormRidge_gt_le`,
   `ge_le`), and scalar-regularized `λ I` specializations.
4. **Non-vacuity & sharpness witnesses**: a nontrivial `Fin 2` witness on `Bool` with strictly
   positive prediction error inside the confidence ellipsoid, and a counterexample showing failure
   when conditional sub-Gaussianity fails.
-/

public section

open Finset Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Primal quadratic form, Cauchy–Schwarz, and Loewner inverse monotonicity -/

private lemma posDef_of_sub_posSemidef {ι : Type*} {A B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hAB : (A - B).PosSemidef) : A.PosDef := by
  simpa only [add_sub_cancel] using hB.add_posSemidef hAB

private lemma posSemidef_vecMulVec_self_real' {ι : Type*} (a : ι → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star a

private lemma selfNormDesignMatrix_sub_posSemidef {Ω ι : Type*} {V : Matrix ι ι ℝ}
    (X : ℕ → Ω → EuclideanSpace ℝ ι) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    (selfNormDesignMatrix V X n ω - selfNormDesignMatrix V X m ω).PosSemidef := by
  have hsum : selfNormDesignMatrix V X n ω - selfNormDesignMatrix V X m ω =
      ∑ k ∈ Finset.range (n - m), Matrix.vecMulVec (X (m + k) ω).ofLp (X (m + k) ω).ofLp := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    simp only [selfNormDesignMatrix_def, Finset.sum_range_add, Nat.add_sub_cancel_left]; abel
  rw [hsum]
  exact Matrix.posSemidef_sum _ fun k _ ↦ posSemidef_vecMulVec_self_real' (X (m + k) ω).ofLp

section PrimalMetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Primal matrix-induced quadratic form:
`selfNormPrimalNormSq A v = ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
noncomputable def selfNormPrimalNormSq (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ⟪v, A.toEuclideanLin v⟫_ℝ

/-- Definitional expansion of `selfNormPrimalNormSq`. -/
theorem selfNormPrimalNormSq_def (A : Matrix ι ι ℝ) :
    selfNormPrimalNormSq A = fun v ↦ ⟪v, A.toEuclideanLin v⟫_ℝ := by rfl

/-- Pointwise evaluation of `selfNormPrimalNormSq`. -/
@[simp, grind =] theorem selfNormPrimalNormSq_apply (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : selfNormPrimalNormSq A v = ⟪v, A.toEuclideanLin v⟫_ℝ := by rfl

/-- Coordinate dot-product formula for `selfNormPrimalNormSq`. -/
theorem selfNormPrimalNormSq_eq_dotProduct (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormPrimalNormSq A v = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
  rw [selfNormPrimalNormSq_apply, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

/-- At `v = 0`, `selfNormPrimalNormSq A 0 = 0`. -/
theorem selfNormPrimalNormSq_zero (A : Matrix ι ι ℝ) : selfNormPrimalNormSq A 0 = 0 := by simp

/-- Symmetry under negation: `selfNormPrimalNormSq A (-v) = selfNormPrimalNormSq A v`. -/
theorem selfNormPrimalNormSq_neg (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormPrimalNormSq A (-v) = selfNormPrimalNormSq A v := by simp [selfNormPrimalNormSq_apply]

/-- Quadratic scaling: `selfNormPrimalNormSq A (c • v) = c ^ 2 * selfNormPrimalNormSq A v`. -/
theorem selfNormPrimalNormSq_smul (A : Matrix ι ι ℝ) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormPrimalNormSq A (c • v) = c ^ 2 * selfNormPrimalNormSq A v := by
  simp only [selfNormPrimalNormSq_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Nonnegativity of `selfNormPrimalNormSq A v` for positive-semidefinite `A`. -/
theorem selfNormPrimalNormSq_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ selfNormPrimalNormSq A v := by
  rw [selfNormPrimalNormSq_eq_dotProduct]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg v.ofLp

/-- Dual-primal identification: `selfNormPrimalNormSq A⁻¹ v = selfNormDesignNormSq A v`. -/
theorem selfNormPrimalNormSq_inv_eq_selfNormDesignNormSq (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : selfNormPrimalNormSq A⁻¹ v = selfNormDesignNormSq A v := by
  rw [selfNormPrimalNormSq_apply, selfNormDesignNormSq_def]

/-- For scalar matrix `lam • 1`, `selfNormPrimalNormSq (lam • 1) v = lam * ‖v‖ ^ 2`. -/
theorem selfNormPrimalNormSq_smul_one (lam : ℝ) (v : EuclideanSpace ℝ ι) :
    selfNormPrimalNormSq (lam • (1 : Matrix ι ι ℝ)) v = lam * ‖v‖ ^ 2 := by
  rw [selfNormPrimalNormSq_apply, ← Matrix.toEuclideanCLM_apply, map_smul, map_one, smul_apply,
    one_apply_eq_self, real_inner_smul_right, real_inner_self_eq_norm_sq]

private lemma inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin u⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM,
    ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, show Aᵀ = A from by simpa using hA.eq, dotProduct_comm]

private lemma toEuclideanLin_inv_cancel {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
  exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hA.det_pos.ne' v

private lemma inv_toEuclideanLin_cancel {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) : A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  have h := (Matrix.toEuclideanCLE A hA.det_pos.ne').symm_apply_apply v
  rwa [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] at h

/-- Primal-to-dual evaluation for positive-definite `A`:
`selfNormPrimalNormSq A (A⁻¹.toEuclideanLin v) = selfNormDesignNormSq A v`. -/
theorem selfNormPrimalNormSq_inv_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    selfNormPrimalNormSq A (A⁻¹.toEuclideanLin v) = selfNormDesignNormSq A v := by
  rw [selfNormPrimalNormSq_apply, toEuclideanLin_inv_cancel hA, real_inner_comm,
    selfNormDesignNormSq_def]

/-- Dual-to-primal evaluation for positive-definite `A`:
`selfNormDesignNormSq A (A.toEuclideanLin v) = selfNormPrimalNormSq A v`. -/
theorem selfNormDesignNormSq_toEuclideanLin {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq A (A.toEuclideanLin v) = selfNormPrimalNormSq A v := by
  rw [selfNormDesignNormSq_def, inv_toEuclideanLin_cancel hA, real_inner_comm,
    selfNormPrimalNormSq_apply]

/-- **Weighted Cauchy–Schwarz inequality** for a positive-semidefinite matrix `A`:
`|⟪u, A.toEuclideanLin v⟫_ℝ| ≤ √(selfNormPrimalNormSq A u) * √(selfNormPrimalNormSq A v)`. -/
theorem abs_inner_toEuclideanLin_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    |⟪u, A.toEuclideanLin v⟫_ℝ| ≤
      Real.sqrt (selfNormPrimalNormSq A u) * Real.sqrt (selfNormPrimalNormSq A v) := by
  set a := selfNormPrimalNormSq A u; set b := ⟪u, A.toEuclideanLin v⟫_ℝ
  set c := selfNormPrimalNormSq A v
  have hquad : ∀ t : ℝ, 0 ≤ c * (t * t) + (2 * b) * t + a := fun t ↦ by
    have hnn := selfNormPrimalNormSq_nonneg hA (u + t • v)
    have hlin : selfNormPrimalNormSq A (u + t • v) = c * (t * t) + (2 * b) * t + a := by
      rw [selfNormPrimalNormSq_apply, map_add, map_smul, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, inner_toEuclideanLin_symm hA.isHermitian v u,
        ← selfNormPrimalNormSq_apply A u, ← selfNormPrimalNormSq_apply A v]
      dsimp only [a, b, c]; ring
    linarith
  have hdisc : discrim c (2 * b) a ≤ 0 := discrim_le_zero hquad
  rw [discrim] at hdisc
  calc |b| = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (a * c) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt a * Real.sqrt c := Real.sqrt_mul (selfNormPrimalNormSq_nonneg hA u) c

/-- **Dual Cauchy–Schwarz inequality** for a positive-definite matrix `A`:
`|⟪u, v⟫_ℝ| ≤ √(selfNormDesignNormSq A u) * √(selfNormPrimalNormSq A v)`. -/
theorem abs_inner_le_sqrt_selfNormDesignNormSq_mul_sqrt_selfNormPrimalNormSq
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (u v : EuclideanSpace ℝ ι) :
    |⟪u, v⟫_ℝ| ≤ Real.sqrt (selfNormDesignNormSq A u) * Real.sqrt (selfNormPrimalNormSq A v) := by
  have heq : ⟪u, v⟫_ℝ = ⟪A⁻¹.toEuclideanLin u, A.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hA.isHermitian, toEuclideanLin_inv_cancel hA, real_inner_comm]
  rw [heq, ← selfNormPrimalNormSq_inv_toEuclideanLin hA u]
  exact abs_inner_toEuclideanLin_le hA.posSemidef (A⁻¹.toEuclideanLin u) v

/-- **Primal triangle inequality** for a positive-semidefinite matrix `A`:
`√(selfNormPrimalNormSq A (u + v)) ≤`
`√(selfNormPrimalNormSq A u) + √(selfNormPrimalNormSq A v)`. -/
theorem sqrt_selfNormPrimalNormSq_add_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Real.sqrt (selfNormPrimalNormSq A (u + v)) ≤
      Real.sqrt (selfNormPrimalNormSq A u) + Real.sqrt (selfNormPrimalNormSq A v) := by
  have hcs := (le_abs_self _).trans (abs_inner_toEuclideanLin_le hA u v)
  have hexp : selfNormPrimalNormSq A (u + v) =
      selfNormPrimalNormSq A u + 2 * ⟪u, A.toEuclideanLin v⟫_ℝ + selfNormPrimalNormSq A v := by
    rw [selfNormPrimalNormSq_apply, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_symm hA.isHermitian v u, selfNormPrimalNormSq_apply,
      selfNormPrimalNormSq_apply]; ring
  have hsq : selfNormPrimalNormSq A (u + v) ≤
      (Real.sqrt (selfNormPrimalNormSq A u) + Real.sqrt (selfNormPrimalNormSq A v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (selfNormPrimalNormSq_nonneg hA u),
      Real.sq_sqrt (selfNormPrimalNormSq_nonneg hA v)]; linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- **Primal subtraction triangle inequality** for a positive-semidefinite matrix `A`. -/
theorem sqrt_selfNormPrimalNormSq_sub_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Real.sqrt (selfNormPrimalNormSq A (u - v)) ≤
      Real.sqrt (selfNormPrimalNormSq A u) + Real.sqrt (selfNormPrimalNormSq A v) := by
  rw [sub_eq_add_neg]; simpa only [selfNormPrimalNormSq_neg] using
    sqrt_selfNormPrimalNormSq_add_le hA u (-v)

/-- **Dual triangle inequality** for a positive-semidefinite matrix `A`. -/
theorem sqrt_selfNormDesignNormSq_add_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Real.sqrt (selfNormDesignNormSq A (u + v)) ≤
      Real.sqrt (selfNormDesignNormSq A u) + Real.sqrt (selfNormDesignNormSq A v) := by
  simpa only [selfNormPrimalNormSq_inv_eq_selfNormDesignNormSq] using
    sqrt_selfNormPrimalNormSq_add_le hA.inv u v

/-- **Dual subtraction triangle inequality** for a positive-semidefinite matrix `A`. -/
theorem sqrt_selfNormDesignNormSq_sub_le {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    Real.sqrt (selfNormDesignNormSq A (u - v)) ≤
      Real.sqrt (selfNormDesignNormSq A u) + Real.sqrt (selfNormDesignNormSq A v) := by
  simpa only [selfNormPrimalNormSq_inv_eq_selfNormDesignNormSq] using
    sqrt_selfNormPrimalNormSq_sub_le hA.inv u v

/-- **Loewner order reversal for inverse quadratic forms**:
if `B.PosDef` and `(A - B).PosSemidef`, then
`selfNormDesignNormSq A v ≤ selfNormDesignNormSq B v`. -/
theorem selfNormDesignNormSq_le_of_sub_posSemidef {A B : Matrix ι ι ℝ} (hB : B.PosDef)
    (hAB : (A - B).PosSemidef) (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq A v ≤ selfNormDesignNormSq B v := by
  have hA : A.PosDef := posDef_of_sub_posSemidef hB hAB
  set u := B⁻¹.toEuclideanLin v; set w := A⁻¹.toEuclideanLin v
  have hAw_eq : selfNormDesignNormSq A v = ⟪u, B.toEuclideanLin w⟫_ℝ := by
    rw [selfNormDesignNormSq_def, real_inner_comm, inner_toEuclideanLin_symm hB.isHermitian,
      toEuclideanLin_inv_cancel hB]
  have hBw_le : selfNormPrimalNormSq B w ≤ selfNormDesignNormSq A v := by
    have hdiff : 0 ≤ selfNormPrimalNormSq (A - B) w := selfNormPrimalNormSq_nonneg hAB w
    rw [selfNormPrimalNormSq_apply, map_sub, LinearMap.sub_apply, inner_sub_right,
      ← selfNormPrimalNormSq_apply A w, ← selfNormPrimalNormSq_apply B w] at hdiff
    dsimp only [w] at hdiff; rw [selfNormPrimalNormSq_inv_toEuclideanLin hA] at hdiff; linarith
  have hcs : selfNormDesignNormSq A v ≤
      Real.sqrt (selfNormDesignNormSq B v) * Real.sqrt (selfNormDesignNormSq A v) := calc
    selfNormDesignNormSq A v = |⟪u, B.toEuclideanLin w⟫_ℝ| := by
        rw [← hAw_eq, abs_of_nonneg (selfNormDesignNormSq_nonneg hA.posSemidef v)]
    _ ≤ Real.sqrt (selfNormPrimalNormSq B u) * Real.sqrt (selfNormPrimalNormSq B w) :=
        abs_inner_toEuclideanLin_le hB.posSemidef u w
    _ = Real.sqrt (selfNormDesignNormSq B v) * Real.sqrt (selfNormPrimalNormSq B w) := by
        rw [selfNormPrimalNormSq_inv_toEuclideanLin hB]
    _ ≤ Real.sqrt (selfNormDesignNormSq B v) * Real.sqrt (selfNormDesignNormSq A v) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBw_le) (Real.sqrt_nonneg _)
  rcases (selfNormDesignNormSq_nonneg hA.posSemidef v).eq_or_lt with h0 | hpos
  · rw [← h0]; exact selfNormDesignNormSq_nonneg hB.posSemidef v
  · have hsqrt_le : Real.sqrt (selfNormDesignNormSq A v) ≤ Real.sqrt (selfNormDesignNormSq B v) :=
      le_of_mul_le_mul_right (by simpa only [Real.mul_self_sqrt hpos.le] using hcs)
        (Real.sqrt_pos.mpr hpos)
    simpa only [Real.sq_sqrt (selfNormDesignNormSq_nonneg hA.posSemidef v),
      Real.sq_sqrt (selfNormDesignNormSq_nonneg hB.posSemidef v)] using
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-- Loewner order reversal in `MatrixOrder`: if `B.PosDef` and `B ≤ A`, then
`selfNormDesignNormSq A v ≤ selfNormDesignNormSq B v`. -/
theorem selfNormDesignNormSq_le_of_le {A B : Matrix ι ι ℝ} (hB : B.PosDef) (hBA : B ≤ A)
    (v : EuclideanSpace ℝ ι) : selfNormDesignNormSq A v ≤ selfNormDesignNormSq B v :=
  selfNormDesignNormSq_le_of_sub_posSemidef hB (Matrix.le_iff.mp hBA) v

/-- Antitonicity of `selfNormDesignNormSq (selfNormDesignMatrix V X n ω) v` in `n` when
`V.PosDef`. -/
theorem selfNormDesignNormSq_designMatrix_anti {Ω : Type*} {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) {m n : ℕ} (hmn : m ≤ n) (ω : Ω)
    (v : EuclideanSpace ℝ ι) :
    selfNormDesignNormSq (selfNormDesignMatrix V X n ω) v ≤
      selfNormDesignNormSq (selfNormDesignMatrix V X m ω) v :=
  selfNormDesignNormSq_le_of_sub_posSemidef (selfNormDesignMatrix_posDef hV X m ω)
    (selfNormDesignMatrix_sub_posSemidef X hmn ω) v

end PrimalMetric

/-! ### 2. Regularized ridge estimator and exact error decomposition -/

section RidgeTarget

variable {Ω ι : Type*}

/-- Regularized ridge target vector `∑ i ∈ Finset.range n, Y i ω • X i ω`. -/
noncomputable def selfNormRidgeTarget (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  ∑ i ∈ Finset.range n, Y i ω • X i ω

/-- Definitional expansion of `selfNormRidgeTarget`. -/
theorem selfNormRidgeTarget_def (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    selfNormRidgeTarget X Y n ω = ∑ i ∈ Finset.range n, Y i ω • X i ω := by rfl

/-- At `n = 0`, `selfNormRidgeTarget X Y 0 ω = 0`. -/
@[simp, grind =] theorem selfNormRidgeTarget_zero (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (Y : ℕ → Ω → ℝ) (ω : Ω) : selfNormRidgeTarget X Y 0 ω = 0 := by simp [selfNormRidgeTarget]

/-- Step-by-step update of `selfNormRidgeTarget`. -/
@[simp, grind =] theorem selfNormRidgeTarget_succ (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormRidgeTarget X Y (n + 1) ω = selfNormRidgeTarget X Y n ω + Y n ω • X n ω := by
  simp only [selfNormRidgeTarget, Finset.sum_range_succ]

end RidgeTarget

section RidgeEstimate

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Regularized least-squares (ridge) estimator
`selfNormRidgeEstimate V X Y n ω = (V_n ω)⁻¹ (selfNormRidgeTarget X Y n ω)`. -/
noncomputable def selfNormRidgeEstimate (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ ι :=
  (selfNormDesignMatrix V X n ω)⁻¹.toEuclideanLin (selfNormRidgeTarget X Y n ω)

/-- Definitional expansion of `selfNormRidgeEstimate`. -/
theorem selfNormRidgeEstimate_def (V : Matrix ι ι ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι)
    (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    selfNormRidgeEstimate V X Y n ω =
      (selfNormDesignMatrix V X n ω)⁻¹.toEuclideanLin (selfNormRidgeTarget X Y n ω) := by rfl

/-- At `n = 0`, `selfNormRidgeEstimate V X Y 0 ω = 0`. -/
@[simp, grind =] theorem selfNormRidgeEstimate_zero (V : Matrix ι ι ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormRidgeEstimate V X Y 0 ω = 0 := by simp [selfNormRidgeEstimate]

private lemma vecMulVec_self_toEuclideanLin (x y : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec x.ofLp x.ofLp).toEuclideanLin y = ⟪y, x⟫_ℝ • x := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [mul_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- **Exact ridge estimation error identity**: if `V.PosDef` and
`Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω` for all `i < n`, then
`(V_n ω).toEuclideanLin (θ̂_n ω - θStar) = S_n ω - V.toEuclideanLin θStar`. -/
theorem selfNormDesignMatrix_toEuclideanLin_ridgeEstimate_sub {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θStar : EuclideanSpace ℝ ι) (hY : ∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) :
    (selfNormDesignMatrix V X n ω).toEuclideanLin (selfNormRidgeEstimate V X Y n ω - θStar) =
      selfNormWeightedSum X η n ω - V.toEuclideanLin θStar := by
  have hVn := selfNormDesignMatrix_posDef hV X n ω
  have hVn_est : (selfNormDesignMatrix V X n ω).toEuclideanLin
      (selfNormRidgeEstimate V X Y n ω) = selfNormRidgeTarget X Y n ω := by
    rw [selfNormRidgeEstimate_def]; exact toEuclideanLin_inv_cancel hVn _
  have hsplit : selfNormRidgeTarget X Y n ω =
      (∑ i ∈ Finset.range n, ⟪θStar, X i ω⟫_ℝ • X i ω) + selfNormWeightedSum X η n ω := by
    rw [selfNormRidgeTarget_def, selfNormWeightedSum_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hY i (Finset.mem_range.mp hi), add_smul]
  have hmat : ∑ i ∈ Finset.range n, ⟪θStar, X i ω⟫_ℝ • X i ω =
      (selfNormDesignMatrix V X n ω).toEuclideanLin θStar - V.toEuclideanLin θStar := by
    have hsub : (∑ i ∈ Finset.range n,
        Matrix.vecMulVec (X i ω).ofLp (X i ω).ofLp).toEuclideanLin θStar =
        (selfNormDesignMatrix V X n ω).toEuclideanLin θStar - V.toEuclideanLin θStar := by
      rw [selfNormDesignMatrix_def, map_add, LinearMap.add_apply, add_sub_cancel_left]
    rw [← hsub, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (vecMulVec_self_toEuclideanLin (X i ω) θStar).symm
  rw [map_sub, hVn_est, hsplit, hmat]; abel

/-- Quadratic-form error identity in `V_n` and `V_n⁻¹`. -/
theorem selfNormPrimalNormSq_ridgeEstimate_sub_eq {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θStar : EuclideanSpace ℝ ι) (hY : ∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) :
    selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar) =
      selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
        (selfNormWeightedSum X η n ω - V.toEuclideanLin θStar) := by
  rw [← selfNormDesignNormSq_toEuclideanLin (selfNormDesignMatrix_posDef hV X n ω),
    selfNormDesignMatrix_toEuclideanLin_ridgeEstimate_sub hV X Y η n ω θStar hY]

/-- **Deterministic confidence-ellipsoid inequality**: if `V.PosDef` and
`Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω` for all `i < n`, then
`√(selfNormPrimalNormSq V_n (θ̂_n - θ*)) ≤ √(selfNormDesignNormSq V_n S_n) + √(‖θ*‖_V^2)`. -/
theorem sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θStar : EuclideanSpace ℝ ι) (hY : ∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) :
    Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar)) ≤
      Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
        (selfNormWeightedSum X η n ω)) +
      Real.sqrt (selfNormPrimalNormSq V θStar) := by
  have hVn := selfNormDesignMatrix_posDef hV X n ω
  rw [selfNormPrimalNormSq_ridgeEstimate_sub_eq hV X Y η n ω θStar hY]
  have htri := sqrt_selfNormDesignNormSq_sub_le hVn.posSemidef
    (selfNormWeightedSum X η n ω) (V.toEuclideanLin θStar)
  have hloew : selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (V.toEuclideanLin θStar) ≤
      selfNormDesignNormSq V (V.toEuclideanLin θStar) := by
    simpa only [selfNormDesignMatrix_zero] using
      selfNormDesignNormSq_designMatrix_anti hV X (Nat.zero_le n) ω (V.toEuclideanLin θStar)
  rw [selfNormDesignNormSq_toEuclideanLin hV] at hloew
  exact htri.trans (add_le_add le_rfl (Real.sqrt_le_sqrt hloew))

/-- Scalar-regularized (`V = lam • 1`) deterministic ridge error bound. -/
theorem sqrt_selfNormPrimalNormSq_ridgeEstimate_smul_one_sub_le {lam : ℝ} (hlam : 0 < lam)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θStar : EuclideanSpace ℝ ι) (hY : ∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) :
    Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω)
        (selfNormRidgeEstimate (lam • (1 : Matrix ι ι ℝ)) X Y n ω - θStar)) ≤
      Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω)
        (selfNormWeightedSum X η n ω)) +
      Real.sqrt lam * ‖θStar‖ := by
  have hrad := sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le (Matrix.PosDef.one.smul hlam)
    X Y η n ω θStar hY
  rwa [selfNormPrimalNormSq_smul_one, Real.sqrt_mul hlam.le, Real.sqrt_sq (norm_nonneg _)] at hrad

/-- Deterministic prediction-error bound at a query vector `x` via dual Cauchy–Schwarz. -/
theorem abs_inner_ridgeEstimate_sub_le {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (θStar x : EuclideanSpace ℝ ι) (hY : ∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) :
    |⟪x, selfNormRidgeEstimate V X Y n ω - θStar⟫_ℝ| ≤
      Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω) x) *
        (Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
          (selfNormWeightedSum X η n ω)) + Real.sqrt (selfNormPrimalNormSq V θStar)) :=
  (abs_inner_le_sqrt_selfNormDesignNormSq_mul_sqrt_selfNormPrimalNormSq
    (selfNormDesignMatrix_posDef hV X n ω) x _).trans (mul_le_mul_of_nonneg_left
      (sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le hV X Y η n ω θStar hY) (Real.sqrt_nonneg _))

end RidgeEstimate

/-! ### 3. Abbasi-Yadkori et al. (2011) Theorem 2: Confidence Ellipsoids -/

section ConfidenceEllipsoid

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Confidence ellipsoid radius
`selfNormConfidenceRadius σ δ B V W = |σ| * √(log (W.det / V.det) + 2 * log (1 / δ)) + B`. -/
noncomputable def selfNormConfidenceRadius (σ δ B : ℝ) (V W : Matrix ι ι ℝ) : ℝ :=
  |σ| * Real.sqrt (Real.log (W.det / V.det) + 2 * Real.log (1 / δ)) + B

/-- Definitional expansion of `selfNormConfidenceRadius`. -/
theorem selfNormConfidenceRadius_def (σ δ B : ℝ) (V : Matrix ι ι ℝ) :
    selfNormConfidenceRadius σ δ B V = fun W ↦
      |σ| * Real.sqrt (Real.log (W.det / V.det) + 2 * Real.log (1 / δ)) + B := by rfl

/-- Pointwise evaluation of `selfNormConfidenceRadius`. -/
@[simp, grind =] theorem selfNormConfidenceRadius_apply (σ δ B : ℝ) (V W : Matrix ι ι ℝ) :
    selfNormConfidenceRadius σ δ B V W =
      |σ| * Real.sqrt (Real.log (W.det / V.det) + 2 * Real.log (1 / δ)) + B := by rfl

/-- Exact square-root identity linking the self-normalized concentration threshold to
`selfNormConfidenceRadius` when `0 < V.det`, `0 < W.det`, and `0 < δ`. -/
theorem selfNormConfidenceRadius_eq_sqrt_add (σ δ B : ℝ) {V W : Matrix ι ι ℝ}
    (hV : 0 < V.det) (hW : 0 < W.det) (hδ : 0 < δ) :
    Real.sqrt (2 * σ ^ 2 * Real.log (Real.sqrt (W.det / V.det) / δ)) + B =
      selfNormConfidenceRadius σ δ B V W := by
  have hr : 0 < W.det / V.det := div_pos hW hV
  have hlog : 2 * Real.log (Real.sqrt (W.det / V.det) / δ) =
      Real.log (W.det / V.det) + 2 * Real.log (1 / δ) := by
    rw [Real.log_div (Real.sqrt_pos.mpr hr).ne' hδ.ne', mul_sub]
    have h2 : 2 * Real.log (Real.sqrt (W.det / V.det)) = Real.log (W.det / V.det) := by
      rw [show (2 : ℝ) * Real.log (Real.sqrt (W.det / V.det)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (W.det / V.det)) by norm_num,
        ← Real.log_pow, Real.sq_sqrt hr.le]
    rw [h2, one_div, Real.log_inv]; ring
  rw [show 2 * σ ^ 2 * Real.log (Real.sqrt (W.det / V.det) / δ) =
      σ ^ 2 * (Real.log (W.det / V.det) + 2 * Real.log (1 / δ)) by rw [← hlog]; ring,
    Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq_eq_abs, selfNormConfidenceRadius_apply]

/-- Nonnegativity of `selfNormConfidenceRadius` when `0 ≤ B`. -/
theorem selfNormConfidenceRadius_nonneg (σ δ : ℝ) {B : ℝ} (hB : 0 ≤ B) (V W : Matrix ι ι ℝ) :
    0 ≤ selfNormConfidenceRadius σ δ B V W := by rw [selfNormConfidenceRadius_apply]; positivity

/-- Monotonicity of `selfNormConfidenceRadius` in the parameter norm bound `B`. -/
theorem selfNormConfidenceRadius_mono_B (σ δ : ℝ) {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    (V W : Matrix ι ι ℝ) :
    selfNormConfidenceRadius σ δ B₁ V W ≤ selfNormConfidenceRadius σ δ B₂ V W := by
  simp only [selfNormConfidenceRadius_apply]; linarith

/-- Monotonicity of `selfNormConfidenceRadius` in the determinant of `W`. -/
theorem selfNormConfidenceRadius_mono_det (σ δ B : ℝ) {V W₁ W₂ : Matrix ι ι ℝ}
    (hV : 0 < V.det) (hW₁ : 0 < W₁.det) (hW : W₁.det ≤ W₂.det) :
    selfNormConfidenceRadius σ δ B V W₁ ≤ selfNormConfidenceRadius σ δ B V W₂ := by
  simp only [selfNormConfidenceRadius_apply]
  have hlog := Real.log_le_log (div_pos hW₁ hV) (div_le_div_of_nonneg_right hW hV.le)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add hlog le_rfl)) (abs_nonneg σ)) le_rfl

/-- Monotonicity of `(selfNormDesignMatrix V X n ω).det` in `n` when `V.PosDef`. -/
theorem selfNormDesignMatrix_det_mono {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    (selfNormDesignMatrix V X m ω).det ≤ (selfNormDesignMatrix V X n ω).det := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have heq : selfNormDesignMatrix V X (m + k) ω =
      selfNormDesignMatrix (selfNormDesignMatrix V X m ω) (fun j ↦ X (m + j)) k ω := by
    simp only [selfNormDesignMatrix_def, Finset.sum_range_add, add_assoc]
  rw [heq]; exact selfNormDesignMatrix_det_ge (selfNormDesignMatrix_posDef hV X m ω) _ k ω

/-- Monotonicity of `selfNormConfidenceRadius` along `n ↦ selfNormDesignMatrix V X n ω`. -/
theorem selfNormConfidenceRadius_designMatrix_mono (σ δ B : ℝ) {V : Matrix ι ι ℝ}
    (hV : V.PosDef) (X : ℕ → Ω → EuclideanSpace ℝ ι) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X m ω) ≤
      selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) :=
  selfNormConfidenceRadius_mono_det σ δ B hV.det_pos (selfNormDesignMatrix_det_pos hV X m ω)
    (selfNormDesignMatrix_det_mono hV X hmn ω)

/-- Explicit trace-based upper bound on `selfNormConfidenceRadius` when `V = lam • 1` and
`‖X i ω‖ ≤ L` for `i < n`. -/
theorem selfNormConfidenceRadius_smul_one_le [Nonempty ι] (σ δ B : ℝ)
    (X : ℕ → Ω → EuclideanSpace ℝ ι) (n : ℕ) (ω : Ω) {lam L : ℝ} (hlam : 0 < lam)
    (hX : ∀ i < n, ‖X i ω‖ ≤ L) :
    selfNormConfidenceRadius σ δ B (lam • (1 : Matrix ι ι ℝ))
        (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω) ≤
      |σ| * Real.sqrt ((Fintype.card ι : ℝ) *
        Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) + 2 * Real.log (1 / δ)) + B := by
  simp only [selfNormConfidenceRadius_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (add_le_add (log_selfNormDesignMatrix_det_div_smul_one_le X n ω hlam hX) le_rfl))
      (abs_nonneg σ)) le_rfl

private lemma sqrt_gt_implies_gt {a b : ℝ} (h : Real.sqrt a < Real.sqrt b) : a < b := by
  by_contra! hle; exact h.not_ge (Real.sqrt_le_sqrt hle)

private lemma sqrt_le_implies_le {a b : ℝ} (hb : 0 ≤ b) (h : Real.sqrt a ≤ Real.sqrt b) :
    a ≤ b := by
  rcases lt_or_ge a 0 with ha | ha
  · exact ha.le.trans hb
  · simpa only [Real.sq_sqrt ha, Real.sq_sqrt hb] using pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

/-- **Good-event self-normalized concentration bound**: with probability at least `1 - δ`,
`√(selfNormDesignNormSq V_n S_n) ≤ selfNormConfidenceRadius σ δ 0 V V_n` for all `n : ℕ`. -/
theorem one_sub_le_measureReal_forall_selfNormDesignNormSq_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ n : ℕ,
      Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
        (selfNormWeightedSum X η n ω)) ≤
        selfNormConfidenceRadius σ δ 0 V (selfNormDesignMatrix V X n ω)} := by
  set G := {ω | ∀ n : ℕ, Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
    (selfNormWeightedSum X η n ω)) ≤
      selfNormConfidenceRadius σ δ 0 V (selfNormDesignMatrix V X n ω)}
  have hGc : P.real Gᶜ ≤ δ := by
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ)
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨n, hn⟩ := hω
    rw [← selfNormConfidenceRadius_eq_sqrt_add σ δ 0 hV.det_pos
      (selfNormDesignMatrix_det_pos hV X n ω) hδ, add_zero] at hn
    exact ⟨n, sqrt_gt_implies_gt hn⟩
  have huniv : (1 : ℝ) ≤ P.real G + P.real Gᶜ := by
    simpa only [Set.union_compl_self, probReal_univ] using
      (measureReal_union_le G Gᶜ : P.real (G ∪ Gᶜ) ≤ P.real G + P.real Gᶜ)
  linarith

/-- **Abbasi-Yadkori et al. (2011) Theorem 2 (universal `1 - δ` good-event confidence
ellipsoid)**: with probability at least `1 - δ`, simultaneously for all `n : ℕ`, all
`θStar : EuclideanSpace ℝ ι`, and all `Y : ℕ → Ω → ℝ` with `Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω`
for `i < n`,
`√(selfNormPrimalNormSq V_n (θ̂_n - θ*)) ≤ selfNormConfidenceRadius σ δ √(‖θ*‖_V^2) V V_n`. -/
theorem one_sub_le_measureReal_forall_selfNormRidge_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hδ : 0 < δ) :
    1 - δ ≤ P.real {ω | ∀ (n : ℕ) (θStar : EuclideanSpace ℝ ι) (Y : ℕ → Ω → ℝ),
      (∀ i < n, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) →
        Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
          (selfNormRidgeEstimate V X Y n ω - θStar)) ≤
          selfNormConfidenceRadius σ δ (Real.sqrt (selfNormPrimalNormSq V θStar)) V
            (selfNormDesignMatrix V X n ω)} := by
  refine (one_sub_le_measureReal_forall_selfNormDesignNormSq_le hV hX hη hδ).trans
    (measureReal_mono fun ω hω n θStar Y hY ↦ ?_)
  have hdet := sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le hV X Y η n ω θStar hY
  have hrad := hω n; simp only [selfNormConfidenceRadius_apply, add_zero] at hrad ⊢; linarith

/-- **Anytime-valid confidence ellipsoid bound (strict threshold, arbitrary `σ`)**. -/
theorem measureReal_exists_selfNormRidge_gt_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {σ δ B : ℝ}
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω)
    (hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ, selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) <
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_gt_le hV hX hη hδ)
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, sqrt_gt_implies_gt ?_⟩
  rw [← add_lt_add_iff_right B, selfNormConfidenceRadius_eq_sqrt_add σ δ B hV.det_pos
    (selfNormDesignMatrix_det_pos hV X n ω) hδ]
  have hsub := sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le hV X Y η n ω θStar fun i _ ↦ hY i ω
  linarith

/-- **Anytime-valid confidence ellipsoid bound (weak threshold, `0 < σ`)**. -/
theorem measureReal_exists_selfNormRidge_ge_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {σ δ B : ℝ}
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω)
    (hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ, selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) ≤
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormDesignNormSq_ge_le hV hX hη hσ hδ)
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, sqrt_le_implies_le
    (selfNormDesignNormSq_nonneg (selfNormDesignMatrix_posDef hV X n ω).posSemidef _) ?_⟩
  rw [← add_le_add_iff_right B, selfNormConfidenceRadius_eq_sqrt_add σ δ B hV.det_pos
    (selfNormDesignMatrix_det_pos hV X n ω) hδ]
  have hsub := sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le hV X Y η n ω θStar fun i _ ↦ hY i ω
  linarith

/-- **Finite-horizon confidence ellipsoid bound (strict threshold, arbitrary `σ`)**. -/
theorem measureReal_exists_le_selfNormRidge_gt_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {σ δ B : ℝ}
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω)
    (hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B) (N : ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n ≤ N, selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) <
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩).trans
    (measureReal_exists_selfNormRidge_gt_le hV θStar hX hη hY hB hδ)

/-- **Finite-horizon confidence ellipsoid bound (weak threshold, `0 < σ`)**. -/
theorem measureReal_exists_le_selfNormRidge_ge_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {σ δ B : ℝ}
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hσ : 0 < σ) (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω)
    (hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B) (N : ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n ≤ N, selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) ≤
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by obtain ⟨n, _, hn⟩ := hω; exact ⟨n, hn⟩).trans
    (measureReal_exists_selfNormRidge_ge_le hV θStar hX hη hσ hY hB hδ)

/-- **Fixed-time confidence ellipsoid bound (strict threshold, arbitrary `σ`)**. -/
theorem measureReal_selfNormRidge_gt_le {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {σ δ B : ℝ}
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω)
    (hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B) (n : ℕ) (hδ : 0 < δ) :
    P.real {ω | selfNormConfidenceRadius σ δ B V (selfNormDesignMatrix V X n ω) <
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
        (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ :=
  (measureReal_mono fun _ hω ↦ by exact ⟨n, hω⟩).trans
    (measureReal_exists_selfNormRidge_gt_le hV θStar hX hη hY hB hδ)

/-- **Scalar-regularized (`V = lam • 1`) anytime-valid confidence ellipsoid bound**. -/
theorem measureReal_exists_selfNormRidge_smul_one_gt_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {lam σ δ S : ℝ} (hlam : 0 < lam)
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) (hS : ‖θStar‖ ≤ S) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ,
      selfNormConfidenceRadius σ δ (Real.sqrt lam * S) (lam • (1 : Matrix ι ι ℝ))
          (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω) <
        Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω)
          (selfNormRidgeEstimate (lam • (1 : Matrix ι ι ℝ)) X Y n ω - θStar))} ≤ δ := by
  have hB : Real.sqrt (selfNormPrimalNormSq (lam • (1 : Matrix ι ι ℝ)) θStar) ≤
      Real.sqrt lam * S := by
    rw [selfNormPrimalNormSq_smul_one, Real.sqrt_mul hlam.le, Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _)
  exact measureReal_exists_selfNormRidge_gt_le (Matrix.PosDef.one.smul hlam) θStar hX hη hY hB hδ

/-- **Scalar-regularized finite-horizon confidence ellipsoid with explicit dimension-logarithmic
radius bound** (combining Theorem 2 with the determinant–trace inequality). -/
theorem measureReal_exists_le_selfNormRidge_smul_one_bound_gt_le [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ ι} {Y η : ℕ → Ω → ℝ} {lam σ δ L S : ℝ} (hlam : 0 < lam)
    (θStar : EuclideanSpace ℝ ι) (hX : StronglyAdapted ℱ X) (hη : IsCondSubgaussian ℱ P η σ)
    (hY : ∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) (hL : ∀ i ω, ‖X i ω‖ ≤ L)
    (hS : ‖θStar‖ ≤ S) (N : ℕ) (hδ : 0 < δ) :
    P.real {ω | ∃ n ≤ N, |σ| * Real.sqrt ((Fintype.card ι : ℝ) *
        Real.log (1 + (n : ℝ) * L ^ 2 / (lam * Fintype.card ι)) + 2 * Real.log (1 / δ)) +
        Real.sqrt lam * S <
      Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix (lam • (1 : Matrix ι ι ℝ)) X n ω)
        (selfNormRidgeEstimate (lam • (1 : Matrix ι ι ℝ)) X Y n ω - θStar))} ≤ δ := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_exists_selfNormRidge_smul_one_gt_le hlam θStar hX hη hY hS hδ)
  obtain ⟨n, _, hn⟩ := hω
  exact ⟨n, lt_of_le_of_lt (selfNormConfidenceRadius_smul_one_le σ (δ := δ)
    (B := Real.sqrt lam * S) X n ω hlam (fun i _ ↦ hL i ω)) hn⟩

end ConfidenceEllipsoid

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable def fairCoinMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private lemma fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoinMeasure := by
  dsimp only [fairCoinMeasure]; infer_instance

private lemma fairCoin_eta_isCondSubgaussian :
    let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 1 else -1) else 0
    IsCondSubgaussian MeasureTheory.fairCoinFiltration fairCoinMeasure η 1 := by
  intro η; have := fairCoin_isProbabilityMeasure
  refine IsCondSubgaussian.of_condExp_eq_zero_of_abs_le (fun i ↦ by
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial)
    (fun i ↦ ae_of_all _ fun b ↦ by cases i <;> cases b <;> norm_num [η]) fun i ↦ ?_
  cases i with
  | zero =>
    change fairCoinMeasure[η 0 | MeasureTheory.fairCoinFiltration 0] =ᵐ[fairCoinMeasure] 0
    rw [MeasureTheory.fairCoinFiltration_zero,
      show fairCoinMeasure[η 0 | ⊥] = fun _ ↦ ∫ ω, η 0 ω ∂fairCoinMeasure by simp]
    refine ae_of_all _ fun _ ↦ ?_
    dsimp only [fairCoinMeasure, η]; rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  | succ k =>
    have hk : η (k + 1) = 0 := by ext b; simp [η]
    rw [hk, condExp_zero]

private lemma fairCoin_biased_not_isCondSubgaussian :
    let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 4 else 3) else 0
    ¬ IsCondSubgaussian MeasureTheory.fairCoinFiltration fairCoinMeasure η 1 := by
  intro η hsub; have := fairCoin_isProbabilityMeasure
  have hconst (c : ℝ) : ∫ _ : Bool, c ∂fairCoinMeasure = c := by
    rw [integral_const, probReal_univ, one_smul]
  have hint : ∫ ω, Real.exp (1 * η 0 ω) ∂fairCoinMeasure ≤ Real.exp (1 ^ 2 * 1 ^ 2 / 2) := by
    rw [← integral_condExp (MeasureTheory.fairCoinFiltration.le 0),
      ← hconst (Real.exp (1 ^ 2 * 1 ^ 2 / 2))]
    exact integral_mono_ae integrable_condExp (integrable_const _) (hsub.condExp_exp_mul_le 0 1)
  have hlow : Real.exp 3 ≤ ∫ ω, Real.exp (1 * η 0 ω) ∂fairCoinMeasure := by
    rw [← hconst (Real.exp 3)]
    exact integral_mono (integrable_const _) (hsub.integrable_exp_mul 0 1) fun b ↦ by
      cases b <;> simp [η]; norm_num
  linarith [Real.exp_lt_exp.mpr (by norm_num : (1 ^ 2 * 1 ^ 2 / 2 : ℝ) < 3)]

/-- Non-vacuity witness on `Bool` with fair Bernoulli measure and `EuclideanSpace ℝ (Fin 2)`:
the confidence ellipsoid and prediction error bound hold everywhere with strictly positive
prediction error at `n = 1`. -/
theorem exists_nontrivial_selfNorm_confidenceEllipsoid_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (V : Matrix (Fin 2) (Fin 2) ℝ) (X : ℕ → Bool → EuclideanSpace ℝ (Fin 2))
      (Y : ℕ → Bool → ℝ) (η : ℕ → Bool → ℝ) (θStar x : EuclideanSpace ℝ (Fin 2)) (B : ℝ),
      IsProbabilityMeasure P ∧ V.PosDef ∧ StronglyAdapted ℱ X ∧ IsCondSubgaussian ℱ P η 1 ∧
      (∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) ∧
      Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B ∧ η 0 true ≠ η 0 false ∧
      X 1 true ≠ X 1 false ∧ (∀ ω, 0 < |⟪x, selfNormRidgeEstimate V X Y 1 ω - θStar⟫_ℝ|) ∧
      (∀ n ω, Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
          (selfNormRidgeEstimate V X Y n ω - θStar)) ≤
        selfNormConfidenceRadius 1 (1 / 2) B V (selfNormDesignMatrix V X n ω)) ∧
      (∀ n ω, |⟪x, selfNormRidgeEstimate V X Y n ω - θStar⟫_ℝ| ≤
        Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω) x) *
          selfNormConfidenceRadius 1 (1 / 2) B V (selfNormDesignMatrix V X n ω)) ∧
      (∀ δ : ℝ, 0 < δ → P.real {ω | ∃ n : ℕ,
          selfNormConfidenceRadius 1 δ B V (selfNormDesignMatrix V X n ω) <
            Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
              (selfNormRidgeEstimate V X Y n ω - θStar))} ≤ δ) := by
  let P := fairCoinMeasure; let ℱ := MeasureTheory.fairCoinFiltration
  have := fairCoin_isProbabilityMeasure
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun i b ↦ if i = 0 then !₂[1, 0] else if b then !₂[0, 1] else !₂[1, 1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 1 else -1) else 0
  let θStar : EuclideanSpace ℝ (Fin 2) := !₂[2, 1]
  let Y : ℕ → Bool → ℝ := fun i b ↦ ⟪θStar, X i b⟫_ℝ + η i b
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]; let B : ℝ := 3
  have hX : StronglyAdapted ℱ X := fun n ↦ by
    cases n with
    | zero =>
      change StronglyMeasurable[MeasureTheory.fairCoinFiltration 0] (X 0)
      rw [MeasureTheory.fairCoinFiltration_zero]; exact stronglyMeasurable_const
    | succ k =>
      change StronglyMeasurable[MeasureTheory.fairCoinFiltration (k + 1)] (X (k + 1))
      rw [MeasureTheory.fairCoinFiltration_succ]
      let : MeasurableSpace Bool := ⊤; exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hB : Real.sqrt (selfNormPrimalNormSq V θStar) ≤ B := by
    have hsq : selfNormPrimalNormSq V θStar = 5 := by
      rw [selfNormPrimalNormSq_eq_dotProduct]; simp [V, θStar, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hsq]; exact (Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) ≤ 3 ^ 2)).trans_eq
      (by rw [Real.sqrt_sq (by norm_num)])
  have hX_ne : X 1 true ≠ X 1 false := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [X] at h0
  have hV1 : ∀ ω, selfNormDesignMatrix V X 1 ω = Matrix.diagonal ![2, 1] := fun ω ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [selfNormDesignMatrix_def, V, X]; norm_num
  have hV1_inv : (Matrix.diagonal ![(2 : ℝ), 1])⁻¹ = Matrix.diagonal ![2⁻¹, 1] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hpred_pos : ∀ ω, 0 < |⟪x, selfNormRidgeEstimate V X Y 1 ω - θStar⟫_ℝ| := fun ω ↦ by
    have hinner : ⟪θStar, X 0 ω⟫_ℝ = 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, θStar, X]
    have htarget : selfNormRidgeTarget X Y 1 ω = Y 0 ω • !₂[1, 0] := by
      simp [selfNormRidgeTarget_def, Y, X]
    have hest : ⟪x, selfNormRidgeEstimate V X Y 1 ω⟫_ℝ = Y 0 ω / 2 := by
      rw [selfNormRidgeEstimate_def, hV1 ω, hV1_inv, htarget, map_smul, real_inner_smul_right,
        ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simp [x, Matrix.mulVec_diagonal, dotProduct]; ring
    have hxth : ⟪x, θStar⟫_ℝ = 2 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, x, θStar]
    rw [inner_sub_right, hest, hxth, show Y 0 ω = 2 + η 0 ω from by simp [Y, hinner]]
    cases ω <;> norm_num [η]
  have hSn_le : ∀ n ω, selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
      (selfNormWeightedSum X η n ω) ≤ 1 / 2 := fun n ω ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have hS_eq : selfNormWeightedSum X η (k + 1) ω = η 0 ω • !₂[1, 0] := by
        induction k with
        | zero => simp [selfNormWeightedSum_def, X]
        | succ j ih => rw [selfNormWeightedSum_succ, ih]; simp [η]
      refine (selfNormDesignNormSq_designMatrix_anti Matrix.PosDef.one X
        (Nat.succ_le_succ (Nat.zero_le k)) ω _).trans ?_
      rw [hV1 ω, hS_eq, selfNormDesignNormSq_eq_dotProduct, hV1_inv]
      cases ω <;> simp [dotProduct, Matrix.mulVec_diagonal, η]
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hell : ∀ n ω, Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
      (selfNormRidgeEstimate V X Y n ω - θStar)) ≤
      selfNormConfidenceRadius 1 (1 / 2) B V (selfNormDesignMatrix V X n ω) := fun n ω ↦ by
    have hdet := sqrt_selfNormPrimalNormSq_ridgeEstimate_sub_le Matrix.PosDef.one X Y η n ω θStar
      (fun i _ ↦ rfl)
    have hlog_nn : 0 ≤ Real.log ((selfNormDesignMatrix V X n ω).det / V.det) :=
      Real.log_nonneg (selfNormDesignMatrix_det_div_ge_one Matrix.PosDef.one X n ω)
    have h1 : Real.sqrt (selfNormDesignNormSq (selfNormDesignMatrix V X n ω)
        (selfNormWeightedSum X η n ω)) ≤
        |1| * Real.sqrt (Real.log ((selfNormDesignMatrix V X n ω).det / V.det) +
          2 * Real.log (1 / (1 / 2 : ℝ))) := by
      rw [abs_one, one_mul, one_div_one_div]
      exact Real.sqrt_le_sqrt ((hSn_le n ω).trans (by linarith))
    rw [selfNormConfidenceRadius_apply]; linarith
  refine ⟨P, ℱ, V, X, Y, η, θStar, x, B, inferInstance, Matrix.PosDef.one, hX,
    fairCoin_eta_isCondSubgaussian, fun _ _ ↦ rfl, hB, by norm_num [η], hX_ne, hpred_pos, hell,
    fun n ω ↦ (abs_inner_le_sqrt_selfNormDesignNormSq_mul_sqrt_selfNormPrimalNormSq
      (selfNormDesignMatrix_posDef Matrix.PosDef.one X n ω) x _).trans
      (mul_le_mul_of_nonneg_left (hell n ω) (Real.sqrt_nonneg _)),
    fun δ hδ ↦ measureReal_exists_selfNormRidge_gt_le Matrix.PosDef.one θStar hX
      fairCoin_eta_isCondSubgaussian (fun _ _ ↦ rfl) hB hδ⟩

/-- Sharpness witness on `Bool`: without `IsCondSubgaussian`, the confidence ellipsoid fails
at `n = 1` with probability `1 > 1 / 2`. -/
theorem exists_biased_noise_violating_confidenceEllipsoid :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (V : Matrix (Fin 1) (Fin 1) ℝ) (X : ℕ → Bool → EuclideanSpace ℝ (Fin 1))
      (Y : ℕ → Bool → ℝ) (η : ℕ → Bool → ℝ) (θStar : EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P ∧ V.PosDef ∧ StronglyAdapted ℱ X ∧
      (∀ i, Measurable[ℱ (i + 1)] (η i)) ∧ (∀ i ω, Y i ω = ⟪θStar, X i ω⟫_ℝ + η i ω) ∧
      Real.sqrt (selfNormPrimalNormSq V θStar) ≤ 0 ∧ η 0 true ≠ η 0 false ∧
      ¬ IsCondSubgaussian ℱ P η 1 ∧ (1 / 2 : ℝ) < P.real {ω | ∃ n ≤ 1,
        selfNormConfidenceRadius 1 (1 / 2) 0 V (selfNormDesignMatrix V X n ω) <
          Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
            (selfNormRidgeEstimate V X Y n ω - θStar))} := by
  let P := fairCoinMeasure; let ℱ := MeasureTheory.fairCoinFiltration
  have := fairCoin_isProbabilityMeasure
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ !₂[1]
  let η : ℕ → Bool → ℝ := fun i b ↦ if i = 0 then (if b then 4 else 3) else 0
  let θStar : EuclideanSpace ℝ (Fin 1) := 0
  let Y : ℕ → Bool → ℝ := fun i b ↦ ⟪θStar, X i b⟫_ℝ + η i b
  have hX : StronglyAdapted ℱ X := fun _ ↦ stronglyMeasurable_const
  have hη_meas : ∀ i, Measurable[ℱ (i + 1)] (η i) := fun i ↦ by
    change Measurable[MeasureTheory.fairCoinFiltration (i + 1)] (η i)
    rw [MeasureTheory.fairCoinFiltration_succ]; intro _ _; trivial
  have hset : {ω : Bool | ∃ n ≤ 1,
      selfNormConfidenceRadius 1 (1 / 2) 0 V (selfNormDesignMatrix V X n ω) <
        Real.sqrt (selfNormPrimalNormSq (selfNormDesignMatrix V X n ω)
          (selfNormRidgeEstimate V X Y n ω - θStar))} = Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨1, le_rfl, ?_⟩
    have hV1 : selfNormDesignMatrix V X 1 b = Matrix.diagonal ![2] := by
      ext i j; fin_cases i; fin_cases j; simp [selfNormDesignMatrix_def, V, X]; norm_num
    have hdet1 : (selfNormDesignMatrix V X 1 b).det = 2 := by rw [hV1, Matrix.det_diagonal]; simp
    have hinv1 : (selfNormDesignMatrix V X 1 b)⁻¹ = Matrix.diagonal ![2⁻¹] := by
      rw [hV1]; exact Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp)
    have hquad_ge : (9 / 2 : ℝ) ≤ selfNormPrimalNormSq (selfNormDesignMatrix V X 1 b)
        (selfNormRidgeEstimate V X Y 1 b - θStar) := by
      rw [selfNormPrimalNormSq_ridgeEstimate_sub_eq Matrix.PosDef.one X Y η 1 b θStar
        (fun _ _ ↦ rfl), selfNormDesignNormSq_eq_dotProduct, hinv1]
      dsimp only [θStar]
      cases b <;> simp [selfNormWeightedSum_def, X, η, dotProduct, Matrix.mulVec_diagonal]
      all_goals norm_num
    have hrad_lt : selfNormConfidenceRadius 1 (1 / 2) 0 V (selfNormDesignMatrix V X 1 b) <
        Real.sqrt (9 / 2) := by
      rw [selfNormConfidenceRadius_apply, abs_one, one_mul, add_zero, hdet1, Matrix.det_one,
        div_one, one_div_one_div]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.log_two_lt_d9])
    exact hrad_lt.trans_le (Real.sqrt_le_sqrt hquad_ge)
  refine ⟨P, ℱ, V, X, Y, η, θStar, inferInstance, Matrix.PosDef.one, hX, hη_meas, fun _ _ ↦ rfl,
    by simp [θStar], by norm_num [η], fairCoin_biased_not_isCondSubgaussian, ?_⟩
  rw [hset, probReal_univ]; norm_num

end Witnesses

end ProbabilityTheory
