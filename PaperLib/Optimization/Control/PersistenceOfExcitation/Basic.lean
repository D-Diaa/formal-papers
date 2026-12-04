module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.Analysis.Matrix.HermitianInverse
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Persistence of Excitation and Time-Varying Observability Gramians

This module develops continuous-time linear time-varying (LTV) state-transition propagators,
observability Gramians, regressor persistence of excitation (PE), output-feedback conservation of
uniform complete observability (Tao 2003; Zhang & Zhang 2015), Weyl subinterval minimum-eigenvalue
superadditivity, and quadratic Lyapunov convergence for preconditioned gradient-damping LTV systems
`z'(t) = -(P * G(t) * G(t)ᵀ) *ᵥ z(t)` under standard Lean axioms:

1. **LTV state-transition matrix (`PaperLib.Dynamics.ltvStateTransition`)**: constructed from
   `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries`, with identity, cocycle, time-reversal
   inverse, joint continuity, forward/backward matrix differential equations, LTI exponential
   specialization, homogeneous trajectory uniqueness, and inhomogeneous variation of constants.
2. **LTV observability and regressor Gramians (`PaperLib.Dynamics.ltvObsGramian`,
   `PaperLib.Dynamics.regressorGramian`)**: zero-generator reduction, unconditional
   symmetry/Hermiticity, quadratic output-energy integral identities, positive semidefiniteness,
   interval additivity, subinterval Loewner monotonicity, Weyl subinterval minimum-eigenvalue
   superadditivity, and whole-line and half-line sliding-grid uniform PE corollaries.
3. **Gradient-damping LTV systems and output-feedback observability conservation
   (`PaperLib.Dynamics.dampingLtvGen`, `PaperLib.Dynamics.dampingObsGramian`,
   `PaperLib.Dynamics.weightedErrorLyapunov`)**: pointwise dissipation derivative, antitonicity,
   exact window dissipation identity, universal Loewner upper bound
   `(1 / 2) • P⁻¹ - dampingObsGramian P G σ₀ (σ₀ + δ₀) ≥ 0`, automatic contraction-rate bounds
   `0 ≤ 1 - 2 * ε̃ * λ_min(P) < 1` without auxiliary smallness assumptions, single-step and
   `k`-step geometric decay, asymptotic convergence, the Tao / Zhang–Zhang output-feedback
   observability lower bound, and global convergence under bounded regressor PE
   (`PaperLib.Dynamics.tendsto_zero_of_regressorGramian_pe`).

Planar rotating-regressor positive and sharpness witnesses (`PaperLib.Dynamics.rotatingRegressor`,
`PaperLib.Dynamics.scaledRotatingRegressor`) are developed in
`PaperLib.Optimization.Control.PersistenceOfExcitation.PlanarRotatingWitnesses`.

## Main declarations

- `PaperLib.Dynamics.ltvStateTransition`, `PaperLib.Dynamics.ltvStateTransition_def`,
  `PaperLib.Dynamics.ltvStateTransition_self`, `PaperLib.Dynamics.ltvStateTransition_mul`,
  `PaperLib.Dynamics.ltvStateTransition_mul_swap_eq_one`,
  `PaperLib.Dynamics.isUnit_ltvStateTransition`, `PaperLib.Dynamics.inv_ltvStateTransition`,
  `PaperLib.Dynamics.continuous_uncurry_ltvStateTransition`,
  `PaperLib.Dynamics.hasDerivAt_ltvStateTransition`,
  `PaperLib.Dynamics.hasDerivAt_ltvStateTransition_right`,
  `PaperLib.Dynamics.hasDerivAt_ltvStateTransition_mulVec`,
  `PaperLib.Dynamics.ltvStateTransition_const`, `PaperLib.Dynamics.ltvStateTransition_zero_gen`,
  `PaperLib.Dynamics.eq_ltvStateTransition_mulVec_of_hasDerivAt`,
  `PaperLib.Dynamics.eq_ltvStateTransition_mulVec_add_integral_of_hasDerivAt`.
- `PaperLib.Dynamics.ltvObsGramian`, `PaperLib.Dynamics.ltvObsGramian_def`,
  `PaperLib.Dynamics.regressorGramian`, `PaperLib.Dynamics.regressorGramian_def`,
  `PaperLib.Dynamics.ltvObsGramian_zero_gen_eq_regressorGramian`,
  `PaperLib.Dynamics.isHermitian_ltvObsGramian`, `PaperLib.Dynamics.isHermitian_regressorGramian`,
  `PaperLib.Dynamics.dotProduct_ltvObsGramian_mulVec`,
  `PaperLib.Dynamics.dotProduct_regressorGramian_mulVec`,
  `PaperLib.Dynamics.posSemidef_ltvObsGramian`, `PaperLib.Dynamics.posSemidef_regressorGramian`,
  `PaperLib.Dynamics.regressorGramian_add_adjacent`,
  `PaperLib.Dynamics.posSemidef_sub_regressorGramian_of_subset`,
  `PaperLib.Dynamics.sum_minEigenvalue_regressorGramian_le`,
  `PaperLib.Dynamics.posSemidef_regressorGramian_sub_of_int_grid`,
  `PaperLib.Dynamics.posSemidef_regressorGramian_sub_of_nat_grid`.
- `PaperLib.Dynamics.dampingLtvGen`, `PaperLib.Dynamics.dampingObsGramian`,
  `PaperLib.Dynamics.weightedErrorLyapunov`,
  `PaperLib.Dynamics.hasDerivAt_weightedErrorLyapunov_damping`,
  `PaperLib.Dynamics.antitone_weightedErrorLyapunov_damping`,
  `PaperLib.Dynamics.weightedErrorLyapunov_add_eq_sub_dampingObsGramian`,
  `PaperLib.Dynamics.posSemidef_half_inv_sub_dampingObsGramian`,
  `PaperLib.Dynamics.damping_contraction_rate_bounds_and_step`,
  `PaperLib.Dynamics.weightedErrorLyapunov_add_nat_mul_le`,
  `PaperLib.Dynamics.weightedErrorLyapunov_rayleigh_sandwich_on_Ioc`,
  `PaperLib.Dynamics.tendsto_weightedErrorLyapunov_zero_of_dampingObsGramian_pe`,
  `PaperLib.Dynamics.tendsto_zero_of_dampingObsGramian_pe`,
  `PaperLib.Dynamics.posSemidef_dampingObsGramian_sub_of_regressorGramian_pe`,
  `PaperLib.Dynamics.tendsto_weightedErrorLyapunov_zero_of_regressorGramian_pe`,
  `PaperLib.Dynamics.tendsto_zero_of_regressorGramian_pe`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PaperLib.Dynamics

/-! ### Part 1: LTV State-Transition Matrix -/

section LtvStateTransition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time linear time-varying (LTV) state-transition matrix (propagator)
`Φ(t, t₀) = Γ_L(A; t) * Γ_R(-A; t₀)` for the matrix differential system `z'(t) = A(t) *ᵥ z(t)`. -/
noncomputable def ltvStateTransition (A : ℝ → Matrix n n ℝ) (t t₀ : ℝ) : Matrix n n ℝ :=
  TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t₀

/-- Definitional unfolding of `PaperLib.Dynamics.ltvStateTransition`. -/
theorem ltvStateTransition_def (A : ℝ → Matrix n n ℝ) (t t₀ : ℝ) :
    ltvStateTransition A t t₀ = TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t₀ := by
  rfl

/-- At `t = t₀ = 0`, `ltvStateTransition A 0 0 = 1` without continuity hypotheses. -/
@[simp, grind =]
theorem ltvStateTransition_zero_zero (A : ℝ → Matrix n n ℝ) :
    ltvStateTransition A 0 0 = 1 := by
  simp [ltvStateTransition]

/-- For continuous `A`, the state-transition matrix at equal times equals the identity:
`Φ(t₀, t₀) = 1`. -/
@[simp]
theorem ltvStateTransition_self {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t₀ : ℝ) :
    ltvStateTransition A t₀ t₀ = 1 :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t₀

/-- Two-parameter cocycle (Chapman–Kolmogorov) identity `Φ(t₂, t₁) * Φ(t₁, t₀) = Φ(t₂, t₀)` for a
continuous generator `A`. -/
theorem ltvStateTransition_mul {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t₂ t₁ t₀ : ℝ) :
    ltvStateTransition A t₂ t₁ * ltvStateTransition A t₁ t₀ = ltvStateTransition A t₂ t₀ := by
  calc ltvStateTransition A t₂ t₁ * ltvStateTransition A t₁ t₀
      = TauCeti.dysonSeriesLeft A t₂ *
          (TauCeti.dysonSeries (-A) t₁ * TauCeti.dysonSeriesLeft A t₁) *
          TauCeti.dysonSeries (-A) t₀ := by
        simp only [ltvStateTransition, Matrix.mul_assoc]
    _ = ltvStateTransition A t₂ t₀ := by
        rw [TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hA t₁, Matrix.mul_one, ltvStateTransition]

/-- Time-reversal inverse identity `Φ(t₀, t₁) * Φ(t₁, t₀) = 1` for continuous `A`. -/
theorem ltvStateTransition_mul_swap_eq_one {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (t₀ t₁ : ℝ) :
    ltvStateTransition A t₀ t₁ * ltvStateTransition A t₁ t₀ = 1 := by
  rw [ltvStateTransition_mul hA t₀ t₁ t₀, ltvStateTransition_self hA t₀]

/-- For continuous `A`, `ltvStateTransition A t t₀` is an invertible matrix at all `t, t₀ : ℝ`. -/
theorem isUnit_ltvStateTransition {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t t₀ : ℝ) :
    IsUnit (ltvStateTransition A t t₀) :=
  ⟨⟨ltvStateTransition A t t₀, ltvStateTransition A t₀ t,
      ltvStateTransition_mul_swap_eq_one hA t t₀,
      ltvStateTransition_mul_swap_eq_one hA t₀ t⟩, rfl⟩

/-- Matrix inverse of `ltvStateTransition`: `(Φ(t, t₀))⁻¹ = Φ(t₀, t)` for continuous `A`. -/
theorem inv_ltvStateTransition {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t t₀ : ℝ) :
    (ltvStateTransition A t t₀)⁻¹ = ltvStateTransition A t₀ t :=
  Matrix.inv_eq_left_inv (ltvStateTransition_mul_swap_eq_one hA t₀ t)

/-- Joint continuity of `(t, t₀) ↦ ltvStateTransition A t t₀` on `ℝ × ℝ` for continuous `A`. -/
theorem continuous_uncurry_ltvStateTransition {A : ℝ → Matrix n n ℝ} (hA : Continuous A) :
    Continuous (fun p : ℝ × ℝ ↦ ltvStateTransition A p.1 p.2) :=
  ((TauCeti.continuous_dysonSeriesLeft hA).comp continuous_fst).mul
    ((TauCeti.continuous_dysonSeries hA.neg).comp continuous_snd)

/-- Continuity of `t ↦ ltvStateTransition A t t₀` in the target time `t`. -/
theorem continuous_ltvStateTransition {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t₀ : ℝ) :
    Continuous (fun t ↦ ltvStateTransition A t t₀) :=
  (TauCeti.continuous_dysonSeriesLeft hA).mul continuous_const

/-- Continuity of `t₀ ↦ ltvStateTransition A t t₀` in the initial time `t₀`. -/
theorem continuous_ltvStateTransition_right {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous (fun t₀ ↦ ltvStateTransition A t t₀) :=
  continuous_const.mul (TauCeti.continuous_dysonSeries hA.neg)

/-- Forward matrix differential equation `d/dt Φ(t, t₀) = A(t) * Φ(t, t₀)`. -/
theorem hasDerivAt_ltvStateTransition {A : ℝ → Matrix n n ℝ} (hA : Continuous A) (t t₀ : ℝ) :
    HasDerivAt (fun s ↦ ltvStateTransition A s t₀) (A t * ltvStateTransition A t t₀) t := by
  simpa only [ltvStateTransition, Matrix.mul_assoc] using
    (TauCeti.hasDerivAt_dysonSeriesLeft hA t).mul_const (TauCeti.dysonSeries (-A) t₀)

/-- Backward matrix differential equation `d/dt₀ Φ(t, t₀) = -(Φ(t, t₀) * A(t₀))`. -/
theorem hasDerivAt_ltvStateTransition_right {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (t t₀ : ℝ) :
    HasDerivAt (fun s ↦ ltvStateTransition A t s) (-(ltvStateTransition A t t₀ * A t₀)) t₀ := by
  have hd := (TauCeti.hasDerivAt_dysonSeries hA.neg t₀).const_mul (TauCeti.dysonSeriesLeft A t)
  refine hd.congr_deriv ?_
  simp only [ltvStateTransition, Pi.neg_apply, mul_neg, Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma hasDerivAt_mulVec_of_hasDerivAt {m : Type*} {M : ℝ → Matrix m n ℝ}
    {M' : Matrix m n ℝ} {z : ℝ → n → ℝ} {z' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ M s *ᵥ z s) (M' *ᵥ z t + M t *ᵥ z') t := by
  rw [hasDerivAt_pi]
  intro i
  have hMij : ∀ j : n, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun j ↦
    (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) j
  have hzj : ∀ j : n, HasDerivAt (fun s ↦ z s j) (z' j) t := hasDerivAt_pi.mp hz
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, M s i j * z s j)
      (∑ j : n, (M' i j * z t j + M t i j * z' j)) t :=
    HasDerivAt.fun_sum (fun j _ ↦ (hMij j).mul (hzj j))
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum

omit [DecidableEq n] in
private lemma continuous_mulVec_of_continuous {m : Type*} {M : ℝ → Matrix m n ℝ}
    {z : ℝ → n → ℝ} (hM : Continuous M) (hz : Continuous z) :
    Continuous (fun s ↦ M s *ᵥ z s) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun s ↦ ∑ j : n, M s i j * z s j)
  fun_prop

/-- Vector propagator differential equation `d/dt (Φ(t, t₀) *ᵥ v) = A(t) *ᵥ (Φ(t, t₀) *ᵥ v)`. -/
theorem hasDerivAt_ltvStateTransition_mulVec {A : ℝ → Matrix n n ℝ} (hA : Continuous A)
    (t t₀ : ℝ) (v : n → ℝ) :
    HasDerivAt (fun s ↦ ltvStateTransition A s t₀ *ᵥ v)
      (A t *ᵥ (ltvStateTransition A t t₀ *ᵥ v)) t := by
  have hd := hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_ltvStateTransition hA t t₀)
    (hasDerivAt_const t v)
  simpa only [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] using hd

/-- For a constant generator `A(t) ≡ A₀`, `ltvStateTransition (fun _ ↦ A₀) t t₀` reduces to the
matrix exponential `exp((t - t₀) • A₀)`. -/
theorem ltvStateTransition_const (A₀ : Matrix n n ℝ) (t t₀ : ℝ) :
    ltvStateTransition (fun _ ↦ A₀) t t₀ = NormedSpace.exp ((t - t₀) • A₀) := by
  have hinv : TauCeti.dysonSeries (-(fun _ : ℝ ↦ A₀)) t₀ = NormedSpace.exp ((-t₀) • A₀) := by
    have h1 := TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (p := fun _ : ℝ ↦ A₀)
      continuous_const t₀
    rw [TauCeti.dysonSeriesLeft_const] at h1
    have h2 : NormedSpace.exp (t₀ • A₀) * NormedSpace.exp ((-t₀) • A₀) = 1 := by
      rw [← Matrix.exp_add_of_commute (t₀ • A₀) ((-t₀) • A₀)
        (((Commute.refl A₀).smul_left t₀).smul_right (-t₀)), ← add_smul, add_neg_cancel,
        zero_smul, NormedSpace.exp_zero]
    calc TauCeti.dysonSeries (-(fun _ : ℝ ↦ A₀)) t₀
        = TauCeti.dysonSeries (-(fun _ : ℝ ↦ A₀)) t₀ *
            (NormedSpace.exp (t₀ • A₀) * NormedSpace.exp ((-t₀) • A₀)) := by
          rw [h2, Matrix.mul_one]
      _ = (TauCeti.dysonSeries (-(fun _ : ℝ ↦ A₀)) t₀ * NormedSpace.exp (t₀ • A₀)) *
            NormedSpace.exp ((-t₀) • A₀) := by
          rw [Matrix.mul_assoc]
      _ = NormedSpace.exp ((-t₀) • A₀) := by
          rw [h1, Matrix.one_mul]
  rw [ltvStateTransition, TauCeti.dysonSeriesLeft_const, hinv,
    ← Matrix.exp_add_of_commute (t • A₀) ((-t₀) • A₀)
      (((Commute.refl A₀).smul_left t).smul_right (-t₀)),
    ← add_smul, ← sub_eq_add_neg]

/-- For the identically zero generator `0`, `ltvStateTransition 0 t t₀ = 1`. -/
@[simp, grind =]
theorem ltvStateTransition_zero_gen (t t₀ : ℝ) :
    ltvStateTransition (0 : ℝ → Matrix n n ℝ) t t₀ = 1 := by
  change ltvStateTransition (fun _ ↦ (0 : Matrix n n ℝ)) t t₀ = 1
  rw [ltvStateTransition_const, smul_zero, NormedSpace.exp_zero]

/-- **LTV inhomogeneous variation of constants (Duhamel formula)**: if `A` and `f` are continuous
and `z'(s) = A(s) *ᵥ z(s) + f(s)` for all `s : ℝ`, then
`z(t) = Φ(t, t₀) *ᵥ z(t₀) + ∫ s in t₀..t, Φ(t, s) *ᵥ f(s)`. -/
theorem eq_ltvStateTransition_mulVec_add_integral_of_hasDerivAt {A : ℝ → Matrix n n ℝ}
    {f z : ℝ → n → ℝ} (hA : Continuous A) (hf : Continuous f)
    (hz : ∀ s, HasDerivAt z (A s *ᵥ z s + f s) s) (t t₀ : ℝ) :
    z t = ltvStateTransition A t t₀ *ᵥ z t₀ +
      ∫ s in t₀..t, ltvStateTransition A t s *ᵥ f s := by
  let w : ℝ → n → ℝ := fun s ↦ TauCeti.dysonSeries (-A) s *ᵥ z s
  have hw_deriv : ∀ s, HasDerivAt w (TauCeti.dysonSeries (-A) s *ᵥ f s) s := fun s ↦ by
    have hd := hasDerivAt_mulVec_of_hasDerivAt (TauCeti.hasDerivAt_dysonSeries hA.neg s) (hz s)
    refine hd.congr_deriv ?_
    simp only [Pi.neg_apply, mul_neg, Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    abel
  have hw_int : IntervalIntegrable (fun s ↦ TauCeti.dysonSeries (-A) s *ᵥ f s) volume t₀ t :=
    (continuous_mulVec_of_continuous (TauCeti.continuous_dysonSeries hA.neg) hf).intervalIntegrable
      t₀ t
  have hftc : w t - w t₀ = ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ f s := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hw_deriv s) hw_int]
  have hwt : w t = w t₀ + ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ f s :=
    eq_add_of_sub_eq' hftc
  have hcomm := ((TauCeti.dysonSeriesLeft A t).mulVecLin.toContinuousLinearMap)
    |>.intervalIntegral_comp_comm hw_int
  calc z t
      = (TauCeti.dysonSeriesLeft A t * TauCeti.dysonSeries (-A) t) *ᵥ z t := by
        rw [TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hA t, Matrix.one_mulVec]
    _ = TauCeti.dysonSeriesLeft A t *ᵥ w t := by
        rw [Matrix.mulVec_mulVec]
    _ = TauCeti.dysonSeriesLeft A t *ᵥ w t₀ +
          TauCeti.dysonSeriesLeft A t *ᵥ ∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ f s := by
        rw [hwt, Matrix.mulVec_add]
    _ = ltvStateTransition A t t₀ *ᵥ z t₀ +
          ∫ s in t₀..t, ltvStateTransition A t s *ᵥ f s := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, ← ltvStateTransition_def]
        congr 1
        change (TauCeti.dysonSeriesLeft A t).mulVecLin.toContinuousLinearMap
            (∫ s in t₀..t, TauCeti.dysonSeries (-A) s *ᵥ f s) = _
        rw [← hcomm]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change TauCeti.dysonSeriesLeft A t *ᵥ (TauCeti.dysonSeries (-A) s *ᵥ f s) = _
        rw [Matrix.mulVec_mulVec, ← ltvStateTransition_def]

/-- **LTV homogeneous trajectory uniqueness**: if `A` is continuous and `z'(s) = A(s) *ᵥ z(s)` for
all `s : ℝ`, then `z(t) = Φ(t, t₀) *ᵥ z(t₀)` for all `t, t₀ : ℝ`. -/
theorem eq_ltvStateTransition_mulVec_of_hasDerivAt {A : ℝ → Matrix n n ℝ} {z : ℝ → n → ℝ}
    (hA : Continuous A) (hz : ∀ s, HasDerivAt z (A s *ᵥ z s) s) (t t₀ : ℝ) :
    z t = ltvStateTransition A t t₀ *ᵥ z t₀ := by
  have h := eq_ltvStateTransition_mulVec_add_integral_of_hasDerivAt hA
    (f := fun _ ↦ 0) continuous_const (fun s ↦ by simpa only [add_zero] using hz s) t t₀
  simpa only [Matrix.mulVec_zero, intervalIntegral.integral_zero, add_zero] using h

end LtvStateTransition

/-! ### Part 2: LTV Observability Gramians, Regressor Gramians, and Weyl Subinterval Grid PE -/

section GramiansAndGridPE

variable {n m : Type*} [Fintype n] [Fintype m]

private noncomputable def transposeLinearIsometry [DecidableEq n] :
    Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

/-- Continuous-time LTV observability Gramian of `(A, C)` over `[t₀, t₁]`:
`∫ τ in t₀..t₁, (Φ(τ, t₀))ᵀ * (C τ)ᵀ * C τ * Φ(τ, t₀)`. -/
noncomputable def ltvObsGramian [DecidableEq n] (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  ∫ τ in t₀..t₁, (ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀

/-- Definitional unfolding of `PaperLib.Dynamics.ltvObsGramian`. -/
theorem ltvObsGramian_def [DecidableEq n] (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t₁ : ℝ) :
    ltvObsGramian A C t₀ t₁ =
      ∫ τ in t₀..t₁, (ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀ := by
  rfl

/-- On a degenerate interval `[t₀, t₀]`, `ltvObsGramian` vanishes. -/
@[simp, grind =]
theorem ltvObsGramian_self [DecidableEq n] (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ : ℝ) :
    ltvObsGramian A C t₀ t₀ = 0 := by
  simp [ltvObsGramian]

/-- Continuous-time regressor information Gramian `∫ τ in t₀..t₁, G τ * (G τ)ᵀ` for
`G : ℝ → Matrix n m ℝ`. -/
noncomputable def regressorGramian [DecidableEq n] (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    Matrix n n ℝ :=
  ∫ τ in t₀..t₁, G τ * (G τ)ᵀ

/-- Definitional unfolding of `PaperLib.Dynamics.regressorGramian`. -/
theorem regressorGramian_def [DecidableEq n] (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    regressorGramian G t₀ t₁ = ∫ τ in t₀..t₁, G τ * (G τ)ᵀ := by
  rfl

/-- On a degenerate interval `[t₀, t₀]`, `regressorGramian` vanishes. -/
@[simp, grind =]
theorem regressorGramian_self [DecidableEq n] (G : ℝ → Matrix n m ℝ) (t₀ : ℝ) :
    regressorGramian G t₀ t₀ = 0 := by
  simp [regressorGramian]

/-- Zero-generator reduction: `ltvObsGramian 0 (fun t ↦ (G t)ᵀ) t₀ t₁ = regressorGramian G t₀ t₁`.
-/
theorem ltvObsGramian_zero_gen_eq_regressorGramian [DecidableEq n] (G : ℝ → Matrix n m ℝ)
    (t₀ t₁ : ℝ) :
    ltvObsGramian 0 (fun t ↦ (G t)ᵀ) t₀ t₁ = regressorGramian G t₀ t₁ := by
  rw [ltvObsGramian_def, regressorGramian_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp [ltvStateTransition_zero_gen]

/-- `ltvObsGramian A C t₀ t₁` is unconditionally Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_ltvObsGramian [DecidableEq n] (A : ℝ → Matrix n n ℝ) (C : ℝ → Matrix m n ℝ)
    (t₀ t₁ : ℝ) :
    (ltvObsGramian A C t₀ t₁).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  change transposeLinearIsometry (ltvObsGramian A C t₀ t₁) = ltvObsGramian A C t₀ t₁
  rw [ltvObsGramian_def, ← transposeLinearIsometry.intervalIntegral_comp_comm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change ((ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀)ᵀ = _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- `regressorGramian G t₀ t₁` is unconditionally Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_regressorGramian [DecidableEq n] (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    (regressorGramian G t₀ t₁).IsHermitian := by
  rw [← ltvObsGramian_zero_gen_eq_regressorGramian]
  exact isHermitian_ltvObsGramian 0 (fun t ↦ (G t)ᵀ) t₀ t₁

private lemma continuous_matrix_transpose {k l : Type*} {M : ℝ → Matrix k l ℝ}
    (hM : Continuous M) : Continuous (fun t ↦ (M t)ᵀ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply i).comp (continuous_apply j : Continuous fun N : Matrix k l ℝ ↦ N j)).comp hM

private lemma continuous_matrix_mul {k l p : Type*} [Fintype l] {M : ℝ → Matrix k l ℝ}
    {N : ℝ → Matrix l p ℝ} (hM : Continuous M) (hN : Continuous N) :
    Continuous (fun t ↦ M t * N t) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous (fun t ↦ ∑ r : l, M t i r * N t r j)
  fun_prop

private lemma continuous_ltvObsGramian_integrand [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : Continuous A) (hC : Continuous C) (t₀ : ℝ) :
    Continuous (fun τ ↦ (ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀) :=
  continuous_matrix_mul
    (continuous_matrix_mul
      (continuous_matrix_mul
        (continuous_matrix_transpose (continuous_ltvStateTransition hA t₀))
        (continuous_matrix_transpose hC))
      hC)
    (continuous_ltvStateTransition hA t₀)

omit [Fintype n] in
private lemma continuous_regressorGramian_integrand {G : ℝ → Matrix n m ℝ} (hG : Continuous G) :
    Continuous (fun τ ↦ G τ * (G τ)ᵀ) :=
  continuous_matrix_mul hG (continuous_matrix_transpose hG)

private lemma dotProduct_self_nonneg_real {k : Type*} [Fintype k] (w : k → ℝ) :
    0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)

/-- Quadratic-form output-energy identity for `ltvObsGramian`:
`v ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ v) = ∫ τ in t₀..t₁, ‖C τ *ᵥ (Φ(τ, t₀) *ᵥ v)‖₂²`. -/
theorem dotProduct_ltvObsGramian_mulVec [DecidableEq n] {A : ℝ → Matrix n n ℝ}
    {C : ℝ → Matrix m n ℝ} (hA : Continuous A) (hC : Continuous C) (t₀ t₁ : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (ltvObsGramian A C t₀ t₁ *ᵥ v) =
      ∫ τ in t₀..t₁,
        (C τ *ᵥ (ltvStateTransition A τ t₀ *ᵥ v)) ⬝ᵥ
          (C τ *ᵥ (ltvStateTransition A τ t₀ *ᵥ v)) := by
  let q : Matrix n n ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hint : IntervalIntegrable
      (fun τ ↦ (ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀)
      volume t₀ t₁ :=
    (continuous_ltvObsGramian_integrand hA hC t₀).intervalIntegrable t₀ t₁
  have hcomm := q.toContinuousLinearMap.intervalIntegral_comp_comm hint
  change q.toContinuousLinearMap (ltvObsGramian A C t₀ t₁) = _
  rw [ltvObsGramian_def, ← hcomm]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  change v ⬝ᵥ (((ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ * C τ * ltvStateTransition A τ t₀) *ᵥ v) = _
  rw [Matrix.mul_assoc ((ltvStateTransition A τ t₀)ᵀ * (C τ)ᵀ) (C τ) (ltvStateTransition A τ t₀),
    ← Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, ← Matrix.mulVec_mulVec]

/-- Quadratic-form output-energy identity for `regressorGramian`:
`v ⬝ᵥ (regressorGramian G t₀ t₁ *ᵥ v) = ∫ τ in t₀..t₁, ((G τ)ᵀ *ᵥ v) ⬝ᵥ ((G τ)ᵀ *ᵥ v)`. -/
theorem dotProduct_regressorGramian_mulVec [DecidableEq n] {G : ℝ → Matrix n m ℝ}
    (hG : Continuous G) (t₀ t₁ : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (regressorGramian G t₀ t₁ *ᵥ v) =
      ∫ τ in t₀..t₁, ((G τ)ᵀ *ᵥ v) ⬝ᵥ ((G τ)ᵀ *ᵥ v) := by
  rw [← ltvObsGramian_zero_gen_eq_regressorGramian,
    dotProduct_ltvObsGramian_mulVec continuous_zero (continuous_matrix_transpose hG)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp [ltvStateTransition_zero_gen]

/-- For `t₀ ≤ t₁` and continuous `A, C`, `ltvObsGramian A C t₀ t₁` is positive semidefinite. -/
theorem posSemidef_ltvObsGramian [DecidableEq n] {A : ℝ → Matrix n n ℝ} {C : ℝ → Matrix m n ℝ}
    (hA : Continuous A) (hC : Continuous C) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (ltvObsGramian A C t₀ t₁).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_ltvObsGramian A C t₀ t₁, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_ltvObsGramian_mulVec hA hC t₀ t₁ v]
  exact intervalIntegral.integral_nonneg ht fun τ _ ↦ dotProduct_self_nonneg_real _

/-- For `t₀ ≤ t₁` and continuous `G`, `regressorGramian G t₀ t₁` is positive semidefinite. -/
theorem posSemidef_regressorGramian [DecidableEq n] {G : ℝ → Matrix n m ℝ}
    (hG : Continuous G) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (regressorGramian G t₀ t₁).PosSemidef := by
  rw [← ltvObsGramian_zero_gen_eq_regressorGramian]
  exact posSemidef_ltvObsGramian continuous_zero (continuous_matrix_transpose hG) ht

/-- Adjacent interval additivity of `regressorGramian`:
`regressorGramian G a b + regressorGramian G b c = regressorGramian G a c`. -/
theorem regressorGramian_add_adjacent [DecidableEq n] {G : ℝ → Matrix n m ℝ}
    (hG : Continuous G) (a b c : ℝ) :
    regressorGramian G a b + regressorGramian G b c = regressorGramian G a c :=
  intervalIntegral.integral_add_adjacent_intervals
    ((continuous_regressorGramian_integrand hG).intervalIntegrable a b)
    ((continuous_regressorGramian_integrand hG).intervalIntegrable b c)

/-- **Subinterval Loewner monotonicity of `regressorGramian`**: if `a' ≤ b'` and
`[a', b'] ⊆ [a, b]`, then `(regressorGramian G a b - regressorGramian G a' b').PosSemidef`. -/
theorem posSemidef_sub_regressorGramian_of_subset [DecidableEq n] {G : ℝ → Matrix n m ℝ}
    (hG : Continuous G) {a b a' b' : ℝ} (ha'b' : a' ≤ b') (hsub : Icc a' b' ⊆ Icc a b) :
    (regressorGramian G a b - regressorGramian G a' b').PosSemidef := by
  have ha : a ≤ a' := (hsub (left_mem_Icc.mpr ha'b')).1
  have hb : b' ≤ b := (hsub (right_mem_Icc.mpr ha'b')).2
  have hsplit : regressorGramian G a b - regressorGramian G a' b' =
      regressorGramian G a a' + regressorGramian G b' b := by
    have h1 := regressorGramian_add_adjacent hG a a' b
    have h2 := regressorGramian_add_adjacent hG a' b' b
    rw [← h1, ← h2]
    abel
  rw [hsplit]
  exact (posSemidef_regressorGramian hG ha).add (posSemidef_regressorGramian hG hb)

/-- **Weyl subinterval minimum-eigenvalue superadditivity** for `regressorGramian`:
`∑ j ∈ range k, λ_min(O_G(t₀ + j ν, t₀ + (j + 1) ν)) ≤ λ_min(O_G(t₀, t₀ + k ν))`. -/
theorem sum_minEigenvalue_regressorGramian_le [DecidableEq n] [Nonempty n]
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) (t₀ ν : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k,
        (isHermitian_regressorGramian (G := G)
          (t₀ + (j : ℝ) * ν) (t₀ + ((j : ℝ) + 1) * ν)).minEigenvalue) ≤
      (isHermitian_regressorGramian (G := G) t₀ (t₀ + (k : ℝ) * ν)).minEigenvalue := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero]
    rw [(isHermitian_regressorGramian (G := G) t₀ t₀).minEigenvalue_congr
      (regressorGramian_self G t₀) Matrix.isHermitian_zero, Matrix.IsHermitian.minEigenvalue_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hadj : regressorGramian G t₀ (t₀ + (k : ℝ) * ν) +
        regressorGramian G (t₀ + (k : ℝ) * ν) (t₀ + ((k : ℝ) + 1) * ν) =
        regressorGramian G t₀ (t₀ + ((k : ℕ) + 1 : ℕ) * ν) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        regressorGramian_add_adjacent hG t₀ (t₀ + (k : ℝ) * ν) (t₀ + ((k : ℝ) + 1) * ν)
    have hweyl := (isHermitian_regressorGramian (G := G) t₀ (t₀ + (k : ℝ) * ν)).le_minEigenvalue_add
      (isHermitian_regressorGramian (G := G) (t₀ + (k : ℝ) * ν) (t₀ + ((k : ℝ) + 1) * ν))
    rw [Matrix.IsHermitian.minEigenvalue_congr hadj _
      (isHermitian_regressorGramian (G := G) t₀ (t₀ + ((k + 1 : ℕ) : ℝ) * ν))] at hweyl
    linarith

omit [Fintype m] in
private lemma posSemidef_sub_smul_one_of_le_minEigenvalue [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {ε : ℝ} (hε : ε ≤ hM.minEigenvalue) :
    (M - ε • (1 : Matrix n n ℝ)).PosSemidef := by
  have hsymm : (M - ε • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, hM.eq,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact (mul_le_mul_of_nonneg_right hε (dotProduct_self_nonneg_real v)).trans
    (hM.minEigenvalue_mul_dotProduct_le v)

/-- **Whole-line sliding-grid persistence of excitation**: if `0 < ν` and the sum of subinterval
minimum eigenvalues over every `r`-block `[(q + j) ν, (q + j + 1) ν]` (`q : ℤ`) is at least `ε`,
then `(regressorGramian G σ₀ (σ₀ + (r + 1) * ν) - ε • 1).PosSemidef` for every `σ₀ : ℝ`. -/
theorem posSemidef_regressorGramian_sub_of_int_grid [DecidableEq n] [Nonempty n]
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) {ν ε : ℝ} {r : ℕ} (hν : 0 < ν)
    (hgrid : ∀ q : ℤ, ε ≤ ∑ j ∈ Finset.range r,
      (isHermitian_regressorGramian (G := G)
        (((q : ℝ) + (j : ℝ)) * ν) (((q : ℝ) + (j : ℝ) + 1) * ν)).minEigenvalue)
    (σ₀ : ℝ) :
    (regressorGramian G σ₀ (σ₀ + ((r : ℝ) + 1) * ν) - ε • (1 : Matrix n n ℝ)).PosSemidef := by
  let q : ℤ := ⌈σ₀ / ν⌉
  have hq_low : σ₀ ≤ (q : ℝ) * ν := (div_le_iff₀ hν).mp (Int.le_ceil (σ₀ / ν))
  have hq_high : (q : ℝ) * ν < σ₀ + ν := by
    have hlt : (q : ℝ) < σ₀ / ν + 1 := Int.ceil_lt_add_one (σ₀ / ν)
    have hmul := mul_lt_mul_of_pos_right hlt hν
    linarith [div_mul_cancel₀ σ₀ hν.ne']
  have hab' : (q : ℝ) * ν ≤ (q : ℝ) * ν + (r : ℝ) * ν :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) hν.le)
  have hsub : Icc ((q : ℝ) * ν) ((q : ℝ) * ν + (r : ℝ) * ν) ⊆
      Icc σ₀ (σ₀ + ((r : ℝ) + 1) * ν) :=
    Icc_subset_Icc hq_low (by linarith)
  have hmono := posSemidef_sub_regressorGramian_of_subset hG hab' hsub
  have hsum : ε ≤ (isHermitian_regressorGramian (G := G)
      ((q : ℝ) * ν) ((q : ℝ) * ν + (r : ℝ) * ν)).minEigenvalue := by
    refine (hgrid q).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (sum_minEigenvalue_regressorGramian_le hG ((q : ℝ) * ν) ν r)
    exact le_of_eq (Matrix.IsHermitian.minEigenvalue_congr
      (by congr 1 <;> ring) _ _)
  have hbase := posSemidef_sub_smul_one_of_le_minEigenvalue
    (isHermitian_regressorGramian (G := G) ((q : ℝ) * ν) ((q : ℝ) * ν + (r : ℝ) * ν)) hsum
  have hadd := hmono.add hbase
  simpa only [sub_add_sub_cancel] using hadd

/-- **Half-line sliding-grid persistence of excitation**: if `0 < ν` and the sum of subinterval
minimum eigenvalues over every `r`-block `[t₀ + (q + j) ν, t₀ + (q + j + 1) ν]` (`q : ℕ`) is at
least `ε`, then `(regressorGramian G σ₀ (σ₀ + (r + 1) * ν) - ε • 1).PosSemidef` for every
`σ₀ ≥ t₀`. -/
theorem posSemidef_regressorGramian_sub_of_nat_grid [DecidableEq n] [Nonempty n]
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) {t₀ ν ε : ℝ} {r : ℕ} (hν : 0 < ν)
    (hgrid : ∀ q : ℕ, ε ≤ ∑ j ∈ Finset.range r,
      (isHermitian_regressorGramian (G := G)
        (t₀ + ((q : ℝ) + (j : ℝ)) * ν) (t₀ + ((q : ℝ) + (j : ℝ) + 1) * ν)).minEigenvalue)
    {σ₀ : ℝ} (hσ₀ : t₀ ≤ σ₀) :
    (regressorGramian G σ₀ (σ₀ + ((r : ℝ) + 1) * ν) - ε • (1 : Matrix n n ℝ)).PosSemidef := by
  let q : ℕ := ⌈(σ₀ - t₀) / ν⌉₊
  have hdiv_nonneg : 0 ≤ (σ₀ - t₀) / ν := div_nonneg (sub_nonneg.mpr hσ₀) hν.le
  have hq_low : σ₀ ≤ t₀ + (q : ℝ) * ν := by
    have hle := (div_le_iff₀ hν).mp (Nat.le_ceil ((σ₀ - t₀) / ν))
    linarith
  have hq_high : t₀ + (q : ℝ) * ν ≤ σ₀ + ν := by
    have hlt : (q : ℝ) < (σ₀ - t₀) / ν + 1 := Nat.ceil_lt_add_one hdiv_nonneg
    have hmul := mul_lt_mul_of_pos_right hlt hν
    linarith [div_mul_cancel₀ (σ₀ - t₀) hν.ne']
  have hab' : t₀ + (q : ℝ) * ν ≤ t₀ + (q : ℝ) * ν + (r : ℝ) * ν :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) hν.le)
  have hsub : Icc (t₀ + (q : ℝ) * ν) (t₀ + (q : ℝ) * ν + (r : ℝ) * ν) ⊆
      Icc σ₀ (σ₀ + ((r : ℝ) + 1) * ν) :=
    Icc_subset_Icc hq_low (by linarith)
  have hmono := posSemidef_sub_regressorGramian_of_subset hG hab' hsub
  have hsum : ε ≤ (isHermitian_regressorGramian (G := G)
      (t₀ + (q : ℝ) * ν) (t₀ + (q : ℝ) * ν + (r : ℝ) * ν)).minEigenvalue := by
    refine (hgrid q).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (sum_minEigenvalue_regressorGramian_le hG (t₀ + (q : ℝ) * ν) ν r)
    exact le_of_eq (Matrix.IsHermitian.minEigenvalue_congr
      (by congr 1 <;> ring) _ _)
  have hbase := posSemidef_sub_smul_one_of_le_minEigenvalue
    (isHermitian_regressorGramian (G := G)
      (t₀ + (q : ℝ) * ν) (t₀ + (q : ℝ) * ν + (r : ℝ) * ν)) hsum
  have hadd := hmono.add hbase
  simpa only [sub_add_sub_cancel] using hadd

end GramiansAndGridPE

/-! ### Part 3: Damping LTV System, Output-Feedback UCO Conservation, and Exponential Decay -/

section DampingAndOutputFeedbackUCO

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Preconditioned gradient-damping LTV generator `A_{P,G}(t) = -(P * G(t) * (G(t))ᵀ)`. -/
def dampingLtvGen (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t : ℝ) : Matrix n n ℝ :=
  -(P * G t * (G t)ᵀ)

omit [DecidableEq n] in
/-- Definitional unfolding of `PaperLib.Dynamics.dampingLtvGen`. -/
theorem dampingLtvGen_def (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t : ℝ) :
    dampingLtvGen P G t = -(P * G t * (G t)ᵀ) := by rfl

omit [DecidableEq n] in
/-- Evaluation formula for `PaperLib.Dynamics.dampingLtvGen`. -/
theorem dampingLtvGen_apply (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t : ℝ) :
    dampingLtvGen P G t = -(P * G t * (G t)ᵀ) := by rfl

/-- Closed-loop observability Gramian `ltvObsGramian (dampingLtvGen P G) (fun t ↦ (G t)ᵀ) t₀ t₁`
of the preconditioned gradient-damping LTV system. -/
noncomputable def dampingObsGramian (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    Matrix n n ℝ :=
  ltvObsGramian (dampingLtvGen P G) (fun t ↦ (G t)ᵀ) t₀ t₁

/-- Definitional unfolding of `PaperLib.Dynamics.dampingObsGramian`. -/
theorem dampingObsGramian_def (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    dampingObsGramian P G t₀ t₁ =
      ltvObsGramian (dampingLtvGen P G) (fun t ↦ (G t)ᵀ) t₀ t₁ := by rfl

/-- `dampingObsGramian P G t₀ t₁` is unconditionally Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_dampingObsGramian (P : Matrix n n ℝ) (G : ℝ → Matrix n m ℝ) (t₀ t₁ : ℝ) :
    (dampingObsGramian P G t₀ t₁).IsHermitian :=
  isHermitian_ltvObsGramian (dampingLtvGen P G) (fun t ↦ (G t)ᵀ) t₀ t₁

/-- Weighted quadratic error Lyapunov function `V_P(z) = (1 / 2) * (z ⬝ᵥ (P⁻¹ *ᵥ z))`. -/
noncomputable def weightedErrorLyapunov (P : Matrix n n ℝ) (z : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (P⁻¹ *ᵥ z))

/-- Definitional unfolding of `PaperLib.Dynamics.weightedErrorLyapunov`. -/
theorem weightedErrorLyapunov_def (P : Matrix n n ℝ) (z : n → ℝ) :
    weightedErrorLyapunov P z = (1 / 2 : ℝ) * (z ⬝ᵥ (P⁻¹ *ᵥ z)) := by rfl

/-- At `z = 0`, `weightedErrorLyapunov P 0 = 0`. -/
@[simp, grind =]
theorem weightedErrorLyapunov_zero (P : Matrix n n ℝ) :
    weightedErrorLyapunov P 0 = 0 := by
  simp [weightedErrorLyapunov]

omit [DecidableEq n] [Fintype m] in
private lemma dotProduct_mulVec_symm_real {H : Matrix n n ℝ} (hH : H.IsHermitian)
    (u v : n → ℝ) : u ⬝ᵥ H *ᵥ v = v ⬝ᵥ H *ᵥ u := by
  have htr : Hᵀ = H := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  calc u ⬝ᵥ H *ᵥ v = (u ᵥ* H) ⬝ᵥ v := Matrix.dotProduct_mulVec u H v
    _ = (Hᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ H *ᵥ u := by rw [htr, dotProduct_comm]

omit [Fintype m] in
private lemma weightedErrorLyapunov_nonneg {P : Matrix n n ℝ} (hP : P.PosDef) (z : n → ℝ) :
    0 ≤ weightedErrorLyapunov P z := by
  rw [weightedErrorLyapunov_def]
  exact mul_nonneg (by norm_num)
    (by simpa only [star_trivial] using hP.inv.posSemidef.dotProduct_mulVec_nonneg z)

omit [DecidableEq n] in
private lemma continuous_dampingLtvGen (P : Matrix n n ℝ) {G : ℝ → Matrix n m ℝ}
    (hG : Continuous G) : Continuous (dampingLtvGen P G) :=
  (continuous_matrix_mul (continuous_matrix_mul continuous_const hG)
    (continuous_matrix_transpose hG)).neg

/-- **Pointwise Lyapunov dissipation derivative**: for `P.PosDef`, any curve `z` satisfying
`HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t` obeys
`HasDerivAt (fun s ↦ weightedErrorLyapunov P (z s)) (-(((G t)ᵀ *ᵥ z t) ⬝ᵥ ((G t)ᵀ *ᵥ z t))) t`. -/
theorem hasDerivAt_weightedErrorLyapunov_damping {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} {z : ℝ → n → ℝ} {t : ℝ}
    (hz : HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    HasDerivAt (fun s ↦ weightedErrorLyapunov P (z s))
      (-(((G t)ᵀ *ᵥ z t) ⬝ᵥ ((G t)ᵀ *ᵥ z t))) t := by
  let z' := dampingLtvGen P G t *ᵥ z t
  have hzi : ∀ i : n, HasDerivAt (fun s ↦ z s i) (z' i) t := hasDerivAt_pi.mp hz
  have hPz : HasDerivAt (fun s ↦ P⁻¹ *ᵥ z s) (P⁻¹ *ᵥ z') t := by
    simpa only [Matrix.zero_mulVec, zero_add] using
      hasDerivAt_mulVec_of_hasDerivAt (hasDerivAt_const t P⁻¹) hz
  have hPzi : ∀ i : n, HasDerivAt (fun s ↦ (P⁻¹ *ᵥ z s) i) ((P⁻¹ *ᵥ z') i) t :=
    hasDerivAt_pi.mp hPz
  have hsum : HasDerivAt (fun s ↦ ∑ i : n, z s i * (P⁻¹ *ᵥ z s) i)
      (∑ i : n, (z' i * (P⁻¹ *ᵥ z t) i + z t i * (P⁻¹ *ᵥ z') i)) t :=
    HasDerivAt.fun_sum (fun i _ ↦ (hzi i).mul (hPzi i))
  have hdot : HasDerivAt (fun s ↦ z s ⬝ᵥ P⁻¹ *ᵥ z s) (2 * (z t ⬝ᵥ P⁻¹ *ᵥ z')) t := by
    have hsum' : HasDerivAt (fun s ↦ z s ⬝ᵥ P⁻¹ *ᵥ z s)
        (z' ⬝ᵥ P⁻¹ *ᵥ z t + z t ⬝ᵥ P⁻¹ *ᵥ z') t := by
      simpa only [dotProduct, Finset.sum_add_distrib] using hsum
    refine hsum'.congr_deriv ?_
    rw [dotProduct_mulVec_symm_real hP.inv.isHermitian z' (z t)]
    ring
  refine (hdot.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPz' : P⁻¹ *ᵥ z' = -((G t * (G t)ᵀ) *ᵥ z t) := by
    dsimp only [z', dampingLtvGen]
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc P⁻¹ (P * G t) (G t)ᵀ, ← Matrix.mul_assoc P⁻¹ P (G t),
      Matrix.nonsing_inv_mul P hdetP, Matrix.one_mul]
  rw [hPz', dotProduct_neg, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  ring

/-- **Monotone nonincrease of `weightedErrorLyapunov`** along global solutions of
`z'(t) = dampingLtvGen P G t *ᵥ z(t)`. -/
theorem antitone_weightedErrorLyapunov_damping {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} {z : ℝ → n → ℝ}
    (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    Antitone (fun t ↦ weightedErrorLyapunov P (z t)) :=
  antitone_of_hasDerivAt_nonpos
    (fun t ↦ hasDerivAt_weightedErrorLyapunov_damping hP (hz t))
    (fun _ ↦ neg_nonpos.mpr (dotProduct_self_nonneg_real _))

/-- **Exact window dissipation identity** for the gradient-damping LTV system:
`weightedErrorLyapunov P (z (σ₀ + δ₀)) = weightedErrorLyapunov P (z σ₀) - z σ₀ ⬝ᵥ (W *ᵥ z σ₀)`. -/
theorem weightedErrorLyapunov_add_eq_sub_dampingObsGramian {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) {z : ℝ → n → ℝ}
    (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) (σ₀ δ₀ : ℝ) :
    weightedErrorLyapunov P (z (σ₀ + δ₀)) =
      weightedErrorLyapunov P (z σ₀) -
        z σ₀ ⬝ᵥ (dampingObsGramian P G σ₀ (σ₀ + δ₀) *ᵥ z σ₀) := by
  have hA : Continuous (dampingLtvGen P G) := continuous_dampingLtvGen P hG
  have hz_cont : Continuous z :=
    continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
  have hd_cont : Continuous (fun τ ↦ -(((G τ)ᵀ *ᵥ z τ) ⬝ᵥ ((G τ)ᵀ *ᵥ z τ))) := by
    have _hy_cont : Continuous (fun τ ↦ (G τ)ᵀ *ᵥ z τ) :=
      continuous_mulVec_of_continuous (continuous_matrix_transpose hG) hz_cont
    change Continuous (fun τ ↦ -(∑ j : m, ((G τ)ᵀ *ᵥ z τ) j * ((G τ)ᵀ *ᵥ z τ) j))
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_weightedErrorLyapunov_damping hP (hz τ))
    (hd_cont.intervalIntegrable σ₀ (σ₀ + δ₀))
  have hgram : z σ₀ ⬝ᵥ (dampingObsGramian P G σ₀ (σ₀ + δ₀) *ᵥ z σ₀) =
      ∫ τ in σ₀..(σ₀ + δ₀), ((G τ)ᵀ *ᵥ z τ) ⬝ᵥ ((G τ)ᵀ *ᵥ z τ) := by
    rw [dampingObsGramian_def,
      dotProduct_ltvObsGramian_mulVec hA (continuous_matrix_transpose hG)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← eq_ltvStateTransition_mulVec_of_hasDerivAt hA hz τ σ₀]
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- **Universal Loewner upper bound on `dampingObsGramian`**: for `P.PosDef` and continuous `G`,
`((1 / 2) • P⁻¹ - dampingObsGramian P G σ₀ (σ₀ + δ₀)).PosSemidef`. -/
theorem posSemidef_half_inv_sub_dampingObsGramian {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) (σ₀ δ₀ : ℝ) :
    ((1 / 2 : ℝ) • P⁻¹ - dampingObsGramian P G σ₀ (σ₀ + δ₀)).PosSemidef := by
  have hA : Continuous (dampingLtvGen P G) := continuous_dampingLtvGen P hG
  have hsymm : ((1 / 2 : ℝ) • P⁻¹ - dampingObsGramian P G σ₀ (σ₀ + δ₀)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial,
      hP.inv.isHermitian.eq, (isHermitian_dampingObsGramian P G σ₀ (σ₀ + δ₀)).eq]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v ↦ ?_⟩
  let z : ℝ → n → ℝ := fun t ↦ ltvStateTransition (dampingLtvGen P G) t σ₀ *ᵥ v
  have hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t :=
    fun t ↦ hasDerivAt_ltvStateTransition_mulVec hA t σ₀ v
  have hz0 : z σ₀ = v := by simp [z, ltvStateTransition_self hA]
  have hdiss := weightedErrorLyapunov_add_eq_sub_dampingObsGramian hP hG hz σ₀ δ₀
  rw [hz0] at hdiss
  have hnonneg : 0 ≤ weightedErrorLyapunov P (z (σ₀ + δ₀)) :=
    weightedErrorLyapunov_nonneg hP (z (σ₀ + δ₀))
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← weightedErrorLyapunov_def, ← hdiss]
  exact hnonneg

/-- **Automatic contraction-rate bounds and single-window contraction**: if `[Nonempty n]`,
`P.PosDef`, `Continuous G`, `0 < ε_tilde`, and
`(dampingObsGramian P G σ₀ (σ₀ + δ₀) - ε_tilde • 1).PosSemidef`, then (with zero auxiliary
smallness hypothesis on `ε_tilde`) both `0 ≤ 1 - 2 * ε_tilde * λ_min(P)` and
`1 - 2 * ε_tilde * λ_min(P) < 1` hold, and every trajectory `z` satisfies
`V_P(z(σ₀ + δ₀)) ≤ (1 - 2 * ε_tilde * λ_min(P)) * V_P(z(σ₀))`. -/
theorem damping_contraction_rate_bounds_and_step [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) {σ₀ δ₀ ε_tilde : ℝ}
    (hε : 0 < ε_tilde)
    (hpe : (dampingObsGramian P G σ₀ (σ₀ + δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef) :
    0 ≤ 1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue ∧
      1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue < 1 ∧
      ∀ z : ℝ → n → ℝ, (∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) →
        weightedErrorLyapunov P (z (σ₀ + δ₀)) ≤
          (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) *
            weightedErrorLyapunov P (z σ₀) := by
  have hlam_pos : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hlt_one : 1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue < 1 := by
    linarith [mul_pos hε hlam_pos]
  have hstep : ∀ z : ℝ → n → ℝ, (∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) →
      weightedErrorLyapunov P (z (σ₀ + δ₀)) ≤
        (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) *
          weightedErrorLyapunov P (z σ₀) := by
    intro z hz
    have hpe_q : ε_tilde * (z σ₀ ⬝ᵥ z σ₀) ≤
        z σ₀ ⬝ᵥ (dampingObsGramian P G σ₀ (σ₀ + δ₀) *ᵥ z σ₀) := by
      have h0 : 0 ≤ z σ₀ ⬝ᵥ ((dampingObsGramian P G σ₀ (σ₀ + δ₀) -
          ε_tilde • (1 : Matrix n n ℝ)) *ᵥ z σ₀) := by
        simpa only [star_trivial] using hpe.dotProduct_mulVec_nonneg (z σ₀)
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h0
      linarith
    have hinv_up : z σ₀ ⬝ᵥ (P⁻¹ *ᵥ z σ₀) ≤
        hP.isHermitian.minEigenvalue⁻¹ * (z σ₀ ⬝ᵥ z σ₀) :=
      (hP.inv_dotProduct_bounds (z σ₀)).2
    have hV_le : 2 * hP.isHermitian.minEigenvalue * weightedErrorLyapunov P (z σ₀) ≤
        z σ₀ ⬝ᵥ z σ₀ := by
      have hm := mul_le_mul_of_nonneg_left hinv_up hlam_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul] at hm
      rw [weightedErrorLyapunov_def]
      linarith
    have hdiss := weightedErrorLyapunov_add_eq_sub_dampingObsGramian hP hG hz σ₀ δ₀
    have hmul := mul_le_mul_of_nonneg_left hV_le hε.le
    linarith
  have hnonneg_rate : 0 ≤ 1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    let e : n → ℝ := fun i ↦ if i = i₀ then (1 : ℝ) else (0 : ℝ)
    have he_ne : e ≠ 0 := fun h0 ↦ one_ne_zero (α := ℝ) (by simpa [e] using congrFun h0 i₀)
    have hVe_pos : 0 < weightedErrorLyapunov P e := by
      rw [weightedErrorLyapunov_def]
      exact mul_pos (by norm_num)
        (by simpa only [star_trivial] using hP.inv.dotProduct_mulVec_pos he_ne)
    have hA : Continuous (dampingLtvGen P G) := continuous_dampingLtvGen P hG
    let z : ℝ → n → ℝ := fun t ↦ ltvStateTransition (dampingLtvGen P G) t σ₀ *ᵥ e
    have hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t :=
      fun t ↦ hasDerivAt_ltvStateTransition_mulVec hA t σ₀ e
    have hz0 : z σ₀ = e := by simp [z, ltvStateTransition_self hA]
    have hle := hstep z hz
    rw [hz0] at hle
    have hV_nonneg := weightedErrorLyapunov_nonneg hP (z (σ₀ + δ₀))
    exact nonneg_of_mul_nonneg_left (hV_nonneg.trans hle) hVe_pos
  exact ⟨hnonneg_rate, hlt_one, hstep⟩

/-- **Multi-window `k`-step geometric contraction**: if `(dampingObsGramian P G (t₀ + k * δ₀)
(t₀ + (k + 1) * δ₀) - ε_tilde • 1).PosSemidef` holds for every `k : ℕ`, then
`V_P(z(t₀ + k * δ₀)) ≤ (1 - 2 * ε_tilde * λ_min(P)) ^ k * V_P(z(t₀))`. -/
theorem weightedErrorLyapunov_add_nat_mul_le [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {G : ℝ → Matrix n m ℝ} (hG : Continuous G) {t₀ δ₀ ε_tilde : ℝ}
    (hε : 0 < ε_tilde)
    (hpe : ∀ k : ℕ, (dampingObsGramian P G (t₀ + (k : ℝ) * δ₀)
      (t₀ + ((k : ℝ) + 1) * δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef)
    {z : ℝ → n → ℝ} (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) (k : ℕ) :
    weightedErrorLyapunov P (z (t₀ + (k : ℝ) * δ₀)) ≤
      (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) ^ k *
        weightedErrorLyapunov P (z t₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_pe : (dampingObsGramian P G ((t₀ + (k : ℝ) * δ₀))
        ((t₀ + (k : ℝ) * δ₀) + δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef := by
      convert hpe k using 3; ring
    obtain ⟨hrate0, _, hstep⟩ := damping_contraction_rate_bounds_and_step hP hG hε hk_pe
    have h1 := hstep z hz
    have h2 : z (t₀ + ((k + 1 : ℕ) : ℝ) * δ₀) = z ((t₀ + (k : ℝ) * δ₀) + δ₀) := by
      congr 1; push_cast; ring
    rw [h2]
    calc weightedErrorLyapunov P (z ((t₀ + (k : ℝ) * δ₀) + δ₀))
        ≤ (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) *
            weightedErrorLyapunov P (z (t₀ + (k : ℝ) * δ₀)) := h1
      _ ≤ (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) *
            ((1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) ^ k *
              weightedErrorLyapunov P (z t₀)) := mul_le_mul_of_nonneg_left ih hrate0
      _ = (1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue) ^ (k + 1) *
            weightedErrorLyapunov P (z t₀) := by rw [← mul_assoc, pow_succ']

/-- **Continuous-time Rayleigh sandwich on `(t₀ + k * δ₀, t₀ + (k + 1) * δ₀]`**:
`(1 / 2) * λ_min(P⁻¹) * (z t ⬝ᵥ z t) ≤ V_P(z t) ∧ V_P(z t) ≤ V_P(z(t₀ + k * δ₀))`. -/
theorem weightedErrorLyapunov_rayleigh_sandwich_on_Ioc [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} {z : ℝ → n → ℝ}
    (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t)
    {t₀ δ₀ t : ℝ} {k : ℕ}
    (ht : t ∈ Ioc (t₀ + (k : ℝ) * δ₀) (t₀ + ((k : ℝ) + 1) * δ₀)) :
    (1 / 2 : ℝ) * hP.inv.isHermitian.minEigenvalue * (z t ⬝ᵥ z t) ≤
        weightedErrorLyapunov P (z t) ∧
      weightedErrorLyapunov P (z t) ≤ weightedErrorLyapunov P (z (t₀ + (k : ℝ) * δ₀)) := by
  refine ⟨?_, antitone_weightedErrorLyapunov_damping hP hz ht.1.le⟩
  rw [weightedErrorLyapunov_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.inv.isHermitian.minEigenvalue_mul_dotProduct_le (z t))
    (by norm_num)

/-- **Asymptotic convergence of `weightedErrorLyapunov` to `0`** under multi-window closed-loop
observability with `0 < δ₀` and `0 < ε_tilde`. -/
theorem tendsto_weightedErrorLyapunov_zero_of_dampingObsGramian_pe [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} (hG : Continuous G)
    {t₀ δ₀ ε_tilde : ℝ} (hε : 0 < ε_tilde) (hδ : 0 < δ₀)
    (hpe : ∀ k : ℕ, (dampingObsGramian P G (t₀ + (k : ℝ) * δ₀)
      (t₀ + ((k : ℝ) + 1) * δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef)
    {z : ℝ → n → ℝ} (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    Tendsto (fun t ↦ weightedErrorLyapunov P (z t)) atTop (𝓝 0) := by
  let ρ := 1 - 2 * ε_tilde * hP.isHermitian.minEigenvalue
  have hpe0 : (dampingObsGramian P G t₀ (t₀ + δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef := by
    simpa using hpe 0
  obtain ⟨hρ0, hρ1, _⟩ := damping_contraction_rate_bounds_and_step hP hG hε hpe0
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hlin : Tendsto (fun t : ℝ ↦ (t - t₀) / δ₀) atTop atTop :=
    ((tendsto_id.atTop_add (tendsto_const_nhds (x := -t₀))).atTop_mul_const
      (inv_pos.mpr hδ)).congr fun t ↦ by
        simp only [id_eq]
        rw [← sub_eq_add_neg, div_eq_mul_inv]
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊(t - t₀) / δ₀⌋₊) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨B, hB⟩ := (tendsto_atTop_atTop.mp hlin) (N : ℝ)
    exact ⟨B, fun b hb ↦ Nat.le_floor (hB b hb)⟩
  have hupper : Tendsto (fun t : ℝ ↦ ρ ^ ⌊(t - t₀) / δ₀⌋₊ * weightedErrorLyapunov P (z t₀))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ ρ ^ ⌊(t - t₀) / δ₀⌋₊) atTop (𝓝 0) := hpow.comp hfloor
    simpa only [zero_mul] using hcomp.mul_const (weightedErrorLyapunov P (z t₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun t ↦ weightedErrorLyapunov_nonneg hP (z t)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  let k : ℕ := ⌊(t - t₀) / δ₀⌋₊
  have hk_le : t₀ + (k : ℝ) * δ₀ ≤ t := by
    have hle := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hδ.le))
    linarith
  exact (antitone_weightedErrorLyapunov_damping hP hz hk_le).trans
    (weightedErrorLyapunov_add_nat_mul_le hP hG hε hpe hz k)

/-- **Asymptotic state convergence `Tendsto z atTop (𝓝 0)`** under multi-window closed-loop
observability with `0 < δ₀` and `0 < ε_tilde`. -/
theorem tendsto_zero_of_dampingObsGramian_pe [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} (hG : Continuous G)
    {t₀ δ₀ ε_tilde : ℝ} (hε : 0 < ε_tilde) (hδ : 0 < δ₀)
    (hpe : ∀ k : ℕ, (dampingObsGramian P G (t₀ + (k : ℝ) * δ₀)
      (t₀ + ((k : ℝ) + 1) * δ₀) - ε_tilde • (1 : Matrix n n ℝ)).PosSemidef)
    {z : ℝ → n → ℝ} (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    Tendsto z atTop (𝓝 0) := by
  have hV := tendsto_weightedErrorLyapunov_zero_of_dampingObsGramian_pe hP hG hε hδ hpe hz
  have hc_pos : 0 < (1 / 2 : ℝ) * hP.inv.isHermitian.minEigenvalue :=
    mul_pos (by norm_num) hP.inv.minEigenvalue_pos
  have hsq : Tendsto (fun t ↦ z t ⬝ᵥ z t) atTop (𝓝 0) := by
    have hup : Tendsto (fun t ↦ ((1 / 2 : ℝ) * hP.inv.isHermitian.minEigenvalue)⁻¹ *
        weightedErrorLyapunov P (z t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hV.const_mul ((1 / 2 : ℝ) * hP.inv.isHermitian.minEigenvalue)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun t ↦ dotProduct_self_nonneg_real (z t))
      (Eventually.of_forall fun t ↦ ?_)
    have hlow : (1 / 2 : ℝ) * hP.inv.isHermitian.minEigenvalue * (z t ⬝ᵥ z t) ≤
        weightedErrorLyapunov P (z t) := by
      rw [weightedErrorLyapunov_def, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hP.inv.isHermitian.minEigenvalue_mul_dotProduct_le (z t))
        (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hm
  rw [tendsto_pi_nhds]
  intro i
  have hsqrt : Tendsto (fun t ↦ Real.sqrt (z t ⬝ᵥ z t)) atTop (𝓝 0) := by
    have hc : Tendsto (Real.sqrt ∘ (fun t ↦ z t ⬝ᵥ z t)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa only [Function.comp_def, Real.sqrt_zero] using hc
  refine squeeze_zero_norm (fun t ↦ ?_) hsqrt
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  change z t i * z t i ≤ ∑ j : n, z t j * z t j
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z t j)) (Finset.mem_univ i)

omit [DecidableEq n] in
private lemma trace_mul_transpose_eq_sum_sq (M : Matrix n m ℝ) :
    Matrix.trace (M * Mᵀ) = ∑ i : n, ∑ j : m, M i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

omit [DecidableEq n] in
private lemma trace_mul_transpose_nonneg (M : Matrix n m ℝ) :
    0 ≤ Matrix.trace (M * Mᵀ) := by
  rw [trace_mul_transpose_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq n] in
private lemma continuous_trace_mul_transpose {G : ℝ → Matrix n m ℝ} (hG : Continuous G) :
    Continuous (fun s ↦ Matrix.trace (G s * (G s)ᵀ)) := by
  have heq : (fun s ↦ Matrix.trace (G s * (G s)ᵀ)) = fun s ↦ ∑ i : n, ∑ j : m, G s i j ^ 2 :=
    funext fun s ↦ trace_mul_transpose_eq_sum_sq (G s)
  rw [heq]
  fun_prop

omit [DecidableEq n] in
private lemma dotProduct_mulVec_le_trace_mul_transpose (M : Matrix n m ℝ) (y : m → ℝ) :
    (M *ᵥ y) ⬝ᵥ (M *ᵥ y) ≤ Matrix.trace (M * Mᵀ) * (y ⬝ᵥ y) := by
  rw [trace_mul_transpose_eq_sum_sq, Finset.sum_mul]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : m ↦ M i j) y

omit [DecidableEq n] in
private lemma dotProduct_transpose_mulVec_le_trace_mul_transpose (M : Matrix n m ℝ) (x : n → ℝ) :
    (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) ≤ Matrix.trace (M * Mᵀ) * (x ⬝ᵥ x) := by
  have htr : Matrix.trace (Mᵀ * (Mᵀ)ᵀ) = Matrix.trace (M * Mᵀ) := by
    rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
  simpa only [htr] using dotProduct_mulVec_le_trace_mul_transpose Mᵀ x

omit [DecidableEq n] [Fintype m] in
private lemma abs_dotProduct_le_sqrt_mul_sqrt (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_mul (dotProduct_self_nonneg_real u)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

omit [Fintype n] [DecidableEq n] [Fintype m] in
private lemma intervalIntegral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ s ∈ Icc a b, 0 ≤ f s) (hg0 : ∀ s ∈ Icc a b, 0 ≤ g s) :
    (∫ s in a..b, f s * g s) ≤
      Real.sqrt (∫ s in a..b, f s ^ 2) * Real.sqrt (∫ s in a..b, g s ^ 2) := by
  let A : ℝ := ∫ s in a..b, f s ^ 2
  let B : ℝ := ∫ s in a..b, f s * g s
  let C : ℝ := ∫ s in a..b, g s ^ 2
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg (f s)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab fun s hs ↦
    mul_nonneg (hf0 s hs) (hg0 s hs)
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg (g s)
  rw [← Real.sqrt_mul hA0]
  refine Real.le_sqrt_of_sq_le ?_
  by_cases hA_zero : A = 0
  · have hquad : ∀ t : ℝ, 0 ≤ 2 * B * t + C * t ^ 2 := fun t ↦ by
      have hnonneg : 0 ≤ ∫ s in a..b, (f s + t * g s) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
      have hexp : (∫ s in a..b, (f s + t * g s) ^ 2) = A + 2 * B * t + C * t ^ 2 := by
        have heq : (fun s ↦ (f s + t * g s) ^ 2) =
            fun s ↦ f s ^ 2 + (2 * t) * (f s * g s) + t ^ 2 * g s ^ 2 := by
          funext s; ring
        have hi1 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
          (hf.pow 2).intervalIntegrable a b
        have hi2 : IntervalIntegrable (fun s ↦ (2 * t) * (f s * g s)) volume a b :=
          ((hf.mul hg).const_mul (2 * t)).intervalIntegrable a b
        have hi3 : IntervalIntegrable (fun s ↦ t ^ 2 * g s ^ 2) volume a b :=
          ((hg.pow 2).const_mul (t ^ 2)).intervalIntegrable a b
        rw [heq, intervalIntegral.integral_add (hi1.add hi2) hi3,
          intervalIntegral.integral_add hi1 hi2]
        have hc2 : (∫ s in a..b, (2 * t) * (f s * g s)) = (2 * t) * B :=
          intervalIntegral.integral_const_mul (2 * t) (fun s ↦ f s * g s)
        have hc3 : (∫ s in a..b, t ^ 2 * g s ^ 2) = t ^ 2 * C :=
          intervalIntegral.integral_const_mul (t ^ 2) (fun s ↦ g s ^ 2)
        rw [hc2, hc3]
        dsimp only [A, C]
        ring
      rw [hexp, hA_zero, zero_add] at hnonneg
      exact hnonneg
    have hB_zero : B = 0 := by
      by_contra hBne
      have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBne)
      let t := -B / (C + 1)
      have hq := hquad t
      have hcalc : 2 * B * t + C * t ^ 2 < 0 := by
        have hc1 : 0 < C + 1 := by linarith
        have hrew : 2 * B * t + C * t ^ 2 = -(B ^ 2 * (C + 2)) / (C + 1) ^ 2 := by
          dsimp only [t]; field_simp; ring
        rw [hrew]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hBpos) (by linarith)))
          (sq_pos_of_pos hc1)
      linarith
    change B ^ 2 ≤ A * C
    rw [hA_zero, hB_zero]
    simp
  · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_zero)
    let t := -B / A
    have hnonneg : 0 ≤ ∫ s in a..b, (t * f s + g s) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
    have hexp : (∫ s in a..b, (t * f s + g s) ^ 2) = t ^ 2 * A + 2 * t * B + C := by
      have heq : (fun s ↦ (t * f s + g s) ^ 2) =
          fun s ↦ t ^ 2 * f s ^ 2 + (2 * t) * (f s * g s) + g s ^ 2 := by
        funext s; ring
      have hi1 : IntervalIntegrable (fun s ↦ t ^ 2 * f s ^ 2) volume a b :=
        ((hf.pow 2).const_mul (t ^ 2)).intervalIntegrable a b
      have hi2 : IntervalIntegrable (fun s ↦ (2 * t) * (f s * g s)) volume a b :=
        ((hf.mul hg).const_mul (2 * t)).intervalIntegrable a b
      have hi3 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
        (hg.pow 2).intervalIntegrable a b
      rw [heq, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2]
      have hc1 : (∫ s in a..b, t ^ 2 * f s ^ 2) = t ^ 2 * A :=
        intervalIntegral.integral_const_mul (t ^ 2) (fun s ↦ f s ^ 2)
      have hc2 : (∫ s in a..b, (2 * t) * (f s * g s)) = (2 * t) * B :=
        intervalIntegral.integral_const_mul (2 * t) (fun s ↦ f s * g s)
      rw [hc1, hc2]
    rw [hexp] at hnonneg
    have hmul : 0 ≤ A * (t ^ 2 * A + 2 * t * B + C) := mul_nonneg hA_pos.le hnonneg
    have hrew : A * (t ^ 2 * A + 2 * t * B + C) = A * C - B ^ 2 := by
      dsimp only [t]; field_simp; ring
    have hle0 : 0 ≤ A * C - B ^ 2 := hrew ▸ hmul
    change B ^ 2 ≤ A * C
    linarith [hle0]

omit [Fintype m] in
private lemma dotProduct_posDef_mulVec_self_le [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (x : n → ℝ) :
    (P *ᵥ x) ⬝ᵥ (P *ᵥ x) ≤ hP.isHermitian.maxEigenvalue ^ 2 * (x ⬝ᵥ x) := by
  have hnorm_P : ‖P‖ = hP.isHermitian.maxEigenvalue := hP.posSemidef.l2_opNorm_eq_maxEigenvalue
  have h1 : ‖(WithLp.toLp 2 (P *ᵥ x) : EuclideanSpace ℝ n)‖ ≤
      ‖P‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ := by
    rw [← Matrix.toEuclideanCLM_toLp, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm (WithLp.toLp 2 x)
  have hn1 : 0 ≤ ‖(WithLp.toLp 2 (P *ᵥ x) : EuclideanSpace ℝ n)‖ := norm_nonneg _
  have hsq : ‖(WithLp.toLp 2 (P *ᵥ x) : EuclideanSpace ℝ n)‖ ^ 2 ≤
      (‖P‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖) ^ 2 := by
    nlinarith [hn1, norm_nonneg P, norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ n)]
  have hnorm_sq : ∀ w : n → ℝ, ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ ^ 2 = w ⬝ᵥ w := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [mul_pow, hnorm_P, hnorm_sq, hnorm_sq] at hsq
  exact hsq

/-- **Tao (2003) / Zhang–Zhang (2015) output-feedback conservation of uniform complete
observability**: if `P.PosDef`, `Continuous G`, `0 ≤ δ₀`, `0 ≤ β`,
`(regressorGramian G σ₀ (σ₀ + δ₀) - ε • 1).PosSemidef`, and
`∫ τ in σ₀..(σ₀ + δ₀), Matrix.trace (G τ * (G τ)ᵀ) ≤ β`, then
`(dampingObsGramian P G σ₀ (σ₀ + δ₀) - (ε / (1 + λ_max(P) * β) ^ 2) • 1).PosSemidef`. -/
theorem posSemidef_dampingObsGramian_sub_of_regressorGramian_pe [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} (hG : Continuous G)
    {σ₀ δ₀ ε β : ℝ} (hδ : 0 ≤ δ₀) (hβ : 0 ≤ β)
    (hpe : (regressorGramian G σ₀ (σ₀ + δ₀) - ε • (1 : Matrix n n ℝ)).PosSemidef)
    (htrace : (∫ τ in σ₀..(σ₀ + δ₀), Matrix.trace (G τ * (G τ)ᵀ)) ≤ β) :
    (dampingObsGramian P G σ₀ (σ₀ + δ₀) -
      (ε / (1 + hP.isHermitian.maxEigenvalue * β) ^ 2) • (1 : Matrix n n ℝ)).PosSemidef := by
  have hA : Continuous (dampingLtvGen P G) := continuous_dampingLtvGen P hG
  have hlmax_nonneg : 0 ≤ hP.isHermitian.maxEigenvalue :=
    hP.minEigenvalue_pos.le.trans hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdenom_pos : 0 < 1 + hP.isHermitian.maxEigenvalue * β :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlmax_nonneg hβ)
  let c := ε / (1 + hP.isHermitian.maxEigenvalue * β) ^ 2
  have hsymm : (dampingObsGramian P G σ₀ (σ₀ + δ₀) - c • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub,
      (isHermitian_dampingObsGramian P G σ₀ (σ₀ + δ₀)).eq,
      Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v ↦ ?_⟩
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg]
  let z : ℝ → n → ℝ := fun τ ↦ ltvStateTransition (dampingLtvGen P G) τ σ₀ *ᵥ v
  let y : ℝ → m → ℝ := fun τ ↦ (G τ)ᵀ *ᵥ z τ
  let u : ℝ → m → ℝ := fun τ ↦ (G τ)ᵀ *ᵥ v
  let w : ℝ → n → ℝ := fun τ ↦ ∫ s in σ₀..τ, G s *ᵥ y s
  let r : ℝ → m → ℝ := fun τ ↦ (G τ)ᵀ *ᵥ (P *ᵥ w τ)
  have hz_deriv : ∀ τ, HasDerivAt z (dampingLtvGen P G τ *ᵥ z τ) τ :=
    fun τ ↦ hasDerivAt_ltvStateTransition_mulVec hA τ σ₀ v
  have hz_cont : Continuous z := continuous_mulVec_of_continuous
    (continuous_ltvStateTransition hA σ₀) continuous_const
  have hy_cont : Continuous y :=
    continuous_mulVec_of_continuous (continuous_matrix_transpose hG) hz_cont
  have hGy_cont : Continuous (fun s ↦ G s *ᵥ y s) :=
    continuous_mulVec_of_continuous hG hy_cont
  have hw_cont : Continuous w :=
    intervalIntegral.continuous_primitive (fun a b ↦ hGy_cont.intervalIntegrable a b) σ₀
  have hr_cont : Continuous r :=
    continuous_mulVec_of_continuous (continuous_matrix_transpose hG)
      (continuous_mulVec_of_continuous continuous_const hw_cont)
  have hu_cont : Continuous u :=
    continuous_mulVec_of_continuous (continuous_matrix_transpose hG) continuous_const
  have htr_cont : Continuous (fun s ↦ Matrix.trace (G s * (G s)ᵀ)) :=
    continuous_trace_mul_transpose hG
  have hu_eq : ∀ τ, u τ = y τ + r τ := fun τ ↦ by
    have hz_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hz_deriv s) ((continuous_mulVec_of_continuous hA hz_cont).intervalIntegrable σ₀ τ)
    have hz0 : z σ₀ = v := by simp [z, ltvStateTransition_self hA]
    have hint_eq : (∫ s in σ₀..τ, dampingLtvGen P G s *ᵥ z s) = -(P *ᵥ w τ) := by
      have heq_fn : (fun s ↦ dampingLtvGen P G s *ᵥ z s) =
          fun s ↦ -(P *ᵥ (G s *ᵥ y s)) := by
        funext s
        simp only [dampingLtvGen, y, Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [heq_fn, intervalIntegral.integral_neg]
      congr 1
      have hcomm : (∫ s in σ₀..τ, P.mulVecLin.toContinuousLinearMap (G s *ᵥ y s)) =
          P.mulVecLin.toContinuousLinearMap (∫ s in σ₀..τ, G s *ᵥ y s) :=
        (P.mulVecLin.toContinuousLinearMap).intervalIntegral_comp_comm
          (hGy_cont.intervalIntegrable σ₀ τ)
      exact hcomm
    have hzv : z τ - v = -(P *ᵥ w τ) := by
      rw [← hz0, ← hz_ftc, hint_eq]
    have hvz : v = z τ + P *ᵥ w τ := by
      ext i
      have hi := congrFun hzv i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
      linarith
    dsimp only [u, y, r]
    conv_lhs => rw [hvz]
    rw [Matrix.mulVec_add]
  let Iy : ℝ := ∫ τ in σ₀..(σ₀ + δ₀), y τ ⬝ᵥ y τ
  let Ir : ℝ := ∫ τ in σ₀..(σ₀ + δ₀), r τ ⬝ᵥ r τ
  have hIy_eq : v ⬝ᵥ (dampingObsGramian P G σ₀ (σ₀ + δ₀) *ᵥ v) = Iy := by
    rw [dampingObsGramian_def,
      dotProduct_ltvObsGramian_mulVec hA (continuous_matrix_transpose hG)]
  have hIy_nonneg : 0 ≤ Iy :=
    intervalIntegral.integral_nonneg (by linarith) fun τ _ ↦ dotProduct_self_nonneg_real (y τ)
  have hw_bound : ∀ τ ∈ Icc σ₀ (σ₀ + δ₀), w τ ⬝ᵥ w τ ≤ β * Iy := by
    intro τ hτ
    let f_tr : ℝ → ℝ := fun s ↦ Real.sqrt (Matrix.trace (G s * (G s)ᵀ))
    let f_y : ℝ → ℝ := fun s ↦ Real.sqrt (y s ⬝ᵥ y s)
    have hf_tr_cont : Continuous f_tr := Real.continuous_sqrt.comp htr_cont
    have hf_y_cont : Continuous f_y := by
      refine Real.continuous_sqrt.comp ?_
      change Continuous (fun s ↦ ∑ j : m, y s j * y s j)
      fun_prop
    have hw_dot : w τ ⬝ᵥ w τ = ∫ s in σ₀..τ, w τ ⬝ᵥ (G s *ᵥ y s) := by
      let lw : (n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ w τ ⬝ᵥ x
          map_add' := fun x₁ x₂ ↦ dotProduct_add (w τ) x₁ x₂
          map_smul' := fun a x ↦ by simp [dotProduct_smul] }
      have hcomm : (∫ s in σ₀..τ, lw.toContinuousLinearMap (G s *ᵥ y s)) =
          lw.toContinuousLinearMap (∫ s in σ₀..τ, G s *ᵥ y s) :=
        lw.toContinuousLinearMap.intervalIntegral_comp_comm
          (hGy_cont.intervalIntegrable σ₀ τ)
      exact hcomm.symm
    have hw_step1 : w τ ⬝ᵥ w τ ≤
        Real.sqrt (w τ ⬝ᵥ w τ) * ∫ s in σ₀..(σ₀ + δ₀), f_tr s * f_y s := by
      have hmono1 : (∫ s in σ₀..τ, w τ ⬝ᵥ (G s *ᵥ y s)) ≤
          ∫ s in σ₀..τ, Real.sqrt (w τ ⬝ᵥ w τ) * (f_tr s * f_y s) := by
        refine intervalIntegral.integral_mono_on hτ.1
          ((continuous_const.dotProduct hGy_cont).intervalIntegrable σ₀ τ)
          ((continuous_const.mul (hf_tr_cont.mul hf_y_cont)).intervalIntegrable σ₀ τ)
          fun s _ ↦ ?_
        calc w τ ⬝ᵥ (G s *ᵥ y s)
            ≤ |w τ ⬝ᵥ (G s *ᵥ y s)| := le_abs_self _
          _ ≤ Real.sqrt (w τ ⬝ᵥ w τ) * Real.sqrt ((G s *ᵥ y s) ⬝ᵥ (G s *ᵥ y s)) :=
              abs_dotProduct_le_sqrt_mul_sqrt _ _
          _ ≤ Real.sqrt (w τ ⬝ᵥ w τ) * (f_tr s * f_y s) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
              rw [← Real.sqrt_mul (trace_mul_transpose_nonneg (G s))]
              exact Real.sqrt_le_sqrt (dotProduct_mulVec_le_trace_mul_transpose (G s) (y s))
      have hcmul : (∫ s in σ₀..τ, Real.sqrt (w τ ⬝ᵥ w τ) * (f_tr s * f_y s)) =
          Real.sqrt (w τ ⬝ᵥ w τ) * ∫ s in σ₀..τ, f_tr s * f_y s :=
        intervalIntegral.integral_const_mul (Real.sqrt (w τ ⬝ᵥ w τ)) (fun s ↦ f_tr s * f_y s)
      have hint_ext : (∫ s in σ₀..τ, f_tr s * f_y s) ≤
          ∫ s in σ₀..(σ₀ + δ₀), f_tr s * f_y s := by
        have hadj : (∫ s in σ₀..τ, f_tr s * f_y s) + (∫ s in τ..(σ₀ + δ₀), f_tr s * f_y s) =
            ∫ s in σ₀..(σ₀ + δ₀), f_tr s * f_y s :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hf_tr_cont.mul hf_y_cont).intervalIntegrable σ₀ τ)
            ((hf_tr_cont.mul hf_y_cont).intervalIntegrable τ (σ₀ + δ₀))
        have htail : 0 ≤ ∫ s in τ..(σ₀ + δ₀), f_tr s * f_y s :=
          intervalIntegral.integral_nonneg hτ.2 fun s _ ↦
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        linarith
      calc w τ ⬝ᵥ w τ
          = ∫ s in σ₀..τ, w τ ⬝ᵥ (G s *ᵥ y s) := hw_dot
        _ ≤ Real.sqrt (w τ ⬝ᵥ w τ) * ∫ s in σ₀..τ, f_tr s * f_y s := hmono1.trans_eq hcmul
        _ ≤ Real.sqrt (w τ ⬝ᵥ w τ) * ∫ s in σ₀..(σ₀ + δ₀), f_tr s * f_y s :=
            mul_le_mul_of_nonneg_left hint_ext (Real.sqrt_nonneg _)
    have hw_sqrt : Real.sqrt (w τ ⬝ᵥ w τ) ≤ ∫ s in σ₀..(σ₀ + δ₀), f_tr s * f_y s := by
      by_cases hw0 : Real.sqrt (w τ ⬝ᵥ w τ) = 0
      · rw [hw0]
        exact intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hw_pos : 0 < Real.sqrt (w τ ⬝ᵥ w τ) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
        have hsq_eq : w τ ⬝ᵥ w τ = Real.sqrt (w τ ⬝ᵥ w τ) * Real.sqrt (w τ ⬝ᵥ w τ) :=
          (Real.mul_self_sqrt (dotProduct_self_nonneg_real (w τ))).symm
        exact le_of_mul_le_mul_left (hsq_eq ▸ hw_step1) hw_pos
    have hcs := intervalIntegral_mul_le_sqrt_mul_sqrt (by linarith : σ₀ ≤ σ₀ + δ₀)
      hf_tr_cont hf_y_cont
      (fun s _ ↦ Real.sqrt_nonneg _) (fun s _ ↦ Real.sqrt_nonneg _)
    have htr_sq : (∫ s in σ₀..(σ₀ + δ₀), f_tr s ^ 2) =
        ∫ s in σ₀..(σ₀ + δ₀), Matrix.trace (G s * (G s)ᵀ) :=
      intervalIntegral.integral_congr fun s _ ↦
        Real.sq_sqrt (trace_mul_transpose_nonneg (G s))
    have hy_sq : (∫ s in σ₀..(σ₀ + δ₀), f_y s ^ 2) = Iy :=
      intervalIntegral.integral_congr fun s _ ↦
        Real.sq_sqrt (dotProduct_self_nonneg_real (y s))
    rw [htr_sq, hy_sq] at hcs
    have hw_le : Real.sqrt (w τ ⬝ᵥ w τ) ≤ Real.sqrt β * Real.sqrt Iy :=
      hw_sqrt.trans (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htrace)
        (Real.sqrt_nonneg _)))
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hw_le
    rw [Real.mul_self_sqrt (dotProduct_self_nonneg_real (w τ)), mul_mul_mul_comm,
      Real.mul_self_sqrt hβ, Real.mul_self_sqrt hIy_nonneg] at hsq
    exact hsq
  have hIr_bound : Ir ≤ (hP.isHermitian.maxEigenvalue * β) ^ 2 * Iy := by
    have hr_pt : ∀ τ ∈ Icc σ₀ (σ₀ + δ₀),
        r τ ⬝ᵥ r τ ≤
          Matrix.trace (G τ * (G τ)ᵀ) * (hP.isHermitian.maxEigenvalue ^ 2 * (β * Iy)) := by
      intro τ hτ
      calc r τ ⬝ᵥ r τ
          ≤ Matrix.trace (G τ * (G τ)ᵀ) * ((P *ᵥ w τ) ⬝ᵥ (P *ᵥ w τ)) :=
            dotProduct_transpose_mulVec_le_trace_mul_transpose (G τ) (P *ᵥ w τ)
        _ ≤ Matrix.trace (G τ * (G τ)ᵀ) *
              (hP.isHermitian.maxEigenvalue ^ 2 * (w τ ⬝ᵥ w τ)) :=
            mul_le_mul_of_nonneg_left (dotProduct_posDef_mulVec_self_le hP (w τ))
              (trace_mul_transpose_nonneg (G τ))
        _ ≤ Matrix.trace (G τ * (G τ)ᵀ) *
              (hP.isHermitian.maxEigenvalue ^ 2 * (β * Iy)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hw_bound τ hτ) (sq_nonneg _))
              (trace_mul_transpose_nonneg (G τ))
    have hint_r : Ir ≤
        ∫ τ in σ₀..(σ₀ + δ₀),
          Matrix.trace (G τ * (G τ)ᵀ) * (hP.isHermitian.maxEigenvalue ^ 2 * (β * Iy)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((by change Continuous (fun τ ↦ ∑ j : m, r τ j * r τ j); fun_prop :
          Continuous fun τ ↦ r τ ⬝ᵥ r τ).intervalIntegrable _ _)
        ((htr_cont.mul continuous_const).intervalIntegrable _ _) hr_pt
    rw [intervalIntegral.integral_mul_const] at hint_r
    refine hint_r.trans ?_
    calc (∫ τ in σ₀..(σ₀ + δ₀), Matrix.trace (G τ * (G τ)ᵀ)) *
          (hP.isHermitian.maxEigenvalue ^ 2 * (β * Iy))
        ≤ β * (hP.isHermitian.maxEigenvalue ^ 2 * (β * Iy)) :=
          mul_le_mul_of_nonneg_right htrace (by positivity)
      _ = (hP.isHermitian.maxEigenvalue * β) ^ 2 * Iy := by ring
  have hu_int_bound : (∫ τ in σ₀..(σ₀ + δ₀), u τ ⬝ᵥ u τ) ≤
      (1 + hP.isHermitian.maxEigenvalue * β) ^ 2 * Iy := by
    let ny : ℝ → ℝ := fun τ ↦ Real.sqrt (y τ ⬝ᵥ y τ)
    let nr : ℝ → ℝ := fun τ ↦ Real.sqrt (r τ ⬝ᵥ r τ)
    have hny_cont : Continuous ny := by
      refine Real.continuous_sqrt.comp ?_
      change Continuous (fun τ ↦ ∑ j : m, y τ j * y τ j); fun_prop
    have hnr_cont : Continuous nr := by
      refine Real.continuous_sqrt.comp ?_
      change Continuous (fun τ ↦ ∑ j : m, r τ j * r τ j); fun_prop
    have hu_pt : ∀ τ ∈ Icc σ₀ (σ₀ + δ₀),
        u τ ⬝ᵥ u τ ≤ y τ ⬝ᵥ y τ + 2 * (ny τ * nr τ) + r τ ⬝ᵥ r τ := by
      intro τ _
      rw [hu_eq τ]
      have hexp : (y τ + r τ) ⬝ᵥ (y τ + r τ) =
          y τ ⬝ᵥ y τ + 2 * (y τ ⬝ᵥ r τ) + r τ ⬝ᵥ r τ := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (r τ) (y τ)]
        ring
      rw [hexp]
      have hcs_yr : y τ ⬝ᵥ r τ ≤ ny τ * nr τ :=
        (le_abs_self _).trans (abs_dotProduct_le_sqrt_mul_sqrt (y τ) (r τ))
      linarith
    have hint_u : (∫ τ in σ₀..(σ₀ + δ₀), u τ ⬝ᵥ u τ) ≤
        Iy + 2 * (∫ τ in σ₀..(σ₀ + δ₀), ny τ * nr τ) + Ir := by
      have hy_cont_dot : Continuous fun τ ↦ y τ ⬝ᵥ y τ := by
        change Continuous (fun τ ↦ ∑ j : m, y τ j * y τ j); fun_prop
      have hr_cont_dot : Continuous fun τ ↦ r τ ⬝ᵥ r τ := by
        change Continuous (fun τ ↦ ∑ j : m, r τ j * r τ j); fun_prop
      have hu_cont_dot : Continuous fun τ ↦ u τ ⬝ᵥ u τ := by
        change Continuous (fun τ ↦ ∑ j : m, u τ j * u τ j); fun_prop
      have hi_u : IntervalIntegrable (fun τ ↦ u τ ⬝ᵥ u τ) volume σ₀ (σ₀ + δ₀) :=
        hu_cont_dot.intervalIntegrable _ _
      have hi_y : IntervalIntegrable (fun τ ↦ y τ ⬝ᵥ y τ) volume σ₀ (σ₀ + δ₀) :=
        hy_cont_dot.intervalIntegrable _ _
      have hi_c : IntervalIntegrable (fun τ ↦ 2 * (ny τ * nr τ)) volume σ₀ (σ₀ + δ₀) :=
        (continuous_const.mul (hny_cont.mul hnr_cont)).intervalIntegrable _ _
      have hi_r : IntervalIntegrable (fun τ ↦ r τ ⬝ᵥ r τ) volume σ₀ (σ₀ + δ₀) :=
        hr_cont_dot.intervalIntegrable _ _
      have h1 := intervalIntegral.integral_mono_on (by linarith) hi_u ((hi_y.add hi_c).add hi_r)
        hu_pt
      rw [intervalIntegral.integral_add (hi_y.add hi_c) hi_r,
        intervalIntegral.integral_add hi_y hi_c,
        intervalIntegral.integral_const_mul (2 : ℝ) (fun τ ↦ ny τ * nr τ)] at h1
      exact h1
    have hcs_ny_nr := intervalIntegral_mul_le_sqrt_mul_sqrt (by linarith : σ₀ ≤ σ₀ + δ₀)
      hny_cont hnr_cont (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
    have hny_sq : (∫ τ in σ₀..(σ₀ + δ₀), ny τ ^ 2) = Iy :=
      intervalIntegral.integral_congr fun τ _ ↦ Real.sq_sqrt (dotProduct_self_nonneg_real (y τ))
    have hnr_sq : (∫ τ in σ₀..(σ₀ + δ₀), nr τ ^ 2) = Ir :=
      intervalIntegral.integral_congr fun τ _ ↦ Real.sq_sqrt (dotProduct_self_nonneg_real (r τ))
    rw [hny_sq, hnr_sq] at hcs_ny_nr
    have hsqrt_Ir : Real.sqrt Ir ≤ (hP.isHermitian.maxEigenvalue * β) * Real.sqrt Iy := by
      refine (Real.sqrt_le_sqrt hIr_bound).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hlmax_nonneg hβ)]
    have hcross : Real.sqrt Iy * Real.sqrt Ir ≤
        (hP.isHermitian.maxEigenvalue * β) * Iy := by
      calc Real.sqrt Iy * Real.sqrt Ir
          ≤ Real.sqrt Iy * ((hP.isHermitian.maxEigenvalue * β) * Real.sqrt Iy) :=
            mul_le_mul_of_nonneg_left hsqrt_Ir (Real.sqrt_nonneg _)
        _ = (hP.isHermitian.maxEigenvalue * β) * (Real.sqrt Iy * Real.sqrt Iy) := by ring
        _ = (hP.isHermitian.maxEigenvalue * β) * Iy := by rw [Real.mul_self_sqrt hIy_nonneg]
    have hstep := hint_u.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hcs_ny_nr.trans hcross) (by norm_num))) hIr_bound)
    refine hstep.trans_eq ?_
    ring
  have hpe_v : ε * (v ⬝ᵥ v) ≤ ∫ τ in σ₀..(σ₀ + δ₀), u τ ⬝ᵥ u τ := by
    have h0 : 0 ≤ v ⬝ᵥ ((regressorGramian G σ₀ (σ₀ + δ₀) -
        ε • (1 : Matrix n n ℝ)) *ᵥ v) := by
      simpa only [star_trivial] using hpe.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_regressorGramian_mulVec hG] at h0
    linarith
  rw [hIy_eq]
  have hcomb : ε * (v ⬝ᵥ v) ≤ (1 + hP.isHermitian.maxEigenvalue * β) ^ 2 * Iy :=
    hpe_v.trans hu_int_bound
  have hdiv := (div_le_iff₀ (sq_pos_of_pos hdenom_pos)).mpr
    (by linarith [hcomb] : ε * (v ⬝ᵥ v) ≤ Iy * (1 + hP.isHermitian.maxEigenvalue * β) ^ 2)
  simpa only [c, div_mul_eq_mul_div] using hdiv

/-- **Global Lyapunov energy convergence under bounded regressor persistence of excitation**:
if `P.PosDef`, `Continuous G`, `0 < δ₀`, `0 < ε`, `trace(G t * (G t)ᵀ) ≤ M` for all `t ≥ t₀`,
and `(regressorGramian G σ₀ (σ₀ + δ₀) - ε • 1).PosSemidef` for all `σ₀ ≥ t₀`, then
`Tendsto (fun t ↦ weightedErrorLyapunov P (z t)) atTop (𝓝 0)` along every solution `z`. -/
theorem tendsto_weightedErrorLyapunov_zero_of_regressorGramian_pe [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} (hG : Continuous G)
    {t₀ δ₀ ε M : ℝ} (hδ : 0 < δ₀) (hε : 0 < ε)
    (hbdd : ∀ t, t₀ ≤ t → Matrix.trace (G t * (G t)ᵀ) ≤ M)
    (hpe : ∀ σ₀, t₀ ≤ σ₀ →
      (regressorGramian G σ₀ (σ₀ + δ₀) - ε • (1 : Matrix n n ℝ)).PosSemidef)
    {z : ℝ → n → ℝ} (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    Tendsto (fun t ↦ weightedErrorLyapunov P (z t)) atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (trace_mul_transpose_nonneg (G t₀)).trans (hbdd t₀ le_rfl)
  let β := M * δ₀
  have hβ0 : 0 ≤ β := mul_nonneg hM0 hδ.le
  have hlmax_nonneg : 0 ≤ hP.isHermitian.maxEigenvalue :=
    hP.minEigenvalue_pos.le.trans hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdenom_pos : 0 < (1 + hP.isHermitian.maxEigenvalue * β) ^ 2 :=
    sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlmax_nonneg hβ0))
  let ε_tilde := ε / (1 + hP.isHermitian.maxEigenvalue * β) ^ 2
  have hε_tilde : 0 < ε_tilde := div_pos hε hdenom_pos
  have htr_cont := continuous_trace_mul_transpose hG
  refine tendsto_weightedErrorLyapunov_zero_of_dampingObsGramian_pe hP hG (t₀ := t₀) hε_tilde hδ
    (fun k ↦ ?_) hz
  let σ₀ := t₀ + (k : ℝ) * δ₀
  have hσ₀ : t₀ ≤ σ₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ.le)
  have htr_int : (∫ τ in σ₀..(σ₀ + δ₀), Matrix.trace (G τ * (G τ)ᵀ)) ≤ β := by
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ M) volume σ₀ (σ₀ + δ₀) :=
      intervalIntegrable_const
    have h1 := intervalIntegral.integral_mono_on (by linarith : σ₀ ≤ σ₀ + δ₀)
      (htr_cont.intervalIntegrable _ _) hi_const (fun τ hτ ↦ hbdd τ (hσ₀.trans hτ.1))
    simpa [β, mul_comm] using h1
  have huco := posSemidef_dampingObsGramian_sub_of_regressorGramian_pe hP hG hδ.le hβ0
    (hpe σ₀ hσ₀) htr_int
  convert huco using 3
  ring

/-- **Global state convergence `Tendsto z atTop (𝓝 0)` under bounded regressor persistence of
excitation**: ready-to-apply convergence theorem combining regressor PE and uniform Frobenius-trace
boundedness on `[t₀, ∞)`. -/
theorem tendsto_zero_of_regressorGramian_pe [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {G : ℝ → Matrix n m ℝ} (hG : Continuous G)
    {t₀ δ₀ ε M : ℝ} (hδ : 0 < δ₀) (hε : 0 < ε)
    (hbdd : ∀ t, t₀ ≤ t → Matrix.trace (G t * (G t)ᵀ) ≤ M)
    (hpe : ∀ σ₀, t₀ ≤ σ₀ →
      (regressorGramian G σ₀ (σ₀ + δ₀) - ε • (1 : Matrix n n ℝ)).PosSemidef)
    {z : ℝ → n → ℝ} (hz : ∀ t, HasDerivAt z (dampingLtvGen P G t *ᵥ z t) t) :
    Tendsto z atTop (𝓝 0) := by
  have hM0 : 0 ≤ M := (trace_mul_transpose_nonneg (G t₀)).trans (hbdd t₀ le_rfl)
  let β := M * δ₀
  have hβ0 : 0 ≤ β := mul_nonneg hM0 hδ.le
  have hlmax_nonneg : 0 ≤ hP.isHermitian.maxEigenvalue :=
    hP.minEigenvalue_pos.le.trans hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hdenom_pos : 0 < (1 + hP.isHermitian.maxEigenvalue * β) ^ 2 :=
    sq_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlmax_nonneg hβ0))
  let ε_tilde := ε / (1 + hP.isHermitian.maxEigenvalue * β) ^ 2
  have hε_tilde : 0 < ε_tilde := div_pos hε hdenom_pos
  have htr_cont := continuous_trace_mul_transpose hG
  refine tendsto_zero_of_dampingObsGramian_pe hP hG (t₀ := t₀) hε_tilde hδ (fun k ↦ ?_) hz
  let σ₀ := t₀ + (k : ℝ) * δ₀
  have hσ₀ : t₀ ≤ σ₀ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ.le)
  have htr_int : (∫ τ in σ₀..(σ₀ + δ₀), Matrix.trace (G τ * (G τ)ᵀ)) ≤ β := by
    have hi_const : IntervalIntegrable (fun _ : ℝ ↦ M) volume σ₀ (σ₀ + δ₀) :=
      intervalIntegrable_const
    have h1 := intervalIntegral.integral_mono_on (by linarith : σ₀ ≤ σ₀ + δ₀)
      (htr_cont.intervalIntegrable _ _) hi_const (fun τ hτ ↦ hbdd τ (hσ₀.trans hτ.1))
    simpa [β, mul_comm] using h1
  have huco := posSemidef_dampingObsGramian_sub_of_regressorGramian_pe hP hG hδ.le hβ0
    (hpe σ₀ hσ₀) htr_int
  convert huco using 3
  ring

end DampingAndOutputFeedbackUCO

end PaperLib.Dynamics
