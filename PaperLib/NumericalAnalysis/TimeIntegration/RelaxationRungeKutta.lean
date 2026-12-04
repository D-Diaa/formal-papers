/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Relaxation Runge–Kutta Methods for Nonlinear Convex Invariants

Structure-preserving relaxation time-stepping methods following Ketcheson (2019) and Ranocha,
Sayyari, Dalcin, Parsani, and Ketcheson (2020): general Runge–Kutta linear-invariant conservation,
steady-state preservation, and stage-weighted entropy production estimates; affine state and time
relaxation updates; secular and conservative relaxation equations; multi-step conservative and
dissipative (monotone / strongly stable) rollouts; strict convexity of the scalar secular
relaxation gap and global uniqueness and existence on `(0, Γ]` and `(0, ∞)` of the positive
relaxation parameter; and concrete harmonic-oscillator explicit Heun RRK and non-strictly-convex /
initial-slope sharpness witnesses. All results are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ButcherTableau.rkEntropyChange`: stage-weighted explicit Runge–Kutta entropy production
  estimate `h * ∑ i, b i * dJ (Y i) (f (Y i))`.
- `NumericalAnalysis.relaxationStep`, `NumericalAnalysis.relaxationTime`: affine state update
  `uOld + γ • (uNew - uOld)` and relaxed physical time update `tOld + γ * dt`.
- `NumericalAnalysis.secularRelaxationGap`, `NumericalAnalysis.IsSecularRelaxation`,
  `NumericalAnalysis.IsConservativeRelaxation`, `NumericalAnalysis.IsStronglyStableStep`: scalar
  secular relaxation residual, secular and conservative relaxation equations, and strong stability.
- `NumericalAnalysis.relaxationRollout`, `NumericalAnalysis.relaxationTimeSeq`,
  `NumericalAnalysis.rrkStep`, `NumericalAnalysis.rrkRollout`: general variable-step relaxation
  rollouts, relaxed time sequences, and explicit relaxation Runge–Kutta (RRK) steps and rollouts.
- `NumericalAnalysis.harmonicField`, `NumericalAnalysis.harmonicNormSq`,
  `NumericalAnalysis.heunHarmonicRelaxParam`, `NumericalAnalysis.heunDecayRelaxParam`: planar
  harmonic-oscillator and linear-decay benchmark systems and closed-form Heun relaxation parameters.

## Main results

- `ButcherTableau.stageOut_preserves_linear`, `ButcherTableau.explicitStages_preserves_linear`,
  `ButcherTableau.explicitStep_preserves_linear`, `ButcherTableau.explicitRollout_preserves_linear`,
  `ButcherTableau.explicitStages_const_of_eq_zero`,
  `ButcherTableau.explicitStep_eq_self_of_eq_zero`,
  `ButcherTableau.explicitRollout_eq_self_of_eq_zero`, `ButcherTableau.rkEntropyChange_eq_zero`,
  `ButcherTableau.rkEntropyChange_nonpos`: linear-invariant conservation, steady-state
  preservation, and stage entropy sign bounds for explicit Runge–Kutta methods.
- `NumericalAnalysis.relaxationTimeSeq_eq_add_sum`, `NumericalAnalysis.monotone_relaxationTimeSeq`,
  `NumericalAnalysis.strictMono_relaxationTimeSeq`, `NumericalAnalysis.linear_relaxationRollout_eq`,
  `NumericalAnalysis.relaxationRollout_eq_self_of_fixedPoint`,
  `NumericalAnalysis.invariant_relaxationRollout_eq_add_sum`,
  `NumericalAnalysis.invariant_relaxationRollout_eq`,
  `NumericalAnalysis.antitone_invariant_relaxationRollout`,
  `NumericalAnalysis.invariant_rrkRollout_eq`,
  `NumericalAnalysis.antitone_invariant_rrkRollout_of_rkEntropyChange`: exact time accumulation,
  unconditional linear-invariant and equilibrium preservation, nonlinear conservation, and monotone
  dissipation for relaxation and explicit RRK rollouts.
- `NumericalAnalysis.hasDerivAt_comp_relaxationStep`,
  `NumericalAnalysis.strictConvexOn_secularRelaxationGap`,
  `NumericalAnalysis.isSecularRelaxation_unique_pos`,
  `NumericalAnalysis.isConservativeRelaxation_unique_pos`,
  `NumericalAnalysis.existsUnique_Ioc_isSecularRelaxation`,
  `NumericalAnalysis.existsUnique_Ioc_isConservativeRelaxation`,
  `NumericalAnalysis.existsUnique_pos_isSecularRelaxation`,
  `NumericalAnalysis.existsUnique_pos_isConservativeRelaxation`: Fréchet initial-slope formula,
  strict convexity of the secular gap, and bounded-interval and global-ray existence and uniqueness
  of positive relaxation parameters.
- `NumericalAnalysis.harmonicNormSq_heunStep`,
  `NumericalAnalysis.isConservativeRelaxation_heunHarmonicRelaxParam`,
  `NumericalAnalysis.eq_heunHarmonicRelaxParam_of_isConservativeRelaxation`,
  `NumericalAnalysis.harmonicNormSq_rrkRollout_heun`,
  `NumericalAnalysis.isSecularRelaxation_heunDecayRelaxParam`,
  `NumericalAnalysis.heunDecayRelaxParam_dissipative`,
  `NumericalAnalysis.exists_convexOn_nonunique_pos_isConservativeRelaxation`,
  `NumericalAnalysis.not_isSecularRelaxation_forwardEuler_linearDecay_pos`: explicit Heun
  harmonic-oscillator energy conservation, linear-decay secular dissipation, and sharpness of
  strict convexity and the strict initial-slope condition.

## References

- D. I. Ketcheson, *Relaxation Runge-Kutta Methods: Conservation and Stability for Inner-Product
  Norms*, SIAM J. Numer. Anal. **57** (2019), no. 6, 2850–2870, doi:10.1137/19M1263662.
- H. Ranocha, M. Sayyari, L. Dalcin, M. Parsani, and D. I. Ketcheson, *Relaxation Runge-Kutta
  Methods: Fully Discrete Explicit Entropy-Stable Schemes for the Compressible Euler and
  Navier-Stokes Equations*, SIAM J. Sci. Comput. **42** (2020), no. 2, A612–A638,
  doi:10.1137/19M1263480.
- J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., John Wiley &
  Sons, Chichester, 2016, ISBN 978-1-119-12150-3, doi:10.1002/9781119121534.
- E. Hairer, C. Lubich, and G. Wanner, *Geometric Numerical Integration: Structure-Preserving
  Algorithms for Ordinary Differential Equations*, Springer Series in Computational Mathematics
  **31**, Springer-Verlag, Berlin, 2002, doi:10.1007/978-3-662-05018-7.

## Tags

Runge-Kutta, relaxation Runge-Kutta, nonlinear invariants, entropy stability, strict convexity,
structure-preserving time integration
-/

public section

/-! ### General Runge–Kutta Linear Invariants, Equilibria, and Stage Entropy Production -/

namespace ButcherTableau

section LinearAndEntropy

variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- `T.stageOut f h y₀ Y` preserves any `ℝ`-linear map `L` vanishing on every `f (Y i)`. -/
theorem stageOut_preserves_linear (T : ButcherTableau s) {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E)
    (hf : ∀ i : Fin s, L (f (Y i)) = 0) :
    L (T.stageOut f h y₀ Y) = L y₀ := by
  rw [stageOut_apply, map_add, map_smul, map_sum,
    Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hf i, smul_zero], smul_zero, add_zero]

/-- Explicit stages `T.explicitStages f h y₀ i` preserve any `ℝ`-linear map annihilating `f`. -/
theorem explicitStages_preserves_linear (T : ButcherTableau s) {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (f : E → E) (hf : ∀ u : E, L (f u) = 0) (h : ℝ) (y₀ : E)
    (i : Fin s) : L (T.explicitStages f h y₀ i) = L y₀ := by
  rw [explicitStages_apply, map_add, map_smul, map_sum]
  have hsum : (∑ j : Fin s, L (if j.1 < i.1 then
      T.matrix i j • f (T.explicitStages f h y₀ j) else 0)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j.1 < i.1
      · rw [ite_eq_left hj, map_smul, hf, smul_zero]
      · rw [ite_eq_right hj, map_zero]
  rw [hsum, smul_zero, add_zero]

/-- `T.explicitStep f h y₀` preserves any `ℝ`-linear map `L : E →ₗ[ℝ] F` annihilating `f`. -/
theorem explicitStep_preserves_linear (T : ButcherTableau s) {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (f : E → E) (hf : ∀ u : E, L (f u) = 0) (h : ℝ) (y₀ : E) :
    L (T.explicitStep f h y₀) = L y₀ := by
  rw [explicitStep_apply]
  exact T.stageOut_preserves_linear L f h y₀ (T.explicitStages f h y₀) fun _ ↦ hf _

/-- `T.explicitRollout f hs y₀` preserves any `L : E →ₗ[ℝ] F` annihilating `f` at every step `n`. -/
theorem explicitRollout_preserves_linear (T : ButcherTableau s) {F : Type*} [AddCommMonoid F]
    [Module ℝ F] (L : E →ₗ[ℝ] F) (f : E → E) (hf : ∀ u : E, L (f u) = 0) (hs : ℕ → ℝ) (y₀ : E)
    (n : ℕ) : L (T.explicitRollout f hs y₀ n) = L y₀ := by
  induction n with
  | zero => rw [explicitRollout_zero]
  | succ m ih => rw [explicitRollout_succ, T.explicitStep_preserves_linear L f hf, ih]

/-- Steady-state preservation for explicit Runge–Kutta stages when `f y₀ = 0`. -/
theorem explicitStages_const_of_eq_zero (T : ButcherTableau s) {f : E → E} (h : ℝ) {y₀ : E}
    (hf : f y₀ = 0) (i : Fin s) : T.explicitStages f h y₀ i = y₀ := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k → T.explicitStages f h y₀ m = y₀ from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm; rw [explicitStages_apply]
    have hsum : (∑ j : Fin s, if j.1 < m.1 then
        T.matrix m j • f (T.explicitStages f h y₀ j) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j.1 < m.1
        · rw [ite_eq_left hj, ih j.1 (hm ▸ hj) j rfl, hf, smul_zero]
        · rw [ite_eq_right hj]
    rw [hsum, smul_zero, add_zero]

/-- Steady-state preservation for an explicit Runge–Kutta step: `f y₀ = 0 → explicitStep = y₀`. -/
theorem explicitStep_eq_self_of_eq_zero (T : ButcherTableau s) {f : E → E} (h : ℝ) {y₀ : E}
    (hf : f y₀ = 0) : T.explicitStep f h y₀ = y₀ := by
  rw [explicitStep_eq_add_smul, Finset.sum_eq_zero fun i _ ↦ by
    rw [T.explicitStages_const_of_eq_zero h hf i, hf, smul_zero], smul_zero, add_zero]

/-- Steady-state preservation for variable-step explicit Runge–Kutta rollouts when `f y₀ = 0`. -/
theorem explicitRollout_eq_self_of_eq_zero (T : ButcherTableau s) {f : E → E} (hs : ℕ → ℝ)
    {y₀ : E} (hf : f y₀ = 0) (n : ℕ) : T.explicitRollout f hs y₀ n = y₀ := by
  induction n with
  | zero => rw [explicitRollout_zero]
  | succ m ih => rw [explicitRollout_succ, ih, T.explicitStep_eq_self_of_eq_zero (hs m) hf]

/-- Stage-weighted Runge–Kutta entropy production estimate `h * ∑_i b_i * dJ (Y_i) (f Y_i)`. -/
@[expose] def rkEntropyChange (T : ButcherTableau s) (dJ : E → E → ℝ) (f : E → E) (h : ℝ)
    (y₀ : E) : ℝ :=
  h * ∑ i : Fin s, T.weights i * dJ (T.explicitStages f h y₀ i) (f (T.explicitStages f h y₀ i))

/-- Definitional unfolding of `ButcherTableau.rkEntropyChange`. -/
lemma rkEntropyChange_def (T : ButcherTableau s) (dJ : E → E → ℝ) (f : E → E) :
    T.rkEntropyChange dJ f = fun h y₀ ↦
      h * ∑ i : Fin s,
        T.weights i * dJ (T.explicitStages f h y₀ i) (f (T.explicitStages f h y₀ i)) := rfl

/-- Evaluation formula for `ButcherTableau.rkEntropyChange`. -/
@[simp, grind =] lemma rkEntropyChange_apply (T : ButcherTableau s) (dJ : E → E → ℝ) (f : E → E)
    (h : ℝ) (y₀ : E) :
    T.rkEntropyChange dJ f h y₀ =
      h * ∑ i : Fin s,
        T.weights i * dJ (T.explicitStages f h y₀ i) (f (T.explicitStages f h y₀ i)) := rfl

/-- Vanishing of `rkEntropyChange` when `∀ y, dJ y (f y) = 0`. -/
theorem rkEntropyChange_eq_zero (T : ButcherTableau s) {dJ : E → E → ℝ} {f : E → E}
    (hdJ : ∀ y : E, dJ y (f y) = 0) (h : ℝ) (y₀ : E) : T.rkEntropyChange dJ f h y₀ = 0 := by
  rw [rkEntropyChange_apply, Finset.sum_eq_zero fun _ _ ↦ by rw [hdJ, mul_zero], mul_zero]

/-- Non-positivity of `rkEntropyChange` under `0 ≤ h`, `0 ≤ T.weights i`, and `dJ y (f y) ≤ 0`. -/
theorem rkEntropyChange_nonpos (T : ButcherTableau s) {dJ : E → E → ℝ} {f : E → E} {h : ℝ}
    (hh : 0 ≤ h) (hb : ∀ i : Fin s, 0 ≤ T.weights i) (hdJ : ∀ y : E, dJ y (f y) ≤ 0) (y₀ : E) :
    T.rkEntropyChange dJ f h y₀ ≤ 0 := by
  rw [rkEntropyChange_apply]
  exact mul_nonpos_of_nonneg_of_nonpos hh
    (Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb i) (hdJ _))

end LinearAndEntropy
end ButcherTableau

/-! ### Relaxation Updates, Secular Equations, and Multi-Step Rollouts -/

namespace NumericalAnalysis

section RelaxationAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Affine state relaxation update `uOld + γ • (uNew - uOld)` with relaxation parameter `γ : ℝ`. -/
@[expose] def relaxationStep (uOld uNew : E) (γ : ℝ) : E := uOld + γ • (uNew - uOld)

/-- Definitional unfolding of `relaxationStep`. -/
lemma relaxationStep_def (uOld uNew : E) :
    relaxationStep uOld uNew = fun γ ↦ uOld + γ • (uNew - uOld) := rfl

/-- Evaluation formula for `relaxationStep`. -/
@[simp, grind =] lemma relaxationStep_apply (uOld uNew : E) (γ : ℝ) :
    relaxationStep uOld uNew γ = uOld + γ • (uNew - uOld) := rfl

/-- At `γ = 0`, `relaxationStep uOld uNew 0` returns `uOld`. -/
theorem relaxationStep_zero (uOld uNew : E) : relaxationStep uOld uNew 0 = uOld := by simp

/-- At `γ = 1`, `relaxationStep uOld uNew 1` returns `uNew`. -/
theorem relaxationStep_one (uOld uNew : E) : relaxationStep uOld uNew 1 = uNew := by simp

/-- When `uNew = uOld`, `relaxationStep u u γ` equals `u` for every `γ : ℝ`. -/
theorem relaxationStep_self (u : E) (γ : ℝ) : relaxationStep u u γ = u := by simp

/-- Two-weight affine combination form `(1 - γ) • uOld + γ • uNew` of `relaxationStep`. -/
theorem relaxationStep_eq_affine (uOld uNew : E) (γ : ℝ) :
    relaxationStep uOld uNew γ = (1 - γ) • uOld + γ • uNew := by rw [relaxationStep_apply]; module

/-- Any `ℝ`-linear map commutes with `relaxationStep`. -/
theorem map_relaxationStep {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    (uOld uNew : E) (γ : ℝ) :
    L (relaxationStep uOld uNew γ) = relaxationStep (L uOld) (L uNew) γ := by
  rw [relaxationStep_apply, relaxationStep_apply, map_add, map_smul, map_sub]

/-- Any `L : E →ₗ[ℝ] F` with `L uNew = L uOld` is preserved by `relaxationStep` for every `γ`. -/
theorem linear_relaxationStep {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    {uOld uNew : E} (hL : L uNew = L uOld) (γ : ℝ) :
    L (relaxationStep uOld uNew γ) = L uOld := by
  rw [map_relaxationStep, hL, relaxationStep_self]

/-- Affine combination compatibility of `relaxationStep` whenever `a + b = 1`. -/
theorem relaxationStep_combo (uOld uNew : E) {a b : ℝ} (hab : a + b = 1) (γ₁ γ₂ : ℝ) :
    relaxationStep uOld uNew (a * γ₁ + b * γ₂) =
      a • relaxationStep uOld uNew γ₁ + b • relaxationStep uOld uNew γ₂ := by
  rw [relaxationStep_apply, relaxationStep_apply, relaxationStep_apply]
  calc
    uOld + (a * γ₁ + b * γ₂) • (uNew - uOld)
        = (a + b) • uOld + (a * γ₁ + b * γ₂) • (uNew - uOld) := by rw [hab, one_smul]
    _ = a • (uOld + γ₁ • (uNew - uOld)) + b • (uOld + γ₂ • (uNew - uOld)) := by module

/-- When `uNew ≠ uOld`, the secant ray `γ ↦ relaxationStep uOld uNew γ` is injective on `ℝ`. -/
theorem relaxationStep_injective_of_ne {uOld uNew : E} (hne : uNew ≠ uOld) :
    Function.Injective (relaxationStep uOld uNew) := by
  intro γ₁ γ₂ hEq
  rw [relaxationStep_apply, relaxationStep_apply, add_right_inj] at hEq
  have hzero : (γ₁ - γ₂) • (uNew - uOld) = 0 := by rw [sub_smul, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hne))

end RelaxationAlgebraic

section RelaxationTime

/-- Relaxed physical time update `tOld + γ * dt`. -/
@[expose] def relaxationTime (tOld dt γ : ℝ) : ℝ := tOld + γ * dt

/-- Definitional unfolding of `relaxationTime`. -/
lemma relaxationTime_def (tOld dt : ℝ) : relaxationTime tOld dt = fun γ ↦ tOld + γ * dt := rfl

/-- Evaluation formula for `relaxationTime`. -/
@[simp, grind =] lemma relaxationTime_apply (tOld dt γ : ℝ) :
    relaxationTime tOld dt γ = tOld + γ * dt := rfl

/-- At `γ = 0`, `relaxationTime tOld dt 0` equals `tOld`. -/
theorem relaxationTime_zero (tOld dt : ℝ) : relaxationTime tOld dt 0 = tOld := by simp

/-- At `γ = 1`, `relaxationTime tOld dt 1` equals `tOld + dt`. -/
theorem relaxationTime_one (tOld dt : ℝ) : relaxationTime tOld dt 1 = tOld + dt := by simp

/-- Affine interpolation representation `tOld + γ * ((tOld + dt) - tOld)` of `relaxationTime`. -/
theorem relaxationTime_eq_affine (tOld dt γ : ℝ) :
    relaxationTime tOld dt γ = tOld + γ * ((tOld + dt) - tOld) := by rw [relaxationTime_apply]; ring

/-- Identification of `relaxationTime tOld dt γ` with `relaxationStep tOld (tOld + dt) γ` on `ℝ`. -/
theorem relaxationTime_eq_relaxationStep (tOld dt γ : ℝ) :
    relaxationTime tOld dt γ = relaxationStep tOld (tOld + dt) γ := by simp [smul_eq_mul]

end RelaxationTime

section SecularEquations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scalar secular relaxation gap `J (relaxationStep uOld uNew γ) - J uOld - γ * δJ`. -/
@[expose] def secularRelaxationGap (J : E → ℝ) (uOld uNew : E) (δJ γ : ℝ) : ℝ :=
  J (relaxationStep uOld uNew γ) - J uOld - γ * δJ

/-- Definitional unfolding of `secularRelaxationGap`. -/
lemma secularRelaxationGap_def (J : E → ℝ) (uOld uNew : E) (δJ : ℝ) :
    secularRelaxationGap J uOld uNew δJ =
      fun γ ↦ J (relaxationStep uOld uNew γ) - J uOld - γ * δJ := rfl

/-- Evaluation formula for `secularRelaxationGap`. -/
@[simp, grind =] lemma secularRelaxationGap_apply (J : E → ℝ) (uOld uNew : E) (δJ γ : ℝ) :
    secularRelaxationGap J uOld uNew δJ γ =
      J (relaxationStep uOld uNew γ) - J uOld - γ * δJ := rfl

/-- At `γ = 0`, `secularRelaxationGap` vanishes identically. -/
theorem secularRelaxationGap_zero (J : E → ℝ) (uOld uNew : E) (δJ : ℝ) :
    secularRelaxationGap J uOld uNew δJ 0 = 0 := by simp

/-- Secular relaxation condition `J (relaxationStep uOld uNew γ) = J uOld + γ * δJ`. -/
@[expose] def IsSecularRelaxation (J : E → ℝ) (uOld uNew : E) (δJ γ : ℝ) : Prop :=
  J (relaxationStep uOld uNew γ) = J uOld + γ * δJ

/-- Definitional unfolding of `IsSecularRelaxation`. -/
lemma isSecularRelaxation_def (J : E → ℝ) (uOld uNew : E) (δJ γ : ℝ) :
    IsSecularRelaxation J uOld uNew δJ γ =
      (J (relaxationStep uOld uNew γ) = J uOld + γ * δJ) := rfl

/-- Characterization of `IsSecularRelaxation` via the secular invariant equation. -/
@[simp, grind =] lemma isSecularRelaxation_iff {J : E → ℝ} {uOld uNew : E} {δJ γ : ℝ} :
    IsSecularRelaxation J uOld uNew δJ γ ↔
      J (relaxationStep uOld uNew γ) = J uOld + γ * δJ := Iff.rfl

/-- Equivalence between vanishing of `secularRelaxationGap` and `IsSecularRelaxation`. -/
theorem secularRelaxationGap_eq_zero_iff {J : E → ℝ} {uOld uNew : E} {δJ γ : ℝ} :
    secularRelaxationGap J uOld uNew δJ γ = 0 ↔ IsSecularRelaxation J uOld uNew δJ γ := by
  rw [secularRelaxationGap_apply, isSecularRelaxation_iff]; constructor <;> intro h <;> linarith

/-- The trivial parameter `γ = 0` always satisfies `IsSecularRelaxation`. -/
theorem isSecularRelaxation_zero (J : E → ℝ) (uOld uNew : E) (δJ : ℝ) :
    IsSecularRelaxation J uOld uNew δJ 0 := by simp

/-- Conservative relaxation condition `J (relaxationStep uOld uNew γ) = J uOld`. -/
@[expose] def IsConservativeRelaxation (J : E → ℝ) (uOld uNew : E) (γ : ℝ) : Prop :=
  J (relaxationStep uOld uNew γ) = J uOld

/-- Definitional unfolding of `IsConservativeRelaxation`. -/
lemma isConservativeRelaxation_def (J : E → ℝ) (uOld uNew : E) (γ : ℝ) :
    IsConservativeRelaxation J uOld uNew γ = (J (relaxationStep uOld uNew γ) = J uOld) := rfl

/-- Characterization of `IsConservativeRelaxation` as discrete invariance of `J`. -/
@[simp, grind =] lemma isConservativeRelaxation_iff {J : E → ℝ} {uOld uNew : E} {γ : ℝ} :
    IsConservativeRelaxation J uOld uNew γ ↔ J (relaxationStep uOld uNew γ) = J uOld := Iff.rfl

/-- Secular relaxation with `δJ = 0` is equivalent to `IsConservativeRelaxation`. -/
theorem isSecularRelaxation_zero_iff {J : E → ℝ} {uOld uNew : E} {γ : ℝ} :
    IsSecularRelaxation J uOld uNew 0 γ ↔ IsConservativeRelaxation J uOld uNew γ := by
  rw [isSecularRelaxation_iff, isConservativeRelaxation_iff, mul_zero, add_zero]

/-- The trivial parameter `γ = 0` always satisfies `IsConservativeRelaxation`. -/
theorem isConservativeRelaxation_zero (J : E → ℝ) (uOld uNew : E) :
    IsConservativeRelaxation J uOld uNew 0 := by simp

end SecularEquations

section StrongStability

/-- Strong stability (monotonicity / dissipation) `J uNext ≤ J uOld` of a discrete step. -/
@[expose] def IsStronglyStableStep {E : Type*} (J : E → ℝ) (uOld uNext : E) : Prop :=
  J uNext ≤ J uOld

/-- Definitional unfolding of `IsStronglyStableStep`. -/
lemma isStronglyStableStep_def {E : Type*} (J : E → ℝ) (uOld uNext : E) :
    IsStronglyStableStep J uOld uNext = (J uNext ≤ J uOld) := rfl

/-- Characterization of `IsStronglyStableStep` as `J uNext ≤ J uOld`. -/
@[simp, grind =] lemma isStronglyStableStep_iff {E : Type*} {J : E → ℝ} {uOld uNext : E} :
    IsStronglyStableStep J uOld uNext ↔ J uNext ≤ J uOld := Iff.rfl

/-- Every secularly relaxed step with `0 ≤ γ` and `δJ ≤ 0` is strongly stable. -/
theorem IsSecularRelaxation.isStronglyStableStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} {uOld uNew : E} {δJ γ : ℝ} (h : IsSecularRelaxation J uOld uNew δJ γ)
    (hγ : 0 ≤ γ) (hδ : δJ ≤ 0) :
    IsStronglyStableStep J uOld (relaxationStep uOld uNew γ) := by
  rw [isStronglyStableStep_iff, isSecularRelaxation_iff.mp h]
  linarith [mul_nonpos_of_nonneg_of_nonpos hγ hδ]

/-- Every conservatively relaxed step is strongly stable. -/
theorem IsConservativeRelaxation.isStronglyStableStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {J : E → ℝ} {uOld uNew : E} {γ : ℝ} (h : IsConservativeRelaxation J uOld uNew γ) :
    IsStronglyStableStep J uOld (relaxationStep uOld uNew γ) := by
  rw [isStronglyStableStep_iff, isConservativeRelaxation_iff.mp h]

end StrongStability

section RelaxationRollout

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Variable-step relaxation rollout advancing from `u₀` via `step` and parameters `γ : ℕ → ℝ`. -/
@[expose] def relaxationRollout (step : ℕ → E → E) (γ : ℕ → ℝ) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 =>
    relaxationStep (relaxationRollout step γ u₀ n) (step n (relaxationRollout step γ u₀ n)) (γ n)

/-- Base step `n = 0` of `relaxationRollout`. -/
@[simp, grind =] lemma relaxationRollout_zero (step : ℕ → E → E) (γ : ℕ → ℝ) (u₀ : E) :
    relaxationRollout step γ u₀ 0 = u₀ := rfl

/-- Recursive step `n + 1` of `relaxationRollout`. -/
@[simp, grind =] lemma relaxationRollout_succ (step : ℕ → E → E) (γ : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    relaxationRollout step γ u₀ (n + 1) =
      relaxationStep (relaxationRollout step γ u₀ n)
        (step n (relaxationRollout step γ u₀ n)) (γ n) := rfl

/-- Relaxed physical time sequence advancing from `t₀` by `dt : ℕ → ℝ` and `γ : ℕ → ℝ`. -/
@[expose] def relaxationTimeSeq (t₀ : ℝ) (dt γ : ℕ → ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => relaxationTime (relaxationTimeSeq t₀ dt γ n) (dt n) (γ n)

/-- Base time `n = 0` of `relaxationTimeSeq`. -/
@[simp, grind =] lemma relaxationTimeSeq_zero (t₀ : ℝ) (dt γ : ℕ → ℝ) :
    relaxationTimeSeq t₀ dt γ 0 = t₀ := rfl

/-- Recursive step `n + 1` of `relaxationTimeSeq`. -/
@[simp, grind =] lemma relaxationTimeSeq_succ (t₀ : ℝ) (dt γ : ℕ → ℝ) (n : ℕ) :
    relaxationTimeSeq t₀ dt γ (n + 1) =
      relaxationTime (relaxationTimeSeq t₀ dt γ n) (dt n) (γ n) := rfl

/-- Closed-form cumulative sum formula `t₀ + ∑ k < n, γ k * dt k` for `relaxationTimeSeq`. -/
theorem relaxationTimeSeq_eq_add_sum (t₀ : ℝ) (dt γ : ℕ → ℝ) (n : ℕ) :
    relaxationTimeSeq t₀ dt γ n = t₀ + ∑ k ∈ Finset.range n, γ k * dt k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [relaxationTimeSeq_succ, relaxationTime_apply, ih, Finset.sum_range_succ, add_assoc]

/-- Non-negative `dt k` and `γ k` make `relaxationTimeSeq` monotone non-decreasing. -/
theorem monotone_relaxationTimeSeq (t₀ : ℝ) {dt γ : ℕ → ℝ} (hdt : ∀ k, 0 ≤ dt k)
    (hγ : ∀ k, 0 ≤ γ k) : Monotone (relaxationTimeSeq t₀ dt γ) :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [relaxationTimeSeq_succ, relaxationTime_apply]; linarith [mul_nonneg (hγ k) (hdt k)]

/-- Positive `dt k` and `γ k` make `relaxationTimeSeq` strictly increasing. -/
theorem strictMono_relaxationTimeSeq (t₀ : ℝ) {dt γ : ℕ → ℝ} (hdt : ∀ k, 0 < dt k)
    (hγ : ∀ k, 0 < γ k) : StrictMono (relaxationTimeSeq t₀ dt γ) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [relaxationTimeSeq_succ, relaxationTime_apply]; linarith [mul_pos (hγ k) (hdt k)]

/-- Unconditional conservation of any `L : E →ₗ[ℝ] F` preserved by each baseline step `step k`. -/
theorem linear_relaxationRollout_eq {F : Type*} [AddCommGroup F] [Module ℝ F] (L : E →ₗ[ℝ] F)
    {step : ℕ → E → E} (hL : ∀ k u, L (step k u) = L u) (γ : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    L (relaxationRollout step γ u₀ n) = L u₀ := by
  induction n with
  | zero => rw [relaxationRollout_zero]
  | succ m ih => rw [relaxationRollout_succ, linear_relaxationStep L (hL m _) (γ m), ih]

/-- Steady-state preservation of `relaxationRollout` when `u₀` is fixed by every `step k`. -/
theorem relaxationRollout_eq_self_of_fixedPoint {step : ℕ → E → E} {u₀ : E}
    (hfp : ∀ k, step k u₀ = u₀) (γ : ℕ → ℝ) (n : ℕ) : relaxationRollout step γ u₀ n = u₀ := by
  induction n with
  | zero => rw [relaxationRollout_zero]
  | succ m ih => rw [relaxationRollout_succ, ih, hfp m, relaxationStep_self]

/-- Exact telescoping `J (u n) = J u₀ + ∑ k < n, γ k * δJ k` along a secularly relaxed rollout. -/
theorem invariant_relaxationRollout_eq_add_sum (J : E → ℝ) {step : ℕ → E → E} {δJ γ : ℕ → ℝ}
    {u₀ : E}
    (hsec : ∀ k, IsSecularRelaxation J (relaxationRollout step γ u₀ k)
      (step k (relaxationRollout step γ u₀ k)) (δJ k) (γ k)) (n : ℕ) :
    J (relaxationRollout step γ u₀ n) = J u₀ + ∑ k ∈ Finset.range n, γ k * δJ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [relaxationRollout_succ, isSecularRelaxation_iff.mp (hsec m), ih, Finset.sum_range_succ,
      add_assoc]

/-- Exact multi-step nonlinear conservation `J (u n) = J u₀` under `IsConservativeRelaxation`. -/
theorem invariant_relaxationRollout_eq (J : E → ℝ) {step : ℕ → E → E} {γ : ℕ → ℝ} {u₀ : E}
    (hcons : ∀ k, IsConservativeRelaxation J (relaxationRollout step γ u₀ k)
      (step k (relaxationRollout step γ u₀ k)) (γ k)) (n : ℕ) :
    J (relaxationRollout step γ u₀ n) = J u₀ := by
  induction n with
  | zero => rw [relaxationRollout_zero]
  | succ m ih => rw [relaxationRollout_succ, isConservativeRelaxation_iff.mp (hcons m), ih]

/-- Stepwise strong stability `J (u (k + 1)) ≤ J (u k)` when `0 ≤ γ k` and `δJ k ≤ 0`. -/
theorem invariant_relaxationRollout_le_succ (J : E → ℝ) {step : ℕ → E → E} {δJ γ : ℕ → ℝ}
    {u₀ : E} {k : ℕ}
    (hsec : IsSecularRelaxation J (relaxationRollout step γ u₀ k)
      (step k (relaxationRollout step γ u₀ k)) (δJ k) (γ k))
    (hγ : 0 ≤ γ k) (hδ : δJ k ≤ 0) :
    J (relaxationRollout step γ u₀ (k + 1)) ≤ J (relaxationRollout step γ u₀ k) := by
  rw [relaxationRollout_succ]; exact isStronglyStableStep_iff.mp (hsec.isStronglyStableStep hγ hδ)

/-- Monotone dissipation (`Antitone`) of `J` along `relaxationRollout` for `0 ≤ γ k`, `δJ k ≤ 0`. -/
theorem antitone_invariant_relaxationRollout (J : E → ℝ) {step : ℕ → E → E} {δJ γ : ℕ → ℝ}
    {u₀ : E}
    (hsec : ∀ k, IsSecularRelaxation J (relaxationRollout step γ u₀ k)
      (step k (relaxationRollout step γ u₀ k)) (δJ k) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) (hδ : ∀ k, δJ k ≤ 0) :
    Antitone (fun n ↦ J (relaxationRollout step γ u₀ n)) :=
  antitone_nat_of_succ_le fun k ↦ invariant_relaxationRollout_le_succ J (hsec k) (hγ k) (hδ k)

/-- Global bound `J (relaxationRollout step γ u₀ n) ≤ J u₀` for `0 ≤ γ k`, `δJ k ≤ 0`. -/
theorem invariant_relaxationRollout_le_init (J : E → ℝ) {step : ℕ → E → E} {δJ γ : ℕ → ℝ}
    {u₀ : E}
    (hsec : ∀ k, IsSecularRelaxation J (relaxationRollout step γ u₀ k)
      (step k (relaxationRollout step γ u₀ k)) (δJ k) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) (hδ : ∀ k, δJ k ≤ 0) (n : ℕ) :
    J (relaxationRollout step γ u₀ n) ≤ J u₀ :=
  antitone_invariant_relaxationRollout J hsec hγ hδ (Nat.zero_le n)

end RelaxationRollout

section ExplicitRRK

variable {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of an explicit relaxation Runge–Kutta (RRK) method with tableau `T`. -/
@[expose] def rrkStep (T : ButcherTableau s) (f : E → E) (dt γ : ℝ) (u : E) : E :=
  relaxationStep u (T.explicitStep f dt u) γ

/-- Definitional unfolding of `rrkStep`. -/
lemma rrkStep_def (T : ButcherTableau s) (f : E → E) (dt γ : ℝ) :
    rrkStep T f dt γ = fun u ↦ relaxationStep u (T.explicitStep f dt u) γ := rfl

/-- Evaluation formula for `rrkStep`. -/
@[simp, grind =] lemma rrkStep_apply (T : ButcherTableau s) (f : E → E) (dt γ : ℝ) (u : E) :
    rrkStep T f dt γ u = relaxationStep u (T.explicitStep f dt u) γ := rfl

/-- At `γ = 0`, `rrkStep` leaves `u` unchanged. -/
theorem rrkStep_zero_gamma (T : ButcherTableau s) (f : E → E) (dt : ℝ) (u : E) :
    rrkStep T f dt 0 u = u := by simp

/-- At `γ = 1`, `rrkStep` recovers `T.explicitStep f dt u`. -/
theorem rrkStep_one_gamma (T : ButcherTableau s) (f : E → E) (dt : ℝ) (u : E) :
    rrkStep T f dt 1 u = T.explicitStep f dt u := by simp

/-- At `dt = 0`, `rrkStep` leaves `u` unchanged for every `γ : ℝ`. -/
theorem rrkStep_zero_step (T : ButcherTableau s) (f : E → E) (γ : ℝ) (u : E) :
    rrkStep T f 0 γ u = u := by simp

/-- Any `L : E →ₗ[ℝ] F` annihilating `f` is preserved by `rrkStep` for all `dt` and `γ`. -/
theorem linear_rrkStep_eq (T : ButcherTableau s) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : E → E) (hf : ∀ u : E, L (f u) = 0) (dt γ : ℝ) (u : E) :
    L (rrkStep T f dt γ u) = L u := by
  rw [rrkStep_apply]; exact linear_relaxationStep L (T.explicitStep_preserves_linear L f hf dt u) γ

/-- Steady-state preservation for `rrkStep`: `f u₀ = 0 → rrkStep T f dt γ u₀ = u₀`. -/
theorem rrkStep_eq_self_of_eq_zero (T : ButcherTableau s) {f : E → E} (dt γ : ℝ) {u₀ : E}
    (hf : f u₀ = 0) : rrkStep T f dt γ u₀ = u₀ := by
  rw [rrkStep_apply, T.explicitStep_eq_self_of_eq_zero dt hf, relaxationStep_self]

/-- Variable-step explicit relaxation Runge–Kutta (RRK) rollout from `u₀`. -/
@[expose] def rrkRollout (T : ButcherTableau s) (f : E → E) (dt γ : ℕ → ℝ) (u₀ : E) : ℕ → E :=
  relaxationRollout (fun k u ↦ T.explicitStep f (dt k) u) γ u₀

/-- Definitional unfolding of `rrkRollout`. -/
lemma rrkRollout_def (T : ButcherTableau s) (f : E → E) (dt γ : ℕ → ℝ) (u₀ : E) :
    rrkRollout T f dt γ u₀ = relaxationRollout (fun k u ↦ T.explicitStep f (dt k) u) γ u₀ := rfl

/-- Base step `n = 0` of `rrkRollout`. -/
@[simp, grind =] lemma rrkRollout_zero (T : ButcherTableau s) (f : E → E) (dt γ : ℕ → ℝ)
    (u₀ : E) : rrkRollout T f dt γ u₀ 0 = u₀ := rfl

/-- Recursive step `n + 1` of `rrkRollout` in terms of `rrkStep`. -/
@[simp, grind =] lemma rrkRollout_succ (T : ButcherTableau s) (f : E → E) (dt γ : ℕ → ℝ)
    (u₀ : E) (n : ℕ) :
    rrkRollout T f dt γ u₀ (n + 1) =
      rrkStep T f (dt n) (γ n) (rrkRollout T f dt γ u₀ n) := rfl

/-- With `γ ≡ 1`, `rrkRollout` coincides with `T.explicitRollout f dt u₀`. -/
theorem rrkRollout_one_gamma (T : ButcherTableau s) (f : E → E) (dt : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    rrkRollout T f dt (fun _ ↦ 1) u₀ n = T.explicitRollout f dt u₀ n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [rrkRollout_succ, rrkStep_one_gamma, ih, ButcherTableau.explicitRollout_succ]

/-- Unconditional linear-invariant conservation for `rrkRollout` when `∀ u, L (f u) = 0`. -/
theorem linear_rrkRollout_eq (T : ButcherTableau s) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : E → E) (hf : ∀ u : E, L (f u) = 0) (dt γ : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    L (rrkRollout T f dt γ u₀ n) = L u₀ :=
  linear_relaxationRollout_eq L (fun k u ↦ T.explicitStep_preserves_linear L f hf (dt k) u) γ u₀ n

/-- Steady-state preservation for `rrkRollout`: `f u₀ = 0 → rrkRollout T f dt γ u₀ n = u₀`. -/
theorem rrkRollout_eq_self_of_eq_zero (T : ButcherTableau s) {f : E → E} (dt γ : ℕ → ℝ) {u₀ : E}
    (hf : f u₀ = 0) (n : ℕ) : rrkRollout T f dt γ u₀ n = u₀ :=
  relaxationRollout_eq_self_of_fixedPoint
    (fun k ↦ T.explicitStep_eq_self_of_eq_zero (dt k) hf) γ n

/-- Exact conservation `J (rrkRollout T f dt γ u₀ n) = J u₀` under `IsConservativeRelaxation`. -/
theorem invariant_rrkRollout_eq (T : ButcherTableau s) (J : E → ℝ) {f : E → E} {dt γ : ℕ → ℝ}
    {u₀ : E}
    (hcons : ∀ k, IsConservativeRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k)) (γ k)) (n : ℕ) :
    J (rrkRollout T f dt γ u₀ n) = J u₀ :=
  invariant_relaxationRollout_eq J hcons n

/-- Monotone dissipation (`Antitone`) of `J` along `rrkRollout` when `0 ≤ γ k` and `δJ k ≤ 0`. -/
theorem antitone_invariant_rrkRollout (T : ButcherTableau s) (J : E → ℝ) {f : E → E}
    {dt δJ γ : ℕ → ℝ} {u₀ : E}
    (hsec : ∀ k, IsSecularRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k)) (δJ k) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) (hδ : ∀ k, δJ k ≤ 0) :
    Antitone (fun n ↦ J (rrkRollout T f dt γ u₀ n)) :=
  antitone_invariant_relaxationRollout J hsec hγ hδ

/-- Global dissipation bound `J (rrkRollout T f dt γ u₀ n) ≤ J u₀` when `0 ≤ γ k` and `δJ k ≤ 0`. -/
theorem invariant_rrkRollout_le_init (T : ButcherTableau s) (J : E → ℝ) {f : E → E}
    {dt δJ γ : ℕ → ℝ} {u₀ : E}
    (hsec : ∀ k, IsSecularRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k)) (δJ k) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) (hδ : ∀ k, δJ k ≤ 0) (n : ℕ) :
    J (rrkRollout T f dt γ u₀ n) ≤ J u₀ :=
  invariant_relaxationRollout_le_init J hsec hγ hδ n

/-- Monotone entropy dissipation (`Antitone`) of `rrkRollout` driven by `T.rkEntropyChange`. -/
theorem antitone_invariant_rrkRollout_of_rkEntropyChange (T : ButcherTableau s) (J : E → ℝ)
    {dJ : E → E → ℝ} {f : E → E} {dt γ : ℕ → ℝ} {u₀ : E}
    (hdt : ∀ k, 0 ≤ dt k) (hb : ∀ i : Fin s, 0 ≤ T.weights i) (hdJ : ∀ y : E, dJ y (f y) ≤ 0)
    (hsec : ∀ k, IsSecularRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k))
      (T.rkEntropyChange dJ f (dt k) (rrkRollout T f dt γ u₀ k)) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) :
    Antitone (fun n ↦ J (rrkRollout T f dt γ u₀ n)) :=
  antitone_invariant_rrkRollout T J hsec hγ
    (fun k ↦ T.rkEntropyChange_nonpos (hdt k) hb hdJ _)

/-- Global entropy bound `J (rrkRollout T f dt γ u₀ n) ≤ J u₀` driven by `T.rkEntropyChange`. -/
theorem invariant_rrkRollout_le_init_of_rkEntropyChange (T : ButcherTableau s) (J : E → ℝ)
    {dJ : E → E → ℝ} {f : E → E} {dt γ : ℕ → ℝ} {u₀ : E}
    (hdt : ∀ k, 0 ≤ dt k) (hb : ∀ i : Fin s, 0 ≤ T.weights i) (hdJ : ∀ y : E, dJ y (f y) ≤ 0)
    (hsec : ∀ k, IsSecularRelaxation J (rrkRollout T f dt γ u₀ k)
      (T.explicitStep f (dt k) (rrkRollout T f dt γ u₀ k))
      (T.rkEntropyChange dJ f (dt k) (rrkRollout T f dt γ u₀ k)) (γ k))
    (hγ : ∀ k, 0 ≤ γ k) (n : ℕ) :
    J (rrkRollout T f dt γ u₀ n) ≤ J u₀ :=
  antitone_invariant_rrkRollout_of_rkEntropyChange T J hdt hb hdJ hsec hγ (Nat.zero_le n)

end ExplicitRRK

/-! ### Strict Convexity, Uniqueness, and Existence of Positive Relaxation Parameters -/

section RelaxationNormedSlope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar derivative `uNew - uOld` of `τ ↦ relaxationStep uOld uNew τ` at `γ : ℝ`. -/
theorem hasDerivAt_relaxationStep (uOld uNew : E) (γ : ℝ) :
    HasDerivAt (relaxationStep uOld uNew) (uNew - uOld) γ := by
  have hsmul : HasDerivAt (fun τ : ℝ ↦ τ • (uNew - uOld)) (uNew - uOld) γ := by
    simpa [one_smul] using (hasDerivAt_id γ).smul_const (uNew - uOld)
  exact ((hasDerivAt_const γ uOld).fun_add hsmul).congr_deriv (zero_add _)

/-- Chain-rule derivative of `τ ↦ J (relaxationStep uOld uNew τ)` at `γ : ℝ`. -/
theorem hasDerivAt_comp_relaxationStep {J : E → ℝ} {dJγ : E →L[ℝ] ℝ} {uOld uNew : E} {γ : ℝ}
    (hJ : HasFDerivAt J dJγ (relaxationStep uOld uNew γ)) :
    HasDerivAt (fun τ ↦ J (relaxationStep uOld uNew τ)) (dJγ (uNew - uOld)) γ :=
  hJ.comp_hasDerivAt γ (hasDerivAt_relaxationStep uOld uNew γ)

/-- Right-hand derivative `dJ₀ (uNew - uOld)` of `τ ↦ J (relaxationStep uOld uNew τ)` at `τ = 0`. -/
theorem hasDerivWithinAt_Ici_comp_relaxationStep_zero {J : E → ℝ} {dJ₀ : E →L[ℝ] ℝ}
    {uOld uNew : E} (hJ : HasFDerivAt J dJ₀ uOld) :
    HasDerivWithinAt (fun τ ↦ J (relaxationStep uOld uNew τ)) (dJ₀ (uNew - uOld)) (Set.Ici 0) 0 :=
  have hJ0 : HasFDerivAt J dJ₀ (relaxationStep uOld uNew 0) := by rwa [relaxationStep_zero]
  (hasDerivAt_comp_relaxationStep hJ0).hasDerivWithinAt

end RelaxationNormedSlope

section StrictConvexExistenceUniqueness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Convexity of `S` implies convexity of `{γ : ℝ | relaxationStep uOld uNew γ ∈ S}`. -/
theorem convex_relaxationStep_preimage {S : Set E} (hS : Convex ℝ S) (uOld uNew : E) :
    Convex ℝ {γ : ℝ | relaxationStep uOld uNew γ ∈ S} := fun γ₁ h₁ γ₂ h₂ a b ha hb hab ↦ by
  change relaxationStep uOld uNew (a * γ₁ + b * γ₂) ∈ S
  rw [relaxationStep_combo uOld uNew hab]; exact hS h₁ h₂ ha hb hab

/-- Convexity of `J` on `S` implies convexity of `secularRelaxationGap J uOld uNew δJ` on
`{γ : ℝ | relaxationStep uOld uNew γ ∈ S}`. -/
theorem convexOn_secularRelaxationGap {S : Set E} {J : E → ℝ} (hJ : ConvexOn ℝ S J)
    (uOld uNew : E) (δJ : ℝ) :
    ConvexOn ℝ {γ : ℝ | relaxationStep uOld uNew γ ∈ S}
      (secularRelaxationGap J uOld uNew δJ) := by
  refine ⟨convex_relaxationStep_preimage hJ.1 uOld uNew, fun γ₁ h₁ γ₂ h₂ a b ha hb hab ↦ ?_⟩
  simp only [secularRelaxationGap_apply, smul_eq_mul]; rw [relaxationStep_combo uOld uNew hab]
  have hconv := hJ.2 h₁ h₂ ha hb hab; simp only [smul_eq_mul] at hconv
  have hlin : (a + b) * J uOld = J uOld := by rw [hab, one_mul]
  linarith

/-- Strict convexity of `J` on `S` and `uNew ≠ uOld` imply strict convexity of
`γ ↦ J (relaxationStep uOld uNew γ)` on `{γ : ℝ | relaxationStep uOld uNew γ ∈ S}`. -/
theorem strictConvexOn_comp_relaxationStep {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld) :
    StrictConvexOn ℝ {γ : ℝ | relaxationStep uOld uNew γ ∈ S}
      (fun γ ↦ J (relaxationStep uOld uNew γ)) := by
  refine ⟨convex_relaxationStep_preimage hJ.1 uOld uNew, fun γ₁ h₁ γ₂ h₂ hγ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [relaxationStep_combo uOld uNew hab]
  simpa only [smul_eq_mul] using hJ.2 h₁ h₂ ((relaxationStep_injective_of_ne hne).ne hγ) ha hb hab

/-- Strict convexity of `J` on `S` and `uNew ≠ uOld` imply strict convexity of
`secularRelaxationGap J uOld uNew δJ` on `{γ : ℝ | relaxationStep uOld uNew γ ∈ S}`. -/
theorem strictConvexOn_secularRelaxationGap {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld) (δJ : ℝ) :
    StrictConvexOn ℝ {γ : ℝ | relaxationStep uOld uNew γ ∈ S}
      (secularRelaxationGap J uOld uNew δJ) := by
  have hcomp := strictConvexOn_comp_relaxationStep hJ hne
  refine ⟨hcomp.1, fun γ₁ h₁ γ₂ h₂ hγ a b ha hb hab ↦ ?_⟩
  have hlt := hcomp.2 h₁ h₂ hγ ha hb hab
  simp only [secularRelaxationGap_apply, smul_eq_mul] at hlt ⊢
  have hlin : (a + b) * J uOld = J uOld := by rw [hab, one_mul]
  linarith

private lemma lt_of_strictConvexOn_secularRelaxationGap_pos {S : Set E} {J : E → ℝ}
    (hJ : StrictConvexOn ℝ S J) {uOld uNew : E} (hne : uNew ≠ uOld) {δJ γ₁ γ₂ : ℝ}
    (hdom : ∀ γ ∈ Set.Icc 0 γ₂, relaxationStep uOld uNew γ ∈ S)
    (hγ₁ : 0 < γ₁) (h₁₂ : γ₁ < γ₂) (hsec₁ : IsSecularRelaxation J uOld uNew δJ γ₁)
    (hsec₂ : IsSecularRelaxation J uOld uNew δJ γ₂) : False := by
  have hγ₂_pos : 0 < γ₂ := hγ₁.trans h₁₂
  have hsc := strictConvexOn_secularRelaxationGap hJ hne δJ
  have h0D : (0 : ℝ) ∈ {γ : ℝ | relaxationStep uOld uNew γ ∈ S} := hdom 0 ⟨le_rfl, hγ₂_pos.le⟩
  have h2D : γ₂ ∈ {γ : ℝ | relaxationStep uOld uNew γ ∈ S} := hdom γ₂ ⟨hγ₂_pos.le, le_rfl⟩
  let θ : ℝ := γ₁ / γ₂
  have hcombo : (1 - θ) • (0 : ℝ) + θ • γ₂ = γ₁ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ γ₁ hγ₂_pos.ne'
  have hstrict := hsc.2 h0D h2D hγ₂_pos.ne (sub_pos.mpr ((div_lt_one hγ₂_pos).mpr h₁₂))
    (div_pos hγ₁ hγ₂_pos) (sub_add_cancel 1 θ)
  rw [hcombo, secularRelaxationGap_eq_zero_iff.mpr hsec₁, secularRelaxationGap_zero,
    secularRelaxationGap_eq_zero_iff.mpr hsec₂, smul_zero, smul_zero, add_zero] at hstrict
  exact lt_irrefl 0 hstrict

/-- Global uniqueness on `(0, ∞)` of the positive secular relaxation parameter when `J` is strictly
convex on `S`, `uNew ≠ uOld`, and `[0, max γ₁ γ₂]` maps into `S`. -/
theorem isSecularRelaxation_unique_pos {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld) {δJ γ₁ γ₂ : ℝ}
    (hdom : ∀ γ ∈ Set.Icc 0 (max γ₁ γ₂), relaxationStep uOld uNew γ ∈ S)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hsec₁ : IsSecularRelaxation J uOld uNew δJ γ₁)
    (hsec₂ : IsSecularRelaxation J uOld uNew δJ γ₂) : γ₁ = γ₂ := by
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · exact (lt_of_strictConvexOn_secularRelaxationGap_pos hJ hne
      (fun γ hγ ↦ hdom γ ⟨hγ.1, hγ.2.trans (le_max_right γ₁ γ₂)⟩) hγ₁ hlt hsec₁ hsec₂).elim
  · rfl
  · exact (lt_of_strictConvexOn_secularRelaxationGap_pos hJ hne
      (fun γ hγ ↦ hdom γ ⟨hγ.1, hγ.2.trans (le_max_left γ₁ γ₂)⟩) hγ₂ hgt hsec₂ hsec₁).elim

/-- Global uniqueness on `(0, ∞)` of the positive conservative relaxation parameter under strict
convexity of `J` on `S` and `uNew ≠ uOld`. -/
theorem isConservativeRelaxation_unique_pos {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld) {γ₁ γ₂ : ℝ}
    (hdom : ∀ γ ∈ Set.Icc 0 (max γ₁ γ₂), relaxationStep uOld uNew γ ∈ S)
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hcons₁ : IsConservativeRelaxation J uOld uNew γ₁)
    (hcons₂ : IsConservativeRelaxation J uOld uNew γ₂) : γ₁ = γ₂ :=
  isSecularRelaxation_unique_pos hJ hne hdom hγ₁ hγ₂
    (isSecularRelaxation_zero_iff.mpr hcons₁) (isSecularRelaxation_zero_iff.mpr hcons₂)

/-- Bounded-interval existence and uniqueness (`∃!`) on `(0, Γ]` of the secular relaxation
parameter under strict convexity of `J` on `S`, `uNew ≠ uOld`, `slope < δJ`, and endpoint bound. -/
theorem existsUnique_Ioc_isSecularRelaxation {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld) {δJ slope Γ : ℝ} (hΓ : 0 < Γ)
    (hdom : ∀ γ ∈ Set.Icc 0 Γ, relaxationStep uOld uNew γ ∈ S)
    (hcont : ContinuousOn (fun γ ↦ J (relaxationStep uOld uNew γ)) (Set.Icc 0 Γ))
    (hderiv : HasDerivWithinAt (fun γ ↦ J (relaxationStep uOld uNew γ)) slope (Set.Ici 0) 0)
    (hslope : slope < δJ) (hupper : J uOld + Γ * δJ ≤ J (relaxationStep uOld uNew Γ)) :
    ∃! γ : ℝ, γ ∈ Set.Ioc 0 Γ ∧ IsSecularRelaxation J uOld uNew δJ γ := by
  -- Step 1: Continuity on `[0, Γ]` and negative right-hand slope at `γ = 0`.
  let g : ℝ → ℝ := secularRelaxationGap J uOld uNew δJ
  have hg_cont : ContinuousOn g (Set.Icc 0 Γ) :=
    (hcont.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  have hlin_deriv : HasDerivWithinAt (fun γ : ℝ ↦ γ * δJ) δJ (Set.Ici 0) 0 := by
    simpa [one_mul] using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).mul_const δJ
  have hg_deriv_Ioi : HasDerivWithinAt g (slope - δJ) (Set.Ioi 0) 0 :=
    ((hderiv.sub_const (J uOld)).sub hlin_deriv).mono Set.Ioi_subset_Ici_self
  -- Step 2: Locate an interior point `γ₀ ∈ (0, Γ)` where `g γ₀ < 0`.
  have hev_lt : ∀ᶠ γ in nhdsWithin (0 : ℝ) (Set.Ioi 0), _root_.slope g 0 γ < 0 :=
    ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hg_deriv_Ioi).eventually
      (gt_mem_nhds (sub_neg.mpr hslope))
  obtain ⟨U, hU_mem, hU_neg⟩ := Filter.eventually_iff_exists_mem.mp hev_lt
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU_mem
  let γ₀ : ℝ := min (ε / 2) (Γ / 2)
  have hγ₀_pos : 0 < γ₀ := lt_min (half_pos hε_pos) (half_pos hΓ)
  have hγ₀_lt_ε : γ₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  have hγ₀_lt_Γ : γ₀ < Γ := (min_le_right _ _).trans_lt (half_lt_self hΓ)
  have hγ₀_in_U : γ₀ ∈ U := hε_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hγ₀_pos]; exact hγ₀_lt_ε, hγ₀_pos⟩
  have hslope_neg : (g γ₀ - g 0) / (γ₀ - 0) < 0 := by
    simpa [slope_def_field] using hU_neg γ₀ hγ₀_in_U
  dsimp only [g] at hslope_neg
  rw [secularRelaxationGap_zero, sub_zero, sub_zero, div_neg_iff] at hslope_neg
  have hg_γ₀_neg : g γ₀ < 0 :=
    (hslope_neg.resolve_left (not_and_of_not_right _ (not_lt.mpr hγ₀_pos.le))).1
  -- Step 3: Apply IVT on `[γ₀, Γ]` and deduce uniqueness from strict convexity.
  have hg_Γ_nonneg : 0 ≤ g Γ := by dsimp only [g]; rw [secularRelaxationGap_apply]; linarith
  obtain ⟨γ, hγ_mem, hg_eq⟩ := intermediate_value_Icc hγ₀_lt_Γ.le
    (hg_cont.mono (Set.Icc_subset_Icc hγ₀_pos.le le_rfl)) ⟨hg_γ₀_neg.le, hg_Γ_nonneg⟩
  have hγ_Ioc : γ ∈ Set.Ioc 0 Γ := ⟨hγ₀_pos.trans_le hγ_mem.1, hγ_mem.2⟩
  have hγ_sec : IsSecularRelaxation J uOld uNew δJ γ := secularRelaxationGap_eq_zero_iff.mp hg_eq
  refine ⟨γ, ⟨hγ_Ioc, hγ_sec⟩, fun γ' ⟨hγ'_Ioc, hγ'_sec⟩ ↦ ?_⟩
  exact isSecularRelaxation_unique_pos hJ hne
    (fun τ hτ ↦ hdom τ ⟨hτ.1, hτ.2.trans (max_le hγ'_Ioc.2 hγ_Ioc.2)⟩)
    hγ'_Ioc.1 hγ_Ioc.1 hγ'_sec hγ_sec

/-- Bounded-interval existence and uniqueness (`∃!`) on `(0, Γ]` of the conservative relaxation
parameter under `slope < 0` and `J uOld ≤ J (relaxationStep uOld uNew Γ)`. -/
theorem existsUnique_Ioc_isConservativeRelaxation {S : Set E} {J : E → ℝ}
    (hJ : StrictConvexOn ℝ S J) {uOld uNew : E} (hne : uNew ≠ uOld) {slope Γ : ℝ} (hΓ : 0 < Γ)
    (hdom : ∀ γ ∈ Set.Icc 0 Γ, relaxationStep uOld uNew γ ∈ S)
    (hcont : ContinuousOn (fun γ ↦ J (relaxationStep uOld uNew γ)) (Set.Icc 0 Γ))
    (hderiv : HasDerivWithinAt (fun γ ↦ J (relaxationStep uOld uNew γ)) slope (Set.Ici 0) 0)
    (hslope : slope < 0) (hupper : J uOld ≤ J (relaxationStep uOld uNew Γ)) :
    ∃! γ : ℝ, γ ∈ Set.Ioc 0 Γ ∧ IsConservativeRelaxation J uOld uNew γ := by
  have hex := existsUnique_Ioc_isSecularRelaxation hJ hne hΓ hdom hcont hderiv hslope (by linarith)
  simpa only [isSecularRelaxation_zero_iff] using hex

/-- Global-ray existence and uniqueness (`∃!`) on `(0, ∞)` of the positive secular relaxation
parameter when `relaxationStep uOld uNew γ ∈ S` for every `γ ≥ 0`. -/
theorem existsUnique_pos_isSecularRelaxation {S : Set E} {J : E → ℝ} (hJ : StrictConvexOn ℝ S J)
    {uOld uNew : E} (hne : uNew ≠ uOld)
    (hdom : ∀ γ : ℝ, 0 ≤ γ → relaxationStep uOld uNew γ ∈ S) {δJ slope Γ : ℝ} (hΓ : 0 < Γ)
    (hcont : ContinuousOn (fun γ ↦ J (relaxationStep uOld uNew γ)) (Set.Icc 0 Γ))
    (hderiv : HasDerivWithinAt (fun γ ↦ J (relaxationStep uOld uNew γ)) slope (Set.Ici 0) 0)
    (hslope : slope < δJ) (hupper : J uOld + Γ * δJ ≤ J (relaxationStep uOld uNew Γ)) :
    ∃! γ : ℝ, 0 < γ ∧ IsSecularRelaxation J uOld uNew δJ γ := by
  obtain ⟨γ, ⟨hγ_Ioc, hγ_sec⟩, _⟩ := existsUnique_Ioc_isSecularRelaxation hJ hne hΓ
    (fun τ hτ ↦ hdom τ hτ.1) hcont hderiv hslope hupper
  refine ⟨γ, ⟨hγ_Ioc.1, hγ_sec⟩, fun γ' ⟨hγ'_pos, hγ'_sec⟩ ↦ ?_⟩
  exact isSecularRelaxation_unique_pos hJ hne (fun τ hτ ↦ hdom τ hτ.1)
    hγ'_pos hγ_Ioc.1 hγ'_sec hγ_sec

/-- Global-ray existence and uniqueness (`∃!`) on `(0, ∞)` of the positive conservative relaxation
parameter when `relaxationStep uOld uNew γ ∈ S` for every `γ ≥ 0`. -/
theorem existsUnique_pos_isConservativeRelaxation {S : Set E} {J : E → ℝ}
    (hJ : StrictConvexOn ℝ S J) {uOld uNew : E} (hne : uNew ≠ uOld)
    (hdom : ∀ γ : ℝ, 0 ≤ γ → relaxationStep uOld uNew γ ∈ S) {slope Γ : ℝ} (hΓ : 0 < Γ)
    (hcont : ContinuousOn (fun γ ↦ J (relaxationStep uOld uNew γ)) (Set.Icc 0 Γ))
    (hderiv : HasDerivWithinAt (fun γ ↦ J (relaxationStep uOld uNew γ)) slope (Set.Ici 0) 0)
    (hslope : slope < 0) (hupper : J uOld ≤ J (relaxationStep uOld uNew Γ)) :
    ∃! γ : ℝ, 0 < γ ∧ IsConservativeRelaxation J uOld uNew γ := by
  have hex := existsUnique_pos_isSecularRelaxation hJ hne hdom hΓ hcont hderiv hslope (by linarith)
  simpa only [isSecularRelaxation_zero_iff] using hex

end StrictConvexExistenceUniqueness

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section HarmonicOscillatorAndSharpness

/-- Skew-symmetric planar harmonic-oscillator vector field `f(u₁, u₂) = (-u₂, u₁)`. -/
@[expose] def harmonicField (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

/-- Definitional unfolding of `harmonicField`. -/
lemma harmonicField_def : harmonicField = fun u : ℝ × ℝ ↦ (-u.2, u.1) := rfl

/-- Evaluation formula for `harmonicField`. -/
@[simp, grind =] lemma harmonicField_apply (u : ℝ × ℝ) : harmonicField u = (-u.2, u.1) := rfl

/-- Squared Euclidean norm `u₁^2 + u₂^2` invariant of `harmonicField`. -/
@[expose] def harmonicNormSq (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- Definitional unfolding of `harmonicNormSq`. -/
lemma harmonicNormSq_def : harmonicNormSq = fun u : ℝ × ℝ ↦ u.1 ^ 2 + u.2 ^ 2 := rfl

/-- Evaluation formula for `harmonicNormSq`. -/
@[simp, grind =] lemma harmonicNormSq_apply (u : ℝ × ℝ) :
    harmonicNormSq u = u.1 ^ 2 + u.2 ^ 2 := rfl

/-- Non-negativity of `harmonicNormSq`. -/
theorem harmonicNormSq_nonneg (u : ℝ × ℝ) : 0 ≤ harmonicNormSq u := by
  rw [harmonicNormSq_apply]; positivity

/-- `harmonicNormSq u = 0` if and only if `u = 0`. -/
theorem harmonicNormSq_eq_zero_iff {u : ℝ × ℝ} : harmonicNormSq u = 0 ↔ u = 0 := by
  rw [harmonicNormSq_apply]
  refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ by simp [h]⟩
  · simp only [Prod.fst_zero]; nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  · simp only [Prod.snd_zero]; nlinarith [sq_nonneg u.1, sq_nonneg u.2]

/-- Strict positivity of `harmonicNormSq u` for `u ≠ 0`. -/
theorem harmonicNormSq_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < harmonicNormSq u :=
  lt_of_le_of_ne (harmonicNormSq_nonneg u) (fun h ↦ hu (harmonicNormSq_eq_zero_iff.mp h.symm))

/-- Strict convexity of `harmonicNormSq` on `ℝ × ℝ`. -/
theorem strictConvexOn_univ_harmonicNormSq : StrictConvexOn ℝ Set.univ harmonicNormSq := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [harmonicNormSq_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have hdiff_pos : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
    harmonicNormSq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
  have hab_pos : 0 < a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) :=
    mul_pos (mul_pos ha hb) hdiff_pos
  have hb_eq : b = 1 - a := by linarith
  have hid : a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2) -
      ((a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2) =
      a * b * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by rw [hb_eq]; ring
  linarith

/-- Exact energy amplification `(1 + dt ^ 4 / 4) * harmonicNormSq u₀` of one explicit Heun step. -/
theorem harmonicNormSq_heunStep (dt : ℝ) (u₀ : ℝ × ℝ) :
    harmonicNormSq (heunStep harmonicField dt u₀) = (1 + dt ^ 4 / 4) * harmonicNormSq u₀ := by
  simp only [heunStep_apply, harmonicField_apply, harmonicNormSq_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Strict single-step energy growth under unrelaxed explicit Heun for `dt ≠ 0` and `u₀ ≠ 0`. -/
theorem harmonicNormSq_lt_heunStep {dt : ℝ} (hdt : dt ≠ 0) {u₀ : ℝ × ℝ} (hu₀ : u₀ ≠ 0) :
    harmonicNormSq u₀ < harmonicNormSq (heunStep harmonicField dt u₀) := by
  rw [harmonicNormSq_heunStep]
  have hdt4 : 0 < dt ^ 4 / 4 := by positivity
  nlinarith [harmonicNormSq_pos_of_ne_zero hu₀]

/-- Closed-form conservative relaxation parameter `4 / (4 + dt ^ 2)` for Heun on `harmonicField`. -/
@[expose] noncomputable def heunHarmonicRelaxParam (dt : ℝ) : ℝ := 4 / (4 + dt ^ 2)

/-- Definitional unfolding of `heunHarmonicRelaxParam`. -/
lemma heunHarmonicRelaxParam_def : heunHarmonicRelaxParam = fun dt : ℝ ↦ 4 / (4 + dt ^ 2) := rfl

/-- Evaluation formula for `heunHarmonicRelaxParam`. -/
@[simp, grind =] lemma heunHarmonicRelaxParam_apply (dt : ℝ) :
    heunHarmonicRelaxParam dt = 4 / (4 + dt ^ 2) := rfl

/-- Strict positivity `0 < heunHarmonicRelaxParam dt` for every step size `dt : ℝ`. -/
theorem heunHarmonicRelaxParam_pos (dt : ℝ) : 0 < heunHarmonicRelaxParam dt := by
  rw [heunHarmonicRelaxParam_apply]; positivity

/-- Second-order consistency deviation `heunHarmonicRelaxParam dt - 1 = -dt ^ 2 / (4 + dt ^ 2)`. -/
theorem heunHarmonicRelaxParam_sub_one (dt : ℝ) :
    heunHarmonicRelaxParam dt - 1 = -dt ^ 2 / (4 + dt ^ 2) := by
  rw [heunHarmonicRelaxParam_apply]
  have hden : (4 : ℝ) + dt ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Exact conservative relaxation of explicit Heun on `harmonicField` for all `dt` and `u₀`. -/
theorem isConservativeRelaxation_heunHarmonicRelaxParam (dt : ℝ) (u₀ : ℝ × ℝ) :
    IsConservativeRelaxation harmonicNormSq u₀ (heunStep harmonicField dt u₀)
      (heunHarmonicRelaxParam dt) := by
  rw [isConservativeRelaxation_iff, relaxationStep_apply, heunStep_apply,
    heunHarmonicRelaxParam_apply, harmonicNormSq_apply, harmonicNormSq_apply]
  simp only [harmonicField_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hden : (4 : ℝ) + dt ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Uniqueness on `(0, ∞)` of `heunHarmonicRelaxParam dt` when `dt ≠ 0` and `u₀ ≠ 0`. -/
theorem eq_heunHarmonicRelaxParam_of_isConservativeRelaxation {dt : ℝ} (hdt : dt ≠ 0)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    (hcons : IsConservativeRelaxation harmonicNormSq u₀ (heunStep harmonicField dt u₀) γ) :
    γ = heunHarmonicRelaxParam dt := by
  have hne : heunStep harmonicField dt u₀ ≠ u₀ := fun hEq ↦
    (harmonicNormSq_lt_heunStep hdt hu₀).ne (congrArg harmonicNormSq hEq).symm
  exact isConservativeRelaxation_unique_pos strictConvexOn_univ_harmonicNormSq hne
    (fun _ _ ↦ Set.mem_univ _) hγ (heunHarmonicRelaxParam_pos dt)
    hcons (isConservativeRelaxation_heunHarmonicRelaxParam dt u₀)

/-- Multi-step exact energy conservation along the explicit Heun RRK rollout of `harmonicField`. -/
theorem harmonicNormSq_rrkRollout_heun (dt : ℕ → ℝ) (u₀ : ℝ × ℝ) (n : ℕ) :
    harmonicNormSq
      (rrkRollout heunTableau harmonicField dt (fun k ↦ heunHarmonicRelaxParam (dt k)) u₀ n) =
      harmonicNormSq u₀ := by
  refine invariant_rrkRollout_eq heunTableau harmonicNormSq (fun k ↦ ?_) n
  rw [heunTableau_explicitStep_eq_heunStep]
  exact isConservativeRelaxation_heunHarmonicRelaxParam (dt k) _

/-- Closed-form secular relaxation parameter `4 * (1 - z) / (2 - z) ^ 2` for Heun on `u' = -λ u`. -/
@[expose] noncomputable def heunDecayRelaxParam (z : ℝ) : ℝ := 4 * (1 - z) / (2 - z) ^ 2

/-- Definitional unfolding of `heunDecayRelaxParam`. -/
lemma heunDecayRelaxParam_def : heunDecayRelaxParam = fun z : ℝ ↦ 4 * (1 - z) / (2 - z) ^ 2 := rfl

/-- Evaluation formula for `heunDecayRelaxParam`. -/
@[simp, grind =] lemma heunDecayRelaxParam_apply (z : ℝ) :
    heunDecayRelaxParam z = 4 * (1 - z) / (2 - z) ^ 2 := rfl

/-- Dissipative secular-relaxation witness for explicit Heun on `u' = -λ u` when `λ * dt < 1`. -/
theorem isSecularRelaxation_heunDecayRelaxParam {lam dt : ℝ} (hz : lam * dt < 1) (u₀ : ℝ) :
    0 < heunDecayRelaxParam (lam * dt) ∧
      IsSecularRelaxation (fun u : ℝ ↦ u ^ 2 / 2) u₀
        (heunStep (fun u : ℝ ↦ -lam * u) dt u₀)
        (heunTableau.rkEntropyChange (fun y w : ℝ ↦ y * w) (fun u : ℝ ↦ -lam * u) dt u₀)
        (heunDecayRelaxParam (lam * dt)) := by
  have h1z : 0 < 1 - lam * dt := sub_pos.mpr hz
  have h2z : 0 < 2 - lam * dt := by linarith
  refine ⟨by
    rw [heunDecayRelaxParam_apply]
    exact div_pos (mul_pos (by norm_num) h1z) (sq_pos_of_pos h2z), ?_⟩
  rw [isSecularRelaxation_iff, relaxationStep_apply, heunStep_apply,
    ButcherTableau.rkEntropyChange_apply, Fin.sum_univ_two, heunDecayRelaxParam_apply]
  simp only [Fin.isValue, heunTableau_weights_apply, heunTableau.explicitStages_zero,
    heunTableau_explicitStages_one, smul_eq_mul]
  field_simp [h2z.ne']; ring

/-- Strict single-step energy dissipation for Heun secular relaxation on `u' = -λ u` when `0 < λ`,
`0 < dt`, `λ * dt < 1`, and `u₀ ≠ 0`. -/
theorem heunDecayRelaxParam_dissipative {lam dt u₀ : ℝ} (hlam : 0 < lam) (hdt : 0 < dt)
    (hz : lam * dt < 1) (hu₀ : u₀ ≠ 0) :
    (relaxationStep u₀ (heunStep (fun u : ℝ ↦ -lam * u) dt u₀)
      (heunDecayRelaxParam (lam * dt))) ^ 2 / 2 < u₀ ^ 2 / 2 := by
  obtain ⟨hγ_pos, hsec⟩ := isSecularRelaxation_heunDecayRelaxParam hz u₀
  rw [isSecularRelaxation_iff] at hsec
  have hdJ_neg : heunTableau.rkEntropyChange (fun y w : ℝ ↦ y * w)
      (fun u : ℝ ↦ -lam * u) dt u₀ < 0 := by
    rw [ButcherTableau.rkEntropyChange_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, heunTableau_weights_apply, heunTableau.explicitStages_zero,
      heunTableau_explicitStages_one, smul_eq_mul]
    have hprod_pos : 0 < (dt * lam / 2) * (1 + (1 - lam * dt) ^ 2) * u₀ ^ 2 :=
      mul_pos (mul_pos (div_pos (mul_pos hdt hlam) zero_lt_two) (by positivity))
        (sq_pos_of_ne_zero hu₀)
    linarith
  linarith [mul_neg_of_pos_of_neg hγ_pos hdJ_neg]

/-- Sharpness of `slope < δJ`: for Forward Euler on `u' = -λ u` (`λ, dt, u₀ ≠ 0`), `slope = δJ`
holds with equality, yet no `γ > 0` satisfies `IsSecularRelaxation`. -/
theorem not_isSecularRelaxation_forwardEuler_linearDecay_pos {lam dt u₀ γ : ℝ} (hlam : lam ≠ 0)
    (hdt : dt ≠ 0) (hu₀ : u₀ ≠ 0) (hγ : 0 < γ) :
    ¬ IsSecularRelaxation (fun u : ℝ ↦ u ^ 2 / 2) u₀
        (forwardEulerTableau.explicitStep (fun u : ℝ ↦ -lam * u) dt u₀)
        (forwardEulerTableau.rkEntropyChange (fun y w : ℝ ↦ y * w)
          (fun u : ℝ ↦ -lam * u) dt u₀) γ := by
  rw [isSecularRelaxation_iff, relaxationStep_apply, ButcherTableau.explicitStep_eq_add_smul,
    ButcherTableau.rkEntropyChange_apply, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [Fin.isValue, forwardEulerTableau_weights_apply,
    forwardEulerTableau.explicitStages_zero, one_mul, smul_eq_mul]
  intro hEq
  have hsq : γ ^ 2 * lam ^ 2 * dt ^ 2 * u₀ ^ 2 = 0 := by linarith
  exact (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hγ) (sq_pos_of_ne_zero hlam))
    (sq_pos_of_ne_zero hdt)) (sq_pos_of_ne_zero hu₀)).ne' hsq

/-- Sharpness of strict convexity (general module form): any `L : E →ₗ[ℝ] ℝ` is convex on
`Set.univ`, yet when `L uNew = L uOld`, EVERY `γ : ℝ` satisfies `IsConservativeRelaxation`. -/
theorem isConservativeRelaxation_linear_of_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {uOld uNew : E} (hL : L uNew = L uOld) :
    ConvexOn ℝ Set.univ L ∧ ∀ γ : ℝ, IsConservativeRelaxation L uOld uNew γ :=
  ⟨L.convexOn convex_univ, fun γ ↦ isConservativeRelaxation_iff.mpr (linear_relaxationStep L hL γ)⟩

/-- Explicit sharpness witness on `ℝ × ℝ` proving that `StrictConvexOn` cannot be weakened to
`ConvexOn` in `isConservativeRelaxation_unique_pos`. -/
theorem exists_convexOn_nonunique_pos_isConservativeRelaxation :
    ∃ (J : ℝ × ℝ → ℝ) (uOld uNew : ℝ × ℝ),
      ConvexOn ℝ Set.univ J ∧ uNew ≠ uOld ∧
      (∀ γ : ℝ, 0 < γ → IsConservativeRelaxation J uOld uNew γ) ∧
      IsConservativeRelaxation J uOld uNew 1 ∧
      IsConservativeRelaxation J uOld uNew 2 := by
  refine ⟨LinearMap.fst ℝ ℝ ℝ, (0, 0), (0, 1), (LinearMap.fst ℝ ℝ ℝ).convexOn convex_univ,
    by simp, fun γ _ ↦ ?_, ?_, ?_⟩
  · exact (isConservativeRelaxation_linear_of_eq (LinearMap.fst ℝ ℝ ℝ) rfl).2 γ
  · exact (isConservativeRelaxation_linear_of_eq (LinearMap.fst ℝ ℝ ℝ) rfl).2 1
  · exact (isConservativeRelaxation_linear_of_eq (LinearMap.fst ℝ ℝ ℝ) rfl).2 2

end HarmonicOscillatorAndSharpness
end NumericalAnalysis
