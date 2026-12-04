module

public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovClassical

import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.EulerPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn

/-!
# Canonical Feynman–Kac Expectation, `C^{1,2}` Parabolic Class, and Kolmogorov Viscosity Definitions

This module defines the foundational objects for the unconditional (under standard Lean axioms)
viscosity theory of
linear Kolmogorov backward PDEs
`∂ₜ u(t, x) = ⟪∇_x u(t, x), φ₁(x)⟫ + ∑ i, ∑ j, A i j * (D²_x u(t, x)) i j`, `u(0, x) = φ₀(x)`:

1. The canonical law-independent Feynman–Kac expectation solution
   `ProbabilityTheory.kolmogorovExpectationSolution` and its identification with any standard
   Brownian motion and any exact additive-noise SDE solution.
2. The polynomial growth class `ProbabilityTheory.HasSpaceTimePolynomialGrowth` and the standard
   textbook parabolic regularity space `ProbabilityTheory.IsParabolicC12On`.
3. Kolmogorov viscosity subsolutions, supersolutions, and solutions
   (`IsKolmogorovViscositySubsolution`, `IsKolmogorovViscositySupersolution`,
   `IsKolmogorovViscositySolution`) against `C^{1,2}((0, T) × ℝ^d)` test functions, classical
   consistency (`iff`), compatibility with `TauCeti.PDE.IsParabolicViscositySolutionOn`, non-vacuity
   witnesses, and the 1D sharpness counterexample `v(t, x) = -|x - t|`.
4. Smooth compactly supported polynomial-growth approximation, uniform `L^p` flow moment bounds,
   `IsParabolicC12On` regularity of smooth classical solutions, polynomial growth and joint
   space-time continuity of `kolmogorovExpectationSolution`.

## Main declarations

* `ProbabilityTheory.kolmogorovExpectationSolution`,
  `ProbabilityTheory.kolmogorovExpectationSolution_def`,
  `ProbabilityTheory.kolmogorovExpectationSolution_zero`,
  `ProbabilityTheory.kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec`,
  `ProbabilityTheory.kolmogorovExpectationSolution_eq_integral_of_isAdditiveNoiseProcess`.
* `ProbabilityTheory.HasSpaceTimePolynomialGrowth`,
  `ProbabilityTheory.hasSpaceTimePolynomialGrowth_def`,
  `ProbabilityTheory.hasSpaceTimePolynomialGrowth_iff`,
  `ProbabilityTheory.exists_hasSpaceTimePolynomialGrowth_and_not`.
* `ProbabilityTheory.IsParabolicC12On`,
  `ProbabilityTheory.isParabolicC12On_def`,
  `ProbabilityTheory.isParabolicC12On_iff`,
  `ProbabilityTheory.isParabolicC12On_const`,
  `ProbabilityTheory.isParabolicC12On_mul_sep`,
  `ProbabilityTheory.IsParabolicC12On.add`,
  `ProbabilityTheory.IsParabolicC12On.const_mul`,
  `ProbabilityTheory.IsParabolicC12On.neg`,
  `ProbabilityTheory.exists_isParabolicC12On_and_not`.
* `ProbabilityTheory.IsKolmogorovViscositySubsolution`,
  `ProbabilityTheory.IsKolmogorovViscositySupersolution`,
  `ProbabilityTheory.IsKolmogorovViscositySolution`,
  `ProbabilityTheory.isKolmogorovViscositySolution_iff_classical`,
  `ProbabilityTheory.isKolmogorovViscositySolution_of_classical`,
  `ProbabilityTheory.isKolmogorovViscositySolution_of_isParabolicViscositySolutionOn`,
  `ProbabilityTheory.isKolmogorovViscositySubsolution_neg`,
  `ProbabilityTheory.exists_isKolmogorovViscositySolution_and_not`,
  `ProbabilityTheory.not_isParabolicViscositySubsolutionOn_neg_abs_sub`.
* `ProbabilityTheory.hasSpaceTimePolynomialGrowth_kolmogorovExpectationSolution`,
  `ProbabilityTheory.continuousOn_kolmogorovExpectationSolution`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric Set Topology WithLp
open scoped ContDiff Convolution ENNReal Gradient MatrixOrder NNReal Real

namespace ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Canonical Feynman–Kac expectation solution -/

section ExpectationSolution

variable {d : ℕ}

/-- Canonical probability space supporting a standard `d`-dimensional Brownian motion. -/
@[expose] def canonicalBrownianSpace (d : ℕ) : Type :=
  (exists_isStandardBrownianVec d).choose

instance (d : ℕ) : MeasurableSpace (canonicalBrownianSpace d) :=
  (exists_isStandardBrownianVec d).choose_spec.choose

/-- Canonical probability measure on `canonicalBrownianSpace d`. -/
@[expose] def canonicalBrownianMeasure (d : ℕ) : Measure (canonicalBrownianSpace d) :=
  (exists_isStandardBrownianVec d).choose_spec.choose_spec.choose

/-- Canonical standard `d`-dimensional Brownian motion on `canonicalBrownianSpace d`. -/
@[expose] def canonicalBrownianProcess (d : ℕ) : ℝ → canonicalBrownianSpace d → Euc(d) :=
  (exists_isStandardBrownianVec d).choose_spec.choose_spec.choose_spec.choose

/-- `canonicalBrownianProcess d` is a standard `d`-dimensional Brownian motion under
`canonicalBrownianMeasure d`. -/
theorem isStandardBrownianVec_canonical (d : ℕ) :
    IsStandardBrownianVec (canonicalBrownianProcess d) (canonicalBrownianMeasure d) :=
  (exists_isStandardBrownianVec d).choose_spec.choose_spec.choose_spec.choose_spec

/-- Canonical Feynman–Kac expectation solution
`v(t, x) = E[φ₀ (Φ_t(x))]` associated with diffusion matrix `A`, initial datum `φ₀`, and drift
`φ₁`, evaluated using a canonical standard `d`-dimensional Brownian motion. -/
def kolmogorovExpectationSolution (A : Matrix (Fin d) (Fin d) ℝ) (φ₀ : Euc(d) → ℝ)
    (φ₁ : Euc(d) → Euc(d)) (t : ℝ) (x : Euc(d)) : ℝ :=
  ∫ a, φ₀ (pathwiseFlow φ₁
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t)
    ∂(canonicalBrownianMeasure d)

/-- Definitional unfolding of `ProbabilityTheory.kolmogorovExpectationSolution`. -/
theorem kolmogorovExpectationSolution_def (A : Matrix (Fin d) (Fin d) ℝ) (φ₀ : Euc(d) → ℝ)
    (φ₁ : Euc(d) → Euc(d)) (t : ℝ) (x : Euc(d)) :
    kolmogorovExpectationSolution A φ₀ φ₁ t x =
      ∫ a, φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t)
        ∂(canonicalBrownianMeasure d) := by
  rfl

/-- At `t = 0`, `kolmogorovExpectationSolution A φ₀ φ₁ 0 x = φ₀ x`. -/
@[simp, grind =]
theorem kolmogorovExpectationSolution_zero (A : Matrix (Fin d) (Fin d) ℝ) (φ₀ : Euc(d) → ℝ)
    (φ₁ : Euc(d) → Euc(d)) (x : Euc(d)) :
    kolmogorovExpectationSolution A φ₀ φ₁ 0 x = φ₀ x := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  simp [kolmogorovExpectationSolution_def]

/-- Law invariance: for ANY standard `d`-dimensional Brownian motion `W` on any probability space
`(Ω, P)`, measurable `φ₀`, Lipschitz `φ₁`, and `0 ≤ t`, `kolmogorovExpectationSolution A φ₀ φ₁ t x`
equals `∫ a, φ₀ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t) ∂P`. -/
theorem kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Measurable φ₀)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    kolmogorovExpectationSolution A φ₀ φ₁ t x =
      ∫ a, φ₀ (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t) ∂P :=
  (isStandardBrownianVec_canonical d).integral_pathwiseFlow_eq hW hφ₀ hφ₁ (diffSqrt A) x ht

/-- Exact SDE identification: for ANY standard `d`-dimensional Brownian motion `W` on `(Ω, P)` and
ANY exact additive-noise SDE solution `X` starting at `x` with Lipschitz drift `φ₁` and dispersion
`diffSqrt A` on `[0, T]`, `kolmogorovExpectationSolution A φ₀ φ₁ t x = ∫ a, φ₀ (X t a) ∂P` for
every `t ∈ [0, T]`. -/
theorem kolmogorovExpectationSolution_eq_integral_of_isAdditiveNoiseProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) {T : ℝ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Measurable φ₀)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {x : Euc(d)} {X : ℝ → Ω → Euc(d)}
    (hX : IsAdditiveNoiseProcess T (fun _ ↦ x) φ₁ id (diffSqrt A) W X)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    kolmogorovExpectationSolution A φ₀ φ₁ t x = ∫ a, φ₀ (X t a) ∂P := by
  rw [kolmogorovExpectationSolution_eq_integral_of_isStandardBrownianVec hW A hφ₀ hφ₁ ht.1 x]
  refine integral_congr_ae (.of_forall fun a ↦ congrArg φ₀ ?_)
  have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hsol : SolvesAdditiveIntegralEqOn T φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x (fun s ↦ X s a) := by
    rw [solvesAdditiveIntegralEqOn_iff]
    refine ⟨hX.continuousOn_path a, fun s hs ↦ ?_⟩
    simpa [hW.init_zero] using hX.eq_add_integral hs a
  exact (eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hφ₁ hBw hsol ht).symm

end ExpectationSolution

/-! ### Section 2: Polynomial growth, parabolic `C^{1,2}`, and Kolmogorov viscosity solutions -/

section ViscosityDefinitions

variable {d : ℕ}

/-- Space-time polynomial growth on `[0, T] × ℝ^d`: there exist `C ≥ 0` and `q ≥ 0` such that
`|u t x| ≤ C * (1 + ‖x‖ ^ q)` for all `t ∈ [0, T]` and `x : Euc(d)`. -/
def HasSpaceTimePolynomialGrowth (T : ℝ) (u : ℝ → Euc(d) → ℝ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ ∀ t ∈ Icc 0 T, ∀ x : Euc(d), |u t x| ≤ C * (1 + ‖x‖ ^ q)

/-- Definitional unfolding of `ProbabilityTheory.HasSpaceTimePolynomialGrowth`. -/
theorem hasSpaceTimePolynomialGrowth_def (T : ℝ) (u : ℝ → Euc(d) → ℝ) :
    HasSpaceTimePolynomialGrowth T u =
      (∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ ∀ t ∈ Icc 0 T, ∀ x : Euc(d), |u t x| ≤ C * (1 + ‖x‖ ^ q)) := by
  rw [HasSpaceTimePolynomialGrowth]

/-- Characterization of `ProbabilityTheory.HasSpaceTimePolynomialGrowth`. -/
@[simp, grind =]
theorem hasSpaceTimePolynomialGrowth_iff {T : ℝ} {u : ℝ → Euc(d) → ℝ} :
    HasSpaceTimePolynomialGrowth T u ↔
      ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ ∀ t ∈ Icc 0 T, ∀ x : Euc(d), |u t x| ≤ C * (1 + ‖x‖ ^ q) := by
  rw [hasSpaceTimePolynomialGrowth_def]

/-- Non-vacuity positive and negative witnesses for `HasSpaceTimePolynomialGrowth` (`d ≥ 1`,
`0 ≤ T`): constant `0` has polynomial growth whereas `(t, x) ↦ Real.exp ‖x‖` does not. -/
theorem exists_hasSpaceTimePolynomialGrowth_and_not (hd : 0 < d) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u₁ u₂ : ℝ → Euc(d) → ℝ,
      HasSpaceTimePolynomialGrowth T u₁ ∧ ¬ HasSpaceTimePolynomialGrowth T u₂ := by
  refine ⟨fun _ _ ↦ 0, fun _ x ↦ Real.exp ‖x‖, ?_, ?_⟩
  · exact ⟨0, 0, le_rfl, le_rfl, fun _ _ _ ↦ by simp⟩
  · rintro ⟨C, q, hC, hq, hbd⟩
    let n : ℕ := ⌈q⌉₊ + 1
    let e : Euc(d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    have hpow : ∀ r : ℝ, 1 ≤ r → r ^ q ≤ r ^ n := fun r hr ↦ by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr (by
        have h1 : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
        have h2 : (⌈q⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_succ ⌈q⌉₊
        linarith)
    have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp hlim).2 (1 / (2 * (C + 1))) (by positivity))
    let r : ℝ := max (max R 1) 1
    have hr1 : 1 ≤ r := le_max_right _ _
    have hrR : R ≤ r := (le_max_left R 1).trans (le_max_left _ _)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hsmall : r ^ n * Real.exp (-r) < 1 / (2 * (C + 1)) := hR r hrR
    have hbd_r := hbd 0 ⟨le_rfl, hT⟩ (r • e)
    dsimp only at hbd_r
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one, abs_of_pos (Real.exp_pos r)] at hbd_r
    have hrn1 : 1 ≤ r ^ n := one_le_pow₀ hr1
    have hle1 : Real.exp r ≤ (C + 1) * (2 * r ^ n) := by
      have h1 : 1 + r ^ q ≤ 2 * r ^ n := by linarith [hpow r hr1]
      have h2 : C * (1 + r ^ q) ≤ (C + 1) * (2 * r ^ n) := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos (-r)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hlt1 : (C + 1) * (2 * r ^ n) * Real.exp (-r) < 1 := by
      calc (C + 1) * (2 * r ^ n) * Real.exp (-r)
          = (2 * (C + 1)) * (r ^ n * Real.exp (-r)) := by ring
        _ < (2 * (C + 1)) * (1 / (2 * (C + 1))) :=
            mul_lt_mul_of_pos_left hsmall (by positivity)
        _ = 1 := by field_simp [(by positivity : 2 * (C + 1) ≠ 0)]
    linarith

/-- Standard textbook parabolic regularity class `C^{1,2}(I ×ˢ Omega, ℝ)`: joint continuity of `φ`,
time differentiability with jointly continuous `∂_t φ`, and spatial `C²` regularity with jointly
continuous `D_x φ` and `D²_x φ` on `I ×ˢ Omega`. -/
def IsParabolicC12On (I : Set ℝ) (Omega : Set (Euc(d))) (φ : ℝ → Euc(d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ) (I ×ˢ Omega) ∧
    (∀ t ∈ I, ∀ x ∈ Omega, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
    ContinuousOn (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ φ s p.2) p.1) (I ×ˢ Omega) ∧
    (∀ t ∈ I, ∀ x ∈ Omega, ContDiffAt ℝ 2 (φ t) x) ∧
    ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (φ p.1) p.2) (I ×ˢ Omega) ∧
    ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (φ p.1)) p.2) (I ×ˢ Omega)

/-- Definitional unfolding of `ProbabilityTheory.IsParabolicC12On`. -/
theorem isParabolicC12On_def (I : Set ℝ) (Omega : Set (Euc(d))) (φ : ℝ → Euc(d) → ℝ) :
    IsParabolicC12On I Omega φ =
      (ContinuousOn (Function.uncurry φ) (I ×ˢ Omega) ∧
        (∀ t ∈ I, ∀ x ∈ Omega, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ φ s p.2) p.1) (I ×ˢ Omega) ∧
        (∀ t ∈ I, ∀ x ∈ Omega, ContDiffAt ℝ 2 (φ t) x) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (φ p.1) p.2) (I ×ˢ Omega) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (φ p.1)) p.2) (I ×ˢ Omega)) := by
  rw [IsParabolicC12On]

/-- Characterization of `ProbabilityTheory.IsParabolicC12On`. -/
@[simp, grind =]
theorem isParabolicC12On_iff {I : Set ℝ} {Omega : Set (Euc(d))} {φ : ℝ → Euc(d) → ℝ} :
    IsParabolicC12On I Omega φ ↔
      ContinuousOn (Function.uncurry φ) (I ×ˢ Omega) ∧
        (∀ t ∈ I, ∀ x ∈ Omega, DifferentiableAt ℝ (fun s ↦ φ s x) t) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ φ s p.2) p.1) (I ×ˢ Omega) ∧
        (∀ t ∈ I, ∀ x ∈ Omega, ContDiffAt ℝ 2 (φ t) x) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (φ p.1) p.2) (I ×ˢ Omega) ∧
        ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (φ p.1)) p.2) (I ×ˢ Omega) := by
  rw [isParabolicC12On_def]

/-- Constant functions belong to `IsParabolicC12On I Omega`. -/
theorem isParabolicC12On_const (I : Set ℝ) (Omega : Set (Euc(d))) (c : ℝ) :
    IsParabolicC12On I Omega (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const c, ?_,
    fun _ _ _ _ ↦ contDiffAt_const, ?_, ?_⟩
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × Euc(d) ↦ (0 : ℝ)) (I ×ˢ Omega))
  · simpa using (continuousOn_const :
      ContinuousOn (fun _ : ℝ × Euc(d) ↦ (0 : Euc(d) →L[ℝ] ℝ)) (I ×ˢ Omega))
  · simpa [fderiv_const] using (continuousOn_const :
      ContinuousOn (fun _ : ℝ × Euc(d) ↦ (0 : Euc(d) →L[ℝ] Euc(d) →L[ℝ] ℝ)) (I ×ˢ Omega))

/-- Separable products `α t * β x` with `C¹` `α` and `C²` `β` belong to `IsParabolicC12On`. -/
theorem isParabolicC12On_mul_sep (I : Set ℝ) (Omega : Set (Euc(d)))
    {α : ℝ → ℝ} {β : Euc(d) → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 2 β) :
    IsParabolicC12On I Omega (fun t x ↦ α t * β x) := by
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le one_le_two
  refine ⟨((hα.continuous.comp continuous_fst).mul
      (hβ.continuous.comp continuous_snd)).continuousOn,
    fun t _ x _ ↦ (hα.differentiable one_ne_zero t).mul_const (β x), ?_,
    fun t _ x _ ↦ contDiffAt_const.mul hβ.contDiffAt, ?_, ?_⟩
  · have heq : (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ α s * β p.2) p.1) =
        fun p ↦ deriv α p.1 * β p.2 := funext fun p ↦ by
      rw [deriv_mul_const (hα.differentiable one_ne_zero p.1)]
    rw [heq]
    exact ((hα.continuous_deriv_one.comp continuous_fst).mul
      (hβ.continuous.comp continuous_snd)).continuousOn
  · have heq : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fun x ↦ α p.1 * β x) p.2) =
        fun p ↦ α p.1 • fderiv ℝ β p.2 := funext fun p ↦ by
      simpa using fderiv_const_mul (hβ1.differentiable one_ne_zero p.2) (α p.1)
    rw [heq]
    exact ((hα.continuous.comp continuous_fst).smul
      ((hβ1.continuous_fderiv one_ne_zero).comp continuous_snd)).continuousOn
  · have heq : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (fun x ↦ α p.1 * β x)) p.2) =
        fun p ↦ α p.1 • fderiv ℝ (fderiv ℝ β) p.2 := funext fun p ↦ by
      have hf : fderiv ℝ (fun x ↦ α p.1 * β x) = fun x ↦ α p.1 • fderiv ℝ β x := funext fun x ↦ by
        simpa using fderiv_const_mul (hβ1.differentiable one_ne_zero x) (α p.1)
      rw [hf]
      exact fderiv_const_smul
        ((hβ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p.2) (α p.1)
    rw [heq]
    exact ((hα.continuous.comp continuous_fst).smul
      (((hβ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
        continuous_snd)).continuousOn

/-- Closure of `IsParabolicC12On` under pointwise addition on open space-time cylinders. -/
theorem IsParabolicC12On.add {I : Set ℝ} {Omega : Set (Euc(d))} (hOmega : IsOpen Omega)
    {φ ψ : ℝ → Euc(d) → ℝ} (hφ : IsParabolicC12On I Omega φ) (hψ : IsParabolicC12On I Omega ψ) :
    IsParabolicC12On I Omega (fun t x ↦ φ t x + ψ t x) := by
  refine ⟨hφ.1.add hψ.1, fun t ht x hx ↦ (hφ.2.1 t ht x hx).add (hψ.2.1 t ht x hx), ?_,
    fun t ht x hx ↦ (hφ.2.2.2.1 t ht x hx).add (hψ.2.2.2.1 t ht x hx), ?_, ?_⟩
  · refine (hφ.2.2.1.add hψ.2.2.1).congr fun p hp ↦ ?_
    exact deriv_add (hφ.2.1 p.1 hp.1 p.2 hp.2) (hψ.2.1 p.1 hp.1 p.2 hp.2)
  · refine (hφ.2.2.2.2.1.add hψ.2.2.2.2.1).congr fun p hp ↦ ?_
    exact fderiv_add ((hφ.2.2.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
      ((hψ.2.2.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num))
  · refine (hφ.2.2.2.2.2.add hψ.2.2.2.2.2).congr fun p hp ↦ ?_
    have hev : fderiv ℝ (fun x ↦ φ p.1 x + ψ p.1 x) =ᶠ[𝓝 p.2]
        fun x ↦ fderiv ℝ (φ p.1) x + fderiv ℝ (ψ p.1) x := by
      filter_upwards [hOmega.mem_nhds hp.2] with y hy
      exact fderiv_add ((hφ.2.2.2.1 p.1 hp.1 y hy).differentiableAt (by norm_num))
        ((hψ.2.2.2.1 p.1 hp.1 y hy).differentiableAt (by norm_num))
    rw [hev.fderiv_eq]
    exact fderiv_add
      (((hφ.2.2.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)
      (((hψ.2.2.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero)

/-- Closure of `IsParabolicC12On` under scalar multiplication on open spatial domains. -/
theorem IsParabolicC12On.const_mul {I : Set ℝ} {Omega : Set (Euc(d))} (hOmega : IsOpen Omega)
    {φ : ℝ → Euc(d) → ℝ} (hφ : IsParabolicC12On I Omega φ) (c : ℝ) :
    IsParabolicC12On I Omega (fun t x ↦ c * φ t x) := by
  refine ⟨continuousOn_const.mul hφ.1, fun t ht x hx ↦ (hφ.2.1 t ht x hx).const_mul c, ?_,
    fun t ht x hx ↦ contDiffAt_const.mul (hφ.2.2.2.1 t ht x hx), ?_, ?_⟩
  · refine ((continuousOn_const (c := c)).mul hφ.2.2.1).congr fun p hp ↦ ?_
    exact deriv_const_mul c (hφ.2.1 p.1 hp.1 p.2 hp.2)
  · refine ((continuousOn_const (c := c)).smul hφ.2.2.2.2.1).congr fun p hp ↦ ?_
    simpa using fderiv_const_mul ((hφ.2.2.2.1 p.1 hp.1 p.2 hp.2).differentiableAt (by norm_num)) c
  · refine ((continuousOn_const (c := c)).smul hφ.2.2.2.2.2).congr fun p hp ↦ ?_
    have hev : fderiv ℝ (fun x ↦ c * φ p.1 x) =ᶠ[𝓝 p.2] fun x ↦ c • fderiv ℝ (φ p.1) x := by
      filter_upwards [hOmega.mem_nhds hp.2] with y hy
      simpa using fderiv_const_mul ((hφ.2.2.2.1 p.1 hp.1 y hy).differentiableAt (by norm_num)) c
    rw [hev.fderiv_eq]
    exact fderiv_const_smul
      (((hφ.2.2.2.1 p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).differentiableAt
        one_ne_zero) c

/-- Closure of `IsParabolicC12On` under negation on open spatial domains. -/
theorem IsParabolicC12On.neg {I : Set ℝ} {Omega : Set (Euc(d))} (hOmega : IsOpen Omega)
    {φ : ℝ → Euc(d) → ℝ} (hφ : IsParabolicC12On I Omega φ) :
    IsParabolicC12On I Omega (fun t x ↦ -φ t x) := by
  simpa using hφ.const_mul hOmega (-1)

/-- Non-vacuity positive and negative witnesses for `IsParabolicC12On` on nonempty `I ×ˢ Omega`. -/
theorem exists_isParabolicC12On_and_not {I : Set ℝ} {Omega : Set (Euc(d))}
    (hI : I.Nonempty) (hOmega : Omega.Nonempty) :
    ∃ φ₁ φ₂ : ℝ → Euc(d) → ℝ,
      IsParabolicC12On I Omega φ₁ ∧ ¬ IsParabolicC12On I Omega φ₂ := by
  obtain ⟨t₀, ht₀⟩ := hI
  obtain ⟨x₀, hx₀⟩ := hOmega
  refine ⟨fun _ _ ↦ 0, fun t _ ↦ |t - t₀|, isParabolicC12On_const I Omega 0, fun h ↦ ?_⟩
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ |s - t₀|) t₀ := h.2.1 t₀ ht₀ x₀ hx₀
  have hshift : DifferentiableAt ℝ (fun r : ℝ ↦ r + t₀) 0 :=
    differentiableAt_id.add (differentiableAt_const t₀)
  have hd0 : DifferentiableAt ℝ (fun r : ℝ ↦ |r|) 0 := by
    have hcomp := (show DifferentiableAt ℝ (fun s : ℝ ↦ |s - t₀|) ((fun r : ℝ ↦ r + t₀) 0) by
      simpa using hd).comp 0 hshift
    simpa [Function.comp_def] using hcomp
  exact not_differentiableAt_abs_zero hd0

/-- Parabolic viscosity subsolution of the linear Kolmogorov PDE
`∂ₜ u = ⟪∇_x u, φ₁(x)⟫ + ∑_{i,j} A_{i,j} ∂²_{x_i x_j} u` on `(0, T) × ℝ^d` against standard
`C^{1,2}((0, T) × ℝ^d)` test functions. -/
def IsKolmogorovViscositySubsolution (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
    ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
      TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ u φ t₀ x₀ →
      deriv (fun s ↦ φ s x₀) t₀ ≤
        kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
          (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀)

/-- Definitional unfolding of `ProbabilityTheory.IsKolmogorovViscositySubsolution`. -/
theorem isKolmogorovViscositySubsolution_def (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) :
    IsKolmogorovViscositySubsolution T A φ₁ u =
      (∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
        ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
          TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ u φ t₀ x₀ →
          deriv (fun s ↦ φ s x₀) t₀ ≤
            kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀)) := by
  rw [IsKolmogorovViscositySubsolution]

/-- Characterization of `ProbabilityTheory.IsKolmogorovViscositySubsolution`. -/
@[simp, grind =]
theorem isKolmogorovViscositySubsolution_iff {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ} :
    IsKolmogorovViscositySubsolution T A φ₁ u ↔
      ∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
        ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
          TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 T) univ u φ t₀ x₀ →
          deriv (fun s ↦ φ s x₀) t₀ ≤
            kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀) := by
  rw [isKolmogorovViscositySubsolution_def]

/-- Parabolic viscosity supersolution of the linear Kolmogorov PDE on `(0, T) × ℝ^d` against
standard `C^{1,2}((0, T) × ℝ^d)` test functions. -/
def IsKolmogorovViscositySupersolution (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) : Prop :=
  ∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
    ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
      TauCeti.PDE.TouchesParabolicallyFromBelow (Ioo 0 T) univ u φ t₀ x₀ →
      kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
          (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀) ≤
        deriv (fun s ↦ φ s x₀) t₀

/-- Definitional unfolding of `ProbabilityTheory.IsKolmogorovViscositySupersolution`. -/
theorem isKolmogorovViscositySupersolution_def (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) :
    IsKolmogorovViscositySupersolution T A φ₁ u =
      (∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
        ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
          TauCeti.PDE.TouchesParabolicallyFromBelow (Ioo 0 T) univ u φ t₀ x₀ →
          kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀) ≤
            deriv (fun s ↦ φ s x₀) t₀) := by
  rw [IsKolmogorovViscositySupersolution]

/-- Characterization of `ProbabilityTheory.IsKolmogorovViscositySupersolution`. -/
@[simp, grind =]
theorem isKolmogorovViscositySupersolution_iff {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ} :
    IsKolmogorovViscositySupersolution T A φ₁ u ↔
      ∀ ⦃t₀ x₀⦄, t₀ ∈ Ioo 0 T →
        ∀ ⦃φ : ℝ → Euc(d) → ℝ⦄, IsParabolicC12On (Ioo 0 T) univ φ →
          TauCeti.PDE.TouchesParabolicallyFromBelow (Ioo 0 T) univ u φ t₀ x₀ →
          kolmogorovOperator A φ₁ t₀ x₀ (u t₀ x₀) (∇ (φ t₀) x₀)
              (TauCeti.PDE.spatialHessianMatrix φ t₀ x₀) ≤
            deriv (fun s ↦ φ s x₀) t₀ := by
  rw [isKolmogorovViscositySupersolution_def]

/-- Parabolic viscosity solution of the Cauchy problem for the linear Kolmogorov PDE on
`[0, T] × ℝ^d`: continuous on `[0, T] × ℝ^d`, matching `u 0 x = φ₀ x`, and simultaneously a
Kolmogorov viscosity subsolution and supersolution on `(0, T) × ℝ^d`. -/
def IsKolmogorovViscositySolution (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₀ : Euc(d) → ℝ) (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
    (∀ x, u 0 x = φ₀ x) ∧
    IsKolmogorovViscositySubsolution T A φ₁ u ∧
    IsKolmogorovViscositySupersolution T A φ₁ u

/-- Definitional unfolding of `ProbabilityTheory.IsKolmogorovViscositySolution`. -/
theorem isKolmogorovViscositySolution_def (T : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₀ : Euc(d) → ℝ) (φ₁ : Euc(d) → Euc(d)) (u : ℝ → Euc(d) → ℝ) :
    IsKolmogorovViscositySolution T A φ₀ φ₁ u =
      (ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
        (∀ x, u 0 x = φ₀ x) ∧
        IsKolmogorovViscositySubsolution T A φ₁ u ∧
        IsKolmogorovViscositySupersolution T A φ₁ u) := by
  rw [IsKolmogorovViscositySolution]

/-- Characterization of `ProbabilityTheory.IsKolmogorovViscositySolution`. -/
@[simp, grind =]
theorem isKolmogorovViscositySolution_iff {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {φ₀ : Euc(d) → ℝ} {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ} :
    IsKolmogorovViscositySolution T A φ₀ φ₁ u ↔
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
        (∀ x, u 0 x = φ₀ x) ∧
        IsKolmogorovViscositySubsolution T A φ₁ u ∧
        IsKolmogorovViscositySupersolution T A φ₁ u := by
  rw [isKolmogorovViscositySolution_def]

/-- Any slicewise parabolic viscosity solution in `TauCeti.PDE.IsParabolicViscositySolutionOn`
which is continuous on `[0, T] × ℝ^d` and matches `φ₀` at `t = 0` is a Kolmogorov viscosity
solution. -/
theorem isKolmogorovViscositySolution_of_isParabolicViscositySolutionOn
    {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {φ₀ : Euc(d) → ℝ} {φ₁ : Euc(d) → Euc(d)}
    {u : ℝ → Euc(d) → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x, u 0 x = φ₀ x)
    (hvisc : TauCeti.PDE.IsParabolicViscositySolutionOn (Ioo 0 T) univ
      (kolmogorovOperator A φ₁) u) :
    IsKolmogorovViscositySolution T A φ₀ φ₁ u := by
  rw [TauCeti.PDE.isParabolicViscositySolutionOn_iff,
    TauCeti.PDE.isParabolicViscositySubsolutionOn_iff,
    TauCeti.PDE.isParabolicViscositySupersolutionOn_iff] at hvisc
  refine ⟨hcont, hinit, ?_, ?_⟩
  · intro t₀ x₀ ht₀ φ hφ htouch
    exact hvisc.1 ht₀ (mem_univ x₀) (hφ.2.1 t₀ ht₀ x₀ (mem_univ x₀))
      (hφ.2.2.2.1 t₀ ht₀ x₀ (mem_univ x₀)) htouch
  · intro t₀ x₀ ht₀ φ hφ htouch
    exact hvisc.2 ht₀ (mem_univ x₀) (hφ.2.1 t₀ ht₀ x₀ (mem_univ x₀))
      (hφ.2.2.2.1 t₀ ht₀ x₀ (mem_univ x₀)) htouch

/-- Classical–viscosity equivalence for `C^{1,2}((0, T) × ℝ^d)` solutions of the linear Kolmogorov
Cauchy problem with positive semidefinite `A`. -/
theorem isKolmogorovViscositySolution_iff_classical
    {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x, u 0 x = φ₀ x) (hu : IsParabolicC12On (Ioo 0 T) univ u) :
    IsKolmogorovViscositySolution T A φ₀ φ₁ u ↔
      ∀ t ∈ Ioo 0 T, ∀ x : Euc(d),
        deriv (fun s ↦ u s x) t =
          kolmogorovOperator A φ₁ t x (u t x) (∇ (u t) x)
            (TauCeti.PDE.spatialHessianMatrix u t x) := by
  have hell := isDegenerateEllipticOn_kolmogorovOperator hA φ₁ (Ioo 0 T ×ˢ univ)
  have htau := TauCeti.PDE.isParabolicViscositySolutionOn_iff_classical isOpen_Ioo isOpen_univ hell
    (fun t ht x _ ↦ hu.2.1 t ht x (mem_univ x)) (fun t ht x _ ↦ hu.2.2.2.1 t ht x (mem_univ x))
  refine ⟨fun hvisc t ht x ↦ ?_, fun hclass ↦ ?_⟩
  · have hsub : deriv (fun s ↦ u s x) t ≤
        kolmogorovOperator A φ₁ t x (u t x) (∇ (u t) x)
          (TauCeti.PDE.spatialHessianMatrix u t x) :=
      hvisc.2.2.1 ht hu (TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
        ⟨rfl, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ le_rfl⟩)
    have hsup : kolmogorovOperator A φ₁ t x (u t x) (∇ (u t) x)
          (TauCeti.PDE.spatialHessianMatrix u t x) ≤
        deriv (fun s ↦ u s x) t :=
      hvisc.2.2.2 ht hu (TauCeti.PDE.touchesParabolicallyFromBelow_iff.mpr
        ⟨rfl, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ le_rfl⟩)
    exact le_antisymm hsub hsup
  · exact isKolmogorovViscositySolution_of_isParabolicViscositySolutionOn hcont hinit
      (htau.mpr fun t ht x _ ↦ hclass t ht x)

/-- Every classical `C^{1,2}` solution of the linear Kolmogorov Cauchy problem with positive
semidefinite `A` is a Kolmogorov viscosity solution. -/
theorem isKolmogorovViscositySolution_of_classical
    {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ}
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x, u 0 x = φ₀ x) (hu : IsParabolicC12On (Ioo 0 T) univ u)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x : Euc(d),
      deriv (fun s ↦ u s x) t =
        kolmogorovOperator A φ₁ t x (u t x) (∇ (u t) x)
          (TauCeti.PDE.spatialHessianMatrix u t x)) :
    IsKolmogorovViscositySolution T A φ₀ φ₁ u :=
  (isKolmogorovViscositySolution_iff_classical hA hcont hinit hu).mpr hpde

/-- Negation duality: if `u` is a Kolmogorov viscosity supersolution, then `-u` is a Kolmogorov
viscosity subsolution. -/
theorem isKolmogorovViscositySubsolution_neg {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {φ₁ : Euc(d) → Euc(d)} {u : ℝ → Euc(d) → ℝ}
    (hu : IsKolmogorovViscositySupersolution T A φ₁ u) :
    IsKolmogorovViscositySubsolution T A φ₁ (fun t x ↦ -u t x) := by
  intro t₀ x₀ ht₀ φ hφ htouch
  have htouch' : TauCeti.PDE.TouchesParabolicallyFromBelow (Ioo 0 T) univ u
      (fun t x ↦ -φ t x) t₀ x₀ := by
    obtain ⟨heq, δ, hδ, hle⟩ := TauCeti.PDE.touchesParabolicallyFromAbove_iff.mp htouch
    exact TauCeti.PDE.touchesParabolicallyFromBelow_iff.mpr
      ⟨by linarith, δ, hδ, fun t x ht hx htt₀ hd ↦ by linarith [hle ht hx htt₀ hd]⟩
  have hsup := hu ht₀ (hφ.neg isOpen_univ) htouch'
  have hd_neg : deriv (fun s ↦ -φ s x₀) t₀ = -deriv (fun s ↦ φ s x₀) t₀ := deriv.neg
  have hg_neg : ∇ (fun x ↦ -φ t₀ x) x₀ = -(∇ (φ t₀) x₀) := by
    simp only [gradient]
    have hf : fderiv ℝ (fun x ↦ -φ t₀ x) x₀ = -fderiv ℝ (φ t₀) x₀ := fderiv_neg
    rw [hf, map_neg]
  have hh_neg : TauCeti.PDE.spatialHessianMatrix (fun t x ↦ -φ t x) t₀ x₀ =
      -TauCeti.PDE.spatialHessianMatrix φ t₀ x₀ := by
    ext i j
    have h1 : fderiv ℝ (fun x ↦ -φ t₀ x) = fun x ↦ -fderiv ℝ (φ t₀) x :=
      funext fun x ↦ fderiv_neg
    simp [TauCeti.PDE.spatialHessianMatrix_apply, h1]
  rw [hd_neg, hg_neg, hh_neg] at hsup
  simp only [kolmogorovOperator_apply, inner_neg_left, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib] at hsup ⊢
  linarith

/-- Non-vacuity positive and negative witnesses for `IsKolmogorovViscositySolution` (`0 < T`):
for `A = 0, φ₀ = 0, φ₁ = 0`, `u₁ = 0` is a viscosity solution whereas `u₂(t, x) = t` is not. -/
theorem exists_isKolmogorovViscositySolution_and_not {T : ℝ} (hT : 0 < T) :
    ∃ u₁ u₂ : ℝ → Euc(d) → ℝ,
      IsKolmogorovViscositySolution T 0 (fun _ ↦ 0) (fun _ ↦ 0) u₁ ∧
      ¬ IsKolmogorovViscositySolution T 0 (fun _ ↦ 0) (fun _ ↦ 0) u₂ := by
  refine ⟨fun _ _ ↦ 0, fun t _ ↦ t, ?_, fun h ↦ ?_⟩
  · refine isKolmogorovViscositySolution_of_classical Matrix.PosSemidef.zero continuousOn_const
      (fun _ ↦ rfl) (isParabolicC12On_const (Ioo 0 T) univ 0) fun _ _ _ ↦ by
        simp [kolmogorovOperator_apply]
  · have hlin : IsParabolicC12On (Ioo 0 T) univ (fun t (_ : Euc(d)) ↦ t) := by
      simpa using isParabolicC12On_mul_sep (Ioo 0 T) (univ : Set (Euc(d))) contDiff_id
        (contDiff_const (c := (1 : ℝ)))
    have hsub := h.2.2.1 (t₀ := T / 2) (x₀ := 0) ⟨half_pos hT, half_lt_self hT⟩ hlin
      (TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
        ⟨rfl, 1, zero_lt_one, fun _ _ _ _ _ _ ↦ le_rfl⟩)
    simp [kolmogorovOperator_apply] at hsub
    linarith

/-- **Sharpness counterexample separating joint `C^{1,2}` from slicewise test functions**:
for `d = 1`, `A = 0`, `φ₁ = -1`, the exact transport/Feynman–Kac viscosity solution
`v(t, x) = -|x 0 - t|` fails the overly weak slicewise test-function predicate
`TauCeti.PDE.IsParabolicViscositySubsolutionOn (Ioo 0 2) univ (kolmogorovOperator 0 φ₁) v`,
witnessed at `(t₀, x₀) = (1, 1)` by the discontinuous test function
`φ(t, x) = if x = x₀ then t - 1 else 0`. -/
theorem not_isParabolicViscositySubsolutionOn_neg_abs_sub :
    let φ₁ : Euc(1) → Euc(1) := fun _ ↦ EuclideanSpace.single 0 (-1)
    let v : ℝ → Euc(1) → ℝ := fun t x ↦ -|x 0 - t|
    ¬ TauCeti.PDE.IsParabolicViscositySubsolutionOn (Ioo 0 2) univ
        (kolmogorovOperator (0 : Matrix (Fin 1) (Fin 1) ℝ) φ₁) v := by
  intro φ₁ v hvisc
  rw [TauCeti.PDE.isParabolicViscositySubsolutionOn_iff] at hvisc
  let x₀ : Euc(1) := EuclideanSpace.single 0 1
  let φ : ℝ → Euc(1) → ℝ := fun t x ↦ if x = x₀ then t - 1 else 0
  have hφ_t : DifferentiableAt ℝ (fun s ↦ φ s x₀) 1 := by
    simp only [φ, ite_true]
    exact differentiableAt_id.sub (differentiableAt_const 1)
  have hφ_x : ContDiffAt ℝ 2 (φ 1) x₀ := by
    have h0 : φ 1 = fun _ ↦ 0 := funext fun x ↦ by simp [φ]
    rw [h0]; exact contDiffAt_const
  have htouch : TauCeti.PDE.TouchesParabolicallyFromAbove (Ioo 0 2) univ v φ 1 x₀ := by
    refine TauCeti.PDE.touchesParabolicallyFromAbove_iff.mpr
      ⟨by simp [v, φ, x₀], 1, zero_lt_one, fun t x _ _ htt₁ _ ↦ ?_⟩
    by_cases hx : x = x₀
    · subst hx
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr htt₁
      simp [v, φ, x₀, abs_of_nonneg h1]
    · simp only [v, φ, hx, ite_false]; linarith [abs_nonneg (x 0 - t)]
  have hineq := hvisc (t₀ := 1) (x₀ := x₀) ⟨zero_lt_one, one_lt_two⟩ (mem_univ x₀)
    hφ_t hφ_x htouch
  have hd : deriv (fun s ↦ φ s x₀) 1 = 1 := by
    have heq : (fun s ↦ φ s x₀) = fun s ↦ s - 1 := funext fun s ↦ by simp [φ]
    rw [heq]; exact ((hasDerivAt_id (1 : ℝ)).sub_const 1).deriv
  have h0 : φ 1 = fun _ ↦ 0 := funext fun x ↦ by simp [φ]
  rw [hd, h0] at hineq
  simp [kolmogorovOperator_apply, gradient] at hineq
  linarith

end ViscosityDefinitions

/-! ### Section 3: Smooth approximation, `C^{1,2}` regularity, and uniform convergence -/

section ApproximationAndConvergence

variable {d : ℕ}

/-- Compactly supported smooth approximation of a continuous polynomially-growing function `φ₀`
preserving a **radius-independent** global polynomial bound `|g x| ≤ C' * (1 + ‖x‖ ^ θ)`. -/
private lemma exists_contDiff_hasCompactSupport_approx_of_polyGrowth
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ)) {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ g : Euc(d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ x ∈ closedBall (0 : Euc(d)) R, |g x - φ₀ x| ≤ η) ∧
      (∀ x : Euc(d), |g x| ≤ (C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖x‖ ^ θ)) := by
  borelize (Euc(d))
  let μ : Measure (Euc(d)) := Measure.addHaar
  let bχ : ContDiffBump (0 : Euc(d)) := ⟨R + 1, R + 3 / 2, by linarith, by linarith⟩
  let χ : Euc(d) → ℝ := bχ
  have hχ_smooth : ContDiff ℝ (⊤ : ℕ∞) χ := bχ.contDiff
  have hχ_cpt : HasCompactSupport χ := bχ.hasCompactSupport
  let f : Euc(d) → ℝ := fun y ↦ χ y * φ₀ y
  have hf_cont : Continuous f := hχ_smooth.continuous.mul hφ₀
  have hf_cpt : HasCompactSupport f := hχ_cpt.mul_right
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuous_iff.mp
    (hf_cpt.uniformContinuous_of_continuous hf_cont) η hη
  let r : ℝ := min (δ₀ / 2) (1 / 2)
  have hr : 0 < r := lt_min (half_pos hδ₀) (by norm_num)
  have hr_δ₀ : r < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hr_half : r ≤ 1 / 2 := min_le_right _ _
  let b : ContDiffBump (0 : Euc(d)) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ρ : Euc(d) → ℝ := b.normed μ
  have hρ_cpt : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := b.contDiff_normed
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := b.nonneg_normed
  have hρ_int1 : ∫ y, ρ y ∂μ = 1 := b.integral_normed
  have hρ_int : Integrable ρ μ := b.integrable_normed
  let g : Euc(d) → ℝ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  refine ⟨g, hρ_cpt.contDiff_convolution_left _ hρ_smooth hf_cont.locallyIntegrable,
    hρ_cpt.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_cpt, ?_, ?_⟩
  · intro x hx
    have hχx : χ x = 1 := bχ.one_of_mem_closedBall (closedBall_subset_closedBall (by linarith) hx)
    have hfx : f x = φ₀ x := by simp [f, hχx]
    have hd := b.dist_normed_convolution_le (μ := μ) (x₀ := x) (ε := η)
      hf_cont.aestronglyMeasurable fun y hy ↦ (huc ((mem_ball.mp hy).trans hr_δ₀)).le
    simpa [g, hfx, Real.dist_eq] using hd
  · intro x
    have hpow_shift : ∀ a : ℝ, 0 ≤ a → (a + 1) ^ θ ≤ (2 : ℝ) ^ θ * (1 + a ^ θ) := fun a ha ↦ by
      rcases le_total a 1 with ha1 | ha1
      · have h1 : (a + 1) ^ θ ≤ (2 : ℝ) ^ θ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hθ
        have h2 : (1 : ℝ) ≤ 1 + a ^ θ := by linarith [Real.rpow_nonneg ha θ]
        nlinarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) θ]
      · have h1 : (a + 1) ^ θ ≤ (2 * a) ^ θ :=
          Real.rpow_le_rpow (by linarith) (by linarith) hθ
        rw [Real.mul_rpow zero_le_two ha] at h1
        nlinarith [Real.rpow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) θ]
    dsimp only [g]
    rw [convolution_def]
    calc |∫ t, ρ t • f (x - t) ∂μ|
        = ‖∫ t, ρ t • f (x - t) ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ρ t * ((C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖x‖ ^ θ)) ∂μ := by
          refine norm_integral_le_of_norm_le (hρ_int.mul_const _) (.of_forall fun t ↦ ?_)
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg t)]
          by_cases ht : t ∈ tsupport ρ
          · have ht_ball : t ∈ closedBall (0 : Euc(d)) r := by
              rwa [b.tsupport_normed_eq] at ht
            have ht_norm : ‖t‖ ≤ 1 := by
              have : ‖t‖ ≤ r := by simpa [mem_closedBall_zero_iff] using ht_ball
              linarith
            have hχt : |χ (x - t)| ≤ 1 := by
              rw [abs_of_nonneg (bχ.nonneg' (x - t))]; exact bχ.le_one
            have hnorm_xt : ‖x - t‖ ≤ ‖x‖ + 1 := (norm_sub_le x t).trans (by linarith)
            have hpow_xt : ‖x - t‖ ^ θ ≤ (2 : ℝ) ^ θ * (1 + ‖x‖ ^ θ) :=
              (Real.rpow_le_rpow (norm_nonneg _) hnorm_xt hθ).trans
                (hpow_shift ‖x‖ (norm_nonneg x))
            have hf_le : |f (x - t)| ≤ (C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖x‖ ^ θ) := by
              calc |χ (x - t) * φ₀ (x - t)| = |χ (x - t)| * |φ₀ (x - t)| := abs_mul _ _
                _ ≤ 1 * (C₀ * (1 + ‖x - t‖ ^ θ)) :=
                    mul_le_mul hχt (hφ₀_poly (x - t)) (abs_nonneg _) zero_le_one
                _ = C₀ * (1 + ‖x - t‖ ^ θ) := one_mul _
                _ ≤ C₀ * (1 + (2 : ℝ) ^ θ * (1 + ‖x‖ ^ θ)) := by gcongr
                _ ≤ (C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖x‖ ^ θ) := by
                    have h2t : 0 ≤ (2 : ℝ) ^ θ := Real.rpow_nonneg zero_le_two θ
                    have hxt : 0 ≤ ‖x‖ ^ θ := Real.rpow_nonneg (norm_nonneg x) θ
                    nlinarith
            exact mul_le_mul_of_nonneg_left hf_le (hρ_nonneg t)
          · have h0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht
            simp [h0]
      _ = (C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖x‖ ^ θ) := by
          rw [integral_mul_const, hρ_int1, one_mul]

/-- Every compactly supported `C^∞` function `g : Euc(d) → ℝ` has uniformly bounded value,
first Fréchet derivative, and second Fréchet derivative. -/
private lemma exists_bounds_of_contDiff_hasCompactSupport
    {g : Euc(d) → ℝ} (hg_c : ContDiff ℝ (⊤ : ℕ∞) g) (hg_cpt : HasCompactSupport g) :
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ y, |g y| ≤ M₀) ∧ (∀ y, ‖fderiv ℝ g y‖ ≤ M₁) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ M₂) := by
  have hg2 : ContDiff ℝ 2 g := hg_c.of_le (by simp)
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  obtain ⟨M₀, hM₀⟩ := hg_cpt.exists_bound_of_continuous hg1.continuous
  obtain ⟨M₁, hM₁⟩ :=
    (hg_cpt.fderiv ℝ).exists_bound_of_continuous (hg1.continuous_fderiv one_ne_zero)
  obtain ⟨M₂, hM₂⟩ := (hg_cpt.iteratedFDeriv 2).exists_bound_of_continuous
    hg2.continuous_iteratedFDeriv'
  refine ⟨max M₀ 0, max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun y ↦ (Real.norm_eq_abs (g y) ▸ hM₀ y).trans (le_max_left _ _),
    fun y ↦ (hM₁ y).trans (le_max_left _ _), fun y ↦ (hM₂ y).trans (le_max_left _ _)⟩

/-- Smooth classical Feynman–Kac solutions belong to `IsParabolicC12On (Ioo 0 T) univ` and solve
the Kolmogorov PDE classically everywhere on `(0, T) × ℝ^d`. -/
theorem isParabolicC12On_and_classical_kolmogorovExpectationSolution
    {T : ℝ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀_c2 : ContDiff ℝ 2 φ₀)
    {M₀ M₁ M₂ : ℝ} (hφ₀_bd : ∀ y, |φ₀ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hφ₀_d1 : ∀ y, ‖fderiv ℝ φ₀ y‖ ≤ M₁) (hφ₀_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₀ y‖ ≤ M₂)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} {L₂ : ℝ} (hφ₁_lip : LipschitzWith K φ₁)
    (hφ₁_c2 : ContDiff ℝ 2 φ₁) (hL₂ : 0 ≤ L₂) (hφ₁_d2 : ∀ y, ‖iteratedFDeriv ℝ 2 φ₁ y‖ ≤ L₂) :
    let v := kolmogorovExpectationSolution A φ₀ φ₁
    ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
    IsParabolicC12On (Ioo 0 T) univ v ∧
    (∀ t ∈ Ioo 0 T, ∀ x : Euc(d),
      deriv (fun s ↦ v s x) t =
        kolmogorovOperator A φ₁ t x (v t x) (∇ (v t) x)
          (TauCeti.PDE.spatialHessianMatrix v t x)) ∧
    (∀ t ∈ Icc 0 T, ∀ x : Euc(d), ‖∇ (v t) x‖ ≤ M₁ * Real.exp (K * T)) := by
  have hW := isStandardBrownianVec_canonical d
  let v := kolmogorovExpectationSolution A φ₀ φ₁
  have hv_cont_Ici : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ univ) :=
    hW.continuous_uncurry_integral_pathwiseFlow hφ₀_c2.continuous hφ₀_bd hφ₁_lip (diffSqrt A)
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) :=
    hv_cont_Ici.mono (Set.prod_mono (fun _ ht ↦ ht.1) Subset.rfl)
  have hv_pde : ∀ t ∈ Ioo 0 T, ∀ x : Euc(d),
      HasDerivAt (fun s ↦ v s x)
        (kolmogorovOperator A φ₁ t x (v t x) (∇ (v t) x)
          (TauCeti.PDE.spatialHessianMatrix v t x)) t := fun t ht x ↦
    hW.hasDerivAt_integral_pathwiseFlow hA hφ₀_c2 hφ₀_bd hM₁ hM₂ hφ₀_d1 hφ₀_d2
      hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 ht.1 x
  have hv_deriv_eq : ∀ t ∈ Ioo 0 T, ∀ x : Euc(d),
      deriv (fun s ↦ v s x) t =
        kolmogorovOperator A φ₁ t x (v t x) (∇ (v t) x)
          (TauCeti.PDE.spatialHessianMatrix v t x) := fun t ht x ↦ (hv_pde t ht x).deriv
  have hdir := fun u w ↦ hW.continuousOn_fderiv_and_hessian_apply_integral_pathwiseFlow hφ₀_c2
    hφ₀_bd hM₁ hM₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt A) u w
  have hfderiv_cont : ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2) (Ici 0 ×ˢ univ) := by
    have hrew : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2) =
        fun p ↦ ∑ i : Fin d, (fderiv ℝ (v p.1) p.2 (EuclideanSpace.single i 1)) •
          (EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ) := funext fun p ↦ by
      ext y
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        PiLp.proj_apply, smul_eq_mul]
      conv_lhs => rw [euclideanSpace_eq_sum_single y, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    rw [hrew]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      ((hdir (EuclideanSpace.single i 1) 0).1).smul continuousOn_const
  have hhess_cont : ContinuousOn
      (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2) (Ici 0 ×ˢ univ) := by
    have hrew : (fun p : ℝ × Euc(d) ↦ fderiv ℝ (fderiv ℝ (v p.1)) p.2) =
        fun p ↦ ∑ i : Fin d, ∑ j : Fin d,
          (fderiv ℝ (fderiv ℝ (v p.1)) p.2 (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) •
          ((EuclideanSpace.proj i : Euc(d) →L[ℝ] ℝ).smulRight
            (EuclideanSpace.proj j : Euc(d) →L[ℝ] ℝ)) := funext fun p ↦ by
      ext u w
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, smul_eq_mul]
      conv_lhs => rw [euclideanSpace_eq_sum_single u, map_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      conv_lhs => rw [euclideanSpace_eq_sum_single w, map_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]; ring
    rw [hrew]
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hdir (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).2).smul continuousOn_const
  have hsub_oo : Ioo (0 : ℝ) T ×ˢ (univ : Set (Euc(d))) ⊆ Ici 0 ×ˢ univ :=
    Set.prod_mono (fun _ ht ↦ ht.1.le) Subset.rfl
  have hdt_cont : ContinuousOn (fun p : ℝ × Euc(d) ↦ deriv (fun s ↦ v s p.2) p.1)
      (Ioo 0 T ×ˢ univ) := by
    have h1 : ContinuousOn (fun p : ℝ × Euc(d) ↦ fderiv ℝ (v p.1) p.2 (φ₁ p.2))
        (Ioo 0 T ×ˢ univ) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc(d)) (F := ℝ)).continuous.comp_continuousOn
        ((hfderiv_cont.mono hsub_oo).prodMk
          (hφ₁_lip.continuous.comp continuous_snd).continuousOn)
    have h2 : ContinuousOn (fun p : ℝ × Euc(d) ↦ ∑ i : Fin d, ∑ j : Fin d,
        A i j * fderiv ℝ (fderiv ℝ (v p.1)) p.2 (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)) (Ioo 0 T ×ˢ univ) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_const.mul
            (((hdir (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).2).mono hsub_oo)
    refine (h1.add h2).congr fun p hp ↦ ?_
    rw [hv_deriv_eq p.1 hp.1 p.2]
    simp [kolmogorovOperator_apply, inner_gradient_left, TauCeti.PDE.spatialHessianMatrix_apply]
  have hc12 : IsParabolicC12On (Ioo 0 T) univ v :=
    ⟨hv_cont_Ici.mono hsub_oo,
      fun t ht x _ ↦ (hv_pde t ht x).differentiableAt, hdt_cont,
      fun t ht x _ ↦ (hW.hasFDerivAt_fderiv_and_contDiff_two_integral_pathwiseFlow hφ₀_c2 hφ₀_bd
        hM₁ hM₂ hφ₀_d1 hφ₀_d2 hφ₁_lip hφ₁_c2 hL₂ hφ₁_d2 (diffSqrt A) ht.1.le).2.1.contDiffAt,
      hfderiv_cont.mono hsub_oo,
      hhess_cont.mono hsub_oo⟩
  refine ⟨hv_cont, hc12, hv_deriv_eq, fun t ht x ↦ ?_⟩
  exact (hW.norm_gradient_integral_pathwiseFlow_le (hφ₀_c2.of_le one_le_two) hφ₀_bd hM₁ hφ₀_d1
    hφ₁_lip (hφ₁_c2.of_le one_le_two) (diffSqrt A) ht.1 x).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) hM₁)

/-- Uniform `L^p` moment bound for the canonical Brownian pathwise flow on `[0, T]` (`p ≥ 1`),
depending on `φ₁` only through `K` and `‖φ₁ 0‖`. -/
private lemma flow_rpow_moment_le {T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc(d)) :
    let W := canonicalBrownianProcess d
    let P := canonicalBrownianMeasure d
    let Φ : canonicalBrownianSpace d → Euc(d) := fun a ↦ pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t
    MemLp (fun a ↦ ‖Φ a‖) (ENNReal.ofReal p) P ∧
    (∫ a, ‖Φ a‖ ^ p ∂P) ^ (1 / p) ≤
      (‖x‖ + ‖φ₁ 0‖ * T + √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T) := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let B := diffSqrt A
  let Φt : ℝ → canonicalBrownianSpace d → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) x (max 0 s)
  have hproc : IsAdditiveNoiseProcess T (fun _ ↦ x) φ₁ id B (canonicalBrownianProcess d) Φt := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).continuousOn.comp
        (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun r hr a ↦ ?_⟩
    have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d s a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    dsimp only [Φt]
    rw [max_eq_right hr.1]
    have heq := pathwiseFlow_eq_integral hφ₁_lip hBw x r
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    refine heq.trans ?_; congr 2
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1] at hu
      exact congrArg φ₁ (congrArg (pathwiseFlow φ₁ _ x) (max_eq_right hu.1)).symm
  have hmeas : Measurable (Function.uncurry Φt) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).comp (continuous_const.max continuous_id))
      (fun s ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip B x (le_max_left 0 s))
  have hgrowth : ∀ y, ‖φ₁ y‖ ≤ ‖φ₁ 0‖ + K * ‖y‖ := fun y ↦ by
    have h1 := hφ₁_lip.norm_sub_le y 0; have h2 := norm_sub_norm_le (φ₁ y) (φ₁ 0)
    simp only [sub_zero] at h1; linarith
  have hmem := memLp_norm_of_isAdditiveNoiseProcess hT (norm_nonneg _) K.coe_nonneg hp
    (memLp_const ‖x‖) hφ₁_lip.continuous.measurable hgrowth measurable_id
    (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hproc hmeas ht
  have hbd := rpow_integral_norm_le_exp_of_isAdditiveNoiseProcess hT (norm_nonneg _) K.coe_nonneg hp
    (memLp_const ‖x‖) hφ₁_lip.continuous.measurable hgrowth measurable_id
    (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hproc hmeas ht
  simp only [Φt, max_eq_right ht.1, integral_const, probReal_univ, one_smul] at hmem hbd
  rw [trace_transpose_mul_diffSqrt hA] at hbd
  have hnorm_p : (‖x‖ ^ p) ^ (1 / p) = ‖x‖ := by
    rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel (by linarith), Real.rpow_one]
  rw [hnorm_p] at hbd
  refine ⟨hmem, hbd.trans (mul_le_mul ?_
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg))
    (Real.exp_pos _).le (by positivity))⟩
  have h1 := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg (φ₁ 0))
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2)
    (by positivity : 0 ≤ √(max 1 (p - 1)) * √(2 * Matrix.trace A))
  linarith

/-- Quantitative polynomial-growth bound and integral tail bound for `kolmogorovExpectationSolution`
with continuous polynomially-growing `φ₀` and `K`-Lipschitz `φ₁`. -/
private lemma integrable_and_bound_kolmogorovExpectationSolution
    {T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀_meas : Measurable φ₀) {C₀ θ : ℝ} (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ y, |φ₀ y| ≤ C₀ * (1 + ‖y‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Euc(d)) :
    let W := canonicalBrownianProcess d
    let P := canonicalBrownianMeasure d
    let Φ := fun a ↦ pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (W s a)) x t
    Integrable (fun a ↦ φ₀ (Φ a)) P ∧
    Integrable (fun a ↦ 1 + ‖Φ a‖ ^ θ) P ∧
    ∫ a, (1 + ‖Φ a‖ ^ θ) ∂P ≤
      1 + ((‖x‖ + ‖φ₁ 0‖ * T +
        √(max 1 (max 1 θ - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T)) ^ θ := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let P := canonicalBrownianMeasure d
  let Φ := fun a ↦ pathwiseFlow φ₁
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t
  let p : ℝ := max 1 θ
  have hp1 : 1 ≤ p := le_max_left 1 θ
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨hmem_p, hbd_p⟩ := flow_rpow_moment_le hT hA hφ₁_lip hp1 ht x
  have hint_p : Integrable (fun a ↦ ‖Φ a‖ ^ p) P := by
    have := hmem_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (norm_nonneg _)] using this
  have hΦ_meas : Measurable Φ :=
    IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁_lip (diffSqrt A) x ht.1
  have hint_θ : Integrable (fun a ↦ ‖Φ a‖ ^ θ) P := by
    refine ((integrable_const (1 : ℝ)).add hint_p).mono'
      (hΦ_meas.norm.pow_const θ).aestronglyMeasurable (.of_forall fun a ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) θ)]
    simp only [Pi.add_apply]
    rcases le_total ‖Φ a‖ 1 with h1 | h1
    · have : ‖Φ a‖ ^ θ ≤ 1 := Real.rpow_le_one (norm_nonneg _) h1 hθ
      linarith [Real.rpow_nonneg (norm_nonneg (Φ a)) p]
    · have : ‖Φ a‖ ^ θ ≤ ‖Φ a‖ ^ p := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right 1 θ)
      linarith
  have hbound_θ : ∫ a, ‖Φ a‖ ^ θ ∂P ≤
      ((‖x‖ + ‖φ₁ 0‖ * T +
        √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T)) ^ θ := by
    rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · simp
    · have hθ_le_p : θ ≤ p := le_max_right 1 θ
      have hmono := eLpNorm_le_eLpNorm_of_exponent_le (f := fun a ↦ ‖Φ a‖) (μ := P)
        (ENNReal.ofReal_le_ofReal hθ_le_p)
      have eLp_eq : ∀ {q : ℝ}, 0 < q → Integrable (fun a ↦ ‖Φ a‖ ^ q) P →
          eLpNorm (fun a ↦ ‖Φ a‖) (ENNReal.ofReal q) P =
            ENNReal.ofReal ((∫ a, ‖Φ a‖ ^ q ∂P) ^ (1 / q)) := fun {q} hq hint_q ↦ by
        rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hq.le, eLpNorm'_eq_lintegral_eNorm]
        · have hc : ∫⁻ a, ‖‖Φ a‖‖ₑ ^ q ∂P = ∫⁻ a, ENNReal.ofReal (‖Φ a‖ ^ q) ∂P :=
            lintegral_congr fun a ↦ by
              rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
          rw [hc, ← ofReal_integral_eq_lintegral_ofReal hint_q
              (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
            ENNReal.ofReal_rpow_of_nonneg
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q) (by positivity)]
        · exact hΦ_meas.norm.aestronglyMeasurable
      rw [eLp_eq hθ_pos hint_θ, eLp_eq hp_pos hint_p] at hmono
      have hle := ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)).mp hmono).trans hbd_p
      have hrp := Real.rpow_le_rpow
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) θ) _) hle hθ
      rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) θ),
        one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hrp
  have hint_1θ : Integrable (fun a ↦ 1 + ‖Φ a‖ ^ θ) P := (integrable_const 1).add hint_θ
  have hint_φ₀ : Integrable (fun a ↦ φ₀ (Φ a)) P :=
    (hint_1θ.const_mul C₀).mono' (hφ₀_meas.comp hΦ_meas).aestronglyMeasurable
      (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hφ₀_poly (Φ a))
  refine ⟨hint_φ₀, hint_1θ, ?_⟩
  rw [integral_add (integrable_const 1) hint_θ, integral_const, probReal_univ, one_smul]
  linarith

/-- Uniform approximation estimate: given continuous polynomially-growing `φ₀` and `K`-Lipschitz
`φ₁`, on any compact `[0, T] × closedBall 0 R₀`, one can choose compactly supported `C^∞` `g₀`
(with uniform polynomial growth independent of `R₀, ε`) and `C^∞` `K`-Lipschitz `g₁` (with
bounded derivatives and arbitrary `‖g₁ - φ₁‖_∞ ≤ min ε (η₀ / (M₁ * exp (K * T)))`) so that their
smooth Feynman–Kac expectation solution approximates `kolmogorovExpectationSolution A φ₀ φ₁` within
`ε` uniformly on `[0, T] × closedBall 0 R₀`. -/
theorem exists_smooth_approx_kolmogorovExpectationSolution
    {T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ y, |φ₀ y| ≤ C₀ * (1 + ‖y‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁)
    {R₀ ε η₀ : ℝ} (hR₀ : 0 ≤ R₀) (hε : 0 < ε) (hη₀ : 0 < η₀)
    {R_min : ℝ} (hR_min : 0 ≤ R_min) :
    ∃ (g₀ : Euc(d) → ℝ) (g₁ : Euc(d) → Euc(d)) (M₀ M₁ M₂ L₂ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g₀ ∧ HasCompactSupport g₀ ∧
      0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ L₂ ∧
      (∀ y, |g₀ y| ≤ M₀) ∧ (∀ y, ‖fderiv ℝ g₀ y‖ ≤ M₁) ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 g₀ y‖ ≤ M₂) ∧
      (∀ y, |g₀ y| ≤ (C₀ * (1 + (2 : ℝ) ^ θ)) * (1 + ‖y‖ ^ θ)) ∧
      (∀ y ∈ closedBall (0 : Euc(d)) R_min, |g₀ y - φ₀ y| ≤ η₀) ∧
      ContDiff ℝ (⊤ : ℕ∞) g₁ ∧ LipschitzWith K g₁ ∧
      (∀ y, ‖iteratedFDeriv ℝ 2 g₁ y‖ ≤ L₂) ∧
      (∀ y, ‖g₁ y - φ₁ y‖ ≤ ε) ∧
      (∀ y, M₁ * Real.exp (K * T) * ‖g₁ y - φ₁ y‖ ≤ η₀) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ closedBall (0 : Euc(d)) R₀,
        |kolmogorovExpectationSolution A g₀ g₁ t x -
          kolmogorovExpectationSolution A φ₀ φ₁ t x| ≤ ε) := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let P := canonicalBrownianMeasure d
  let C₀' : ℝ := C₀ * (1 + (2 : ℝ) ^ θ)
  have hC₀' : 0 ≤ C₀' := by positivity
  let p : ℝ := θ + 1
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let B_mom : ℝ := (R₀ + ‖φ₁ 0‖ * T + √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) *
    Real.exp (K * T)
  have hB_nn : 0 ≤ B_mom := by positivity
  let C_tot : ℝ := C₀ + C₀'
  have hC_tot : 0 ≤ C_tot := add_nonneg hC₀ hC₀'
  let R_tail : ℝ := max (max R_min 1) (8 * C_tot * (1 + B_mom ^ p) / ε)
  have hR_ge1 : 1 ≤ R_tail := (le_max_right R_min 1).trans (le_max_left _ _)
  have hR_pos : 0 < R_tail := zero_lt_one.trans_le hR_ge1
  have hR_min_le : R_min ≤ R_tail := (le_max_left R_min 1).trans (le_max_left _ _)
  have hR_tail_bd : 2 * C_tot * (1 + B_mom ^ p) / R_tail ≤ ε / 4 := by
    rw [div_le_iff₀ hR_pos]
    have h1 : 8 * C_tot * (1 + B_mom ^ p) / ε ≤ R_tail := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 4)
    have h3 : ε / 4 * (8 * C_tot * (1 + B_mom ^ p) / ε) = 2 * C_tot * (1 + B_mom ^ p) := by
      field_simp [hε.ne']; ring
    linarith
  let η₁ : ℝ := min η₀ (ε / 4)
  have hη₁ : 0 < η₁ := lt_min hη₀ (by positivity)
  obtain ⟨g₀, hg₀_c, hg₀_cpt, hg₀_ball, hg₀_poly⟩ :=
    exists_contDiff_hasCompactSupport_approx_of_polyGrowth hφ₀ hC₀ hθ hφ₀_poly
      (le_trans hR_min hR_min_le) hη₁
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hg₀_bd, hg₀_d1, hg₀_d2⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hg₀_c hg₀_cpt
  let M_grad : ℝ := M₁ * Real.exp (K * T) + 1
  have hMg_pos : 0 < M_grad := by positivity
  let δ : ℝ := min (η₀ / ((K + 1) * M_grad)) (ε / (4 * (K + 1) * (T + 1) * M_grad))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨g₁, hg₁_c, hg₁_lip, hg₁_approx, hg₁_d⟩ :=
    exists_contDiff_lipschitzWith_approx_and_bounded_iteratedFDeriv hφ₁_lip hδ
  obtain ⟨L₂, hL₂, hg₁_d2⟩ := hg₁_d 2 (by norm_num)
  refine ⟨g₀, g₁, M₀, M₁, M₂, L₂, hg₀_c, hg₀_cpt, hM₀, hM₁, hM₂, hL₂, hg₀_bd, hg₀_d1, hg₀_d2,
    hg₀_poly, fun y hy ↦ (hg₀_ball y (closedBall_subset_closedBall hR_min_le hy)).trans
      (min_le_left _ _), hg₁_c, hg₁_lip, hg₁_d2, fun y ↦ ?_, fun y ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have h1 : ‖g₁ y - φ₁ y‖ ≤ K * δ := hg₁_approx y
    have hδ2 : δ ≤ ε / (4 * (K + 1) * (T + 1) * M_grad) := min_le_right _ _
    have hMg1 : 1 ≤ M_grad := by
      dsimp only [M_grad]; linarith [mul_nonneg hM₁ (Real.exp_pos (K * T)).le]
    have hden : 1 ≤ 4 * (T + 1) * M_grad := by nlinarith
    calc ‖g₁ y - φ₁ y‖ ≤ K * δ := h1
      _ ≤ (K + 1) * (ε / (4 * (K + 1) * (T + 1) * M_grad)) :=
          mul_le_mul (by linarith) hδ2 hδ.le (by positivity)
      _ = ε / (4 * (T + 1) * M_grad) := by
          field_simp [(by positivity : (K : ℝ) + 1 ≠ 0), (by positivity : T + 1 ≠ 0), hMg_pos.ne']
      _ ≤ ε / 1 := div_le_div_of_nonneg_left hε.le zero_lt_one hden
      _ = ε := div_one ε
  · have h1 : ‖g₁ y - φ₁ y‖ ≤ K * δ := hg₁_approx y
    have h2 : M₁ * Real.exp (K * T) * (K * δ) ≤ M_grad * ((K + 1) * δ) := by
      have : (K : ℝ) ≤ K + 1 := by linarith
      have hK1 : (K : ℝ) * δ ≤ (K + 1) * δ := mul_le_mul_of_nonneg_right this hδ.le
      exact mul_le_mul (by dsimp only [M_grad]; linarith) hK1 (by positivity) hMg_pos.le
    have h3 : M_grad * ((K + 1) * δ) ≤ η₀ := by
      have hδ1 : δ ≤ η₀ / ((K + 1) * M_grad) := min_le_left _ _
      calc M_grad * ((K + 1) * δ)
          ≤ M_grad * ((K + 1) * (η₀ / ((K + 1) * M_grad))) := by gcongr
        _ = η₀ := by field_simp [(by positivity : (K : ℝ) + 1 ≠ 0), hMg_pos.ne']
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (h2.trans h3)
  · let Φ := fun a ↦ pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t
    let Ψ := fun a ↦ pathwiseFlow g₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t
    have hΦ_int := (integrable_and_bound_kolmogorovExpectationSolution hT hA
      hφ₀.measurable hθ hφ₀_poly hφ₁_lip ht x).1
    have hΨ_int := (integrable_and_bound_kolmogorovExpectationSolution hT hA
      hg₀_c.continuous.measurable hθ hg₀_poly hg₁_lip ht x).1
    have hg₀Φ_int := (integrable_and_bound_kolmogorovExpectationSolution hT hA
      hg₀_c.continuous.measurable hθ hg₀_poly hφ₁_lip ht x).1
    have hg₀_lip : ∀ u v : Euc(d), |g₀ u - g₀ v| ≤ M₁ * ‖u - v‖ := fun u v ↦ by
      have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
        (fun z _ ↦ ((hg₀_c.of_le (by simp)).differentiable one_ne_zero z))
        (fun z _ ↦ hg₀_d1 z) convex_univ (mem_univ v) (mem_univ u)
      simpa [Real.norm_eq_abs] using h
    have hterm1 : |∫ a, g₀ (Ψ a) ∂P - ∫ a, g₀ (Φ a) ∂P| ≤ ε / 4 := by
      rw [← integral_sub hΨ_int hg₀Φ_int, ← Real.norm_eq_abs]
      calc ‖∫ a, (g₀ (Ψ a) - g₀ (Φ a)) ∂P‖
          ≤ ∫ _a, M₁ * ((K * δ * T) * Real.exp (K * T)) ∂P := by
            refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun a ↦ ?_)
            have hBw : Continuous (fun s ↦ Matrix.toEuclideanLin (diffSqrt A)
                (canonicalBrownianProcess d s a)) :=
              (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp
                (hW.continuous_path a)
            have hflow_sub : ‖Ψ a - Φ a‖ ≤ (K * δ * T) * Real.exp (K * T) := by
              have hs1 := solvesAdditiveIntegralEqOn_pathwiseFlow T hg₁_lip hBw x
              have hs2 := solvesAdditiveIntegralEqOn_pathwiseFlow T hφ₁_lip hBw x
              have hpert := norm_sub_le_of_solvesAdditiveIntegralEqOn (δ_w := 0) K.coe_nonneg
                (by positivity : 0 ≤ (K : ℝ) * δ) hg₁_lip.continuous hφ₁_lip.continuous
                (fun y z ↦ hg₁_lip.norm_sub_le y z) (fun y ↦ hg₁_approx y)
                (fun _ _ ↦ by simp) hs1 hs2 t ht
              simp only [sub_self, norm_zero, zero_add, add_zero] at hpert
              exact hpert.trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)) (by positivity))
            rw [Real.norm_eq_abs]
            exact (hg₀_lip (Ψ a) (Φ a)).trans (mul_le_mul_of_nonneg_left hflow_sub hM₁)
        _ = M₁ * ((K * δ * T) * Real.exp (K * T)) := by simp
        _ ≤ M_grad * ((K + 1) * (T + 1) * δ) := by
            have h1 : M₁ * Real.exp (K * T) ≤ M_grad := by dsimp only [M_grad]; linarith
            have h2 : (K : ℝ) * δ * T ≤ (K + 1) * (T + 1) * δ := by
              have : (K : ℝ) * T ≤ (K + 1) * (T + 1) := by nlinarith [K.coe_nonneg]
              nlinarith [hδ.le]
            calc M₁ * ((K * δ * T) * Real.exp (K * T))
                = (M₁ * Real.exp (K * T)) * (K * δ * T) := by ring
              _ ≤ M_grad * ((K + 1) * (T + 1) * δ) :=
                  mul_le_mul h1 h2 (by positivity) hMg_pos.le
        _ ≤ ε / 4 := by
            have hδ2 : δ ≤ ε / (4 * (K + 1) * (T + 1) * M_grad) := min_le_right _ _
            calc M_grad * ((K + 1) * (T + 1) * δ)
                ≤ M_grad * ((K + 1) * (T + 1) * (ε / (4 * (K + 1) * (T + 1) * M_grad))) := by
                  gcongr
              _ = ε / 4 := by
                  field_simp [(by positivity : (K : ℝ) + 1 ≠ 0),
                    (by positivity : T + 1 ≠ 0), hMg_pos.ne']
    have hterm2 : |∫ a, g₀ (Φ a) ∂P - ∫ a, φ₀ (Φ a) ∂P| ≤ ε / 2 := by
      rw [← integral_sub hg₀Φ_int hΦ_int, ← Real.norm_eq_abs]
      obtain ⟨hmem_p, hbd_p⟩ := flow_rpow_moment_le hT hA hφ₁_lip hp1 ht x
      have hint_p : Integrable (fun a ↦ ‖Φ a‖ ^ p) P := by
        have := hmem_p.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top
        simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_of_nonneg (norm_nonneg _)] using this
      have hint_p_le : ∫ a, ‖Φ a‖ ^ p ∂P ≤ B_mom ^ p := by
        have hxR : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hx
        have hbd_x : (∫ a, ‖Φ a‖ ^ p ∂P) ^ (1 / p) ≤ B_mom := hbd_p.trans (by
          dsimp only [B_mom]
          gcongr)
        have hpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
          hbd_x hp_pos.le
        rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
          one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
      have hpt : ∀ a, |g₀ (Φ a) - φ₀ (Φ a)| ≤
          η₁ + (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p) := fun a ↦ by
        by_cases hball : ‖Φ a‖ ≤ R_tail
        · have h1 := hg₀_ball (Φ a) (by simpa [mem_closedBall_zero_iff] using hball)
          have h2 : 0 ≤ (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p) :=
            mul_nonneg (div_nonneg (mul_nonneg zero_le_two hC_tot) hR_pos.le)
              (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) p))
          linarith
        · push Not at hball
          have hge1 : 1 ≤ ‖Φ a‖ := hR_ge1.trans hball.le
          have h1 : |g₀ (Φ a) - φ₀ (Φ a)| ≤ C_tot * (1 + ‖Φ a‖ ^ θ) := by
            have := abs_sub (g₀ (Φ a)) (φ₀ (Φ a))
            have hb1 := hg₀_poly (Φ a)
            have hb2 := hφ₀_poly (Φ a)
            dsimp only [C_tot, C₀'] at *
            linarith
          have h2 : 1 + ‖Φ a‖ ^ θ ≤ 2 * (1 + ‖Φ a‖ ^ p) / R_tail := by
            rw [le_div_iff₀ hR_pos]
            have hp_eq : ‖Φ a‖ ^ p = ‖Φ a‖ ^ θ * ‖Φ a‖ := by
              dsimp only [p]; rw [Real.rpow_add (zero_lt_one.trans_le hge1), Real.rpow_one]
            have h1_le : R_tail ≤ ‖Φ a‖ ^ p := by
              calc R_tail ≤ ‖Φ a‖ := hball.le
                _ = 1 * ‖Φ a‖ := (one_mul _).symm
                _ ≤ ‖Φ a‖ ^ θ * ‖Φ a‖ :=
                    mul_le_mul_of_nonneg_right (Real.one_le_rpow hge1 hθ) (norm_nonneg _)
                _ = ‖Φ a‖ ^ p := hp_eq.symm
            have h2_le : ‖Φ a‖ ^ θ * R_tail ≤ ‖Φ a‖ ^ p := by
              rw [hp_eq]
              exact mul_le_mul_of_nonneg_left hball.le (Real.rpow_nonneg (norm_nonneg _) θ)
            linarith
          have h3 : C_tot * (1 + ‖Φ a‖ ^ θ) ≤ (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p) := by
            calc C_tot * (1 + ‖Φ a‖ ^ θ)
                ≤ C_tot * (2 * (1 + ‖Φ a‖ ^ p) / R_tail) := mul_le_mul_of_nonneg_left h2 hC_tot
              _ = (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p) := by ring
          linarith
      have hint_1p : Integrable (fun a ↦ 1 + ‖Φ a‖ ^ p) P := (integrable_const 1).add hint_p
      calc ‖∫ a, (g₀ (Φ a) - φ₀ (Φ a)) ∂P‖
          ≤ ∫ a, (η₁ + (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p)) ∂P :=
            norm_integral_le_of_norm_le
              ((integrable_const _).add (hint_1p.const_mul _))
              (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hpt a)
        _ = η₁ + (2 * C_tot / R_tail) * (1 + ∫ a, ‖Φ a‖ ^ p ∂P) := by
            rw [integral_add (f := fun _ ↦ η₁)
                (g := fun a ↦ (2 * C_tot / R_tail) * (1 + ‖Φ a‖ ^ p))
                (integrable_const _) (hint_1p.const_mul _),
              integral_const_mul,
              integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun a ↦ ‖Φ a‖ ^ p)
                (integrable_const 1) hint_p,
              integral_const, integral_const, probReal_univ, one_smul, one_smul]
        _ ≤ ε / 4 + (2 * C_tot / R_tail) * (1 + B_mom ^ p) := by
            have hη_le : η₁ ≤ ε / 4 := min_le_right _ _
            have hC_nn : 0 ≤ 2 * C_tot / R_tail :=
              div_nonneg (mul_nonneg zero_le_two hC_tot) hR_pos.le
            nlinarith
        _ ≤ ε / 2 := by
            have : (2 * C_tot / R_tail) * (1 + B_mom ^ p) =
                2 * C_tot * (1 + B_mom ^ p) / R_tail := by ring
            linarith
    have htri := abs_sub_le (kolmogorovExpectationSolution A g₀ g₁ t x)
      (∫ a, g₀ (Φ a) ∂P) (kolmogorovExpectationSolution A φ₀ φ₁ t x)
    dsimp only [kolmogorovExpectationSolution] at htri ⊢
    linarith

/-- **Polynomial growth of the Feynman–Kac expectation solution**: for `0 ≤ T`, positive
semidefinite `A`, continuous polynomially-growing `φ₀`, and `K`-Lipschitz `φ₁`,
`kolmogorovExpectationSolution A φ₀ φ₁` has space-time polynomial growth on `[0, T] × ℝ^d`. -/
theorem hasSpaceTimePolynomialGrowth_kolmogorovExpectationSolution
    {T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) :
    HasSpaceTimePolynomialGrowth T (kolmogorovExpectationSolution A φ₀ φ₁) := by
  let p : ℝ := max 1 θ
  let B₀ : ℝ :=
    (‖φ₁ 0‖ * T + √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T)
  let E_T : ℝ := Real.exp (K * T)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hET_nn : 0 ≤ E_T := (Real.exp_pos _).le
  let C_out : ℝ := C₀ * (1 + (2 : ℝ) ^ θ * (B₀ ^ θ + E_T ^ θ))
  refine ⟨C_out, θ, by positivity, hθ, fun t ht x ↦ ?_⟩
  obtain ⟨_, hint_1θ, hbd⟩ := integrable_and_bound_kolmogorovExpectationSolution hT hA
    hφ₀.measurable hθ hφ₀_poly hφ₁_lip ht x
  have h1 : |kolmogorovExpectationSolution A φ₀ φ₁ t x| ≤
      C₀ * (1 + ((‖x‖ + ‖φ₁ 0‖ * T +
        √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T)) ^ θ) := by
    rw [kolmogorovExpectationSolution_def, ← Real.norm_eq_abs]
    calc ‖∫ a, φ₀ (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t)
            ∂(canonicalBrownianMeasure d)‖
        ≤ ∫ a, C₀ * (1 + ‖pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t‖ ^ θ)
            ∂(canonicalBrownianMeasure d) :=
          norm_integral_le_of_norm_le (hint_1θ.const_mul C₀)
            (.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact hφ₀_poly _)
      _ = C₀ * ∫ a, (1 + ‖pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t‖ ^ θ)
            ∂(canonicalBrownianMeasure d) := integral_const_mul _ _
      _ ≤ C₀ * (1 + ((‖x‖ + ‖φ₁ 0‖ * T +
            √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T)) ^ θ) :=
          mul_le_mul_of_nonneg_left hbd hC₀
  have hsplit : (‖x‖ + ‖φ₁ 0‖ * T +
        √(max 1 (p - 1)) * √(2 * Matrix.trace A) * √T) * Real.exp (K * T) =
      E_T * ‖x‖ + B₀ := by dsimp only [E_T, B₀]; ring
  rw [hsplit] at h1
  have hadd_rpow : (E_T * ‖x‖ + B₀) ^ θ ≤ (2 : ℝ) ^ θ * (E_T ^ θ * ‖x‖ ^ θ + B₀ ^ θ) := by
    have ha : 0 ≤ E_T * ‖x‖ := mul_nonneg hET_nn (norm_nonneg x)
    rcases le_total (E_T * ‖x‖) B₀ with hle | hle
    · have h2 : (E_T * ‖x‖ + B₀) ^ θ ≤ (2 * B₀) ^ θ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hθ
      rw [Real.mul_rpow zero_le_two hB₀_nn] at h2
      have hnn : 0 ≤ (2 : ℝ) ^ θ * (E_T ^ θ * ‖x‖ ^ θ) := by positivity
      linarith
    · have h2 : (E_T * ‖x‖ + B₀) ^ θ ≤ (2 * (E_T * ‖x‖)) ^ θ :=
        Real.rpow_le_rpow (by linarith) (by linarith) hθ
      rw [Real.mul_rpow zero_le_two ha, Real.mul_rpow hET_nn (norm_nonneg x)] at h2
      have hnn : 0 ≤ (2 : ℝ) ^ θ * B₀ ^ θ := by positivity
      linarith
  refine h1.trans ?_
  have h2t : 0 ≤ (2 : ℝ) ^ θ := Real.rpow_nonneg zero_le_two θ
  have hBt : 0 ≤ B₀ ^ θ := Real.rpow_nonneg hB₀_nn θ
  have hEt : 0 ≤ E_T ^ θ := Real.rpow_nonneg hET_nn θ
  have hxt : 0 ≤ ‖x‖ ^ θ := Real.rpow_nonneg (norm_nonneg x) θ
  have h2B : 0 ≤ (2 : ℝ) ^ θ * B₀ ^ θ * ‖x‖ ^ θ := mul_nonneg (mul_nonneg h2t hBt) hxt
  have h2E : 0 ≤ (2 : ℝ) ^ θ * E_T ^ θ := mul_nonneg h2t hEt
  have hineq : 1 + (E_T * ‖x‖ + B₀) ^ θ ≤
      (1 + (2 : ℝ) ^ θ * (B₀ ^ θ + E_T ^ θ)) * (1 + ‖x‖ ^ θ) := by
    have hexp : (1 + (2 : ℝ) ^ θ * (B₀ ^ θ + E_T ^ θ)) * (1 + ‖x‖ ^ θ) =
        1 + (2 : ℝ) ^ θ * (E_T ^ θ * ‖x‖ ^ θ + B₀ ^ θ) +
          (‖x‖ ^ θ + (2 : ℝ) ^ θ * B₀ ^ θ * ‖x‖ ^ θ + (2 : ℝ) ^ θ * E_T ^ θ) := by ring
    linarith
  calc C₀ * (1 + (E_T * ‖x‖ + B₀) ^ θ)
      ≤ C₀ * ((1 + (2 : ℝ) ^ θ * (B₀ ^ θ + E_T ^ θ)) * (1 + ‖x‖ ^ θ)) :=
        mul_le_mul_of_nonneg_left hineq hC₀
    _ = C_out * (1 + ‖x‖ ^ θ) := by dsimp only [C_out]; ring

/-- **Joint space-time continuity of the Feynman–Kac expectation solution**: for `0 ≤ T`, positive
semidefinite `A`, continuous polynomially-growing `φ₀`, and `K`-Lipschitz `φ₁`,
`kolmogorovExpectationSolution A φ₀ φ₁` is jointly continuous on `[0, T] × ℝ^d`. -/
theorem continuousOn_kolmogorovExpectationSolution
    {T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₀ : Euc(d) → ℝ} (hφ₀ : Continuous φ₀) {C₀ θ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : 0 ≤ θ)
    (hφ₀_poly : ∀ x, |φ₀ x| ≤ C₀ * (1 + ‖x‖ ^ θ))
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁_lip : LipschitzWith K φ₁) :
    ContinuousOn (Function.uncurry (kolmogorovExpectationSolution A φ₀ φ₁)) (Icc 0 T ×ˢ univ) := by
  let v := kolmogorovExpectationSolution A φ₀ φ₁
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  let R₀ : ℝ := ‖x₀‖ + 1
  obtain ⟨g₀, g₁, M₀, M₁, M₂, L₂, hg₀_c, _, _, hM₁, hM₂, hL₂, hg₀_bd, hg₀_d1, hg₀_d2, _, _,
    hg₁_c, hg₁_lip, hg₁_d2, _, _, happrox⟩ :=
    exists_smooth_approx_kolmogorovExpectationSolution hT hA hφ₀ hC₀ hθ hφ₀_poly hφ₁_lip
      (by positivity : 0 ≤ R₀) (by positivity : 0 < ε / 3) zero_lt_one le_rfl
  have hv_k_cont := (isParabolicC12On_and_classical_kolmogorovExpectationSolution (T := T) hA
    (hg₀_c.of_le (by simp)) hg₀_bd hM₁ hM₂ hg₀_d1 hg₀_d2 hg₁_lip
    (hg₁_c.of_le (by simp)) hL₂ hg₁_d2).1
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hv_k_cont (t₀, x₀) ⟨ht₀, mem_univ x₀⟩
    (ε / 3) (by positivity)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun ⟨t, x⟩ ⟨ht, _⟩ hdist ↦ ?_⟩
  have hdist_δ : dist (t, x) (t₀, x₀) < δ := hdist.trans_le (min_le_left _ _)
  have hx_dist : dist x x₀ < 1 :=
    ((le_max_right (dist t t₀) (dist x x₀)).trans_lt hdist).trans_le (min_le_right _ _)
  have hx_ball : x ∈ closedBall (0 : Euc(d)) R₀ := by
    rw [mem_closedBall_zero_iff]
    rw [dist_eq_norm] at hx_dist
    have h1 := norm_sub_norm_le x x₀
    dsimp only [R₀]; linarith
  have hx₀_ball : x₀ ∈ closedBall (0 : Euc(d)) R₀ := by
    rw [mem_closedBall_zero_iff]; dsimp only [R₀]; linarith
  have h1 : |v t x - kolmogorovExpectationSolution A g₀ g₁ t x| ≤ ε / 3 := by
    rw [abs_sub_comm]; exact happrox t ht x hx_ball
  have h2 : |kolmogorovExpectationSolution A g₀ g₁ t₀ x₀ - v t₀ x₀| ≤ ε / 3 :=
    happrox t₀ ht₀ x₀ hx₀_ball
  have h3 : |kolmogorovExpectationSolution A g₀ g₁ t x -
      kolmogorovExpectationSolution A g₀ g₁ t₀ x₀| < ε / 3 := by
    simpa [Real.dist_eq] using hδ (t, x) ⟨ht, mem_univ x⟩ hdist_δ
  rw [Real.dist_eq]
  change |v t x - v t₀ x₀| < ε
  have htri1 := abs_sub_le (v t x) (kolmogorovExpectationSolution A g₀ g₁ t x) (v t₀ x₀)
  have htri2 := abs_sub_le (kolmogorovExpectationSolution A g₀ g₁ t x)
    (kolmogorovExpectationSolution A g₀ g₁ t₀ x₀) (v t₀ x₀)
  linarith

end ApproximationAndConvergence

end ProbabilityTheory
