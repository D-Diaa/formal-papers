module

public import PaperLib.Probability.OptimalStopping.SnellProphet.ExtremalStoppingRules
public import PaperLib.Probability.Martingale.Transform.Basic

import PaperLib.Statistics.Sequential.Ville
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Process.StoppedValue
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Discrete Doob Decomposition, Snell Envelope Optimal Stopping, and Azuma–Freedman Bounds

This module develops a unified discrete-time martingale toolkit:

1. **Discrete Doob decomposition and bounded optional sampling**: `IsDoobDecomposition`,
   `doobMartingale`, existence/uniqueness `doobDecomposition_uniquePredictableComp`, bounded
   optional sampling (`martingale_optionalSampling_bounded`,
   `submartingale_optionalSampling_bounded`, `supermartingale_optionalSampling_bounded`), and
   `stopped_doobDecomposition_integral_eq`.
2. **Snell envelope and optimal stopping**: `snellEnvelope_minimalSupermartingale_optStop` unifying
   backward DP recursion, domination, supermartingale property, Snell minimality, Doob decomposition
   `U_stop = M - A`, admissibility, stopped martingale property, and optimality of
   `firstOptimalStoppingTime`, plus `snellEnvelope_isOptimalStopping_iff` and
   `snellEnvelope_isOptimalStopping_zero_iff`.
3. **Azuma–Hoeffding and Freedman concentration**: `supermartingale_freedmanExpProcess`,
   Ville-based anytime and finite-horizon supermartingale and martingale Freedman bounds,
   finite-horizon Azuma–Hoeffding bounds, and the unified
   `azumaFreedman_predictableVariance_tail`.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory ProbabilityTheory.SnellProphet
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace PaperLib.Probability.DoobSnell

/-! ### Section 1: Discrete Doob Decomposition and Bounded Optional Sampling -/

section DoobDecomposition

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `(M, A)` is a discrete-time Doob decomposition of `X` with respect to
`(ℱ, μ)`: `M` is a zero-initialized martingale, `A` is integrable, zero-initialized, and strongly
predictable (`n ↦ A (n + 1)` is `ℱ`-adapted), and `X n = X 0 + M n + A n` almost everywhere. -/
def IsDoobDecomposition (X M A : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) : Prop :=
  Martingale M ℱ μ ∧ (M 0 =ᵐ[μ] 0) ∧ StronglyAdapted ℱ (fun n ↦ A (n + 1)) ∧
    (A 0 =ᵐ[μ] 0) ∧ (∀ n, Integrable (A n) μ) ∧
    (∀ n, X n =ᵐ[μ] fun ω ↦ X 0 ω + M n ω + A n ω)

/-- Definitional equality for `IsDoobDecomposition`. -/
theorem isDoobDecomposition_def (X M A : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    IsDoobDecomposition X M A ℱ μ =
      (Martingale M ℱ μ ∧ (M 0 =ᵐ[μ] 0) ∧ StronglyAdapted ℱ (fun n ↦ A (n + 1)) ∧
        (A 0 =ᵐ[μ] 0) ∧ (∀ n, Integrable (A n) μ) ∧
        (∀ n, X n =ᵐ[μ] fun ω ↦ X 0 ω + M n ω + A n ω)) := by rfl

/-- Characterization of `IsDoobDecomposition` by its six defining properties. -/
theorem isDoobDecomposition_iff {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω} :
    IsDoobDecomposition X M A ℱ μ ↔
      Martingale M ℱ μ ∧ (M 0 =ᵐ[μ] 0) ∧ StronglyAdapted ℱ (fun n ↦ A (n + 1)) ∧
        (A 0 =ᵐ[μ] 0) ∧ (∀ n, Integrable (A n) μ) ∧
        (∀ n, X n =ᵐ[μ] fun ω ↦ X 0 ω + M n ω + A n ω) := by rfl

/-- Projection: the martingale component of a Doob decomposition is an `(ℱ, μ)`-martingale. -/
theorem IsDoobDecomposition.martingale {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (h : IsDoobDecomposition X M A ℱ μ) : Martingale M ℱ μ := h.1

/-- Projection: the martingale component of a Doob decomposition vanishes a.e. at time `0`. -/
theorem IsDoobDecomposition.martingale_zero_ae {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (h : IsDoobDecomposition X M A ℱ μ) : M 0 =ᵐ[μ] 0 := h.2.1

/-- Projection: the shifted compensator `n ↦ A (n + 1)` is strongly adapted to `ℱ`. -/
theorem IsDoobDecomposition.stronglyAdapted_compensator_succ {X M A : ℕ → Ω → E}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} (h : IsDoobDecomposition X M A ℱ μ) :
    StronglyAdapted ℱ (fun n ↦ A (n + 1)) := h.2.2.1

/-- Projection: the compensator of a Doob decomposition vanishes a.e. at time `0`. -/
theorem IsDoobDecomposition.compensator_zero_ae {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (h : IsDoobDecomposition X M A ℱ μ) : A 0 =ᵐ[μ] 0 := h.2.2.2.1

/-- Projection: the compensator of a Doob decomposition is integrable at every step. -/
theorem IsDoobDecomposition.integrable_compensator {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (h : IsDoobDecomposition X M A ℱ μ) (n : ℕ) : Integrable (A n) μ :=
  h.2.2.2.2.1 n

/-- Projection: `X n` equals `X 0 + M n + A n` almost everywhere for every `n`. -/
theorem IsDoobDecomposition.ae_eq_add {X M A : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (h : IsDoobDecomposition X M A ℱ μ) (n : ℕ) :
    X n =ᵐ[μ] fun ω ↦ X 0 ω + M n ω + A n ω := h.2.2.2.2.2 n

/-- The canonical zero-initialized Doob martingale part `M_n = martingalePart X ℱ μ n - X 0`. -/
noncomputable def doobMartingale (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : E := martingalePart X ℱ μ n ω - X 0 ω

/-- Unapplied definitional equality for `doobMartingale`. -/
theorem doobMartingale_def (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    doobMartingale X ℱ μ = fun n ω ↦ martingalePart X ℱ μ n ω - X 0 ω := by rfl

/-- Pointwise evaluation of `doobMartingale`. -/
@[simp, grind =]
theorem doobMartingale_apply (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) : doobMartingale X ℱ μ n ω = martingalePart X ℱ μ n ω - X 0 ω := by rfl

/-- The canonical Doob martingale vanishes identically at time `0`. -/
@[grind =]
theorem doobMartingale_zero (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) (ω : Ω) :
    doobMartingale X ℱ μ 0 ω = 0 := by simp [doobMartingale_apply, martingalePart_zero]

/-- Function-level vanishing of `doobMartingale` at time `0`. -/
theorem doobMartingale_zero_fun (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω) :
    doobMartingale X ℱ μ 0 = 0 := funext (doobMartingale_zero X ℱ μ)

/-- Pointwise Doob decomposition identity `X_0 + M_n + A_n = X_n`. -/
theorem doobMartingale_add_predictablePart (X : ℕ → Ω → E) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (n : ℕ) (ω : Ω) :
    X 0 ω + doobMartingale X ℱ μ n ω + predictablePart X ℱ μ n ω = X n ω := by
  have hsum := congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
  simp only [Pi.add_apply] at hsum
  simp only [doobMartingale_apply, add_sub_cancel, hsum]

/-- `doobMartingale X ℱ μ` is strongly adapted whenever `X` is strongly adapted. -/
theorem stronglyAdapted_doobMartingale {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (hX : StronglyAdapted ℱ X) : StronglyAdapted ℱ (doobMartingale X ℱ μ) := fun n ↦
  (stronglyAdapted_martingalePart hX n).sub ((hX 0).mono (ℱ.mono (Nat.zero_le n)))

/-- `doobMartingale X ℱ μ n` is integrable whenever each `X k` is integrable. -/
theorem integrable_doobMartingale [CompleteSpace E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (hX_int : ∀ k, Integrable (X k) μ) (n : ℕ) :
    Integrable (doobMartingale X ℱ μ n) μ :=
  (integrable_martingalePart hX_int n).sub (hX_int 0)

/-- `doobMartingale X ℱ μ` is an `(ℱ, μ)`-martingale for any adapted integrable process `X`. -/
theorem martingale_doobMartingale [CompleteSpace E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X)
    (hX_int : ∀ k, Integrable (X k) μ) : Martingale (doobMartingale X ℱ μ) ℱ μ := by
  have hC : Martingale (fun _ ↦ X 0) ℱ μ :=
    ⟨fun n ↦ (hX 0).mono (ℱ.mono (Nat.zero_le n)), fun i _ _ ↦ EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (ℱ.le i) ((hX 0).mono (ℱ.mono (Nat.zero_le i))) (hX_int 0))⟩
  exact (martingale_martingalePart hX hX_int).sub hC

/-- `predictablePart X ℱ μ n` is integrable whenever each `X k` is integrable. -/
theorem integrable_predictablePart [CompleteSpace E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} (hX_int : ∀ k, Integrable (X k) μ) (n : ℕ) :
    Integrable (predictablePart X ℱ μ n) μ := by
  have h : predictablePart X ℱ μ n = fun ω ↦ X n ω - martingalePart X ℱ μ n ω := funext fun ω ↦ by
    have hsum := congrFun (congrFun (martingalePart_add_predictablePart ℱ μ X) n) ω
    simp only [Pi.add_apply] at hsum
    exact eq_sub_of_add_eq' hsum
  rw [h]
  exact (hX_int n).sub (integrable_martingalePart hX_int n)

/-- The canonical pair `(doobMartingale X ℱ μ, predictablePart X ℱ μ)` satisfies
`IsDoobDecomposition X _ _ ℱ μ`. -/
theorem isDoobDecomposition_canonical [CompleteSpace E] {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] (hX : StronglyAdapted ℱ X)
    (hX_int : ∀ k, Integrable (X k) μ) :
    IsDoobDecomposition X (doobMartingale X ℱ μ) (predictablePart X ℱ μ) ℱ μ :=
  ⟨martingale_doobMartingale hX hX_int, EventuallyEq.of_eq (doobMartingale_zero_fun X ℱ μ),
    stronglyAdapted_predictablePart, EventuallyEq.of_eq predictablePart_zero,
    integrable_predictablePart hX_int, fun n ↦
    Filter.Eventually.of_forall fun ω ↦ (doobMartingale_add_predictablePart X ℱ μ n ω).symm⟩

/-- Almost-sure uniqueness of the discrete Doob decomposition for any Banach-space-valued
process `X`. -/
theorem doobDecomposition_unique_ae [CompleteSpace E] {X M' A' : ℕ → Ω → E} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    (hMA' : IsDoobDecomposition X M' A' ℱ μ) (n : ℕ) :
    M' n =ᵐ[μ] doobMartingale X ℱ μ n ∧ A' n =ᵐ[μ] predictablePart X ℱ μ n := by
  have hA : ∀ k, A' k =ᵐ[μ] predictablePart X ℱ μ k := fun k ↦ by
    induction k with
    | zero => rw [predictablePart_zero]; exact hMA'.compensator_zero_ae
    | succ k ih =>
      have hinc : X (k + 1) - X k =ᵐ[μ] (M' (k + 1) - M' k) + (A' (k + 1) - A' k) := by
        filter_upwards [hMA'.ae_eq_add (k + 1), hMA'.ae_eq_add k] with ω h1 h0
        simp only [Pi.sub_apply, Pi.add_apply, h1, h0]; abel
      have hce_inc : μ[X (k + 1) - X k | ℱ k] =ᵐ[μ]
          μ[M' (k + 1) - M' k | ℱ k] + μ[A' (k + 1) - A' k | ℱ k] :=
        (condExp_congr_ae hinc).trans (condExp_add
          ((hMA'.martingale.integrable (k + 1)).sub (hMA'.martingale.integrable k))
          ((hMA'.integrable_compensator (k + 1)).sub (hMA'.integrable_compensator k)) (ℱ k))
      have hce_M' : μ[M' (k + 1) - M' k | ℱ k] =ᵐ[μ] 0 := by
        have hsub := condExp_sub (hMA'.martingale.integrable (k + 1))
          (hMA'.martingale.integrable k) (ℱ k)
        have hm0 : μ[M' k | ℱ k] =ᵐ[μ] M' k := EventuallyEq.of_eq (condExp_of_stronglyMeasurable
          (ℱ.le k) (hMA'.martingale.stronglyAdapted k) (hMA'.martingale.integrable k))
        filter_upwards [hsub, hMA'.martingale.condExp_ae_eq (Nat.le_succ k), hm0] with ω hs h1 h0
        simp only [Pi.sub_apply, Pi.zero_apply, hs, h1, h0, sub_self]
      have hce_A' : μ[A' (k + 1) - A' k | ℱ k] =ᵐ[μ] A' (k + 1) - A' k := by
        cases k with
        | zero =>
          have h0 : A' 1 - A' 0 =ᵐ[μ] A' 1 := by
            filter_upwards [hMA'.compensator_zero_ae] with ω hω
            simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢; rw [hω, sub_zero]
          exact (condExp_congr_ae h0).trans ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable
            (ℱ.le 0) (hMA'.stronglyAdapted_compensator_succ 0)
            (hMA'.integrable_compensator 1))).trans h0.symm)
        | succ m =>
          exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le (m + 1))
            ((hMA'.stronglyAdapted_compensator_succ (m + 1)).sub
              ((hMA'.stronglyAdapted_compensator_succ m).mono (ℱ.mono (Nat.le_succ m))))
            ((hMA'.integrable_compensator (m + 2)).sub (hMA'.integrable_compensator (m + 1))))
      have hstep : A' (k + 1) - A' k =ᵐ[μ] μ[X (k + 1) - X k | ℱ k] := by
        filter_upwards [hce_inc, hce_M', hce_A'] with ω h1 h2 h3
        simp only [Pi.add_apply, Pi.zero_apply] at h1 h2; rw [h1, h2, zero_add, h3]
      rw [predictablePart_add_one]
      filter_upwards [ih, hstep] with ω hih hs
      simp only [Pi.add_apply, Pi.sub_apply] at hs ⊢; rw [← hih, ← hs, add_sub_cancel]
  have hMn : M' n =ᵐ[μ] doobMartingale X ℱ μ n := by
    filter_upwards [hMA'.ae_eq_add n, hA n] with ω hXω hAω
    have h1 : X 0 ω + M' n ω + A' n ω = X 0 ω + doobMartingale X ℱ μ n ω + A' n ω := by
      rw [← hXω, ← doobMartingale_add_predictablePart X ℱ μ n ω, hAω]
    exact add_left_cancel (add_right_cancel h1)
  exact ⟨hMn, hA n⟩

/-- **Discrete Doob Decomposition Theorem**: for every `(ℱ, μ)`-submartingale `X`, the canonical
pair `(M, A) = (doobMartingale X ℱ μ, predictablePart X ℱ μ)` satisfies `M 0 = 0`, `A 0 = 0`,
`Martingale M ℱ μ`, `IsStronglyPredictable ℱ A`, pointwise `X n = X 0 + M n + A n`, a.e.
monotone nondecreasing and nonnegative paths of `A`, and a.s. uniqueness among all Doob
decompositions `(M', A')`. -/
theorem doobDecomposition_uniquePredictableComp
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [PartialOrder E] [IsOrderedAddMonoid E]
    {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    (hX : Submartingale X ℱ μ) :
    let M := doobMartingale X ℱ μ
    let A := predictablePart X ℱ μ
    M 0 = 0 ∧ A 0 = 0 ∧ Martingale M ℱ μ ∧ IsStronglyPredictable ℱ A ∧
      (∀ n ω, X n ω = X 0 ω + M n ω + A n ω) ∧
      (∀ᵐ ω ∂μ, Monotone (A · ω)) ∧ (∀ᵐ ω ∂μ, ∀ n, 0 ≤ A n ω) ∧
      (∀ M' A', IsDoobDecomposition X M' A' ℱ μ →
        ∀ n, M' n =ᵐ[μ] M n ∧ A' n =ᵐ[μ] A n) :=
  ⟨doobMartingale_zero_fun X ℱ μ, predictablePart_zero,
    martingale_doobMartingale hX.stronglyAdapted hX.integrable,
    isPredictable_predictablePart,
    fun n ω ↦ (doobMartingale_add_predictablePart X ℱ μ n ω).symm,
    hX.monotone_predictablePart, hX.predictablePart_nonneg,
    fun _ _ hMA' n ↦ doobDecomposition_unique_ae hMA' n⟩

/-! #### Bounded Optional Sampling -/

/-- Bounded optional sampling theorem for martingales: for stopping times `σ ≤ τ ≤ N`,
`μ[M_τ | ℱ_σ] =ᵐ[μ] M_σ` and `∫ M_τ = ∫ M_σ`. -/
theorem martingale_optionalSampling_bounded [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {M : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : σ ≤ τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue M τ | hσ.measurableSpace] =ᵐ[μ] stoppedValue M σ ∧
      ∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, stoppedValue M σ ω ∂μ := by
  have hcond := hM.stoppedValue_min_ae_eq_condExp hτ hσ hτN
  rw [show (fun ω ↦ min (σ ω) (τ ω)) = σ from funext fun ω ↦ min_eq_left (hστ ω)] at hcond
  exact ⟨hcond.symm, (hM.expected_stoppedValue_eq hσ hτ hστ hτN).symm⟩

omit [NormedSpace ℝ E] in
/-- Integrability of `stoppedValue X τ` for any integrable process `X` and bounded stopping time. -/
private lemma integrable_stoppedValue_of_le {X : ℕ → Ω → E} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    (hX_int : ∀ k, Integrable (X k) μ) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hτN : ∀ ω, τ ω ≤ (N : WithTop ℕ)) : Integrable (stoppedValue X τ) μ := by
  have hdecomp : stoppedValue X τ =
      ∑ k ∈ Finset.range (N + 1), {ω | τ ω = (k : WithTop ℕ)}.indicator (X k) := by
    funext ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτN ω) with m hm
    rw [Finset.sum_apply, Finset.sum_eq_single m]
    · simp [stoppedValue_of_eq hm.symm, Set.indicator_of_mem, hm.symm]
    · intro k _ hkm
      have hne : τ ω ≠ (k : WithTop ℕ) := by
        rw [← hm]; exact fun h ↦ hkm (WithTop.coe_injective h).symm
      simp [Set.indicator_of_notMem, hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
        (WithTop.coe_le_coe.mp (hm ▸ hτN ω)))) hnot
  rw [hdecomp]
  have hsum_int : ∀ s : Finset ℕ,
      Integrable (∑ k ∈ s, {ω | τ ω = (k : WithTop ℕ)}.indicator (X k)) μ := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hX_int a).indicator (ℱ.le a _ (hτ.measurableSet_eq a))).add ih
  exact hsum_int (Finset.range (N + 1))

/-- Stopped Doob decomposition integral identity: for any adapted integrable process `X` and
bounded stopping times `σ ≤ τ ≤ N`, `∫ X_τ - ∫ X_σ = ∫ (A_τ - A_σ)`. -/
theorem stopped_doobDecomposition_integral_eq [CompleteSpace E] {X : ℕ → Ω → E}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    (hX : StronglyAdapted ℱ X) (hX_int : ∀ k, Integrable (X k) μ)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : σ ≤ τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, stoppedValue X τ ω ∂μ - ∫ ω, stoppedValue X σ ω ∂μ =
      ∫ ω, (stoppedValue (predictablePart X ℱ μ) τ ω -
        stoppedValue (predictablePart X ℱ μ) σ ω) ∂μ := by
  have hσN : ∀ ω, σ ω ≤ (N : WithTop ℕ) := fun ω ↦ (hστ ω).trans (hτN ω)
  have hM := martingale_doobMartingale hX hX_int
  have hM_eq := (hM.expected_stoppedValue_eq hσ hτ hστ hτN).symm
  have hMτ_int := integrable_stoppedValue_of_le hM.integrable hτ hτN
  have hMσ_int := integrable_stoppedValue_of_le hM.integrable hσ hσN
  have hAτ_int := integrable_stoppedValue_of_le (integrable_predictablePart (ℱ := ℱ) hX_int) hτ hτN
  have hAσ_int := integrable_stoppedValue_of_le (integrable_predictablePart (ℱ := ℱ) hX_int) hσ hσN
  have hdiff : ∀ ω, stoppedValue X τ ω - stoppedValue X σ ω =
      (stoppedValue (doobMartingale X ℱ μ) τ ω - stoppedValue (doobMartingale X ℱ μ) σ ω) +
      (stoppedValue (predictablePart X ℱ μ) τ ω - stoppedValue (predictablePart X ℱ μ) σ ω) := by
    intro ω
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτN ω) with k hk
    lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω) with j hj
    rw [stoppedValue_of_eq hk.symm, stoppedValue_of_eq hj.symm, stoppedValue_of_eq hk.symm,
      stoppedValue_of_eq hj.symm, stoppedValue_of_eq hk.symm, stoppedValue_of_eq hj.symm,
      ← doobMartingale_add_predictablePart X ℱ μ k ω,
      ← doobMartingale_add_predictablePart X ℱ μ j ω]; abel
  rw [← integral_sub (integrable_stoppedValue_of_le hX_int hτ hτN)
    (integrable_stoppedValue_of_le hX_int hσ hσN)]
  simp_rw [hdiff]
  have hadd := integral_add (hMτ_int.sub hMσ_int) (hAτ_int.sub hAσ_int)
  simp only [Pi.sub_apply] at hadd
  rw [hadd, integral_sub hMτ_int hMσ_int, hM_eq, sub_self, zero_add]

/-- Bounded optional sampling theorem for real-valued submartingales: for stopping times
`σ ≤ τ ≤ N`, `X_σ ≤ᵐ[μ] μ[X_τ | ℱ_σ]` and `∫ X_σ ≤ ∫ X_τ`. -/
theorem submartingale_optionalSampling_bounded {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] (hX : Submartingale X ℱ μ)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : σ ≤ τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    stoppedValue X σ ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] ∧
      ∫ ω, stoppedValue X σ ω ∂μ ≤ ∫ ω, stoppedValue X τ ω ∂μ := by
  have hσN : ∀ ω, σ ω ≤ (N : WithTop ℕ) := fun ω ↦ (hστ ω).trans (hτN ω)
  have hM := martingale_doobMartingale hX.stronglyAdapted hX.integrable
  have hXτ_int := integrable_stoppedValue_of_le hX.integrable hτ hτN
  have hXσ_int := integrable_stoppedValue_of_le hX.integrable hσ hσN
  have hMτ_int := integrable_stoppedValue_of_le hM.integrable hτ hτN
  have hMσ_int := integrable_stoppedValue_of_le hM.integrable hσ hσN
  have hAτ_int :=
    integrable_stoppedValue_of_le (integrable_predictablePart (ℱ := ℱ) hX.integrable) hτ hτN
  have hAσ_int :=
    integrable_stoppedValue_of_le (integrable_predictablePart (ℱ := ℱ) hX.integrable) hσ hσN
  have hA_diff_nn :
      0 ≤ᵐ[μ] stoppedValue (predictablePart X ℱ μ) τ - stoppedValue (predictablePart X ℱ μ) σ := by
    filter_upwards [hX.monotone_predictablePart] with ω hmono
    lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτN ω) with k hk
    lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω) with j hj
    simp only [Pi.sub_apply, Pi.zero_apply, stoppedValue_of_eq hk.symm, stoppedValue_of_eq hj.symm]
    exact sub_nonneg.mpr (hmono (WithTop.coe_le_coe.mp (by rw [hj, hk]; exact hστ ω)))
  have hdiff_eq : stoppedValue X τ - stoppedValue X σ =
      (stoppedValue (doobMartingale X ℱ μ) τ - stoppedValue (doobMartingale X ℱ μ) σ) +
      (stoppedValue (predictablePart X ℱ μ) τ - stoppedValue (predictablePart X ℱ μ) σ) :=
    funext fun ω ↦ by
      lift τ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hτN ω) with k hk
      lift σ ω to ℕ using ne_top_of_le_ne_top WithTop.coe_ne_top (hσN ω) with j hj
      simp only [Pi.add_apply, Pi.sub_apply, stoppedValue_of_eq hk.symm, stoppedValue_of_eq hj.symm,
        ← doobMartingale_add_predictablePart X ℱ μ k ω,
        ← doobMartingale_add_predictablePart X ℱ μ j ω]; ring
  have hce_M : μ[stoppedValue (doobMartingale X ℱ μ) τ - stoppedValue (doobMartingale X ℱ μ) σ |
      hσ.measurableSpace] =ᵐ[μ] 0 := by
    have hMσ_m := hM.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hσ
      (Set.to_countable _)
    have hmσ : μ[stoppedValue (doobMartingale X ℱ μ) σ | hσ.measurableSpace] =ᵐ[μ]
        stoppedValue (doobMartingale X ℱ μ) σ :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hσ.measurableSpace_le hMσ_m hMσ_int)
    filter_upwards [condExp_sub hMτ_int hMσ_int hσ.measurableSpace,
      (martingale_optionalSampling_bounded hM hσ hτ hστ hτN).1, hmσ] with ω hs h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2 ⊢; rw [hs, h1, h2, sub_self]
  have hce_diff : 0 ≤ᵐ[μ] μ[stoppedValue X τ - stoppedValue X σ | hσ.measurableSpace] := by
    rw [hdiff_eq]
    have hA_ce : 0 ≤ᵐ[μ] μ[stoppedValue (predictablePart X ℱ μ) τ -
        stoppedValue (predictablePart X ℱ μ) σ | hσ.measurableSpace] := condExp_nonneg hA_diff_nn
    filter_upwards [condExp_add (hMτ_int.sub hMσ_int) (hAτ_int.sub hAσ_int) hσ.measurableSpace,
      hce_M, hA_ce] with ω ha hm hAn
    simp only [Pi.add_apply, Pi.zero_apply] at ha hm hAn ⊢; rw [ha, hm, zero_add]; exact hAn
  have hXσ_m := hX.stronglyAdapted.stronglyMeasurable_stoppedValue_of_countable_range hσ
    (Set.to_countable _)
  have hce : stoppedValue X σ ≤ᵐ[μ] μ[stoppedValue X τ | hσ.measurableSpace] := by
    have hxσ : μ[stoppedValue X σ | hσ.measurableSpace] =ᵐ[μ] stoppedValue X σ :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hσ.measurableSpace_le hXσ_m hXσ_int)
    filter_upwards [hce_diff, condExp_sub hXτ_int hXσ_int hσ.measurableSpace, hxσ] with ω hnn hs h2
    simp only [Pi.sub_apply, Pi.zero_apply] at hnn hs h2 ⊢; rw [hs, h2] at hnn
    exact sub_nonneg.mp hnn
  have hint_eq :=
    stopped_doobDecomposition_integral_eq hX.stronglyAdapted hX.integrable hσ hτ hστ hτN
  have hint_nn : 0 ≤ ∫ ω, (stoppedValue (predictablePart X ℱ μ) τ ω -
      stoppedValue (predictablePart X ℱ μ) σ ω) ∂μ := integral_nonneg_of_ae hA_diff_nn
  exact ⟨hce, by linarith⟩

/-- Bounded optional sampling theorem for real-valued supermartingales: for stopping times
`σ ≤ τ ≤ N`, `μ[X_τ | ℱ_σ] ≤ᵐ[μ] X_σ` and `∫ X_τ ≤ ∫ X_σ`. -/
theorem supermartingale_optionalSampling_bounded {X : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ] (hX : Supermartingale X ℱ μ)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hστ : σ ≤ τ) {N : ℕ} (hτN : ∀ ω, τ ω ≤ (N : WithTop ℕ)) :
    μ[stoppedValue X τ | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X σ ∧
      ∫ ω, stoppedValue X τ ω ∂μ ≤ ∫ ω, stoppedValue X σ ω ∂μ := by
  have hneg := submartingale_optionalSampling_bounded hX.neg hσ hτ hστ hτN
  have hsn : ∀ ρ : Ω → WithTop ℕ, stoppedValue (-X) ρ = -stoppedValue X ρ :=
    fun ρ ↦ funext fun ω ↦ by simp [stoppedValue]
  rw [hsn σ, hsn τ] at hneg
  refine ⟨?_, ?_⟩
  · filter_upwards [hneg.1, condExp_neg (stoppedValue X τ) hσ.measurableSpace] with ω hle hn
    simp only [Pi.neg_apply] at hle hn; linarith
  · have hle := hneg.2
    simp only [Pi.neg_apply, integral_neg] at hle
    linarith

end DoobDecomposition

/-! ### Section 2: Snell Envelope and Optimal Stopping -/

section SnellOptimalStopping

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- **Unified Snell Envelope and Optimal Stopping Theorem**: for any finite horizon `N`, starting
time `n ≤ N`, and adapted integrable reward process `Z`, the Snell envelope `U = snellEnvelope`,
its horizon-stopped process `U_stop = snellStopped`, its Doob decomposition `(M^U, A^U)`, and
`τ* = firstOptimalStoppingTime` satisfy backward DP recursion, reward domination, supermartingale
property, Snell minimality, Doob decomposition, admissibility, optimality, and the stopped
martingale property up to the `[0, N]` minimal optimal stopping time. -/
theorem snellEnvelope_minimalSupermartingale_optStop
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N n : ℕ} (hnN : n ≤ N)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    let U := snellEnvelope Z ℱ μ N
    let U_stop := snellStopped Z ℱ μ N
    let M := snellMartingalePart Z ℱ μ N
    let A := snellCompensator Z ℱ μ N
    let τStar := firstOptimalStoppingTime Z ℱ μ N n
    (∀ ω, U N ω = Z N ω) ∧
      (∀ k < N, ∀ ω, U k ω = max (Z k ω) (μ[U (k + 1) | ℱ k] ω)) ∧
      (∀ k ≤ N, ∀ ω, Z k ω ≤ U k ω) ∧
      Supermartingale (stoppedProcess U (fun _ ↦ (N : WithTop ℕ))) ℱ μ ∧
      (∀ Y : ℕ → Ω → ℝ, Supermartingale Y ℱ μ → (∀ k ≤ N, Z k ≤ᵐ[μ] Y k) →
        ∀ k ≤ N, U k ≤ᵐ[μ] Y k) ∧
      (Martingale M ℱ μ ∧ IsStronglyPredictable ℱ A ∧
        (∀ ω, Monotone (fun k ↦ A k ω)) ∧ (∀ k ω, 0 ≤ A k ω) ∧
        (∀ ω, A 0 ω = 0) ∧ (∀ k ω, U_stop k ω = M k ω - A k ω)) ∧
      IsAdmissibleStoppingTime ℱ n N τStar ∧
      (∀ ω, stoppedValue U τStar ω = stoppedValue Z τStar ω) ∧
      (μ[stoppedValue Z τStar | ℱ n] =ᵐ[μ] U n) ∧
      IsGreatest ((fun τ ↦ ∫ ω, stoppedValue Z τ ω ∂μ) ''
        {τ | IsAdmissibleStoppingTime ℱ n N τ}) (∫ ω, stoppedValue Z τStar ω ∂μ) ∧
      Martingale (stoppedProcess U_stop (firstOptimalStoppingTime Z ℱ μ N 0)) ℱ μ := by
  dsimp only
  refine ⟨fun ω ↦ snellEnvelope_self Z ℱ μ N ω,
    fun k hk ω ↦ snellEnvelope_of_lt Z ℱ μ hk ω,
    fun k hk ω ↦ ?_,
    supermartingale_stoppedProcess_snellEnvelope hZ_meas hZ_int,
    fun Y hY hZY k hk ↦ snellEnvelope_ae_le_of_supermartingale hZ_int hY hZY hk,
    ⟨martingale_snellMartingalePart hZ_meas hZ_int,
      isStronglyPredictable_snellCompensator hZ_meas,
      monotone_snellCompensator Z ℱ μ N, snellCompensator_nonneg Z ℱ μ N,
      snellCompensator_zero Z ℱ μ N, snellStopped_eq_sub_compensator Z ℱ μ N⟩,
    isAdmissibleStoppingTime_firstOptimalStoppingTime hnN hZ_meas,
    stoppedValue_snellEnvelope_firstOptimalStoppingTime Z ℱ μ hnN,
    condExp_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int,
    integral_snellEnvelope_eq_stoppedValue_firstOptimalStoppingTime hnN hZ_meas hZ_int ▸
      isGreatest_integral_stoppedValue hnN hZ_meas hZ_int, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [snellEnvelope_self]
    · rw [snellEnvelope_of_lt Z ℱ μ hlt]; exact le_max_left _ _
  · rw [← minimalOptStopping_eq_firstOptimalStoppingTime]
    exact snell_stopped_isMartingale_upTo_minOpt hZ_meas hZ_int

/-- Characterization of `[n, N]`-optimal stopping times via the Snell envelope and compensator:
an admissible stopping time `σ` on `[n, N]` is optimal if and only if `Z_σ = U_σ` almost everywhere
and the Snell compensator does not increase between `n` and `σ`. -/
theorem snellEnvelope_isOptimalStopping_iff
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {n N : ℕ} {σ : Ω → WithTop ℕ}
    (hnN : n ≤ N) (hσ : IsAdmissibleStoppingTime ℱ n N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ n N σ ↔
      (stoppedValue Z σ =ᵐ[μ] stoppedValue (snellEnvelope Z ℱ μ N) σ) ∧
        (stoppedValue (snellCompensator Z ℱ μ N) σ =ᵐ[μ] snellCompensator Z ℱ μ N n) := by
  refine ⟨fun hopt ↦ ⟨hopt.stoppedValue_ae_eq_snellEnvelope hnN hZ_meas hZ_int,
    hopt.snellCompensator_stoppedValue_ae_eq hnN hZ_meas hZ_int⟩, fun ⟨hZU, hA⟩ ↦ ?_⟩
  rw [isOptimalStopping_iff_integral_eq_snellEnvelope hnN hσ hZ_meas hZ_int]
  have hbal := integral_stoppedValue_snellEnvelope_add_compensator_eq hnN hσ hZ_meas hZ_int
  have hA0 : (fun ω ↦ stoppedValue (snellCompensator Z ℱ μ N) σ ω -
      snellCompensator Z ℱ μ N n ω) =ᵐ[μ] 0 := hA.mono fun ω hω ↦ by simp [hω]
  have hA_int0 : ∫ ω, (stoppedValue (snellCompensator Z ℱ μ N) σ ω -
      snellCompensator Z ℱ μ N n ω) ∂μ = 0 := by rw [integral_congr_ae hA0]; simp
  rw [hA_int0, add_zero] at hbal
  exact (integral_congr_ae hZU).trans hbal

/-- Characterization of `[0, N]`-optimal stopping times via the stopped-martingale property of the
horizon-stopped Snell envelope `U_stop`. -/
theorem snellEnvelope_isOptimalStopping_zero_iff
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [SigmaFiniteFiltration μ ℱ]
    {Z : ℕ → Ω → ℝ} {N : ℕ} {σ : Ω → WithTop ℕ}
    (hσ : IsAdmissibleStoppingTime ℱ 0 N σ)
    (hZ_meas : ∀ k ≤ N, StronglyMeasurable[ℱ k] (Z k))
    (hZ_int : ∀ k ≤ N, Integrable (Z k) μ) :
    IsOptimalStopping Z ℱ μ 0 N σ ↔
      (stoppedValue Z σ =ᵐ[μ] stoppedValue (snellEnvelope Z ℱ μ N) σ) ∧
        Martingale (stoppedProcess (snellStopped Z ℱ μ N) σ) ℱ μ := by
  rw [isOptimalStopping_iff_between_and_martingale hσ hZ_meas hZ_int]
  refine ⟨fun ⟨hZU, _, hM⟩ ↦ ⟨hZU, hM⟩, fun ⟨hZU, hM⟩ ↦ ?_⟩
  have hopt : IsOptimalStopping Z ℱ μ 0 N σ := by
    rw [isOptimalStopping_iff_integral_eq_snellEnvelope (Nat.zero_le N) hσ hZ_meas hZ_int]
    have h0 : stoppedValue (snellStopped Z ℱ μ N) σ = stoppedValue (snellEnvelope Z ℱ μ N) σ :=
      funext (stoppedValue_snellStopped_eq hσ.2.2)
    have hN : stoppedProcess (snellStopped Z ℱ μ N) σ N =
        stoppedValue (snellStopped Z ℱ μ N) σ :=
      funext fun ω ↦ stoppedProcess_eq_of_ge (hσ.2.2 ω)
    have hM0 : stoppedProcess (snellStopped Z ℱ μ N) σ 0 = snellEnvelope Z ℱ μ N 0 :=
      funext fun ω ↦ by
        rw [stoppedProcess_eq_of_le (i := 0) (hσ.2.1 ω), snellStopped_of_le Z ℱ μ (Nat.zero_le N)]
    have hint := hM.setIntegral_eq (Nat.zero_le N) MeasurableSet.univ
    simp only [Measure.restrict_univ, hN, hM0, h0] at hint
    exact (integral_congr_ae hZU).trans hint.symm
  exact ⟨hZU, hopt.ae_between_minOpt_maxOpt (Nat.zero_le N) hZ_meas hZ_int, hM⟩

end SnellOptimalStopping

/-! ### Section 3: Azuma–Hoeffding and Freedman Exponential Tail Inequalities -/

section AzumaFreedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Private Bennett–Freedman quadratic cumulant envelope `ψ_b(θ) = θ² / (2 (1 - θ b / 3))`. -/
private noncomputable def freedmanCumulant (b θ : ℝ) : ℝ := θ ^ 2 / (2 * (1 - θ * b / 3))

/-- Pointwise evaluation of `freedmanCumulant`. -/
private theorem freedmanCumulant_apply (b θ : ℝ) :
    freedmanCumulant b θ = θ ^ 2 / (2 * (1 - θ * b / 3)) := by rfl

/-- `freedmanCumulant b θ` is nonnegative whenever `θ * b < 3`. -/
private theorem freedmanCumulant_nonneg {b θ : ℝ} (hθb : θ * b < 3) :
    0 ≤ freedmanCumulant b θ :=
  div_nonneg (sq_nonneg θ) (by linarith)

/-- Private Freedman exponential process `E_n = exp(θ M_n - freedmanCumulant b θ * ⟨M⟩_n)`. -/
private noncomputable def freedmanExpProcess (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω)

/-- Pointwise evaluation of `freedmanExpProcess`. -/
private theorem freedmanExpProcess_apply (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (n : ℕ) (ω : Ω) :
    freedmanExpProcess M ℱ μ b θ n ω =
      Real.exp (θ * M n ω - freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω) := by rfl

/-- Evaluation of `freedmanExpProcess` at time `0`. -/
private theorem freedmanExpProcess_zero (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (ω : Ω) : freedmanExpProcess M ℱ μ b θ 0 ω = Real.exp (θ * M 0 ω) := by
  simp [freedmanExpProcess_apply, predictableQuadVariation_zero]

/-- `freedmanExpProcess` is strictly positive everywhere. -/
private theorem freedmanExpProcess_pos (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (n : ℕ) (ω : Ω) : 0 < freedmanExpProcess M ℱ μ b θ n ω := Real.exp_pos _

/-- `freedmanExpProcess` is nonnegative everywhere. -/
private theorem freedmanExpProcess_nonneg (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (n : ℕ) (ω : Ω) : 0 ≤ freedmanExpProcess M ℱ μ b θ n ω :=
  (freedmanExpProcess_pos M ℱ μ b θ n ω).le

/-- One-step multiplicative recursion for `freedmanExpProcess`. -/
private theorem freedmanExpProcess_succ (M : ℕ → Ω → ℝ) (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (b θ : ℝ) (n : ℕ) (ω : Ω) :
    freedmanExpProcess M ℱ μ b θ (n + 1) ω =
      (freedmanExpProcess M ℱ μ b θ n ω *
        Real.exp (-freedmanCumulant b θ *
          μ[fun ω' ↦ (M (n + 1) ω' - M n ω') ^ 2 | ℱ n] ω)) *
      Real.exp (θ * (M (n + 1) ω - M n ω)) := by
  simp only [freedmanExpProcess_apply, predictableQuadVariation_succ, Real.norm_eq_abs, sq_abs]
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Helper: an adapted integrable process satisfying `μ[f (k + 1) | ℱ k] ≤ᵐ[μ] f k` is a
supermartingale. -/
private lemma supermartingale_of_succ_condExp {f : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [SigmaFiniteFiltration μ ℱ] (hadp : StronglyAdapted ℱ f) (hint : ∀ k, Integrable (f k) μ)
    (hstep : ∀ k, μ[f (k + 1) | ℱ k] ≤ᵐ[μ] f k) : Supermartingale f ℱ μ := by
  refine ⟨hadp, fun i j hij ↦ ?_, hint⟩
  induction j, hij using Nat.le_induction with
  | base => exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le i) (hadp i) (hint i))).le
  | succ m him ih =>
    exact ((ℱ.condExp_condExp (f (m + 1)) him).symm.le.trans
      (condExp_mono integrable_condExp (hint m) (hstep m))).trans ih

/-- Helper: bounded martingale increments are square-integrable on a finite measure space. -/
private lemma integrable_sq_diff_of_bdd {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hM : StronglyAdapted ℱ M) {b : ℝ}
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b) (k : ℕ) :
    Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ := by
  refine Integrable.mono' (integrable_const (b ^ 2))
    ((((hM (k + 1)).mono (ℱ.le (k + 1))).sub ((hM k).mono (ℱ.le k))).pow 2).aestronglyMeasurable ?_
  filter_upwards [hbdd k] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hω 2

/-- **Freedman Exponential Supermartingale Theorem**: for a real-valued supermartingale `M` on a
finite measure space with `M (k + 1) - M k ≤ b` a.e. and square-integrable increments, if
`exp (θ * M 0)` is integrable, `0 ≤ b`, `0 ≤ θ`, and `θ * b < 3`, then the Freedman exponential
process `n, ω ↦ exp (θ * M n ω - (θ ^ 2 / (2 * (1 - θ * b / 3))) * ⟨M⟩_n ω)` is an
`(ℱ, μ)`-supermartingale. -/
theorem supermartingale_freedmanExpProcess {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hM : Supermartingale M ℱ μ) {b θ : ℝ}
    (hb : 0 ≤ b) (hθ : 0 ≤ θ) (hθb : θ * b < 3)
    (hinit : Integrable (fun ω ↦ Real.exp (θ * M 0 ω)) μ)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b)
    (hsq : ∀ k, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ) :
    Supermartingale
      (fun n ω ↦ Real.exp
        (θ * M n ω - (θ ^ 2 / (2 * (1 - θ * b / 3))) * predictableQuadVariation M ℱ μ n ω))
      ℱ μ := by
  change Supermartingale (freedmanExpProcess M ℱ μ b θ) ℱ μ
  have hψ : 0 ≤ freedmanCumulant b θ := freedmanCumulant_nonneg hθb
  have hadp : StronglyAdapted ℱ (freedmanExpProcess M ℱ μ b θ) := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((hM.stronglyAdapted n).const_mul θ).sub
        ((stronglyAdapted_predictableQuadVariation M ℱ μ n).const_mul (freedmanCumulant b θ)))
  have hM_le : ∀ n, ∀ᵐ ω ∂μ, M n ω ≤ M 0 ω + n * b := fun n ↦ by
    induction n with
    | zero => exact Filter.Eventually.of_forall fun ω ↦ by simp
    | succ n ih => filter_upwards [ih, hbdd n] with ω h1 h2; push_cast; linarith
  have hint : ∀ n, Integrable (freedmanExpProcess M ℱ μ b θ n) μ := fun n ↦ by
    refine Integrable.mono' (hinit.const_mul (Real.exp (θ * (n * b))))
      ((hadp n).mono (ℱ.le n)).aestronglyMeasurable ?_
    filter_upwards [hM_le n, ae_nonneg_predictableQuadVariation M ℱ μ] with ω hMn hV
    rw [Real.norm_of_nonneg (freedmanExpProcess_nonneg M ℱ μ b θ n ω), freedmanExpProcess_apply,
      ← Real.exp_add]
    have hVn : 0 ≤ freedmanCumulant b θ * predictableQuadVariation M ℱ μ n ω :=
      mul_nonneg hψ (hV n)
    have hmul : θ * M n ω ≤ θ * (M 0 ω + n * b) := mul_le_mul_of_nonneg_left hMn hθ
    exact Real.exp_le_exp.mpr (by linarith)
  refine supermartingale_of_succ_condExp hadp hint fun n ↦ ?_
  set v : Ω → ℝ := μ[fun ω' ↦ (M (n + 1) ω' - M n ω') ^ 2 | ℱ n]
  set f : Ω → ℝ := fun ω ↦
    freedmanExpProcess M ℱ μ b θ n ω * Real.exp (-freedmanCumulant b θ * v ω)
  set g : Ω → ℝ := fun ω ↦ Real.exp (θ * (M (n + 1) ω - M n ω))
  have hf_meas : StronglyMeasurable[ℱ n] f :=
    (hadp n).mul (Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_condExp.const_mul (-freedmanCumulant b θ)))
  have hg_int : Integrable g μ := by
    refine Integrable.mono' (integrable_const (Real.exp (θ * b)))
      (Real.continuous_exp.comp_stronglyMeasurable
        ((((hM.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1))).sub
          ((hM.stronglyAdapted n).mono (ℱ.le n))).const_mul θ)).aestronglyMeasurable ?_
    filter_upwards [hbdd n] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  have hfg_eq : freedmanExpProcess M ℱ μ b θ (n + 1) = f * g :=
    funext (freedmanExpProcess_succ M ℱ μ b θ n)
  have hpull : μ[freedmanExpProcess M ℱ μ b θ (n + 1) | ℱ n] =ᵐ[μ] f * μ[g | ℱ n] := by
    rw [hfg_eq]; exact condExp_mul_of_stronglyMeasurable_left hf_meas (hfg_eq ▸ hint (n + 1)) hg_int
  have hg_bound : g ≤ᵐ[μ] fun ω ↦
      1 + θ * (M (n + 1) ω - M n ω) + freedmanCumulant b θ * (M (n + 1) ω - M n ω) ^ 2 := by
    filter_upwards [hbdd n] with ω hω
    have hq := Real.exp_le_one_add_add_sq_div_of_le
      (mul_le_mul_of_nonneg_left hω hθ) (mul_nonneg hθ hb) hθb
    have hrew : (θ * (M (n + 1) ω - M n ω)) ^ 2 / (2 * (1 - θ * b / 3)) =
        freedmanCumulant b θ * (M (n + 1) ω - M n ω) ^ 2 := by rw [freedmanCumulant_apply]; ring
    linarith
  have hΔ_int : Integrable (M (n + 1) - M n) μ := (hM.integrable (n + 1)).sub (hM.integrable n)
  have hΔ_ce : μ[M (n + 1) - M n | ℱ n] ≤ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
      hM.condExp_ae_le (Nat.le_succ n), EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n)
        (hM.stronglyAdapted n) (hM.integrable n))] with ω hs h2 h3
    simp only [Pi.sub_apply, Pi.zero_apply] at hs h2 h3 ⊢; rw [hs, h3]; exact sub_nonpos.mpr h2
  have hce_g_le : μ[g | ℱ n] ≤ᵐ[μ] fun ω ↦ 1 + freedmanCumulant b θ * v ω := by
    have h1 := condExp_mono (m := ℱ n) hg_int (((integrable_const (1 : ℝ)).add
      (hΔ_int.const_mul θ)).add ((hsq n).const_mul (freedmanCumulant b θ))) hg_bound
    have hs1 : μ[fun ω ↦ θ * (M (n + 1) - M n) ω | ℱ n] =ᵐ[μ]
        fun ω ↦ θ * μ[M (n + 1) - M n | ℱ n] ω := by
      rw [show (fun ω ↦ θ * (M (n + 1) - M n) ω) = θ • (M (n + 1) - M n) from
        funext fun _ ↦ (smul_eq_mul _ _).symm]
      exact (condExp_smul θ (M (n + 1) - M n) (ℱ n)).mono fun _ hω ↦ hω
    have hs2 : μ[fun ω ↦ freedmanCumulant b θ * (M (n + 1) ω - M n ω) ^ 2 | ℱ n] =ᵐ[μ]
        fun ω ↦ freedmanCumulant b θ * v ω := by
      rw [show (fun ω ↦ freedmanCumulant b θ * (M (n + 1) ω - M n ω) ^ 2) =
          freedmanCumulant b θ • (fun ω ↦ (M (n + 1) ω - M n ω) ^ 2) from
        funext fun _ ↦ (smul_eq_mul _ _).symm]
      exact (condExp_smul (freedmanCumulant b θ) (fun ω ↦ (M (n + 1) ω - M n ω) ^ 2) (ℱ n)).mono
        fun _ hω ↦ hω
    filter_upwards [h1,
      condExp_add ((integrable_const (1 : ℝ)).add (hΔ_int.const_mul θ))
        ((hsq n).const_mul (freedmanCumulant b θ)) (ℱ n),
      condExp_add (integrable_const (1 : ℝ)) (hΔ_int.const_mul θ) (ℱ n),
      hs1, hs2, hΔ_ce] with ω hle ha1 ha0 hsm1 hsm2 hΔ
    simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha0 hΔ
    rw [ha1, ha0, condExp_const (ℱ.le n) (1 : ℝ), hsm1, hsm2] at hle
    have hθΔ : θ * μ[M (n + 1) - M n | ℱ n] ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hΔ
    linarith
  filter_upwards [hpull, hce_g_le] with ω hp hgle
  simp only [Pi.mul_apply] at hp; rw [hp]
  have hf_nn : 0 ≤ f ω := mul_nonneg (freedmanExpProcess_nonneg M ℱ μ b θ n ω) (Real.exp_pos _).le
  have hexp : 1 + freedmanCumulant b θ * v ω ≤ Real.exp (freedmanCumulant b θ * v ω) := by
    linarith [Real.add_one_le_exp (freedmanCumulant b θ * v ω)]
  calc f ω * μ[g | ℱ n] ω ≤ f ω * Real.exp (freedmanCumulant b θ * v ω) :=
        mul_le_mul_of_nonneg_left (hgle.trans hexp) hf_nn
    _ = freedmanExpProcess M ℱ μ b θ n ω *
          (Real.exp (-freedmanCumulant b θ * v ω) * Real.exp (freedmanCumulant b θ * v ω)) := by
        dsimp only [f]; ring
    _ = freedmanExpProcess M ℱ μ b θ n ω := by
        rw [← Real.exp_add, show -freedmanCumulant b θ * v ω + freedmanCumulant b θ * v ω = 0
          by ring, Real.exp_zero, mul_one]

/-- **Anytime-valid One-Sided Supermartingale Freedman Inequality**: for a supermartingale `M`
with `M 0 =ᵐ[μ] 0`, `M (k + 1) - M k ≤ b` a.e., and square-integrable increments,
`μ.real {ω | ∃ n : ℕ, t ≤ M n ω ∧ ⟨M⟩_n(ω) ≤ v} ≤ exp (-t² / (2 (v + b t / 3)))`. -/
theorem supermartingale_freedman_tail_anytime {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Supermartingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b t v : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hv : 0 < v)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b)
    (hsq : ∀ k, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ) :
    μ.real {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  have hden : 0 < v + b * t / 3 := by positivity
  set θ : ℝ := t / (v + b * t / 3)
  have hθ : 0 ≤ θ := div_nonneg ht hden.le
  have hθb : θ * b < 3 := by
    dsimp only [θ]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith
  have hinit_eq : (fun ω ↦ Real.exp (θ * M 0 ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hM0] with ω hω; simp at hω; simp [hω]
  have hsup : Supermartingale (freedmanExpProcess M ℱ μ b θ) ℱ μ :=
    supermartingale_freedmanExpProcess hM hb hθ hθb
      ((integrable_const (1 : ℝ)).congr hinit_eq.symm) hbdd hsq
  have hcalc : θ * t - freedmanCumulant b θ * v = t ^ 2 / (2 * (v + b * t / 3)) := by
    dsimp only [θ]; rw [freedmanCumulant_apply]
    have h1sub : 1 - t / (v + b * t / 3) * b / 3 = v / (v + b * t / 3) := by
      field_simp [hden.ne']; ring
    rw [h1sub]; field_simp [hden.ne', hv.ne']; ring
  set c : ℝ := Real.exp (t ^ 2 / (2 * (v + b * t / 3)))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ⊆
      {ω | ∃ n : ℕ, c ≤ freedmanExpProcess M ℱ μ b θ n ω} := by
    rintro ω ⟨n, hMn, hVn⟩; refine ⟨n, ?_⟩
    rw [freedmanExpProcess_apply]; dsimp only [c]; rw [← hcalc]
    have h1 := mul_le_mul_of_nonneg_left hMn hθ
    have h2 := mul_le_mul_of_nonneg_left hVn (freedmanCumulant_nonneg hθb)
    exact Real.exp_le_exp.mpr (by linarith)
  have hville := hsup.measureReal_exists_ge_le_div
    (fun n ↦ Filter.Eventually.of_forall (freedmanExpProcess_nonneg M ℱ μ b θ n)) hc_pos
  have h0eq : freedmanExpProcess M ℱ μ b θ 0 =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
    hinit_eq.mono fun ω hω ↦ by rw [freedmanExpProcess_zero]; exact hω
  have hint0 : ∫ ω, freedmanExpProcess M ℱ μ b θ 0 ω ∂μ = 1 := by
    rw [integral_congr_ae h0eq]; simp
  rw [hint0] at hville
  calc μ.real {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v}
      ≤ μ.real {ω | ∃ n : ℕ, c ≤ freedmanExpProcess M ℱ μ b θ n ω} := measureReal_mono hsub
    _ ≤ 1 / c := hville
    _ = Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
        dsimp only [c]; rw [one_div, ← Real.exp_neg, neg_div]

/-- Finite-horizon one-sided supermartingale Freedman inequality. -/
theorem supermartingale_freedman_tail_finite {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Supermartingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b t v : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hv : 0 < v)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b)
    (hsq : ∀ k, Integrable (fun ω ↦ (M (k + 1) ω - M k ω) ^ 2) μ) :
    μ.real {ω | ∃ n ≤ N, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  refine (measureReal_mono ?_).trans
    (supermartingale_freedman_tail_anytime hM hM0 hb ht hv hbdd hsq)
  rintro ω ⟨n, _, hMn, hVn⟩; exact ⟨n, hMn, hVn⟩

/-- **Anytime-valid Two-Sided Martingale Freedman Inequality**: for a martingale `M` with
`M 0 =ᵐ[μ] 0` and bounded increments `|M (k + 1) - M k| ≤ b` a.e.,
`μ.real {ω | ∃ n : ℕ, t ≤ |M n ω| ∧ ⟨M⟩_n(ω) ≤ v} ≤ 2 * exp (-t² / (2 (v + b t / 3)))`. -/
theorem martingale_freedman_tail_anytime {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    {b t v : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hv : 0 < v)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b) :
    μ.real {ω | ∃ n : ℕ, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  have hsq := integrable_sq_diff_of_bdd hM.stronglyAdapted hbdd
  have hbdd_pos : ∀ k, ∀ᵐ ω ∂μ, M (k + 1) ω - M k ω ≤ b := fun k ↦
    (hbdd k).mono fun _ hω ↦ (le_abs_self _).trans hω
  have hbdd_neg : ∀ k, ∀ᵐ ω ∂μ, (-M) (k + 1) ω - (-M) k ω ≤ b := fun k ↦
    (hbdd k).mono fun ω hω ↦ by
      simp only [Pi.neg_apply]
      rw [show -M (k + 1) ω - -M k ω = -(M (k + 1) ω - M k ω) by ring]
      exact (neg_le_abs _).trans hω
  have hsq_neg : ∀ k, Integrable (fun ω ↦ ((-M) (k + 1) ω - (-M) k ω) ^ 2) μ := fun k ↦ by
    simpa only [show (fun ω ↦ ((-M) (k + 1) ω - (-M) k ω) ^ 2) =
      fun ω ↦ (M (k + 1) ω - M k ω) ^ 2 from funext fun ω ↦ by simp only [Pi.neg_apply]; ring]
      using hsq k
  have hM0_neg : (-M) 0 =ᵐ[μ] 0 := hM0.mono fun ω hω ↦ by
    simp only [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hω ⊢; exact hω
  have hpos := supermartingale_freedman_tail_anytime hM.supermartingale hM0 hb ht hv hbdd_pos hsq
  have hneg := supermartingale_freedman_tail_anytime hM.neg.supermartingale hM0_neg
    hb ht hv hbdd_neg hsq_neg
  have hcov : {ω | ∃ n : ℕ, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ⊆
      {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ∪
      {ω | ∃ n : ℕ, t ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v} := by
    rintro ω ⟨n, habs, hVn⟩
    rcases le_or_gt 0 (M n ω) with hnn | hlt
    · exact Or.inl ⟨n, by rwa [abs_of_nonneg hnn] at habs, hVn⟩
    · exact Or.inr ⟨n, by simpa [Pi.neg_apply, abs_of_neg hlt] using habs,
        by rwa [predictableQuadVariation_neg]⟩
  calc μ.real {ω | ∃ n : ℕ, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v}
      ≤ μ.real ({ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ∪
        {ω | ∃ n : ℕ, t ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v}) :=
        measureReal_mono hcov
    _ ≤ μ.real {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} +
        μ.real {ω | ∃ n : ℕ, t ≤ (-M) n ω ∧ predictableQuadVariation (-M) ℱ μ n ω ≤ v} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) +
        Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by ring

/-- Finite-horizon two-sided martingale Freedman inequality. -/
theorem martingale_freedman_tail_finite {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b t v : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hv : 0 < v)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b) :
    μ.real {ω | ∃ n ≤ N, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) := by
  refine (measureReal_mono ?_).trans (martingale_freedman_tail_anytime hM hM0 hb ht hv hbdd)
  rintro ω ⟨n, _, habs, hVn⟩
  exact ⟨n, habs, hVn⟩

/-! #### Conditional Hoeffding Lemma and Azuma–Hoeffding Inequality -/

/-- Pointwise convexity bound for `exp (θ x)` on `[-r, r]`. -/
private lemma exp_mul_le_cosh_add_linear {r θ x : ℝ} (hr : 0 < r) (hx : |x| ≤ r) :
    Real.exp (θ * x) ≤
      Real.cosh (θ * r) + ((Real.exp (θ * r) - Real.exp (-(θ * r))) / (2 * r)) * x := by
  have hx' := abs_le.mp hx
  set a : ℝ := (r + x) / (2 * r)
  set b : ℝ := (r - x) / (2 * r)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hr.ne']; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (θ * r)) (Set.mem_univ (-(θ * r))) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hcomb : a * (θ * r) + b * (-(θ * r)) = θ * x := by
    dsimp only [a, b]; field_simp [hr.ne']; ring
  rw [hcomb] at hconv
  have hrhs : a * Real.exp (θ * r) + b * Real.exp (-(θ * r)) =
      Real.cosh (θ * r) + ((Real.exp (θ * r) - Real.exp (-(θ * r))) / (2 * r)) * x := by
    dsimp only [a, b]; rw [Real.cosh_eq]; field_simp [hr.ne']; ring
  linarith

/-- Conditional Hoeffding's lemma on an arbitrary measurable space. -/
private lemma condExp_exp_mul_le_of_abs_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {Δ : Ω → ℝ} (hΔ_int : Integrable Δ μ) {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (hΔ_zero : μ[Δ | m] =ᵐ[μ] 0) {r : ℝ} (hr : 0 ≤ r)
    (hΔ_bdd : ∀ᵐ ω ∂μ, |Δ ω| ≤ r) (θ : ℝ) :
    μ[fun ω ↦ Real.exp (θ * Δ ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp (θ ^ 2 * r ^ 2 / 2) := by
  have hexp_int : Integrable (fun ω ↦ Real.exp (θ * Δ ω)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (|θ| * r)))
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hΔ_int.aestronglyMeasurable.const_mul θ)) ?_
    filter_upwards [hΔ_bdd] with ω hω
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)))
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hexp1 : (fun ω ↦ Real.exp (θ * Δ ω)) =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      hΔ_bdd.mono fun ω hω ↦ by simp [abs_nonpos_iff.mp hω]
    have hce : μ[fun ω ↦ Real.exp (θ * Δ ω) | m] =ᵐ[μ] fun _ ↦ (1 : ℝ) :=
      (condExp_congr_ae hexp1).trans (EventuallyEq.of_eq (condExp_const hm (1 : ℝ)))
    filter_upwards [hce] with ω hω
    rw [hω]; simp
  · set α : ℝ := (Real.exp (θ * r) - Real.exp (-(θ * r))) / (2 * r)
    have h1 := condExp_mono (m := m) hexp_int ((integrable_const _).add (hΔ_int.const_mul α))
      (hΔ_bdd.mono fun _ hω ↦ exp_mul_le_cosh_add_linear hr_pos hω)
    have hsm : μ[fun ω ↦ α * Δ ω | m] =ᵐ[μ] fun ω ↦ α * μ[Δ | m] ω := by
      rw [show (fun ω ↦ α * Δ ω) = α • Δ from funext fun _ ↦ (smul_eq_mul _ _).symm]
      exact (condExp_smul α Δ m).mono fun _ hω ↦ hω
    filter_upwards [h1, condExp_add (integrable_const (Real.cosh (θ * r))) (hΔ_int.const_mul α) m,
      hsm, hΔ_zero] with ω hle ha hs h0
    simp only [Pi.add_apply, Pi.zero_apply] at ha h0
    rw [ha, condExp_const hm (Real.cosh (θ * r)), hs, h0, mul_zero, add_zero] at hle
    exact hle.trans (by
      have hc := Real.cosh_le_exp_half_sq (θ * r)
      rwa [show (θ * r) ^ 2 / 2 = θ ^ 2 * r ^ 2 / 2 by ring] at hc)

/-- Finite-horizon Azuma–Hoeffding exponential supermartingale. -/
private noncomputable def azumaExpProcess (M : ℕ → Ω → ℝ) (N : ℕ) (c : ℕ → ℝ)
    (θ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (θ * (M (min n N) ω - M 0 ω) -
    (θ ^ 2 / 2) * ∑ k ∈ Finset.range (min n N), (c k) ^ 2)

/-- The Azuma–Hoeffding exponential process is an `(ℱ, μ)`-supermartingale. -/
private lemma supermartingale_azumaExpProcess {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hM : Martingale M ℱ μ) (N : ℕ) {c : ℕ → ℝ}
    (hc : ∀ k < N, 0 ≤ c k) (hbdd : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c k) (θ : ℝ) :
    Supermartingale (azumaExpProcess M N c θ) ℱ μ := by
  have hadp : StronglyAdapted ℱ (azumaExpProcess M N c θ) := fun n ↦
    Real.continuous_exp.comp_stronglyMeasurable
      (((((hM.stronglyAdapted (min n N)).mono (ℱ.mono (min_le_left n N))).sub
        ((hM.stronglyAdapted 0).mono (ℱ.mono (Nat.zero_le n)))).const_mul θ).sub
        stronglyMeasurable_const)
  have hdiff_bdd_m : ∀ m ≤ N, ∀ᵐ ω ∂μ, |M m ω - M 0 ω| ≤ ∑ k ∈ Finset.range m, c k := by
    intro m
    induction m with
    | zero => intro _; exact Filter.Eventually.of_forall fun ω ↦ by simp
    | succ k ih =>
      intro hm
      have hkN : k < N := Nat.lt_of_succ_le hm
      filter_upwards [ih hkN.le, hbdd k hkN] with ω h1 h2
      rw [Finset.sum_range_succ]
      have htri : |M (k + 1) ω - M 0 ω| ≤ |M (k + 1) ω - M k ω| + |M k ω - M 0 ω| := by
        simpa [sub_add_sub_cancel] using abs_add_le (M (k + 1) ω - M k ω) (M k ω - M 0 ω)
      linarith
  have hint : ∀ n, Integrable (azumaExpProcess M N c θ n) μ := fun n ↦ by
    refine Integrable.mono'
      (integrable_const (Real.exp (|θ| * ∑ k ∈ Finset.range (min n N), c k)))
      ((hadp n).mono (ℱ.le n)).aestronglyMeasurable ?_
    filter_upwards [hdiff_bdd_m (min n N) (min_le_right n N)] with ω hω
    dsimp only [azumaExpProcess]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsq_nn : 0 ≤ (θ ^ 2 / 2) * ∑ k ∈ Finset.range (min n N), (c k) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k))
    have h1 : θ * (M (min n N) ω - M 0 ω) ≤ |θ| * ∑ k ∈ Finset.range (min n N), c k :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ))
    exact Real.exp_le_exp.mpr (by linarith)
  refine supermartingale_of_succ_condExp hadp hint fun n ↦ ?_
  by_cases hn : n < N
  · set a : ℝ := Real.exp (-(θ ^ 2 * (c n) ^ 2 / 2))
    set f : Ω → ℝ := fun ω ↦ azumaExpProcess M N c θ n ω * a
    set g : Ω → ℝ := fun ω ↦ Real.exp (θ * (M (n + 1) ω - M n ω))
    have hstep_eq : azumaExpProcess M N c θ (n + 1) = f * g := funext fun ω ↦ by
      simp only [Pi.mul_apply, azumaExpProcess, f, g, a, min_eq_left (Nat.succ_le_of_lt hn),
        min_eq_left hn.le, Finset.sum_range_succ]
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hΔ_int : Integrable (M (n + 1) - M n) μ := (hM.integrable (n + 1)).sub (hM.integrable n)
    have hΔ_zero : μ[M (n + 1) - M n | ℱ n] =ᵐ[μ] 0 := by
      filter_upwards [condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n),
        hM.condExp_ae_eq (Nat.le_succ n), EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n)
          (hM.stronglyAdapted n) (hM.integrable n))] with ω hs h1 h0
      simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h0 ⊢; rw [hs, h1, h0, sub_self]
    have hg_int : Integrable g μ := by
      refine Integrable.mono' (integrable_const (Real.exp (|θ| * c n)))
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hΔ_int.aestronglyMeasurable.const_mul θ)) ?_
      filter_upwards [hbdd n hn] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg θ)))
    have hpull : μ[azumaExpProcess M N c θ (n + 1) | ℱ n] =ᵐ[μ] f * μ[g | ℱ n] := by
      rw [hstep_eq]
      exact condExp_mul_of_stronglyMeasurable_left ((hadp n).mul_const a)
        (hstep_eq ▸ hint (n + 1)) hg_int
    have hhoeff : μ[g | ℱ n] ≤ᵐ[μ] fun _ ↦ Real.exp (θ ^ 2 * (c n) ^ 2 / 2) :=
      condExp_exp_mul_le_of_abs_le hΔ_int (ℱ.le n) hΔ_zero (hc n hn) (hbdd n hn) θ
    filter_upwards [hpull, hhoeff] with ω hp hh
    simp only [Pi.mul_apply] at hp; rw [hp]
    calc f ω * μ[g | ℱ n] ω ≤ f ω * Real.exp (θ ^ 2 * (c n) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hh (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = azumaExpProcess M N c θ n ω *
            (Real.exp (-(θ ^ 2 * (c n) ^ 2 / 2)) * Real.exp (θ ^ 2 * (c n) ^ 2 / 2)) := by
          dsimp only [f, a]; ring
      _ = azumaExpProcess M N c θ n ω := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · have hge : N ≤ n := Nat.le_of_not_lt hn
    rw [show azumaExpProcess M N c θ (n + 1) = azumaExpProcess M N c θ n from funext fun ω ↦ by
      simp only [azumaExpProcess, min_eq_right hge, min_eq_right (Nat.le_succ_of_le hge)]]
    exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n) (hadp n) (hint n))).le

/-- **Maximal One-Sided Finite-Horizon Azuma–Hoeffding Inequality**: for a martingale `M` with
`|M (k + 1) - M k| ≤ c k` a.e. for `k < N` and `0 < ∑_{k < N} (c k)²`,
`μ.real {ω | ∃ n ≤ N, t ≤ M n ω - M 0 ω} ≤ exp (-t² / (2 ∑_{k < N} (c k)²))`. -/
theorem martingale_azuma_hoeffding_one_sided {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Martingale M ℱ μ) (N : ℕ) {c : ℕ → ℝ}
    (hc : ∀ k < N, 0 ≤ c k) (hbdd : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) (hS : 0 < ∑ k ∈ Finset.range N, (c k) ^ 2) :
    μ.real {ω | ∃ n ≤ N, t ≤ M n ω - M 0 ω} ≤
      Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range N, (c k) ^ 2)) := by
  set S : ℝ := ∑ k ∈ Finset.range N, (c k) ^ 2
  set θ : ℝ := t / S
  have hsup := supermartingale_azumaExpProcess hM N hc hbdd θ
  have hcalc : θ * t - (θ ^ 2 / 2) * S = t ^ 2 / (2 * S) := by
    dsimp only [θ]; field_simp [hS.ne']; ring
  set r : ℝ := Real.exp (t ^ 2 / (2 * S))
  have hr_pos : 0 < r := Real.exp_pos _
  have hsub : {ω | ∃ n ≤ N, t ≤ M n ω - M 0 ω} ⊆
      {ω | ∃ n : ℕ, r ≤ azumaExpProcess M N c θ n ω} := by
    rintro ω ⟨n, hnN, hMn⟩; refine ⟨n, ?_⟩
    dsimp only [azumaExpProcess, r]; rw [min_eq_left hnN, ← hcalc]
    have h1 := mul_le_mul_of_nonneg_left hMn (div_nonneg ht hS.le)
    have h2 : ∑ k ∈ Finset.range n, (c k) ^ 2 ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnN) fun _ _ _ ↦ sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ θ ^ 2 / 2 by positivity)
    exact Real.exp_le_exp.mpr (by linarith)
  have hville := hsup.measureReal_exists_ge_le_div
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hr_pos
  have hint0 : ∫ ω, azumaExpProcess M N c θ 0 ω ∂μ = 1 := by
    rw [show azumaExpProcess M N c θ 0 = fun _ ↦ (1 : ℝ) from
      funext fun _ ↦ by simp [azumaExpProcess]]
    simp
  rw [hint0] at hville
  calc μ.real {ω | ∃ n ≤ N, t ≤ M n ω - M 0 ω}
      ≤ μ.real {ω | ∃ n : ℕ, r ≤ azumaExpProcess M N c θ n ω} := measureReal_mono hsub
    _ ≤ 1 / r := hville
    _ = Real.exp (-t ^ 2 / (2 * S)) := by dsimp only [r]; rw [one_div, ← Real.exp_neg, neg_div]

/-- **Maximal Two-Sided Finite-Horizon Azuma–Hoeffding Inequality**: for a martingale `M` with
`|M (k + 1) - M k| ≤ c k` a.e. for `k < N` and `0 < ∑_{k < N} (c k)²`,
`μ.real {ω | ∃ n ≤ N, t ≤ |M n ω - M 0 ω|} ≤ 2 * exp (-t² / (2 ∑_{k < N} (c k)²))`. -/
theorem martingale_azuma_hoeffding_two_sided {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Martingale M ℱ μ) (N : ℕ) {c : ℕ → ℝ}
    (hc : ∀ k < N, 0 ≤ c k) (hbdd : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) (hS : 0 < ∑ k ∈ Finset.range N, (c k) ^ 2) :
    μ.real {ω | ∃ n ≤ N, t ≤ |M n ω - M 0 ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range N, (c k) ^ 2)) := by
  have hbdd_neg : ∀ k < N, ∀ᵐ ω ∂μ, |(-M) (k + 1) ω - (-M) k ω| ≤ c k := fun k hk ↦
    (hbdd k hk).mono fun ω hω ↦ by
      simp only [Pi.neg_apply]
      rwa [show -M (k + 1) ω - -M k ω = -(M (k + 1) ω - M k ω) by ring, abs_neg]
  have hcov : {ω | ∃ n ≤ N, t ≤ |M n ω - M 0 ω|} ⊆
      {ω | ∃ n ≤ N, t ≤ M n ω - M 0 ω} ∪ {ω | ∃ n ≤ N, t ≤ (-M) n ω - (-M) 0 ω} := by
    rintro ω ⟨n, hnN, habs⟩
    rcases le_or_gt 0 (M n ω - M 0 ω) with hnn | hlt
    · exact Or.inl ⟨n, hnN, by rwa [abs_of_nonneg hnn] at habs⟩
    · refine Or.inr ⟨n, hnN, ?_⟩
      simp only [Pi.neg_apply]; rw [show -M n ω - -M 0 ω = -(M n ω - M 0 ω) by ring]
      rwa [abs_of_neg hlt] at habs
  have h1 := (measureReal_mono (μ := μ) hcov).trans (measureReal_union_le _ _)
  have h2 := add_le_add (martingale_azuma_hoeffding_one_sided hM N hc hbdd ht hS)
    (martingale_azuma_hoeffding_one_sided hM.neg N hc hbdd_neg ht hS)
  linarith

/-- **Unified Azuma–Hoeffding and Freedman Tail Theorem**: packages anytime-valid and finite-horizon
two-sided martingale Freedman bounds, one-sided supermartingale Freedman bound for `M`, and
finite-horizon maximal and terminal two-sided Azuma–Hoeffding bounds. -/
theorem azumaFreedman_predictableVariance_tail {M : ℕ → Ω → ℝ} {ℱ : Filtration ℕ m0}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0)
    (N : ℕ) {b t v : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hv : 0 < v)
    (hbdd : ∀ k, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ b)
    {c : ℕ → ℝ} (hc : ∀ k < N, 0 ≤ c k)
    (hbdd_c : ∀ k < N, ∀ᵐ ω ∂μ, |M (k + 1) ω - M k ω| ≤ c k)
    (hS : 0 < ∑ k ∈ Finset.range N, (c k) ^ 2) :
    μ.real {ω | ∃ n : ℕ, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
        2 * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) ∧
      μ.real {ω | ∃ n ≤ N, t ≤ |M n ω| ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
        2 * Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) ∧
      μ.real {ω | ∃ n : ℕ, t ≤ M n ω ∧ predictableQuadVariation M ℱ μ n ω ≤ v} ≤
        Real.exp (-t ^ 2 / (2 * (v + b * t / 3))) ∧
      μ.real {ω | ∃ n ≤ N, t ≤ |M n ω - M 0 ω|} ≤
        2 * Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range N, (c k) ^ 2)) ∧
      μ.real {ω | t ≤ |M N ω - M 0 ω|} ≤
        2 * Real.exp (-t ^ 2 / (2 * ∑ k ∈ Finset.range N, (c k) ^ 2)) := by
  have hazuma := martingale_azuma_hoeffding_two_sided hM N hc hbdd_c ht hS
  exact ⟨martingale_freedman_tail_anytime hM hM0 hb ht hv hbdd,
    martingale_freedman_tail_finite hM hM0 N hb ht hv hbdd,
    supermartingale_freedman_tail_anytime hM.supermartingale hM0 hb ht hv
      (fun k ↦ (hbdd k).mono fun _ hω ↦ (le_abs_self _).trans hω)
      (integrable_sq_diff_of_bdd hM.stronglyAdapted hbdd),
    hazuma, (measureReal_mono (s₂ := {ω | ∃ n ≤ N, t ≤ |M n ω - M 0 ω|})
      fun _ hω ↦ ⟨N, le_rfl, hω⟩).trans hazuma⟩

end AzumaFreedman

/-! ### Section 4: Concrete Non-Degenerate Positive and Sharpness Witnesses -/

section Witnesses

/-- One-step information filtration on `Bool`: trivial at `0`, full σ-algebra at `k ≥ 1`. -/
private def boolOneStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq k := if k = 0 then ⊥ else inferInstance
  mono' i j hij := by dsimp only; split_ifs <;> first | exact bot_le | exact le_rfl | omega
  le' k := by by_cases hk : k = 0 <;> simp [hk]

/-- Coin probability measure `p • δ_true + q • δ_false` on `Bool`. -/
private noncomputable def boolCoinMeasure (p q : ℝ≥0∞) : Measure Bool :=
  p • Measure.dirac true + q • Measure.dirac false

private lemma isProbabilityMeasure_boolCoinMeasure {p q : ℝ≥0∞} (hpq : p + q = 1) :
    IsProbabilityMeasure (boolCoinMeasure p q) := ⟨by
  simp only [boolCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, hpq]⟩

private lemma integral_boolCoinMeasure {p q : ℝ≥0∞} (hpq : p + q = 1) (g : Bool → ℝ) :
    ∫ b, g b ∂boolCoinMeasure p q = p.toReal * g true + q.toReal * g false := by
  have : IsProbabilityMeasure (boolCoinMeasure p q) := isProbabilityMeasure_boolCoinMeasure hpq
  have : IsFiniteMeasure (p • Measure.dirac true) :=
    ⟨by simp [(show p ≠ ⊤ from fun h ↦ by simp [h] at hpq).lt_top]⟩
  have : IsFiniteMeasure (q • Measure.dirac false) :=
    ⟨by simp [(show q ≠ ⊤ from fun h ↦ by simp [h] at hpq).lt_top]⟩
  simp only [boolCoinMeasure]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]

private lemma condExp_bot_eq_const {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    μ[f | (⊥ : MeasurableSpace Ω)] = fun _ ↦ ∫ ω, f ω ∂μ := by rw [condExp_bot' (μ := μ) f]; simp

private lemma condExp_top_bool {μ : Measure Bool} [IsFiniteMeasure μ] (f : Bool → ℝ) :
    μ[f | (inferInstance : MeasurableSpace Bool)] = f :=
  condExp_of_stronglyMeasurable le_rfl (measurable_of_countable f).stronglyMeasurable
    Integrable.of_finite

/-- Fair Rademacher one-step martingale on `Bool`: `0` at time `0`, `±1` at times `k ≥ 1`. -/
private def boolRademacher : ℕ → Bool → ℝ
  | 0, _ => 0
  | _ + 1, b => if b then 1 else -1

private lemma stronglyAdapted_boolOneStep (f : ℕ → Bool → ℝ) (h0 : ∃ c, f 0 = fun _ ↦ c) :
    StronglyAdapted boolOneStepFiltration f := fun k ↦ by
  cases k with
  | zero => rcases h0 with ⟨c, hc⟩; rw [hc]; exact stronglyMeasurable_const
  | succ k => exact (measurable_of_countable (f (k + 1))).stronglyMeasurable

private lemma ennreal_half_add_half : (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma ennreal_three_quarters_add_quarter : (3 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma martingale_boolRademacher :
    let μ := boolCoinMeasure (1 / 2) (1 / 2)
    IsProbabilityMeasure μ ∧ Martingale boolRademacher boolOneStepFiltration μ := by
  have hpq := ennreal_half_add_half
  have hprob := isProbabilityMeasure_boolCoinMeasure hpq
  have : IsProbabilityMeasure (boolCoinMeasure (1 / 2) (1 / 2)) := hprob
  have hadp := stronglyAdapted_boolOneStep boolRademacher ⟨0, rfl⟩
  have hstep : ∀ k, (boolCoinMeasure (1 / 2) (1 / 2))[boolRademacher (k + 1) |
      boolOneStepFiltration k] =ᵐ[boolCoinMeasure (1 / 2) (1 / 2)] boolRademacher k := fun k ↦ by
    cases k with
    | zero =>
      change (boolCoinMeasure (1 / 2) (1 / 2))[boolRademacher 1 | (⊥ : MeasurableSpace Bool)]
        =ᵐ[boolCoinMeasure (1 / 2) (1 / 2)] boolRademacher 0
      rw [condExp_bot_eq_const, integral_boolCoinMeasure hpq]
      exact Filter.Eventually.of_forall fun _ ↦ by simp [boolRademacher]
    | succ k =>
      change (boolCoinMeasure (1 / 2) (1 / 2))[boolRademacher (k + 2) |
          (inferInstance : MeasurableSpace Bool)]
        =ᵐ[boolCoinMeasure (1 / 2) (1 / 2)] boolRademacher (k + 1)
      rw [condExp_top_bool]; exact Filter.Eventually.of_forall fun _ ↦ by simp [boolRademacher]
  refine ⟨hprob, hadp, fun i j hij ↦ ?_⟩
  induction j, hij using Nat.le_induction with
  | base => exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (boolOneStepFiltration.le i)
      (hadp i) Integrable.of_finite)
  | succ m him ih =>
    exact ((boolOneStepFiltration.condExp_condExp (boolRademacher (m + 1)) him).symm.trans
      (condExp_congr_ae (hstep m))).trans ih

/-- **Positive Witness (Strict Submartingale & Optional Sampling)**: on `Bool` with the biased
coin `μ = (3/4) δ_true + (1/4) δ_false`, there exists a nonconstant strict submartingale `X` with
strictly positive compensator at time `1` and a nonconstant stopping time `τ` (`0 ≤ τ ≤ 2`) with
strict optional sampling inequality `∫ X_0 < ∫ X_τ`. -/
private theorem exists_strictSubmartingale_doobDecomp_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ) (σ τ : Bool → WithTop ℕ),
      IsProbabilityMeasure μ ∧ Submartingale X ℱ μ ∧ ¬ Martingale X ℱ μ ∧
        X 1 true ≠ X 1 false ∧
        IsDoobDecomposition X (doobMartingale X ℱ μ) (predictablePart X ℱ μ) ℱ μ ∧
        0 < predictablePart X ℱ μ 1 true ∧
        IsStoppingTime ℱ σ ∧ IsStoppingTime ℱ τ ∧
        σ ≤ τ ∧ (∀ b, τ b ≤ (2 : WithTop ℕ)) ∧ τ true ≠ τ false ∧
        ∫ b, stoppedValue X σ b ∂μ < ∫ b, stoppedValue X τ b ∂μ := by
  have hpq := ennreal_three_quarters_add_quarter
  let μ := boolCoinMeasure (3 / 4) (1 / 4)
  have hprob := isProbabilityMeasure_boolCoinMeasure hpq
  have : IsProbabilityMeasure μ := hprob
  let X : ℕ → Bool → ℝ
    | 0, _ => 0
    | 1, b => if b then 1 else 0
    | _ + 2, b => if b then 2 else 0
  let σ : Bool → WithTop ℕ := fun _ ↦ (0 : WithTop ℕ)
  let τ : Bool → WithTop ℕ := fun b ↦ if b then (1 : WithTop ℕ) else (2 : WithTop ℕ)
  have hX_adp := stronglyAdapted_boolOneStep X ⟨0, rfl⟩
  have hX_int : ∀ k, Integrable (X k) μ := fun _ ↦ Integrable.of_finite
  have hX_sub : Submartingale X boolOneStepFiltration μ := by
    have hstep : ∀ k, X k ≤ᵐ[μ] μ[X (k + 1) | boolOneStepFiltration k] := fun k ↦ by
      cases k with
      | zero =>
        change X 0 ≤ᵐ[μ] μ[X 1 | (⊥ : MeasurableSpace Bool)]
        rw [condExp_bot_eq_const, integral_boolCoinMeasure hpq]
        exact Filter.Eventually.of_forall fun _ ↦ by simp [X]; norm_num
      | succ k =>
        change X (k + 1) ≤ᵐ[μ] μ[X (k + 2) | (inferInstance : MeasurableSpace Bool)]
        rw [condExp_top_bool]
        exact Filter.Eventually.of_forall fun b ↦ by cases k <;> cases b <;> simp [X]
    refine ⟨hX_adp, fun i j hij ↦ ?_, hX_int⟩
    induction j, hij using Nat.le_induction with
    | base => exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
        (boolOneStepFiltration.le i) (hX_adp i) (hX_int i)).symm).le
    | succ m him ih =>
      exact ih.trans ((condExp_mono (hX_int m) integrable_condExp (hstep m)).trans
        (boolOneStepFiltration.condExp_condExp (X (m + 1)) him).le)
  have hX_not_mart : ¬ Martingale X boolOneStepFiltration μ := fun hM ↦ by
    have h01 := hM.setIntegral_eq (Nat.zero_le 1) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h01
    rw [integral_boolCoinMeasure hpq, integral_boolCoinMeasure hpq] at h01
    simp [X] at h01; norm_num at h01
  have hA1 : 0 < predictablePart X boolOneStepFiltration μ 1 true := by
    rw [predictablePart_add_one, predictablePart_zero]
    change 0 < (0 + μ[X 1 - X 0 | (⊥ : MeasurableSpace Bool)]) true
    simp only [Pi.add_apply, Pi.zero_apply, zero_add]
    rw [condExp_bot_eq_const, integral_boolCoinMeasure hpq]
    simp [X]
  have hτ_st : IsStoppingTime boolOneStepFiltration τ := fun k ↦ by
    cases k with
    | zero =>
      change MeasurableSet[⊥] {ω : Bool | τ ω ≤ ((0 : ℕ) : WithTop ℕ)}
      rw [show {ω : Bool | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ by ext b; cases b <;> simp [τ]]
      exact @MeasurableSet.empty Bool ⊥
    | succ k =>
      change MeasurableSet[(inferInstance : MeasurableSpace Bool)] _
      exact MeasurableSet.of_discrete
  have hstrict : ∫ b, stoppedValue X σ b ∂μ < ∫ b, stoppedValue X τ b ∂μ := by
    rw [integral_boolCoinMeasure hpq, integral_boolCoinMeasure hpq]
    have hsT : stoppedValue X σ true = 0 := stoppedValue_of_eq (u := X) (τ := σ) (i := 0) rfl
    have hsF : stoppedValue X σ false = 0 := stoppedValue_of_eq (u := X) (τ := σ) (i := 0) rfl
    have htT : stoppedValue X τ true = 1 := stoppedValue_of_eq (u := X) (τ := τ) (i := 1) rfl
    have htF : stoppedValue X τ false = 0 := stoppedValue_of_eq (u := X) (τ := τ) (i := 2) rfl
    rw [hsT, hsF, htT, htF]; norm_num
  exact ⟨μ, boolOneStepFiltration, X, σ, τ, hprob, hX_sub, hX_not_mart, by simp [X],
    isDoobDecomposition_canonical hX_adp hX_int, hA1,
    isStoppingTime_const boolOneStepFiltration 0, hτ_st,
    fun b ↦ by cases b <;> simp [σ, τ], fun b ↦ by cases b <;> simp [τ], by simp [τ], hstrict⟩

/-- **Sharpness Counterexample (Predictability Necessary for Doob Uniqueness)**: on `Bool` with
the fair coin measure, the nonconstant Rademacher martingale `X` admits an adapted non-predictable
decomposition `X = X 0 + 0 + X` that strictly disagrees with the canonical Doob decomposition at
time `1`. -/
private theorem exists_nonPredictable_compensator_counterexample :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X M' A' : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale X ℱ μ ∧ X 1 true ≠ X 1 false ∧
        Martingale M' ℱ μ ∧ M' 0 = 0 ∧ A' 0 = 0 ∧ StronglyAdapted ℱ A' ∧
        (∀ n, Integrable (A' n) μ) ∧ (∀ n b, X n b = X 0 b + M' n b + A' n b) ∧
        ¬ StronglyAdapted ℱ (fun n ↦ A' (n + 1)) ∧
        ¬ (A' 1 =ᵐ[μ] predictablePart X ℱ μ 1) ∧
        ¬ (M' 1 =ᵐ[μ] doobMartingale X ℱ μ 1) := by
  let μ := boolCoinMeasure (1 / 2) (1 / 2)
  obtain ⟨hprob, hX_mart⟩ := martingale_boolRademacher
  have : IsProbabilityMeasure μ := hprob
  have hnot_pred : ¬ StronglyAdapted boolOneStepFiltration (fun n ↦ boolRademacher (n + 1)) := by
    intro hpred
    have hset : MeasurableSet[⊥] ((boolRademacher 1) ⁻¹' ({1} : Set ℝ)) :=
      (hpred 0).measurable (measurableSet_singleton 1)
    rw [show (boolRademacher 1) ⁻¹' ({1} : Set ℝ) = {true} by
      ext b; cases b <;> simp [boolRademacher]; norm_num] at hset
    rcases MeasurableSpace.measurableSet_bot_iff.mp hset with h1 | h2
    · exact Set.singleton_ne_empty true h1
    · have : false ∈ ({true} : Set Bool) := by rw [h2]; trivial
      simp at this
  have hμ_true : μ {true} ≠ 0 := by
    simp only [μ, boolCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_apply,
      Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    norm_num
  have hA_ne :
      ¬ (boolRademacher 1 =ᵐ[μ] predictablePart boolRademacher boolOneStepFiltration μ 1) :=
    fun hae ↦ hμ_true (measure_mono_null (fun b hb ↦ by
      simp only [Set.mem_singleton_iff] at hb; subst hb; simp [boolRademacher])
      (hae.trans (hX_mart.predictablePart_eq_zero 1)))
  have hM_ne : ¬ ((fun _ : Bool ↦ (0 : ℝ)) =ᵐ[μ]
      doobMartingale boolRademacher boolOneStepFiltration μ 1) := fun hae ↦ by
    have hM1 : doobMartingale boolRademacher boolOneStepFiltration μ 1 =ᵐ[μ] boolRademacher 1 :=
      (hX_mart.predictablePart_eq_zero 1).mono fun b hb ↦ by
        simp only [Pi.zero_apply] at hb
        have hsum := doobMartingale_add_predictablePart boolRademacher boolOneStepFiltration μ 1 b
        rw [hb, add_zero] at hsum; simpa [boolRademacher] using hsum
    exact hμ_true (measure_mono_null (fun b hb ↦ by
      simp only [Set.mem_singleton_iff] at hb; subst hb; simp [boolRademacher]) (hae.trans hM1))
  exact ⟨μ, boolOneStepFiltration, boolRademacher, fun _ _ ↦ 0, boolRademacher, hprob, hX_mart,
    by simp [boolRademacher]; norm_num, martingale_zero (E := ℝ) boolOneStepFiltration μ, rfl, rfl,
    hX_mart.stronglyAdapted, fun _ ↦ Integrable.of_finite,
    fun n b ↦ by simp [boolRademacher], hnot_pred, hA_ne, hM_ne⟩

/-- **Positive Witness (Snell Strict Continuation & Freedman Martingale)**: on `Bool` with the
fair coin measure, there exist a nonconstant reward `Z` with strict Snell continuation (`Z 0 < U 0`
and `τ* = 1`) and the fair Rademacher martingale `M` with `⟨M⟩_1 = 1` satisfying the Freedman
exponential supermartingale property and a strictly nontrivial (`< 1`) Freedman tail bound. -/
private theorem exists_snell_strictContinuation_and_freedman_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (Z M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ StronglyAdapted ℱ Z ∧ Z 1 true ≠ Z 1 false ∧
        (∀ b, Z 0 b < snellEnvelope Z ℱ μ 1 0 b) ∧
        (∀ b, firstOptimalStoppingTime Z ℱ μ 1 0 b = (1 : WithTop ℕ)) ∧
        Martingale M ℱ μ ∧ M 0 = 0 ∧ M 1 true ≠ M 1 false ∧
        (∀ b, predictableQuadVariation M ℱ μ 1 b = 1) ∧
        Supermartingale
          (fun n ω ↦ Real.exp
            (1 * M n ω - (1 ^ 2 / (2 * (1 - 1 * 1 / 3))) * predictableQuadVariation M ℱ μ n ω))
          ℱ μ ∧
        μ.real {b | ∃ n : ℕ, 2 ≤ |M n b| ∧ predictableQuadVariation M ℱ μ n b ≤ 1} ≤
          2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 + 1 * 2 / 3))) ∧
        2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 + 1 * 2 / 3))) < 1 := by
  have hpq := ennreal_half_add_half
  let μ := boolCoinMeasure (1 / 2) (1 / 2)
  obtain ⟨hprob, hM_mart⟩ := martingale_boolRademacher
  have : IsProbabilityMeasure μ := hprob
  let Z : ℕ → Bool → ℝ
    | 0, _ => 0
    | _ + 1, b => if b then 4 else 0
  have hU0 : ∀ b, snellEnvelope Z boolOneStepFiltration μ 1 0 b = 2 := fun b ↦ by
    rw [snellEnvelope_of_lt Z boolOneStepFiltration μ Nat.zero_lt_one,
      show snellEnvelope Z boolOneStepFiltration μ 1 1 = Z 1 from
        funext (snellEnvelope_self Z boolOneStepFiltration μ 1)]
    change max (Z 0 b) (μ[Z 1 | (⊥ : MeasurableSpace Bool)] b) = 2
    rw [condExp_bot_eq_const, integral_boolCoinMeasure hpq]
    simp [Z]; norm_num
  have hV1 : ∀ b, predictableQuadVariation boolRademacher boolOneStepFiltration μ 1 b = 1 :=
    fun b ↦ by
      rw [predictableQuadVariation_succ, predictableQuadVariation_zero, zero_add]
      change μ[fun b' ↦ ‖boolRademacher 1 b' - boolRademacher 0 b'‖ ^ 2 |
        (⊥ : MeasurableSpace Bool)] b = 1
      rw [condExp_bot_eq_const, integral_boolCoinMeasure hpq]
      simp [boolRademacher]; norm_num
  have hbdd : ∀ k, ∀ᵐ b ∂μ, |boolRademacher (k + 1) b - boolRademacher k b| ≤ 1 := fun k ↦
    Filter.Eventually.of_forall fun b ↦ by cases k <;> cases b <;> simp [boolRademacher]
  have hlt_one : 2 * Real.exp (-(2 : ℝ) ^ 2 / (2 * (1 + 1 * 2 / 3))) < 1 := by
    rw [show -(2 : ℝ) ^ 2 / (2 * (1 + 1 * 2 / 3)) = -(6 / 5 : ℝ) by norm_num, Real.exp_neg,
      mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (6 / 5 : ℝ)]
  exact ⟨μ, boolOneStepFiltration, Z, boolRademacher, hprob, stronglyAdapted_boolOneStep Z ⟨0, rfl⟩,
    by simp [Z], fun b ↦ by rw [hU0 b]; simp [Z],
    fun b ↦ by
      rw [firstOptimalStoppingTime_eq_succ_of_lt Nat.zero_lt_one (by rw [hU0 b]; simp [Z]),
        firstOptimalStoppingTime_self]; rfl,
    hM_mart, rfl, by simp [boolRademacher]; norm_num, hV1,
    supermartingale_freedmanExpProcess hM_mart.supermartingale (b := 1) (θ := 1)
      (by norm_num) (by norm_num) (by norm_num) Integrable.of_finite
      (fun k ↦ (hbdd k).mono fun _ h ↦ (le_abs_self _).trans h) (fun _ ↦ Integrable.of_finite),
    martingale_freedman_tail_anytime hM_mart (EventuallyEq.of_eq rfl) (b := 1) (t := 2) (v := 1)
      (by norm_num) (by norm_num) (by norm_num) hbdd,
    hlt_one⟩

end Witnesses

end PaperLib.Probability.DoobSnell
