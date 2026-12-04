module

public import PaperLib.Analysis.FractionalSobolev.Embedding
public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet
public import PaperLib.Analysis.PDE.NonlocalPorousMedium.PowerNonlinearity
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Fractional Fast Diffusion Asymptotic Profiles and Optimal Convergence Rate Conjecture

For a finite-dimensional real inner product space `E`, fractional differentiation order `0 < θ < 1`,
nonempty bounded open domain `Ω : Set E`, subcritical fast-diffusion exponent `q > 2` (with
`q < RealFracSobolev.critExp E θ` when `2 * θ < Module.finrank ℝ E`), and extinction time
`tStar > 0` (`λ_q := (q - 1) / (q - 2)`), this module formalizes the stationary fractional
Lane–Emden–Fowler asymptotic profile problem, its weighted linearization, the weak fast-diffusion
flow and its logarithmic time-rescaled counterpart, and the canonical open conjecture predicting the
sharp exponential convergence rate toward nondegenerate profiles (Hivert–Salin 2024; cf.
Bonforte–Figalli 2021 and Akagi 2023 for the local case `θ = 1`):

1. **Logarithmic extinction-time rescaling (`rescaleTime`, `rescaleFactor`, `rescaledFlow`)**:
   `rescaleTime tStar s = tStar * (1 - Real.exp (-s / tStar))` maps `[0, ∞)` monotonically onto
   `[0, tStar)` with inverse `s = tStar * log (tStar / (tStar - t))`, and
   `rescaleFactor q tStar s = Real.exp (s / ((q - 2) * tStar)) = (1 - t / tStar) ^ (-1 / (q - 2))`
   rescales `u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω` via
   `rescaledFlow q tStar u s = rescaleFactor q tStar s • u (rescaleTime tStar s)`.
2. **Stationary Lane–Emden profiles, nondegeneracy, and weighted eigenvalues**:
   - `IsFractionalLaneEmdenProfile q tStar φ`: weak positive solution in `tildeSubmodule E θ Ω` to
     `(-Δ)^θ φ = (λ_q / tStar) * φ ^ (q - 1)` on `Ω`.
   - `IsNondegenerateFractionalProfile q tStar φ`: triviality of the kernel of the linearized
     operator `ℒ_{φ,θ} h = (-Δ)^θ h - (q - 1) * (λ_q / tStar) * φ ^ (q - 2) * h`.
   - `IsFractionalWeightedEigenvalue q tStar φ ν`: weak eigenpair condition
     `ℒ_{φ,θ} h = ν * φ ^ (q - 2) * h` for a nonzero `h : tildeSubmodule E θ Ω`.
3. **Weak fast-diffusion flows, rescaled flows, and separation-of-variables profiles**:
   `IsFastDiffusionWeakFlow` and `IsRescaledFastDiffusionFlow` formulate the Cauchy–Dirichlet
   evolution `∂_t (porosityPhi (q - 1) (u t)) + (-Δ)^θ (u t) = 0` and its rescaled form via
   `TauCeti.HasWeakLineDerivOn` in time against spatial test functions in `tildeSubmodule E θ Ω`.
   Every `IsFastDiffusionWeakFlow` maps under `rescaledFlow` to an `IsRescaledFastDiffusionFlow`,
   and every Lane–Emden profile `φ` generates both a stationary rescaled flow and an explicit
   separation-of-variables solution `sepVarFlow q tStar φ`.
4. **Canonical open conjecture (`FractionalFastDiffusionOptimalRateConjecture`)**:
   pure `Prop` statement (under standard Lean axioms; no `axiom`, `opaque`, or `megatheorem`)
   asserting exponential convergence
   `‖(rescaledFlow q tStar u s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s)` whenever the
   rescaled flow converges in `RealFracSobolev E θ` to a nondegenerate profile `φ` with smallest
   positive weighted eigenvalue `ν₀ > 0`.
5. **Unconditional theorems (under standard Lean axioms)**:
   `isFractionalWeightedEigenvalue_first`,
   `isNondegenerateFractionalProfile_iff_not_eigenvalue_zero`,
   `memLp_of_subcritical`, `integrableOn_abs_rpow_of_subcritical`,
   `integrableOn_weighted_triple_of_subcritical`,
   `fracSeminormSq_eq_of_isFractionalLaneEmdenProfile`, and
   `IsFractionalLaneEmdenProfile.pos_fracSeminormSq_and_integral`.

## Main declarations

* `PaperLib.NonlocalPorousMedium.rescaleTime`, `PaperLib.NonlocalPorousMedium.rescaleFactor`,
  `PaperLib.NonlocalPorousMedium.rescaledFlow`, `PaperLib.NonlocalPorousMedium.sepVarFlow`:
  logarithmic extinction-time rescaling and separation-of-variables flow.
* `PaperLib.NonlocalPorousMedium.IsFractionalLaneEmdenProfile`,
  `PaperLib.NonlocalPorousMedium.IsNondegenerateFractionalProfile`,
  `PaperLib.NonlocalPorousMedium.IsFractionalWeightedEigenvalue`:
  stationary fractional Lane–Emden profiles, nondegeneracy, and weighted linearized eigenvalues.
* `PaperLib.NonlocalPorousMedium.IsFastDiffusionWeakFlow`,
  `PaperLib.NonlocalPorousMedium.IsRescaledFastDiffusionFlow`,
  `PaperLib.NonlocalPorousMedium.IsFastDiffusionWeakFlow.isRescaledFastDiffusionFlow`,
  `PaperLib.NonlocalPorousMedium.IsFractionalLaneEmdenProfile.sepVarFlow_isFastDiffusionWeakFlow`:
  weak fast-diffusion flows, rescaling theorem, and separation-of-variables witness.
* `PaperLib.NonlocalPorousMedium.isFractionalWeightedEigenvalue_first`,
  `PaperLib.NonlocalPorousMedium.isNondegenerateFractionalProfile_iff_not_eigenvalue_zero`,
  `PaperLib.NonlocalPorousMedium.fracSeminormSq_eq_of_isFractionalLaneEmdenProfile`,
  `PaperLib.NonlocalPorousMedium.IsFractionalLaneEmdenProfile.pos_fracSeminormSq_and_integral`:
  unconditional spectral, integrability, and energy identities.
* `PaperLib.NonlocalPorousMedium.FractionalFastDiffusionOptimalRateConjecture`,
  `PaperLib.NonlocalPorousMedium.FractionalFastDiffusionOptimalRateConjecture.optimal_rate_decay`:
  canonical open conjecture and conditional decay projection.
-/

public section

noncomputable section

namespace PaperLib.NonlocalPorousMedium

open Filter MeasureTheory Set TopologicalSpace TauCeti PaperLib.PDE
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ContDiff Distributions ENNReal Real Topology

/-! ### 1. Extinction-Time Logarithmic Rescaling -/

section Rescaling

/-- Logarithmic extinction-time change of variables `t(s) = tStar * (1 - exp (-s / tStar))`,
mapping `[0, ∞)` onto `[0, tStar)` for `tStar > 0`. -/
def rescaleTime (tStar s : ℝ) : ℝ :=
  tStar * (1 - Real.exp (-s / tStar))

/-- Definitional formula for `PaperLib.NonlocalPorousMedium.rescaleTime`. -/
theorem rescaleTime_def (tStar s : ℝ) :
    rescaleTime tStar s = tStar * (1 - Real.exp (-s / tStar)) := by
  rfl

@[simp, grind =]
theorem rescaleTime_zero (tStar : ℝ) : rescaleTime tStar 0 = 0 := by
  simp [rescaleTime_def]

/-- Nonnegativity of `rescaleTime tStar s` for `0 ≤ tStar` and `0 ≤ s`. -/
theorem rescaleTime_nonneg {tStar s : ℝ} (ht : 0 ≤ tStar) (hs : 0 ≤ s) :
    0 ≤ rescaleTime tStar s := by
  rw [rescaleTime_def]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hexp : Real.exp (-s / tStar) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      exact neg_nonpos.mpr (div_nonneg hs ht_pos.le)
    exact mul_nonneg ht_pos.le (sub_nonneg.mpr hexp)

/-- Strict upper bound `rescaleTime tStar s < tStar` for `0 < tStar`. -/
theorem rescaleTime_lt {tStar s : ℝ} (ht : 0 < tStar) :
    rescaleTime tStar s < tStar := by
  rw [rescaleTime_def]
  have h1 : 1 - Real.exp (-s / tStar) < 1 := sub_lt_self 1 (Real.exp_pos _)
  nlinarith

/-- For `0 < tStar` and `0 ≤ s`, `rescaleTime tStar s ∈ Set.Ico 0 tStar`. -/
theorem rescaleTime_mem_Ico {tStar s : ℝ} (ht : 0 < tStar) (hs : 0 ≤ s) :
    rescaleTime tStar s ∈ Set.Ico 0 tStar :=
  ⟨rescaleTime_nonneg ht.le hs, rescaleTime_lt ht⟩

/-- For `0 < tStar` and `0 < s`, `rescaleTime tStar s ∈ Set.Ioo 0 tStar`. -/
theorem rescaleTime_mem_Ioo {tStar s : ℝ} (ht : 0 < tStar) (hs : 0 < s) :
    rescaleTime tStar s ∈ Set.Ioo 0 tStar := by
  refine ⟨?_, rescaleTime_lt ht⟩
  rw [rescaleTime_def]
  have hexp : Real.exp (-s / tStar) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div]
    exact neg_neg_iff_pos.mpr (div_pos hs ht)
  exact mul_pos ht (sub_pos.mpr hexp)

/-- Exact identity `1 - rescaleTime tStar s / tStar = Real.exp (-s / tStar)` for `tStar ≠ 0`. -/
theorem one_sub_rescaleTime_div {tStar : ℝ} (ht : tStar ≠ 0) (s : ℝ) :
    1 - rescaleTime tStar s / tStar = Real.exp (-s / tStar) := by
  rw [rescaleTime_def, mul_div_cancel_left₀ _ ht]
  ring

/-- Exact distance to extinction `tStar - rescaleTime tStar s = tStar * Real.exp (-s / tStar)`. -/
theorem tStar_sub_rescaleTime (tStar s : ℝ) :
    tStar - rescaleTime tStar s = tStar * Real.exp (-s / tStar) := by
  rw [rescaleTime_def]
  ring

/-- Strict monotonicity of `rescaleTime tStar` for `0 < tStar`. -/
theorem strictMono_rescaleTime {tStar : ℝ} (ht : 0 < tStar) :
    StrictMono (rescaleTime tStar) := by
  intro s₁ s₂ hs
  rw [rescaleTime_def, rescaleTime_def]
  refine mul_lt_mul_of_pos_left (sub_lt_sub_left ?_ 1) ht
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hs) ht)

/-- Continuity of `rescaleTime tStar`. -/
theorem continuous_rescaleTime (tStar : ℝ) : Continuous (rescaleTime tStar) := by
  have heq : rescaleTime tStar = fun s ↦ tStar * (1 - Real.exp (-s / tStar)) :=
    funext (rescaleTime_def tStar)
  rw [heq]
  fun_prop

/-- Smoothness (`ContDiff ℝ ∞`) of `rescaleTime tStar`. -/
theorem contDiff_rescaleTime (tStar : ℝ) : ContDiff ℝ ∞ (rescaleTime tStar) := by
  have heq : rescaleTime tStar = fun s ↦ tStar * (1 - Real.exp (-s / tStar)) :=
    funext (rescaleTime_def tStar)
  rw [heq]
  fun_prop

/-- Classical derivative of `rescaleTime tStar` for `tStar ≠ 0`. -/
theorem hasDerivAt_rescaleTime {tStar : ℝ} (ht : tStar ≠ 0) (s : ℝ) :
    HasDerivAt (rescaleTime tStar) (Real.exp (-s / tStar)) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ -τ / tStar) (-tStar⁻¹) s := by
    have hneg : HasDerivAt (fun τ : ℝ ↦ (-τ) * tStar⁻¹) ((-1) * tStar⁻¹) s :=
      (hasDerivAt_neg s).mul_const tStar⁻¹
    simpa only [div_eq_mul_inv, neg_one_mul] using hneg
  have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - Real.exp (-τ / tStar))
      (-(Real.exp (-s / tStar) * (-tStar⁻¹))) s :=
    h1.exp.const_sub 1
  have h2 : HasDerivAt (fun τ : ℝ ↦ tStar * (1 - Real.exp (-τ / tStar)))
      (Real.exp (-s / tStar)) s := by
    refine (hsub.const_mul tStar).congr_deriv ?_
    field_simp [ht]
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ rescaleTime_def tStar τ)

/-- As `s → ∞`, `rescaleTime tStar s` approaches `tStar` from below when `0 < tStar`. -/
theorem tendsto_rescaleTime_atTop {tStar : ℝ} (ht : 0 < tStar) :
    Tendsto (rescaleTime tStar) atTop (𝓝[<] tStar) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun s ↦ rescaleTime_lt ht⟩
  have hlin : Tendsto (fun s : ℝ ↦ -s / tStar) atTop atBot := by
    have hneg : Tendsto (fun s : ℝ ↦ -s) atTop atBot := tendsto_neg_atTop_atBot
    simpa only [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr ht)
  have hexp : Tendsto (fun s : ℝ ↦ tStar * (1 - Real.exp (-s / tStar)))
      atTop (𝓝 (tStar * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hlin))
  have heq : (fun s : ℝ ↦ tStar * (1 - Real.exp (-s / tStar))) = rescaleTime tStar :=
    funext fun s ↦ (rescaleTime_def tStar s).symm
  rw [heq] at hexp
  simpa only [sub_zero, mul_one] using hexp

/-- Amplitude rescaling factor `exp (s / ((q - 2) * tStar)) = (1 - t / tStar) ^ (-1 / (q - 2))`
matching the fast-diffusion self-similar scaling near extinction time `tStar`. -/
def rescaleFactor (q tStar s : ℝ) : ℝ :=
  Real.exp (s / ((q - 2) * tStar))

/-- Definitional formula for `PaperLib.NonlocalPorousMedium.rescaleFactor`. -/
theorem rescaleFactor_def (q tStar s : ℝ) :
    rescaleFactor q tStar s = Real.exp (s / ((q - 2) * tStar)) := by
  rfl

@[simp, grind =]
theorem rescaleFactor_zero (q tStar : ℝ) : rescaleFactor q tStar 0 = 1 := by
  simp [rescaleFactor_def]

/-- Strict positivity of `rescaleFactor`. -/
theorem rescaleFactor_pos (q tStar s : ℝ) : 0 < rescaleFactor q tStar s :=
  Real.exp_pos _

/-- Continuity of `s ↦ rescaleFactor q tStar s`. -/
theorem continuous_rescaleFactor (q tStar : ℝ) : Continuous (rescaleFactor q tStar) := by
  have heq : rescaleFactor q tStar = fun s ↦ Real.exp (s / ((q - 2) * tStar)) :=
    funext (rescaleFactor_def q tStar)
  rw [heq]
  fun_prop

/-- Equivalence `(1 - rescaleTime tStar s / tStar) ^ (-(q - 2)⁻¹) = rescaleFactor q tStar s`
for `q ≠ 2` and `tStar ≠ 0`. -/
theorem one_sub_rescaleTime_div_rpow {q tStar : ℝ} (hq : q ≠ 2) (ht : tStar ≠ 0) (s : ℝ) :
    (1 - rescaleTime tStar s / tStar) ^ (-((q - 2)⁻¹)) = rescaleFactor q tStar s := by
  rw [one_sub_rescaleTime_div ht s, ← Real.exp_mul, rescaleFactor_def]
  congr 1
  have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq
  field_simp [hq2, ht]

/-- Derivative identity for `(rescaleFactor q tStar s) ^ (q - 1)`. -/
theorem hasDerivAt_rescaleFactor_rpow {q tStar : ℝ} (hq : q ≠ 2) (ht : tStar ≠ 0) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (rescaleFactor q tStar τ) ^ (q - 1))
      (((q - 1) / ((q - 2) * tStar)) * (rescaleFactor q tStar s) ^ (q - 1)) s := by
  have heq : ∀ τ : ℝ, (rescaleFactor q tStar τ) ^ (q - 1) =
      Real.exp (((q - 1) / ((q - 2) * tStar)) * τ) := fun τ ↦ by
    rw [rescaleFactor_def, ← Real.exp_mul]
    congr 1
    have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq
    field_simp [hq2, ht]
  have hlin : HasDerivAt (fun τ : ℝ ↦ ((q - 1) / ((q - 2) * tStar)) * τ)
      ((q - 1) / ((q - 2) * tStar)) s := by
    have h1 := (hasDerivAt_id s).const_mul ((q - 1) / ((q - 2) * tStar))
    exact h1.congr_deriv (mul_one _)
  refine (hlin.exp.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall heq)
  rw [← heq s, mul_comm]

/-- Time-rescaled trajectory `v(s) = rescaleFactor q tStar s • u (rescaleTime tStar s)` in
`FractionalSobolev.tildeSubmodule E θ Ω`. -/
def rescaledFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) (s : ℝ) :
    FractionalSobolev.tildeSubmodule E θ Ω :=
  rescaleFactor q tStar s • u (rescaleTime tStar s)

/-- Definitional formula for `PaperLib.NonlocalPorousMedium.rescaledFlow`. -/
theorem rescaledFlow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) (s : ℝ) :
    rescaledFlow q tStar u s = rescaleFactor q tStar s • u (rescaleTime tStar s) := by
  rfl

@[simp, grind =]
theorem rescaledFlow_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) (s : ℝ) :
    rescaledFlow q tStar u s = rescaleFactor q tStar s • u (rescaleTime tStar s) := by
  rfl

end Rescaling

/-! ### 2. Fractional Lane–Emden Profiles, Linearization, and Unconditional Properties -/

section LaneEmdenAndSpectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `IsFractionalLaneEmdenProfile q tStar φ` asserts that `φ ∈ tildeSubmodule E θ Ω` is a
positive weak solution of the stationary fractional Lane–Emden–Fowler equation
`(-Δ)^θ φ = (λ_q / tStar) φ^{q-1}` in `Ω` (`λ_q = (q - 1) / (q - 2)`) with exterior
Dirichlet condition `φ = 0` outside `Ω`. -/
def IsFractionalLaneEmdenProfile {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) : Prop :=
  (∀ᵐ x ∂(volume.restrict Ω), 0 < φ.1.toLp x) ∧
    ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
      φ.1.fracDirichletForm η.1 =
        ((q - 1) / ((q - 2) * tStar)) *
          ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x

/-- Definitional unfolding of `PaperLib.NonlocalPorousMedium.IsFractionalLaneEmdenProfile`. -/
theorem isFractionalLaneEmdenProfile_def {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    IsFractionalLaneEmdenProfile q tStar φ =
      ((∀ᵐ x ∂(volume.restrict Ω), 0 < φ.1.toLp x) ∧
        ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          φ.1.fracDirichletForm η.1 =
            ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x) := by
  rfl

/-- Unfolding equivalence for `PaperLib.NonlocalPorousMedium.IsFractionalLaneEmdenProfile`. -/
theorem isFractionalLaneEmdenProfile_iff {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    IsFractionalLaneEmdenProfile q tStar φ ↔
      (∀ᵐ x ∂(volume.restrict Ω), 0 < φ.1.toLp x) ∧
        ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          φ.1.fracDirichletForm η.1 =
            ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x :=
  Iff.rfl

/-- Every fractional Lane–Emden profile on a nonempty open set `Ω` is nonzero. -/
theorem IsFractionalLaneEmdenProfile.ne_zero {θ q tStar : ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    φ ≠ 0 := by
  intro h0
  have hae_pos : ∀ᵐ x ∂(volume.restrict Ω), 0 < φ.1.toLp x := hφ.1
  have hae_zero : ∀ᵐ x ∂(volume.restrict Ω), φ.1.toLp x = 0 := by
    have hlp : (φ.1.toLp : E → ℝ) =ᵐ[volume] 0 := by
      have hsub : φ.1 = 0 := congrArg Subtype.val h0
      rw [hsub, RealFracSobolev.toLp_zero]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure E)
    exact ae_restrict_of_ae hlp
  have hfalse : ∀ᵐ x ∂(volume.restrict Ω), False := by
    filter_upwards [hae_pos, hae_zero] with x hx_pos hx_zero
    linarith
  have hvol_zero : volume Ω = 0 := by
    simpa [ae_iff] using hfalse
  exact (hΩ_open.measure_pos volume hΩ_ne).ne' hvol_zero

/-- `IsNondegenerateFractionalProfile q tStar φ` asserts that the linearized operator
`ℒ_{φ,θ} h = (-Δ)^θ h - (q - 1) (λ_q / tStar) φ^{q - 2} h` has trivial kernel in
`tildeSubmodule E θ Ω`. -/
def IsNondegenerateFractionalProfile {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) : Prop :=
  ∀ h : FractionalSobolev.tildeSubmodule E θ Ω,
    (∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
      h.1.fracDirichletForm η.1 =
        (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
          ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x) →
    h = 0

/-- Definitional unfolding of `PaperLib.NonlocalPorousMedium.IsNondegenerateFractionalProfile`. -/
theorem isNondegenerateFractionalProfile_def {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    IsNondegenerateFractionalProfile q tStar φ =
      (∀ h : FractionalSobolev.tildeSubmodule E θ Ω,
        (∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          h.1.fracDirichletForm η.1 =
            (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x) →
        h = 0) := by
  rfl

/-- Unfolding equivalence for `PaperLib.NonlocalPorousMedium.IsNondegenerateFractionalProfile`. -/
theorem isNondegenerateFractionalProfile_iff {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    IsNondegenerateFractionalProfile q tStar φ ↔
      ∀ h : FractionalSobolev.tildeSubmodule E θ Ω,
        (∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          h.1.fracDirichletForm η.1 =
            (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x) →
        h = 0 :=
  Iff.rfl

/-- `IsFractionalWeightedEigenvalue q tStar φ ν` holds when `ν : ℝ` is a weak eigenvalue of
`ℒ_{φ,θ} h = ν φ^{q - 2} h` on `tildeSubmodule E θ Ω`, i.e., there exists a nonzero eigenfunction
`h : tildeSubmodule E θ Ω` pairing to `ν ∫_Ω |φ|^{q - 2} h η`. -/
def IsFractionalWeightedEigenvalue {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (ν : ℝ) : Prop :=
  ∃ h : FractionalSobolev.tildeSubmodule E θ Ω, h ≠ 0 ∧
    ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
      h.1.fracDirichletForm η.1 -
        (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
          ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x =
        ν * ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x

/-- Definitional unfolding of `PaperLib.NonlocalPorousMedium.IsFractionalWeightedEigenvalue`. -/
theorem isFractionalWeightedEigenvalue_def {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (ν : ℝ) :
    IsFractionalWeightedEigenvalue q tStar φ ν =
      (∃ h : FractionalSobolev.tildeSubmodule E θ Ω, h ≠ 0 ∧
        ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          h.1.fracDirichletForm η.1 -
            (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x =
            ν * ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x) := by
  rfl

/-- Unfolding equivalence for `PaperLib.NonlocalPorousMedium.IsFractionalWeightedEigenvalue`. -/
theorem isFractionalWeightedEigenvalue_iff {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (ν : ℝ) :
    IsFractionalWeightedEigenvalue q tStar φ ν ↔
      ∃ h : FractionalSobolev.tildeSubmodule E θ Ω, h ≠ 0 ∧
        ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          h.1.fracDirichletForm η.1 -
            (q - 1) * ((q - 1) / ((q - 2) * tStar)) *
              ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x =
            ν * ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * h.1.toLp x * η.1.toLp x :=
  Iff.rfl

/-- **First weighted eigenvalue of `ℒ_{φ,θ}`**: for any fractional Lane–Emden profile `φ` on a
nonempty open set `Ω` with `q > 2` and `tStar > 0`, the value `-(q - 1) / tStar` is strictly
negative and is an eigenvalue under `IsFractionalWeightedEigenvalue` with eigenfunction `φ`. -/
theorem isFractionalWeightedEigenvalue_first {θ q tStar : ℝ} {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hq : 2 < q) (ht : 0 < tStar)
    {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    -(q - 1) / tStar < 0 ∧ IsFractionalWeightedEigenvalue q tStar φ (-(q - 1) / tStar) := by
  have hneg : -(q - 1) / tStar < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos (by linarith) ht
  refine ⟨hneg, φ, hφ.ne_zero hΩ_open hΩ_ne, fun η ↦ ?_⟩
  have hq2 : q - 2 ≠ 0 := by linarith
  rw [hφ.2 η]
  set I : ℝ := ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x
  calc ((q - 1) / ((q - 2) * tStar)) * I - (q - 1) * ((q - 1) / ((q - 2) * tStar)) * I
      = (-(q - 2)) * ((q - 1) / ((q - 2) * tStar)) * I := by ring
    _ = (-(q - 1) / tStar) * I := by
        congr 1
        field_simp [hq2, ht.ne']

/-- **Nondegeneracy iff `0` is not a weighted eigenvalue**: `IsNondegenerateFractionalProfile`
holds if and only if `0` is not an eigenvalue under `IsFractionalWeightedEigenvalue`. -/
theorem isNondegenerateFractionalProfile_iff_not_eigenvalue_zero {θ q tStar : ℝ} {Ω : Set E}
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    IsNondegenerateFractionalProfile q tStar φ ↔
      ¬ IsFractionalWeightedEigenvalue q tStar φ 0 := by
  rw [isNondegenerateFractionalProfile_iff, isFractionalWeightedEigenvalue_iff]
  simp only [zero_mul, sub_eq_zero, not_exists, not_and]
  constructor
  · intro hnd h hne heq
    exact hne (hnd h heq)
  · intro hnot h heq
    by_contra hne
    exact hnot h hne heq

/-- **Subcritical `L^q` membership**: for `[Nontrivial E]`, `0 < θ`, `2 ≤ q` with
`q ≤ RealFracSobolev.critExp E θ` whenever `2 * θ < Module.finrank ℝ E`, every
`u : RealFracSobolev E θ` belongs to `L^q(E)` via `toLpQCLM` or `toLpQCLMOfFinrankLe`. -/
theorem memLp_of_subcritical [Nontrivial E] {θ q : ℝ} (hθ : 0 < θ) (hq : 2 ≤ q)
    (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (u : RealFracSobolev E θ) :
    MemLp u.toLp (ENNReal.ofReal q) (volume : Measure E) := by
  have hfact : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  by_cases hN : 2 * θ < (Module.finrank ℝ E : ℝ)
  · exact (Lp.memLp (RealFracSobolev.toLpQCLM hθ hN hq (hsub hN) u)).ae_eq
      (RealFracSobolev.toLpQCLM_ae hθ hN hq (hsub hN) u)
  · push Not at hN
    exact (Lp.memLp (RealFracSobolev.toLpQCLMOfFinrankLe hN hq u)).ae_eq
      (RealFracSobolev.toLpQCLMOfFinrankLe_ae hN hq u)

/-- **Global `L^q` integrability**: in the subcritical/supercritical Sobolev range `2 ≤ q`,
`|u.toLp| ^ q` is integrable on `E`. -/
theorem integrable_abs_rpow_of_subcritical [Nontrivial E] {θ q : ℝ} (hθ : 0 < θ) (hq : 2 ≤ q)
    (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (u : RealFracSobolev E θ) :
    Integrable (fun x : E ↦ |u.toLp x| ^ q) volume := by
  have hq_pos : 0 < q := by linarith
  have hint := (memLp_of_subcritical hθ hq hsub u).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using hint

/-- **Domain `L^q` integrability**: in the subcritical/supercritical Sobolev range `2 ≤ q`,
`|u.toLp| ^ q` is integrable on any set `Ω : Set E`. -/
theorem integrableOn_abs_rpow_of_subcritical [Nontrivial E] {θ q : ℝ} (hθ : 0 < θ) (hq : 2 ≤ q)
    (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (Ω : Set E) (u : RealFracSobolev E θ) :
    IntegrableOn (fun x : E ↦ |u.toLp x| ^ q) Ω volume :=
  (integrable_abs_rpow_of_subcritical hθ hq hsub u).integrableOn

private theorem rpow_sub_two_mul_mul_le_sum_rpow {q a b c : ℝ} (hq : 2 < q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ (q - 2) * b * c ≤ a ^ q + b ^ q + c ^ q := by
  set M : ℝ := max a (max b c)
  have haM : a ≤ M := le_max_left a _
  have hbM : b ≤ M := (le_max_left b c).trans (le_max_right a _)
  have hcM : c ≤ M := (le_max_right b c).trans (le_max_right a _)
  have hM_nn : 0 ≤ M := ha.trans haM
  have hq2_nn : 0 ≤ q - 2 := by linarith
  have hprod : a ^ (q - 2) * b * c ≤ M ^ q := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have ha0 : a = 0 := le_antisymm (haM.trans hM0.symm.le) ha
      have hb0 : b = 0 := le_antisymm (hbM.trans hM0.symm.le) hb
      have hc0 : c = 0 := le_antisymm (hcM.trans hM0.symm.le) hc
      rw [ha0, hb0, hc0, mul_zero]
      exact Real.rpow_nonneg hM_nn q
    · have ha_pow : a ^ (q - 2) ≤ M ^ (q - 2) := Real.rpow_le_rpow ha haM hq2_nn
      have h1 : a ^ (q - 2) * b * c ≤ M ^ (q - 2) * M * M :=
        mul_le_mul (mul_le_mul ha_pow hbM hb (by positivity)) hcM hc (by positivity)
      have hMq : M ^ (q - 2) * M * M = M ^ q := by
        rw [mul_assoc, ← sq, ← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]
        congr 1
        norm_num
      exact h1.trans_eq hMq
  have hM_le : M ^ q ≤ a ^ q + b ^ q + c ^ q := by
    dsimp only [M]
    rcases le_total a (max b c) with hle | hle
    · rw [max_eq_right hle]
      rcases le_total b c with hbc | hbc
      · rw [max_eq_right hbc]
        linarith [Real.rpow_nonneg ha q, Real.rpow_nonneg hb q]
      · rw [max_eq_left hbc]
        linarith [Real.rpow_nonneg ha q, Real.rpow_nonneg hc q]
    · rw [max_eq_left hle]
      linarith [Real.rpow_nonneg hb q, Real.rpow_nonneg hc q]
  exact hprod.trans hM_le

/-- **Weighted triple-product integrability**: for `[Nontrivial E]`, `0 < θ`, and subcritical
`q > 2`, every triple `u, v, w : RealFracSobolev E θ` satisfies
`Integrable (fun x ↦ |u.toLp x| ^ (q - 2) * v.toLp x * w.toLp x) volume` (and on `Ω`). -/
theorem integrable_weighted_triple_of_subcritical [Nontrivial E] {θ q : ℝ} (hθ : 0 < θ)
    (hq : 2 < q) (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (u v w : RealFracSobolev E θ) :
    Integrable (fun x : E ↦ |u.toLp x| ^ (q - 2) * v.toLp x * w.toLp x) volume := by
  have hu := integrable_abs_rpow_of_subcritical hθ hq.le hsub u
  have hv := integrable_abs_rpow_of_subcritical hθ hq.le hsub v
  have hw := integrable_abs_rpow_of_subcritical hθ hq.le hsub w
  have hmeas : AEStronglyMeasurable
      (fun x : E ↦ |u.toLp x| ^ (q - 2) * v.toLp x * w.toLp x) volume :=
    ((((Lp.aestronglyMeasurable u.toLp).norm.aemeasurable.pow_const (q - 2)).mul
      (Lp.aestronglyMeasurable v.toLp).aemeasurable).mul
      (Lp.aestronglyMeasurable w.toLp).aemeasurable).aestronglyMeasurable
  refine (hu.add (hv.add hw)).mono' hmeas (.of_forall fun x ↦ ?_)
  have hnorm : ‖|u.toLp x| ^ (q - 2) * v.toLp x * w.toLp x‖ =
      |u.toLp x| ^ (q - 2) * |v.toLp x| * |w.toLp x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [hnorm, ← add_assoc]
  exact rpow_sub_two_mul_mul_le_sum_rpow hq (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

/-- **Domain weighted triple-product integrability**: `|u.toLp| ^ (q - 2) * v.toLp * w.toLp`
is integrable on any `Ω : Set E` for subcritical `q > 2`. -/
theorem integrableOn_weighted_triple_of_subcritical [Nontrivial E] {θ q : ℝ} (hθ : 0 < θ)
    (hq : 2 < q) (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (Ω : Set E) (u v w : RealFracSobolev E θ) :
    IntegrableOn (fun x : E ↦ |u.toLp x| ^ (q - 2) * v.toLp x * w.toLp x) Ω volume :=
  (integrable_weighted_triple_of_subcritical hθ hq hsub u v w).integrableOn

/-- **Exact Lane–Emden energy identity**: testing `IsFractionalLaneEmdenProfile q tStar φ` with
`η = φ` gives `φ.1.fracSeminormSq = ((q - 1) / ((q - 2) * tStar)) * ∫ x in Ω, |φ.1.toLp x| ^ q`. -/
theorem fracSeminormSq_eq_of_isFractionalLaneEmdenProfile {θ q tStar : ℝ} {Ω : Set E}
    (hq : 0 < q) {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    φ.1.fracSeminormSq =
      ((q - 1) / ((q - 2) * tStar)) * ∫ x in Ω, |φ.1.toLp x| ^ q := by
  rw [RealFracSobolev.fracSeminormSq_def, hφ.2 φ]
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  by_cases hx : φ.1.toLp x = 0
  · rw [hx, abs_zero, mul_zero, Real.zero_rpow hq.ne']
  · have hpos : 0 < |φ.1.toLp x| := abs_pos.mpr hx
    calc |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * φ.1.toLp x
        = |φ.1.toLp x| ^ (q - 2) * |φ.1.toLp x| ^ (2 : ℝ) := by
          rw [mul_assoc, ← sq, ← sq_abs (φ.1.toLp x), Real.rpow_two]
      _ = |φ.1.toLp x| ^ ((q - 2) + 2) := (Real.rpow_add hpos _ _).symm
      _ = |φ.1.toLp x| ^ q := by ring_nf

/-- **Honest positivity of both sides of the Lane–Emden energy identity**: for `[Nontrivial E]`,
`0 < θ < 1`, bounded nonempty open `Ω`, subcritical `q > 2`, and `tStar > 0`, every profile
`φ` has integrable `|φ| ^ q` on `Ω` via `toLpQCLM` / `toLpQCLMOfFinrankLe` and strictly positive
`φ.1.fracSeminormSq` and `∫ x in Ω, |φ.1.toLp x| ^ q`. -/
theorem IsFractionalLaneEmdenProfile.pos_fracSeminormSq_and_integral [Nontrivial E]
    {θ q tStar : ℝ} {Ω : Set E} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hq : 2 < q)
    (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q ≤ RealFracSobolev.critExp E θ)
    (ht : 0 < tStar) {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    IntegrableOn (fun x : E ↦ |φ.1.toLp x| ^ q) Ω volume ∧
      0 < φ.1.fracSeminormSq ∧ 0 < ∫ x in Ω, |φ.1.toLp x| ^ q := by
  have hint := integrableOn_abs_rpow_of_subcritical hθ₀ hq.le hsub Ω φ.1
  obtain ⟨C, hC_pos, hC⟩ :=
    FractionalSobolev.exists_norm_sq_le_fracSeminormSq_on_tildeSubmodule hθ₀ hθ₁ hΩ_bdd
  have hφ_ne : φ ≠ 0 := hφ.ne_zero hΩ_open hΩ_ne
  have hval_ne : φ.1 ≠ 0 := fun h0 ↦ hφ_ne (Subtype.ext h0)
  have hnorm_pos : 0 < ‖φ.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hval_ne)
  have hpoincare := hC φ.1 φ.2
  have hsemi_pos : 0 < φ.1.fracSeminormSq := by
    by_contra hle
    push Not at hle
    have hmul : C * φ.1.fracSeminormSq ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC_pos.le hle
    linarith
  have hcoef : 0 < (q - 1) / ((q - 2) * tStar) :=
    div_pos (by linarith) (mul_pos (by linarith) ht)
  have hid := fracSeminormSq_eq_of_isFractionalLaneEmdenProfile (by linarith) hφ
  have hint_pos : 0 < ∫ x in Ω, |φ.1.toLp x| ^ q := by
    by_contra hle
    push Not at hle
    have hmul : ((q - 1) / ((q - 2) * tStar)) * ∫ x in Ω, |φ.1.toLp x| ^ q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef.le hle
    linarith
  exact ⟨hint, hsemi_pos, hint_pos⟩

end LaneEmdenAndSpectrum

/-! ### 3. Weak Fast-Diffusion Flows, Rescaled Flows, and Optimal Rate Conjecture -/

section WeakFlowDefs

/-- `IsFastDiffusionWeakFlow E θ q tStar Ω u` states that
`u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω` is continuous on `[0, tStar)`, positive a.e. on
`Ω` for every `t ∈ [0, tStar)`, and solves the fractional fast-diffusion equation
`∂_t (porosityPhi (q - 1) (u t)) + (-Δ)^θ (u t) = 0` in the weak time-derivative sense
`TauCeti.HasWeakLineDerivOn` on `(0, T)` for every `T < tStar` against every test function
`η : FractionalSobolev.tildeSubmodule E θ Ω`. -/
def IsFastDiffusionWeakFlow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (θ q tStar : ℝ) (Ω : Set E) (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) : Prop :=
  ContinuousOn u (Set.Ico 0 tStar) ∧
    (∀ t ∈ Set.Ico 0 tStar, ∀ᵐ x ∂(volume.restrict Ω), 0 < (u t).1.toLp x) ∧
    ∀ T : ℝ, T < tStar → ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
      HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 T, isOpen_Ioo⟩
        (fun t ↦ ∫ x in Ω, porosityPhi (q - 1) ((u t).1.toLp x) * η.1.toLp x)
        (fun t ↦ -((u t).1.fracDirichletForm η.1)) 1

/-- Definitional unfolding of `PaperLib.NonlocalPorousMedium.IsFastDiffusionWeakFlow`. -/
theorem isFastDiffusionWeakFlow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {θ q tStar : ℝ} {Ω : Set E}
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) :
    IsFastDiffusionWeakFlow E θ q tStar Ω u =
      (ContinuousOn u (Set.Ico 0 tStar) ∧
        (∀ t ∈ Set.Ico 0 tStar, ∀ᵐ x ∂(volume.restrict Ω), 0 < (u t).1.toLp x) ∧
        ∀ T : ℝ, T < tStar → ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun t ↦ ∫ x in Ω, porosityPhi (q - 1) ((u t).1.toLp x) * η.1.toLp x)
            (fun t ↦ -((u t).1.fracDirichletForm η.1)) 1) := by
  rfl

/-- Unfolding equivalence for `PaperLib.NonlocalPorousMedium.IsFastDiffusionWeakFlow`. -/
theorem isFastDiffusionWeakFlow_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {θ q tStar : ℝ} {Ω : Set E}
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) :
    IsFastDiffusionWeakFlow E θ q tStar Ω u ↔
      ContinuousOn u (Set.Ico 0 tStar) ∧
        (∀ t ∈ Set.Ico 0 tStar, ∀ᵐ x ∂(volume.restrict Ω), 0 < (u t).1.toLp x) ∧
        ∀ T : ℝ, T < tStar → ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 T, isOpen_Ioo⟩
            (fun t ↦ ∫ x in Ω, porosityPhi (q - 1) ((u t).1.toLp x) * η.1.toLp x)
            (fun t ↦ -((u t).1.fracDirichletForm η.1)) 1 :=
  Iff.rfl

/-- `IsRescaledFastDiffusionFlow E θ q tStar Ω v` states that
`v : ℝ → FractionalSobolev.tildeSubmodule E θ Ω` is continuous on `[0, ∞)`, positive a.e. on `Ω`
for every `s ≥ 0`, and solves the rescaled fractional fast-diffusion equation
`∂_s (porosityPhi (q - 1) (v s)) + (-Δ)^θ (v s) = (λ_q / tStar) porosityPhi (q - 1) (v s)` in
the weak time-derivative sense on every `(0, S)` against every `η : tildeSubmodule E θ Ω`. -/
def IsRescaledFastDiffusionFlow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (θ q tStar : ℝ) (Ω : Set E) (v : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) : Prop :=
  ContinuousOn v (Set.Ici 0) ∧
    (∀ s ∈ Set.Ici 0, ∀ᵐ x ∂(volume.restrict Ω), 0 < (v s).1.toLp x) ∧
    ∀ S : ℝ, ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
      HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 S, isOpen_Ioo⟩
        (fun s ↦ ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x)
        (fun s ↦ -((v s).1.fracDirichletForm η.1) +
          ((q - 1) / ((q - 2) * tStar)) *
            ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x) 1

/-- Definitional unfolding of `PaperLib.NonlocalPorousMedium.IsRescaledFastDiffusionFlow`. -/
theorem isRescaledFastDiffusionFlow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {θ q tStar : ℝ} {Ω : Set E}
    (v : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) :
    IsRescaledFastDiffusionFlow E θ q tStar Ω v =
      (ContinuousOn v (Set.Ici 0) ∧
        (∀ s ∈ Set.Ici 0, ∀ᵐ x ∂(volume.restrict Ω), 0 < (v s).1.toLp x) ∧
        ∀ S : ℝ, ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 S, isOpen_Ioo⟩
            (fun s ↦ ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x)
            (fun s ↦ -((v s).1.fracDirichletForm η.1) +
              ((q - 1) / ((q - 2) * tStar)) *
                ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x) 1) := by
  rfl

/-- Unfolding equivalence for `PaperLib.NonlocalPorousMedium.IsRescaledFastDiffusionFlow`. -/
theorem isRescaledFastDiffusionFlow_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {θ q tStar : ℝ} {Ω : Set E}
    (v : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) :
    IsRescaledFastDiffusionFlow E θ q tStar Ω v ↔
      ContinuousOn v (Set.Ici 0) ∧
        (∀ s ∈ Set.Ici 0, ∀ᵐ x ∂(volume.restrict Ω), 0 < (v s).1.toLp x) ∧
        ∀ S : ℝ, ∀ η : FractionalSobolev.tildeSubmodule E θ Ω,
          HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 S, isOpen_Ioo⟩
            (fun s ↦ ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x)
            (fun s ↦ -((v s).1.fracDirichletForm η.1) +
              ((q - 1) / ((q - 2) * tStar)) *
                ∫ x in Ω, porosityPhi (q - 1) ((v s).1.toLp x) * η.1.toLp x) 1 :=
  Iff.rfl

end WeakFlowDefs

section WeakFlowAndConjecture

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem hasWeakLineDerivOn_Ioo_of_le {a b : ℝ} (hba : b ≤ a) (f f' : ℝ → ℝ) :
    HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo a b, isOpen_Ioo⟩ f f' 1 := by
  have h0 : (volume : Measure ℝ).restrict (Set.Ioo a b) = 0 := by
    simp [Set.Ioo_eq_empty_of_le hba]
  exact (hasWeakLineDerivOn_zero.congr_ae (by simp [h0, EventuallyEq])).congr_ae_deriv
    (by simp [h0, EventuallyEq])

private theorem integral_porosityPhi_smul_mul {θ : ℝ} {Ω : Set E} {q c : ℝ}
    (hq1 : 0 < q - 1) (hc : 0 < c) (u η : FractionalSobolev.tildeSubmodule E θ Ω) :
    (∫ x in Ω, porosityPhi (q - 1) ((c • u).1.toLp x) * η.1.toLp x) =
      c ^ (q - 1) * ∫ x in Ω, porosityPhi (q - 1) (u.1.toLp x) * η.1.toLp x := by
  have hae : (fun x : E ↦ porosityPhi (q - 1) ((c • u).1.toLp x) * η.1.toLp x) =ᵐ[
      volume.restrict Ω]
      fun x : E ↦ c ^ (q - 1) * (porosityPhi (q - 1) (u.1.toLp x) * η.1.toLp x) := by
    have hsmul : ((c • u).1.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ c * u.1.toLp x := by
      filter_upwards [Lp.coeFn_smul c u.1.toLp] with x hx
      change (c • u.1).toLp x = _
      rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [ae_restrict_of_ae hsmul] with x hx
    rw [hx, porosityPhi_mul, porosityPhi_eq_rpow_of_nonneg hq1 hc.le, mul_assoc]
  rw [integral_congr_ae hae, integral_const_mul]

private theorem inv_rescaleTime_cancel {tStar : ℝ} (ht : 0 < tStar) (s : ℝ) :
    tStar * Real.log (tStar / (tStar - rescaleTime tStar s)) = s := by
  rw [tStar_sub_rescaleTime, div_mul_eq_div_div, div_self ht.ne', one_div, Real.log_inv,
    Real.log_exp]
  field_simp [ht.ne']

private theorem rescaleTime_inv_cancel {tStar t : ℝ} (ht : 0 < tStar) (htt : t < tStar) :
    rescaleTime tStar (tStar * Real.log (tStar / (tStar - t))) = t := by
  have hpos : 0 < tStar - t := sub_pos.mpr htt
  have hdiv : 0 < tStar / (tStar - t) := div_pos ht hpos
  have hexp :
      -(tStar * Real.log (tStar / (tStar - t))) / tStar = -Real.log (tStar / (tStar - t)) := by
    field_simp [ht.ne']
  rw [rescaleTime_def, hexp, Real.exp_neg, Real.exp_log hdiv, inv_div]
  field_simp [ht.ne']
  ring

private theorem contDiffOn_invRescaleTime {tStar : ℝ} (ht : 0 < tStar) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ tStar * Real.log (tStar / (tStar - t))) (Set.Iio tStar) := by
  refine ContDiffOn.const_smul tStar ?_
  refine ContDiffOn.log ?_ fun t ht_mem ↦ (div_pos ht (sub_pos.mpr ht_mem)).ne'
  refine contDiffOn_const.div (contDiffOn_const.sub contDiffOn_id) fun t ht_mem ↦ ?_
  exact (sub_pos.mpr ht_mem).ne'

private theorem image_rescaleTime_Ioo {tStar S : ℝ} (ht : 0 < tStar) :
    rescaleTime tStar '' Set.Ioo 0 S = Set.Ioo 0 (rescaleTime tStar S) := by
  ext t
  constructor
  · rintro ⟨s, ⟨hs0, hsS⟩, rfl⟩
    exact ⟨(rescaleTime_mem_Ioo ht hs0).1, strictMono_rescaleTime ht hsS⟩
  · rintro ⟨ht0, htS⟩
    have htt : t < tStar := htS.trans (rescaleTime_lt ht)
    refine ⟨tStar * Real.log (tStar / (tStar - t)), ⟨?_, ?_⟩, rescaleTime_inv_cancel ht htt⟩
    · have h1 : 1 < tStar / (tStar - t) := by
        rw [one_lt_div (sub_pos.mpr htt)]
        linarith
      exact mul_pos ht (Real.log_pos h1)
    · by_contra hle
      push Not at hle
      have hmono := (strictMono_rescaleTime ht).monotone hle
      rw [rescaleTime_inv_cancel ht htt] at hmono
      linarith

/-- **Logarithmic rescaling transforms a fast-diffusion weak flow into a rescaled flow**:
if `u` satisfies `IsFastDiffusionWeakFlow E θ q tStar Ω u` with `0 < tStar` and `2 < q`, then
`rescaledFlow q tStar u` satisfies `IsRescaledFastDiffusionFlow E θ q tStar Ω`. -/
theorem IsFastDiffusionWeakFlow.isRescaledFastDiffusionFlow {θ q tStar : ℝ} {Ω : Set E}
    (hq : 2 < q) (ht : 0 < tStar)
    {u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω}
    (hu : IsFastDiffusionWeakFlow E θ q tStar Ω u) :
    IsRescaledFastDiffusionFlow E θ q tStar Ω (rescaledFlow q tStar u) := by
  have hq2_ne : q ≠ 2 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine (continuous_rescaleFactor q tStar).continuousOn.smul ?_
    exact hu.1.comp (continuous_rescaleTime tStar).continuousOn
      fun s hs ↦ rescaleTime_mem_Ico ht hs
  · intro s hs
    have hu_pos := hu.2.1 (rescaleTime tStar s) (rescaleTime_mem_Ico ht hs)
    have hsmul : ((rescaledFlow q tStar u s).1.toLp : E → ℝ) =ᵐ[volume]
        fun x : E ↦ rescaleFactor q tStar s * (u (rescaleTime tStar s)).1.toLp x := by
      filter_upwards [Lp.coeFn_smul (rescaleFactor q tStar s)
        (u (rescaleTime tStar s)).1.toLp] with x hx
      rw [rescaledFlow_apply]
      change (rescaleFactor q tStar s • (u (rescaleTime tStar s)).1).toLp x = _
      rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [ae_restrict_of_ae hsmul, hu_pos] with x hxeq hxp
    rw [hxeq]
    exact mul_pos (rescaleFactor_pos q tStar s) hxp
  · intro S η
    rcases le_or_gt S 0 with hS_le | _
    · exact hasWeakLineDerivOn_Ioo_of_le hS_le _ _
    set τ : ℝ → ℝ := rescaleTime tStar
    set T : ℝ := τ S
    have hT_lt : T < tStar := rescaleTime_lt ht
    set T' : ℝ := (T + tStar) / 2
    have hT_lt_T' : T < T' := by dsimp only [T']; linarith
    have hT'_lt : T' < tStar := by dsimp only [T']; linarith
    have h_weak := hu.2.2 T' hT'_lt η
    set g_u : ℝ → ℝ := fun t ↦ ∫ x in Ω, porosityPhi (q - 1) ((u t).1.toLp x) * η.1.toLp x
    set d_u : ℝ → ℝ := fun t ↦ -((u t).1.fracDirichletForm η.1)
    set g_v : ℝ → ℝ := fun s ↦
      ∫ x in Ω, porosityPhi (q - 1) ((rescaledFlow q tStar u s).1.toLp x) * η.1.toLp x
    set d_v : ℝ → ℝ := fun s ↦
      -((rescaledFlow q tStar u s).1.fracDirichletForm η.1) +
        ((q - 1) / ((q - 2) * tStar)) * g_v s
    have hg_v_eq : ∀ s : ℝ, g_v s = (rescaleFactor q tStar s) ^ (q - 1) * g_u (τ s) := fun s ↦ by
      dsimp only [g_v, g_u, rescaledFlow_apply]
      exact integral_porosityPhi_smul_mul hq1_pos (rescaleFactor_pos q tStar s) (u (τ s)) η
    have hd_v_eq : ∀ s : ℝ, d_v s = rescaleFactor q tStar s * d_u (τ s) +
        ((q - 1) / ((q - 2) * tStar)) *
          ((rescaleFactor q tStar s) ^ (q - 1) * g_u (τ s)) := fun s ↦ by
      dsimp only [d_v, d_u]
      rw [hg_v_eq s, rescaledFlow_apply]
      change -((rescaleFactor q tStar s • (u (τ s)).1).fracDirichletForm η.1) + _ = _
      rw [RealFracSobolev.fracDirichletForm_smul_left]
      ring
    have hτ_cd : ContDiffOn ℝ 1 τ (Set.Ioo 0 S) :=
      ((contDiff_rescaleTime tStar).of_le (by simp)).contDiffOn
    have hτ_inj : Set.InjOn τ (Set.Ioo 0 S) :=
      fun _ _ _ _ h ↦ (strictMono_rescaleTime ht).injective h
    have hτ_det : ∀ s ∈ Set.Ioo 0 S, (fderiv ℝ τ s).det ≠ 0 := fun s _ ↦ by
      have hd := (hasDerivAt_rescaleTime ht.ne' s).hasFDerivAt
      rw [hd.fderiv]
      simp [Real.exp_ne_zero]
    have hτ_maps : Set.MapsTo τ (Set.Ioo 0 S) (Set.Ioo 0 T') := fun s hs ↦ by
      have hm := rescaleTime_mem_Ioo ht hs.1
      exact ⟨hm.1, ((strictMono_rescaleTime ht) hs.2).trans hT_lt_T'⟩
    have hgu_loc : LocallyIntegrableOn (fun s ↦ g_u (τ s)) (Set.Ioo 0 S) volume :=
      h_weak.locallyIntegrableOn.comp_contDiffOn_diffeo isOpen_Ioo hτ_cd hτ_inj hτ_det hτ_maps
    have hdu_loc : LocallyIntegrableOn (fun s ↦ d_u (τ s)) (Set.Ioo 0 S) volume :=
      h_weak.locallyIntegrableOn_deriv.comp_contDiffOn_diffeo isOpen_Ioo hτ_cd hτ_inj hτ_det
        hτ_maps
    have hgv_loc : LocallyIntegrableOn g_v (Set.Ioo 0 S) volume := by
      have heq : g_v = fun s ↦ (rescaleFactor q tStar s) ^ (q - 1) * g_u (τ s) :=
        funext hg_v_eq
      rw [heq]
      have hcont : Continuous (fun s : ℝ ↦ (rescaleFactor q tStar s) ^ (q - 1)) :=
        (continuous_rescaleFactor q tStar).rpow_const fun _ ↦ Or.inr hq1_pos.le
      exact hgu_loc.continuousOn_smul isOpen_Ioo.isLocallyClosed hcont.continuousOn
    have hdv_loc : LocallyIntegrableOn d_v (Set.Ioo 0 S) volume := by
      have heq : d_v = fun s ↦ rescaleFactor q tStar s * d_u (τ s) +
          ((q - 1) / ((q - 2) * tStar)) * g_v s := by
        ext s; rw [hd_v_eq, hg_v_eq]
      rw [heq]
      refine (hdu_loc.continuousOn_smul isOpen_Ioo.isLocallyClosed
        (continuous_rescaleFactor q tStar).continuousOn).add ?_
      exact hgv_loc.continuousOn_smul isOpen_Ioo.isLocallyClosed
        (continuousOn_const (c := ((q - 1) / ((q - 2) * tStar))))
    rw [hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hgv_loc, hdv_loc, fun ψ ↦ ?_⟩
    set σ : ℝ → ℝ := fun t ↦ tStar * Real.log (tStar / (tStar - t))
    set exp_k : ℝ := -((q - 1) / (q - 2))
    set φ_fun : ℝ → ℝ := fun t ↦
      if t < tStar then (1 - t / tStar) ^ exp_k * (ψ : ℝ → ℝ) (σ t) else 0
    have hφ_on_Iio : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ (1 - t / tStar) ^ exp_k * (ψ : ℝ → ℝ) (σ t)) (Set.Iio tStar) := by
      refine ContDiffOn.mul ?_ (ψ.contDiff.comp_contDiffOn (contDiffOn_invRescaleTime ht))
      intro t ht_mem
      have hpos : 0 < 1 - t / tStar := by rw [sub_pos, div_lt_one ht]; exact ht_mem
      have hbase : ContDiffWithinAt ℝ ∞ (fun r : ℝ ↦ 1 - r / tStar) (Set.Iio tStar) t :=
        (contDiffOn_const.sub (contDiffOn_id.div_const tStar)) t ht_mem
      exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').comp_contDiffWithinAt t hbase
    have hφ_zero_Ioi : ∀ t ∈ Set.Ioi T, φ_fun t = 0 := fun t ht_gt ↦ by
      dsimp only [φ_fun]
      split_ifs with htt
      · have hσ_gt : S < σ t := by
          by_contra hle
          push Not at hle
          have hmono := (strictMono_rescaleTime ht).monotone hle
          rw [rescaleTime_inv_cancel ht htt] at hmono
          exact (lt_irrefl T) (ht_gt.trans_le hmono)
        have hnot : σ t ∉ tsupport (ψ : ℝ → ℝ) := fun hm ↦
          (ψ.tsupport_subset hm).2.not_ge hσ_gt.le
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
      · rfl
    have hφ_cd : ContDiff ℝ ∞ φ_fun := by
      rw [contDiff_iff_contDiffAt]
      intro t
      rcases lt_or_ge t tStar with htt | htt
      · have h_ev : φ_fun =ᶠ[𝓝 t] fun r ↦ (1 - r / tStar) ^ exp_k * (ψ : ℝ → ℝ) (σ r) := by
          filter_upwards [Iio_mem_nhds htt] with r hr
          exact ite_eq_left_iff.mpr fun h ↦ absurd hr h
        exact (hφ_on_Iio.contDiffAt (Iio_mem_nhds htt)).congr_of_eventuallyEq h_ev
      · have hT_lt_t : T < t := hT_lt.trans_le htt
        have h_ev : φ_fun =ᶠ[𝓝 t] 0 := by
          filter_upwards [Ioi_mem_nhds hT_lt_t] with r hr
          exact hφ_zero_Ioi r hr
        exact contDiffAt_const.congr_of_eventuallyEq h_ev
    set K : Set ℝ := τ '' tsupport (ψ : ℝ → ℝ)
    have hK_cpt : IsCompact K :=
      ψ.hasCompactSupport.image_of_continuousOn (continuous_rescaleTime tStar).continuousOn
    have hK_sub_T : K ⊆ Set.Ioo 0 T := by
      rintro t ⟨s, hs, rfl⟩
      have hs_Ioo := ψ.tsupport_subset hs
      exact ⟨(rescaleTime_mem_Ioo ht hs_Ioo.1).1, strictMono_rescaleTime ht hs_Ioo.2⟩
    have hK_sub_T' : K ⊆ Set.Ioo 0 T' :=
      hK_sub_T.trans (Set.Ioo_subset_Ioo_right hT_lt_T'.le)
    have hsupp_sub : Function.support φ_fun ⊆ K := by
      intro t ht_supp
      rw [Function.mem_support] at ht_supp
      have htt : t < tStar := by
        by_contra hge
        push Not at hge
        exact ht_supp (by simp [φ_fun, not_lt.mpr hge])
      have hψ_ne : (ψ : ℝ → ℝ) (σ t) ≠ 0 := by
        intro hz
        exact ht_supp (by simp [φ_fun, htt, hz])
      exact ⟨σ t, subset_tsupport _ hψ_ne, rescaleTime_inv_cancel ht htt⟩
    have hφ_supp : HasCompactSupport φ_fun :=
      HasCompactSupport.of_support_subset_isCompact hK_cpt hsupp_sub
    have hφ_tsupp : tsupport φ_fun ⊆ Set.Ioo 0 T' :=
      (closure_minimal hsupp_sub hK_cpt.isClosed).trans hK_sub_T'
    let φ : 𝓓(⟨Set.Ioo 0 T', isOpen_Ioo⟩, ℝ) := ⟨φ_fun, hφ_cd, hφ_supp, hφ_tsupp⟩
    have hcomp_eq : ∀ s : ℝ, φ_fun (τ s) = (rescaleFactor q tStar s) ^ (q - 1) * (ψ : ℝ → ℝ) s :=
      fun s ↦ by
        have hlt_s : τ s < tStar := rescaleTime_lt ht
        dsimp only [φ_fun]
        simp only [hlt_s, ↓reduceIte]
        dsimp only [σ, τ]
        rw [inv_rescaleTime_cancel ht s, one_sub_rescaleTime_div ht.ne', ← Real.exp_mul,
          rescaleFactor_def, ← Real.exp_mul]
        congr 2
        have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq2_ne
        dsimp only [exp_k]
        field_simp [hq2, ht.ne']
    have hchain : ∀ s : ℝ,
        deriv φ_fun (τ s) * Real.exp (-s / tStar) =
          ((q - 1) / ((q - 2) * tStar)) * (rescaleFactor q tStar s) ^ (q - 1) * (ψ : ℝ → ℝ) s +
            (rescaleFactor q tStar s) ^ (q - 1) * deriv (ψ : ℝ → ℝ) s := fun s ↦ by
      have hL := (hφ_cd.differentiable (by simp) (τ s)).hasDerivAt.comp s
        (hasDerivAt_rescaleTime ht.ne' s)
      have hR1 := hasDerivAt_rescaleFactor_rpow hq2_ne ht.ne' s
      have hR2 := (ψ.contDiff.differentiable (by simp) s).hasDerivAt
      have hR := hR1.mul hR2
      exact hL.unique (hR.congr_of_eventuallyEq (Eventually.of_forall hcomp_eq))
    have hIoo_eq : τ '' Set.Ioo 0 S = Set.Ioo 0 T := image_rescaleTime_Ioo ht
    have hφ_zero_out : ∀ t ∉ Set.Ioo 0 T, φ_fun t = 0 := fun t ht_not ↦ by
      by_contra hne
      exact ht_not (hK_sub_T (hsupp_sub (Function.mem_support.mpr hne)))
    have hφ'_zero_out : ∀ t ∉ Set.Ioo 0 T, deriv φ_fun t = 0 := fun t ht_not ↦
      Function.notMem_support.mp fun hm ↦
        ht_not (hK_sub_T (closure_minimal hsupp_sub hK_cpt.isClosed (support_deriv_subset hm)))
    have hL_split : (∫ t : ℝ, deriv φ_fun t * g_u t) =
        ∫ t in Set.Ioo 0 T, deriv φ_fun t * g_u t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht_not ↦ ?_).symm
      rw [hφ'_zero_out t ht_not, zero_mul]
    have hR_split : (∫ t : ℝ, φ_fun t * d_u t) =
        ∫ t in Set.Ioo 0 T, φ_fun t * d_u t := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht_not ↦ ?_).symm
      rw [hφ_zero_out t ht_not, zero_mul]
    have hτ_deriv_on : ∀ s ∈ Set.Ioo 0 S,
        HasDerivWithinAt τ (Real.exp (-s / tStar)) (Set.Ioo 0 S) s :=
      fun s _ ↦ (hasDerivAt_rescaleTime ht.ne' s).hasDerivWithinAt
    have hL_chg : (∫ t in Set.Ioo 0 T, deriv φ_fun t * g_u t) =
        ∫ s in Set.Ioo 0 S, (deriv φ_fun (τ s) * Real.exp (-s / tStar)) * g_u (τ s) := by
      rw [← hIoo_eq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hτ_deriv_on hτ_inj]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, abs_of_pos (Real.exp_pos _)]
      ring
    have hR_chg : (∫ t in Set.Ioo 0 T, φ_fun t * d_u t) =
        ∫ s in Set.Ioo 0 S, rescaleFactor q tStar s * (ψ : ℝ → ℝ) s * d_u (τ s) := by
      rw [← hIoo_eq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hτ_deriv_on hτ_inj]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, abs_of_pos (Real.exp_pos _), hcomp_eq s]
      have hfac_prod : (rescaleFactor q tStar s) ^ (q - 1) * Real.exp (-s / tStar) =
          rescaleFactor q tStar s := by
        rw [rescaleFactor_def, ← Real.exp_mul, ← Real.exp_add]
        congr 1
        have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq2_ne
        field_simp [hq2, ht.ne']
        ring
      calc Real.exp (-s / tStar) * ((rescaleFactor q tStar s) ^ (q - 1) * (ψ : ℝ → ℝ) s * d_u (τ s))
          = ((rescaleFactor q tStar s) ^ (q - 1) * Real.exp (-s / tStar)) *
              (ψ : ℝ → ℝ) s * d_u (τ s) := by ring
        _ = rescaleFactor q tStar s * (ψ : ℝ → ℝ) s * d_u (τ s) := by rw [hfac_prod]
    have hint_gv_deriv : IntegrableOn (fun s : ℝ ↦ deriv (ψ : ℝ → ℝ) s * g_v s) (Set.Ioo 0 S) := by
      simpa only [smul_eq_mul, TauCeti.lineDeriv_one] using
        (integrable_lineDeriv_smul_of_locallyIntegrableOn hgv_loc ψ 1).integrableOn
    have hint_gv_ψ : IntegrableOn
        (fun s : ℝ ↦ ((q - 1) / ((q - 2) * tStar)) * (ψ : ℝ → ℝ) s * g_v s) (Set.Ioo 0 S) := by
      have h1 :=
        ((ψ.integrable_smul hgv_loc).const_mul ((q - 1) / ((q - 2) * tStar))).integrableOn
          (s := Set.Ioo 0 S)
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      simp only [smul_eq_mul]; ring
    have hint_du_ψ : IntegrableOn
        (fun s : ℝ ↦ rescaleFactor q tStar s * (ψ : ℝ → ℝ) s * d_u (τ s)) (Set.Ioo 0 S) := by
      have hloc_c : LocallyIntegrableOn (fun s ↦ rescaleFactor q tStar s * d_u (τ s))
          (Set.Ioo 0 S) volume :=
        hdu_loc.continuousOn_smul isOpen_Ioo.isLocallyClosed
          (continuous_rescaleFactor q tStar).continuousOn
      have h1 := (ψ.integrable_smul hloc_c).integrableOn (s := Set.Ioo 0 S)
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      simp only [smul_eq_mul]; ring
    have h_pair := h_weak.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have h_pair' : (∫ t : ℝ, deriv φ_fun t * g_u t) = -∫ t : ℝ, φ_fun t * d_u t := by
      have hφ_coe : (φ : ℝ → ℝ) = φ_fun := rfl
      rw [hφ_coe] at h_pair
      simpa only [smul_eq_mul, TauCeti.lineDeriv_one] using h_pair
    rw [hL_split, hR_split, hL_chg, hR_chg] at h_pair'
    have hL_expand : (∫ s in Set.Ioo 0 S,
          (deriv φ_fun (τ s) * Real.exp (-s / tStar)) * g_u (τ s)) =
        (∫ s in Set.Ioo 0 S, ((q - 1) / ((q - 2) * tStar)) * (ψ : ℝ → ℝ) s * g_v s) +
          ∫ s in Set.Ioo 0 S, deriv (ψ : ℝ → ℝ) s * g_v s := by
      rw [← integral_add hint_gv_ψ hint_gv_deriv]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [hchain s, hg_v_eq s]
      ring
    have hL_full : (∫ s : ℝ, lineDeriv ℝ (ψ : ℝ → ℝ) s 1 • g_v s) =
        ∫ s in Set.Ioo 0 S, deriv (ψ : ℝ → ℝ) s * g_v s := by
      have h1 := (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (Ω := ⟨Set.Ioo 0 S, isOpen_Ioo⟩) (w := g_v) ψ 1).symm
      simpa only [smul_eq_mul, TauCeti.lineDeriv_one, TopologicalSpace.Opens.coe_mk] using h1
    have hR_full : (∫ s : ℝ, (ψ : ℝ → ℝ) s • d_v s) =
        (∫ s in Set.Ioo 0 S, rescaleFactor q tStar s * (ψ : ℝ → ℝ) s * d_u (τ s)) +
          ∫ s in Set.Ioo 0 S, ((q - 1) / ((q - 2) * tStar)) * (ψ : ℝ → ℝ) s * g_v s := by
      have h1 := (setIntegral_smul_eq_integral_smul (μ := volume)
        (Ω := ⟨Set.Ioo 0 S, isOpen_Ioo⟩) (w := d_v) ψ).symm
      rw [TopologicalSpace.Opens.coe_mk] at h1
      rw [h1, ← integral_add hint_du_ψ hint_gv_ψ]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul, hd_v_eq s, hg_v_eq s]
      ring
    rw [hL_expand] at h_pair'
    rw [hL_full, hR_full]
    linarith

/-- Any stationary fractional Lane–Emden profile `φ` is a constant-in-time solution of
`IsRescaledFastDiffusionFlow`. -/
theorem IsFractionalLaneEmdenProfile.const_isRescaledFastDiffusionFlow {θ q tStar : ℝ} {Ω : Set E}
    {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    IsRescaledFastDiffusionFlow E θ q tStar Ω (fun _ ↦ φ) := by
  refine ⟨continuousOn_const, fun _ _ ↦ hφ.1, fun S η ↦ ?_⟩
  have hzero : (fun _ : ℝ ↦
      -(φ.1.fracDirichletForm η.1) +
        ((q - 1) / ((q - 2) * tStar)) *
          ∫ x in Ω, porosityPhi (q - 1) (φ.1.toLp x) * η.1.toLp x) = fun _ ↦ 0 := by
    ext _
    have hphi_eq : (fun x : E ↦ porosityPhi (q - 1) (φ.1.toLp x) * η.1.toLp x) =
        fun x : E ↦ |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x := by
      ext x
      rw [porosityPhi_def]
      ring_nf
    rw [hphi_eq, hφ.2 η]
    ring
  rw [hzero]
  exact hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 S, isOpen_Ioo⟩) (v := 1) _

/-- Explicit separation-of-variables fast-diffusion solution
`u(t) = (1 - t / tStar) ^ (q - 2)⁻¹ • φ` associated to a Lane–Emden profile `φ`. -/
def sepVarFlow {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (t : ℝ) :
    FractionalSobolev.tildeSubmodule E θ Ω :=
  (1 - t / tStar) ^ (q - 2)⁻¹ • φ

/-- Definitional formula for `PaperLib.NonlocalPorousMedium.sepVarFlow`. -/
theorem sepVarFlow_def {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (t : ℝ) :
    sepVarFlow q tStar φ t = (1 - t / tStar) ^ (q - 2)⁻¹ • φ := by
  rfl

@[simp, grind =]
theorem sepVarFlow_apply {θ : ℝ} {Ω : Set E} (q tStar : ℝ)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω) (t : ℝ) :
    sepVarFlow q tStar φ t = (1 - t / tStar) ^ (q - 2)⁻¹ • φ := by
  rfl

/-- Applying `rescaledFlow` to `sepVarFlow q tStar φ` recovers `φ` identically. -/
theorem rescaledFlow_sepVarFlow_eq {θ q tStar : ℝ} {Ω : Set E}
    (hq : q ≠ 2) (ht : tStar ≠ 0) (φ : FractionalSobolev.tildeSubmodule E θ Ω) (s : ℝ) :
    rescaledFlow q tStar (sepVarFlow q tStar φ) s = φ := by
  rw [rescaledFlow_apply, sepVarFlow_apply, one_sub_rescaleTime_div ht s,
    ← Real.exp_mul, smul_smul, rescaleFactor_def, ← Real.exp_add]
  have hq2 : q - 2 ≠ 0 := sub_ne_zero.mpr hq
  have hexp : s / ((q - 2) * tStar) + (-s / tStar) * (q - 2)⁻¹ = 0 := by
    field_simp [hq2, ht]
    ring
  rw [hexp, Real.exp_zero, one_smul]

/-- Every fractional Lane–Emden profile `φ` (`q > 2`, `tStar > 0`) generates an explicit
separation-of-variables weak fast-diffusion flow `sepVarFlow q tStar φ`. -/
theorem IsFractionalLaneEmdenProfile.sepVarFlow_isFastDiffusionWeakFlow {θ q tStar : ℝ}
    {Ω : Set E} (hq : 2 < q) (ht : 0 < tStar)
    {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ) :
    IsFastDiffusionWeakFlow E θ q tStar Ω (sepVarFlow q tStar φ) := by
  have hq2_pos : 0 < q - 2 := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ (1 - t / tStar) ^ (q - 2)⁻¹) :=
      (continuous_const.sub (continuous_id.div_const tStar)).rpow_const fun _ ↦
        Or.inr (inv_pos.mpr hq2_pos).le
    exact hcont.continuousOn.smul continuousOn_const
  · intro t ht_mem
    have hpos : 0 < (1 - t / tStar) ^ (q - 2)⁻¹ :=
      Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one ht).mpr ht_mem.2)) _
    have hsmul : ((sepVarFlow q tStar φ t).1.toLp : E → ℝ) =ᵐ[volume]
        fun x : E ↦ (1 - t / tStar) ^ (q - 2)⁻¹ * φ.1.toLp x := by
      filter_upwards [Lp.coeFn_smul ((1 - t / tStar) ^ (q - 2)⁻¹) φ.1.toLp] with x hx
      rw [sepVarFlow_apply]
      change (((1 - t / tStar) ^ (q - 2)⁻¹ • φ.1).toLp x) = _
      rw [RealFracSobolev.toLp_smul, hx, Pi.smul_apply, smul_eq_mul]
    filter_upwards [ae_restrict_of_ae hsmul, hφ.1] with x hxeq hxp
    rw [hxeq]
    exact mul_pos hpos hxp
  · intro T hT η
    rcases le_or_gt T 0 with hT_le | _
    · exact hasWeakLineDerivOn_Ioo_of_le hT_le _ _
    set I : ℝ := ∫ x in Ω, porosityPhi (q - 1) (φ.1.toLp x) * η.1.toLp x
    have hI_eq : I = ∫ x in Ω, |φ.1.toLp x| ^ (q - 2) * φ.1.toLp x * η.1.toLp x := by
      dsimp only [I]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [porosityPhi_def]
      ring_nf
    have hφ_pair : φ.1.fracDirichletForm η.1 = ((q - 1) / ((q - 2) * tStar)) * I := by
      rw [hI_eq]; exact hφ.2 η
    set α : ℝ → ℝ := fun t ↦ (1 - t / tStar) ^ (q - 2)⁻¹
    set g : ℝ → ℝ := fun t ↦ (α t) ^ (q - 1) * I
    set g' : ℝ → ℝ := fun t ↦ -(α t * φ.1.fracDirichletForm η.1)
    have hweak_g : HasWeakLineDerivOn (volume : Measure ℝ) ⟨Set.Ioo 0 T, isOpen_Ioo⟩ g g' 1 := by
      have hg_cont : ContinuousOn g (Set.Ioo 0 T) := by
        have hα_cont : Continuous α :=
          (continuous_const.sub (continuous_id.div_const tStar)).rpow_const fun _ ↦
            Or.inr (inv_pos.mpr hq2_pos).le
        exact ((hα_cont.rpow_const fun _ ↦ Or.inr hq1_pos.le).mul continuous_const).continuousOn
      have hg'_cont : ContinuousOn g' (Set.Ioo 0 T) := by
        have hα_cont : Continuous α :=
          (continuous_const.sub (continuous_id.div_const tStar)).rpow_const fun _ ↦
            Or.inr (inv_pos.mpr hq2_pos).le
        exact ((hα_cont.mul continuous_const).neg).continuousOn
      refine hasWeakLineDerivOn_of_hasLineDerivAt
        (hg_cont.locallyIntegrableOn measurableSet_Ioo)
        (hg'_cont.locallyIntegrableOn measurableSet_Ioo) fun t ht_mem ↦ ?_
      have htt : t < tStar := ht_mem.2.trans hT
      have hbase_pos : 0 < 1 - t / tStar := sub_pos.mpr ((div_lt_one ht).mpr htt)
      have hexp_eq : ∀ τ : ℝ, 0 < 1 - τ / tStar →
          (α τ) ^ (q - 1) = (1 - τ / tStar) ^ ((q - 1) / (q - 2)) := fun τ hτ ↦ by
        dsimp only [α]
        rw [← Real.rpow_mul hτ.le]
        congr 1
        ring
      have hlin : HasDerivAt (fun τ : ℝ ↦ 1 - τ / tStar) (-tStar⁻¹) t :=
        (((hasDerivAt_id t).div_const tStar).const_sub 1).congr_deriv (by rw [one_div])
      have hpow : HasDerivAt (fun τ : ℝ ↦ (1 - τ / tStar) ^ ((q - 1) / (q - 2)))
          (((q - 1) / (q - 2)) * (1 - t / tStar) ^ ((q - 1) / (q - 2) - 1) * (-tStar⁻¹)) t :=
        (hlin.rpow_const (Or.inl hbase_pos.ne')).congr_deriv (by ring)
      have hderiv_val : ((q - 1) / (q - 2)) * (1 - t / tStar) ^ ((q - 1) / (q - 2) - 1) *
          (-tStar⁻¹) * I = g' t := by
        have hexp_sub : (q - 1) / (q - 2) - 1 = (q - 2)⁻¹ := by
          field_simp [hq2_pos.ne']; ring
        rw [hexp_sub]
        dsimp only [g', α]
        rw [hφ_pair]
        field_simp [hq2_pos.ne', ht.ne']
      have h_ev : (fun τ : ℝ ↦ (α τ) ^ (q - 1) * I) =ᶠ[𝓝 t]
          fun τ : ℝ ↦ (1 - τ / tStar) ^ ((q - 1) / (q - 2)) * I := by
        have hlt_mem : Set.Iio tStar ∈ 𝓝 t := Iio_mem_nhds htt
        filter_upwards [hlt_mem] with τ hτ
        rw [hexp_eq τ (sub_pos.mpr ((div_lt_one ht).mpr hτ))]
      have hd_g : HasDerivAt g (g' t) t := by
        have hm := (hpow.mul_const I).congr_of_eventuallyEq h_ev
        rwa [hderiv_val] at hm
      simpa using hd_g.hasFDerivAt.hasLineDerivAt 1
    refine (hweak_g.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht_mem
      have hbase_pos : 0 < α t :=
        Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one ht).mpr (ht_mem.2.trans hT))) _
      dsimp only [g]
      rw [sepVarFlow_apply]
      exact (integral_porosityPhi_smul_mul hq1_pos hbase_pos φ η).symm
    · filter_upwards with t
      dsimp only [g']
      rw [sepVarFlow_apply]
      change _ = -((α t • φ.1).fracDirichletForm η.1)
      rw [RealFracSobolev.fracDirichletForm_smul_left]

/-- For any `q ≠ 2`, `tStar ≠ 0`, `φ : tildeSubmodule E θ Ω`, and any `ν₀ : ℝ`, the
separation-of-variables flow `sepVarFlow q tStar φ` unconditionally converges to `φ` and
satisfies the exponential decay bound. -/
private theorem sepVarFlow_optimal_rate_witness {θ q tStar ν₀ : ℝ} {Ω : Set E}
    (hq : q ≠ 2) (ht : tStar ≠ 0) (φ : FractionalSobolev.tildeSubmodule E θ Ω) :
    Tendsto (fun s : ℝ ↦ (rescaledFlow q tStar (sepVarFlow q tStar φ) s).1) atTop (𝓝 φ.1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
        ‖(rescaledFlow q tStar (sepVarFlow q tStar φ) s).1 - φ.1‖ ≤
          C * Real.exp (-(ν₀ / (q - 1)) * s) := by
  simp only [rescaledFlow_sepVarFlow_eq hq ht, sub_self, norm_zero]
  exact ⟨tendsto_const_nhds, 1, one_pos, fun s _ ↦ mul_nonneg zero_le_one (Real.exp_pos _).le⟩

end WeakFlowAndConjecture

section OptimalRateConjecture

universe u

/-- **Optimal Convergence Rate Conjecture for Fractional Fast Diffusion** (Hivert–Salin 2024;
cf. Bonforte–Figalli 2021 and Akagi 2023 for `θ = 1`):
for every nontrivial finite-dimensional real inner product space `E`, fractional order
`θ ∈ (0, 1)`, bounded nonempty open domain `Ω ⊆ E`, subcritical fast-diffusion exponent `q > 2`,
extinction time `tStar > 0`, positive weak fast-diffusion flow `u` on `[0, tStar)`,
nondegenerate positive fractional Lane–Emden profile `φ` to which the logarithmic rescaling
`v(s) = rescaledFlow q tStar u s` converges in `RealFracSobolev E θ` as `s → ∞`, and smallest
positive eigenvalue `ν₀ > 0` of the weighted linearized operator `ℒ_{φ,θ} h = ν φ^{q - 2} h`,
there exists a constant `C > 0` such that
`‖(v s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s)` for all `s ≥ 0`. -/
def FractionalFastDiffusionOptimalRateConjecture : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (θ : ℝ) (_ : 0 < θ) (_ : θ < 1)
    (Ω : Set E) (_ : IsOpen Ω) (_ : Ω.Nonempty) (_ : Bornology.IsBounded Ω)
    (q : ℝ) (_ : 2 < q) (_ : 2 * θ < (Module.finrank ℝ E : ℝ) → q < RealFracSobolev.critExp E θ)
    (tStar : ℝ) (_ : 0 < tStar)
    (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω) (_ : IsFastDiffusionWeakFlow E θ q tStar Ω u)
    (φ : FractionalSobolev.tildeSubmodule E θ Ω)
    (_ : IsFractionalLaneEmdenProfile q tStar φ)
    (_ : IsNondegenerateFractionalProfile q tStar φ)
    (_ : Tendsto (fun s : ℝ ↦ (rescaledFlow q tStar u s).1) atTop (𝓝 φ.1))
    (ν₀ : ℝ) (_ : 0 < ν₀) (_ : IsFractionalWeightedEigenvalue q tStar φ ν₀)
    (_ : ∀ ν : ℝ, 0 < ν → IsFractionalWeightedEigenvalue q tStar φ ν → ν₀ ≤ ν),
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      ‖(rescaledFlow q tStar u s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s)

/-- Definitional unfolding of
`PaperLib.NonlocalPorousMedium.FractionalFastDiffusionOptimalRateConjecture`. -/
theorem fractionalFastDiffusionOptimalRateConjecture_def :
    FractionalFastDiffusionOptimalRateConjecture.{u} =
      (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
        (θ : ℝ) (_ : 0 < θ) (_ : θ < 1)
        (Ω : Set E) (_ : IsOpen Ω) (_ : Ω.Nonempty) (_ : Bornology.IsBounded Ω)
        (q : ℝ) (_ : 2 < q)
        (_ : 2 * θ < (Module.finrank ℝ E : ℝ) → q < RealFracSobolev.critExp E θ)
        (tStar : ℝ) (_ : 0 < tStar)
        (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω)
        (_ : IsFastDiffusionWeakFlow E θ q tStar Ω u)
        (φ : FractionalSobolev.tildeSubmodule E θ Ω)
        (_ : IsFractionalLaneEmdenProfile q tStar φ)
        (_ : IsNondegenerateFractionalProfile q tStar φ)
        (_ : Tendsto (fun s : ℝ ↦ (rescaledFlow q tStar u s).1) atTop (𝓝 φ.1))
        (ν₀ : ℝ) (_ : 0 < ν₀) (_ : IsFractionalWeightedEigenvalue q tStar φ ν₀)
        (_ : ∀ ν : ℝ, 0 < ν → IsFractionalWeightedEigenvalue q tStar φ ν → ν₀ ≤ ν),
        ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
          ‖(rescaledFlow q tStar u s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s)) := by
  rfl

/-- Unfolding equivalence for
`PaperLib.NonlocalPorousMedium.FractionalFastDiffusionOptimalRateConjecture`. -/
theorem fractionalFastDiffusionOptimalRateConjecture_iff :
    FractionalFastDiffusionOptimalRateConjecture.{u} ↔
      (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
        (θ : ℝ) (_ : 0 < θ) (_ : θ < 1)
        (Ω : Set E) (_ : IsOpen Ω) (_ : Ω.Nonempty) (_ : Bornology.IsBounded Ω)
        (q : ℝ) (_ : 2 < q)
        (_ : 2 * θ < (Module.finrank ℝ E : ℝ) → q < RealFracSobolev.critExp E θ)
        (tStar : ℝ) (_ : 0 < tStar)
        (u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω)
        (_ : IsFastDiffusionWeakFlow E θ q tStar Ω u)
        (φ : FractionalSobolev.tildeSubmodule E θ Ω)
        (_ : IsFractionalLaneEmdenProfile q tStar φ)
        (_ : IsNondegenerateFractionalProfile q tStar φ)
        (_ : Tendsto (fun s : ℝ ↦ (rescaledFlow q tStar u s).1) atTop (𝓝 φ.1))
        (ν₀ : ℝ) (_ : 0 < ν₀) (_ : IsFractionalWeightedEigenvalue q tStar φ ν₀)
        (_ : ∀ ν : ℝ, 0 < ν → IsFractionalWeightedEigenvalue q tStar φ ν → ν₀ ≤ ν),
        ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
          ‖(rescaledFlow q tStar u s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s)) :=
  Iff.rfl

/-- Conditional optimal exponential decay rate projected from
`PaperLib.NonlocalPorousMedium.FractionalFastDiffusionOptimalRateConjecture`. -/
theorem FractionalFastDiffusionOptimalRateConjecture.optimal_rate_decay
    (hconj : FractionalFastDiffusionOptimalRateConjecture.{u})
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    {q : ℝ} (hq : 2 < q)
    (hsub : 2 * θ < (Module.finrank ℝ E : ℝ) → q < RealFracSobolev.critExp E θ)
    {tStar : ℝ} (ht : 0 < tStar)
    {u : ℝ → FractionalSobolev.tildeSubmodule E θ Ω}
    (hu : IsFastDiffusionWeakFlow E θ q tStar Ω u)
    {φ : FractionalSobolev.tildeSubmodule E θ Ω}
    (hφ : IsFractionalLaneEmdenProfile q tStar φ)
    (hnd : IsNondegenerateFractionalProfile q tStar φ)
    (hlim : Tendsto (fun s : ℝ ↦ (rescaledFlow q tStar u s).1) atTop (𝓝 φ.1))
    {ν₀ : ℝ} (hν₀_pos : 0 < ν₀) (hν₀ : IsFractionalWeightedEigenvalue q tStar φ ν₀)
    (hν₀_min : ∀ ν : ℝ, 0 < ν → IsFractionalWeightedEigenvalue q tStar φ ν → ν₀ ≤ ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 ≤ s →
      ‖(rescaledFlow q tStar u s).1 - φ.1‖ ≤ C * Real.exp (-(ν₀ / (q - 1)) * s) :=
  hconj E θ hθ₀ hθ₁ Ω hΩ_open hΩ_ne hΩ_bdd q hq hsub tStar ht u hu φ hφ hnd hlim
    ν₀ hν₀_pos hν₀ hν₀_min

end OptimalRateConjecture

end PaperLib.NonlocalPorousMedium
