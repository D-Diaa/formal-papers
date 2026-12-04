module

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Moments.Variance

/-!
# Optimized Certainty Equivalent Risk Measures

This module develops Ben-Tal and Teboulle's Optimized Certainty Equivalent ($\mathrm{OCE}$) risk
measure $\mathrm{OCE}_\rho(L) = \inf_{t \in \mathbb{R}} \{t + \mathbb{E}[\rho(L - t)]\}$ for
convex nondecreasing penalty functions $\rho : \mathbb{R} \to \mathbb{R}$, proves its fundamental
convex risk-measure properties, and establishes exact specializations to mean-variance risk,
Conditional Value-at-Risk ($\mathrm{CVaR}$), and smooth $\mathrm{CVaR}$ ($\mathrm{sCVaR}$)
together with zero-temperature convergence $\lim_{\tau \to 0^+} \mathrm{sCVaR}_{\alpha,\tau}(L) =
\mathrm{CVaR}_{1-\alpha}(L)$ (where $\alpha \in (0, 1)$ is the upper-tail probability).

## Main declarations

* `ProbabilityTheory.IsOCEPenalty`: predicate characterizing convex nondecreasing penalty
  functions $\rho : \mathbb{R} \to \mathbb{R}$ with $z \le \rho(z)$ for all $z \in \mathbb{R}$.
* `ProbabilityTheory.oceObj`, `ProbabilityTheory.oceRisk`: the reserve objective
  $t + \int \rho(L(\omega) - t)\,dP(\omega)$ and its infimum $\mathrm{OCE}_\rho(L)$.
* `ProbabilityTheory.meanVarPenalty`, `ProbabilityTheory.cvarPenalty`,
  `ProbabilityTheory.smoothCvarPenalty`, `ProbabilityTheory.logisticSigmoid`: mean-variance,
  $\mathrm{CVaR}$, and smooth $\mathrm{CVaR}$ penalties together with the logistic sigmoid.
* `ProbabilityTheory.integral_le_oceRisk`, `ProbabilityTheory.oceRisk_const`,
  `ProbabilityTheory.oceRisk_add_const`, `ProbabilityTheory.oceRisk_mono_ae`,
  `ProbabilityTheory.oceRisk_convex_le`: risk aversion, normalization, cash-translation
  equivariance, monotonicity, and convexity of $\mathrm{OCE}_\rho$.
* `ProbabilityTheory.oceRisk_meanVarPenalty_eq`: exact mean-variance identity
  $\mathrm{OCE}_{\rho_{\mathrm{MV},\beta}}(L) = \mathbb{E}[L] + \beta \mathrm{Var}(L)$.
* `ProbabilityTheory.oceRisk_cvarPenalty_eq_rvExpectedShortfall`,
  `ProbabilityTheory.oceObj_cvarPenalty_rvValueAtRisk`: identification of $\mathrm{OCE}$ under
  $\rho_{\mathrm{CVaR},\alpha}(z) = \alpha^{-1} \max(z, 0)$ (upper-tail probability $\alpha$,
  confidence level $1 - \alpha$) with `rvExpectedShortfall P (1 - α) L`, attained at
  `rvValueAtRisk P (1 - α) L`.
* `ProbabilityTheory.hasDerivAt_smoothCvarPenalty`, `ProbabilityTheory.deriv_smoothCvarPenalty`,
  `ProbabilityTheory.tendsto_oceRisk_smoothCvarPenalty`: derivative formula
  $\rho'_{\alpha,\tau}(z) = \alpha^{-1} \sigma(z / \tau)$ and zero-temperature limit
  $\lim_{\tau \to 0^+} \mathrm{sCVaR}_{\alpha,\tau}(L) = \mathrm{CVaR}_{1-\alpha}(L)$.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Core OCE Definitions and Standard Penalties -/

/-- A Ben-Tal–Teboulle OCE penalty function `ρ : ℝ → ℝ` is convex on `Set.univ`, monotone, and
satisfies `z ≤ ρ z` for all `z : ℝ`. -/
def IsOCEPenalty (ρ : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ ρ ∧ Monotone ρ ∧ ∀ z : ℝ, z ≤ ρ z

/-- Definitional equality for `ProbabilityTheory.IsOCEPenalty`. -/
lemma isOCEPenalty_def (ρ : ℝ → ℝ) :
    IsOCEPenalty ρ = (ConvexOn ℝ Set.univ ρ ∧ Monotone ρ ∧ ∀ z : ℝ, z ≤ ρ z) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsOCEPenalty`. -/
lemma isOCEPenalty_iff {ρ : ℝ → ℝ} :
    IsOCEPenalty ρ ↔ ConvexOn ℝ Set.univ ρ ∧ Monotone ρ ∧ ∀ z : ℝ, z ≤ ρ z := by
  rfl

/-- Convexity of an OCE penalty function. -/
lemma IsOCEPenalty.convexOn {ρ : ℝ → ℝ} (hρ : IsOCEPenalty ρ) : ConvexOn ℝ Set.univ ρ :=
  hρ.1

/-- Monotonicity of an OCE penalty function. -/
lemma IsOCEPenalty.monotone {ρ : ℝ → ℝ} (hρ : IsOCEPenalty ρ) : Monotone ρ :=
  hρ.2.1

/-- Linear lower bound `z ≤ ρ z` for an OCE penalty function. -/
lemma IsOCEPenalty.le_apply {ρ : ℝ → ℝ} (hρ : IsOCEPenalty ρ) (z : ℝ) : z ≤ ρ z :=
  hρ.2.2 z

section OCEDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Reserve-parameterized OCE objective `t ↦ t + ∫ ω, ρ (L ω - t) ∂P`. -/
noncomputable def oceObj (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) (t : ℝ) : ℝ :=
  t + ∫ ω, ρ (L ω - t) ∂P

/-- Definitional equality for `ProbabilityTheory.oceObj`. -/
lemma oceObj_def (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) :
    oceObj P ρ L = fun t ↦ t + ∫ ω, ρ (L ω - t) ∂P := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.oceObj`. -/
@[simp, grind =] lemma oceObj_apply (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) (t : ℝ) :
    oceObj P ρ L t = t + ∫ ω, ρ (L ω - t) ∂P := by
  rfl

/-- Optimized Certainty Equivalent risk `OCE_ρ(L) = sInf (Set.range (oceObj P ρ L))`. -/
noncomputable def oceRisk (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) : ℝ :=
  sInf (Set.range (oceObj P ρ L))

/-- Definitional equality for `ProbabilityTheory.oceRisk`. -/
lemma oceRisk_def (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) :
    oceRisk P ρ L = sInf (Set.range (oceObj P ρ L)) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.oceRisk`. -/
lemma oceRisk_apply (P : Measure Ω) (ρ : ℝ → ℝ) (L : Ω → ℝ) :
    oceRisk P ρ L = sInf (Set.range (oceObj P ρ L)) := by
  rfl

end OCEDefs

/-- Mean-variance quadratic OCE penalty `ρ_{MV,β}(z) = z + β * z ^ 2`. -/
def meanVarPenalty (β z : ℝ) : ℝ :=
  z + β * z ^ 2

/-- Definitional equality for `ProbabilityTheory.meanVarPenalty`. -/
lemma meanVarPenalty_def (β : ℝ) : meanVarPenalty β = fun z ↦ z + β * z ^ 2 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanVarPenalty`. -/
@[simp, grind =] lemma meanVarPenalty_apply (β z : ℝ) :
    meanVarPenalty β z = z + β * z ^ 2 := by
  rfl

/-- Conditional Value-at-Risk OCE penalty `ρ_{CVaR,α}(z) = α⁻¹ * max z 0`. -/
noncomputable def cvarPenalty (α z : ℝ) : ℝ :=
  α⁻¹ * max z 0

/-- Definitional equality for `ProbabilityTheory.cvarPenalty`. -/
lemma cvarPenalty_def (α : ℝ) : cvarPenalty α = fun z ↦ α⁻¹ * max z 0 := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.cvarPenalty`. -/
@[simp, grind =] lemma cvarPenalty_apply (α z : ℝ) :
    cvarPenalty α z = α⁻¹ * max z 0 := by
  rfl

/-- Smooth Conditional Value-at-Risk (`sCVaR`) OCE penalty `(τ / α) * Real.softplus (z / τ)`. -/
noncomputable def smoothCvarPenalty (α τ z : ℝ) : ℝ :=
  (τ / α) * Real.softplus (z / τ)

/-- Definitional equality for `ProbabilityTheory.smoothCvarPenalty`. -/
lemma smoothCvarPenalty_def (α τ : ℝ) :
    smoothCvarPenalty α τ = fun z ↦ (τ / α) * Real.softplus (z / τ) := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.smoothCvarPenalty`. -/
@[simp, grind =] lemma smoothCvarPenalty_apply (α τ z : ℝ) :
    smoothCvarPenalty α τ z = (τ / α) * Real.softplus (z / τ) := by
  rfl

/-- Standard logistic sigmoid function `σ(u) = (1 + exp (-u))⁻¹`. -/
noncomputable def logisticSigmoid (u : ℝ) : ℝ :=
  (1 + Real.exp (-u))⁻¹

/-- Definitional equality for `ProbabilityTheory.logisticSigmoid`. -/
lemma logisticSigmoid_def : logisticSigmoid = fun u ↦ (1 + Real.exp (-u))⁻¹ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.logisticSigmoid`. -/
@[simp, grind =] lemma logisticSigmoid_apply (u : ℝ) :
    logisticSigmoid u = (1 + Real.exp (-u))⁻¹ := by
  rfl

/-! ### General Properties of OCE Risk Measures -/

section GeneralOCE
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Under `∀ z, z ≤ ρ z`, the reserve objective `oceObj P ρ L t` dominates the expectation
`∫ ω, L ω ∂P` for every reserve `t : ℝ`. -/
theorem oceObj_ge_integral {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : ∀ z : ℝ, z ≤ ρ z) {L : Ω → ℝ} (hL : Integrable L P)
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L ω - t)) P) (t : ℝ) :
    ∫ ω, L ω ∂P ≤ oceObj P ρ L t := by
  rw [oceObj_apply]
  have hle : (fun ω ↦ L ω - t) ≤ fun ω ↦ ρ (L ω - t) := fun ω ↦ hρ (L ω - t)
  have hint_sub : Integrable (fun ω ↦ L ω - t) P := hL.sub (integrable_const t)
  have hmono := integral_mono hint_sub (hint t) hle
  rw [integral_sub hL (integrable_const t), integral_const, probReal_univ, one_smul] at hmono
  linarith

/-- Under `∀ z, z ≤ ρ z` and integrability, `Set.range (oceObj P ρ L)` is bounded below. -/
theorem bddBelow_range_oceObj {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : ∀ z : ℝ, z ≤ ρ z) {L : Ω → ℝ} (hL : Integrable L P)
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L ω - t)) P) :
    BddBelow (Set.range (oceObj P ρ L)) :=
  ⟨∫ ω, L ω ∂P, by rintro _ ⟨t, rfl⟩; exact oceObj_ge_integral hρ hL hint t⟩

/-- Whenever `Set.range (oceObj P ρ L)` is bounded below, `oceRisk P ρ L ≤ oceObj P ρ L t`. -/
theorem oceRisk_le_oceObj {P : Measure Ω} {ρ : ℝ → ℝ} {L : Ω → ℝ}
    (hbdd : BddBelow (Set.range (oceObj P ρ L))) (t : ℝ) :
    oceRisk P ρ L ≤ oceObj P ρ L t :=
  csInf_le hbdd ⟨t, rfl⟩

/-- Risk aversion (mean dominance): `∫ ω, L ω ∂P ≤ oceRisk P ρ L`. -/
theorem integral_le_oceRisk {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : ∀ z : ℝ, z ≤ ρ z) {L : Ω → ℝ} (hL : Integrable L P)
    (hint : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L ω - t)) P) :
    ∫ ω, L ω ∂P ≤ oceRisk P ρ L :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact oceObj_ge_integral hρ hL hint t)

/-- Normalization on constant losses: when `ρ 0 = 0` and `∀ z, z ≤ ρ z`,
`oceRisk P ρ (fun _ ↦ c) = c`. -/
theorem oceRisk_const {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : ∀ z : ℝ, z ≤ ρ z) (h0 : ρ 0 = 0) (c : ℝ) :
    oceRisk P ρ (fun _ ↦ c) = c := by
  have hint : ∀ t : ℝ, Integrable (fun _ : Ω ↦ ρ (c - t)) P := fun t ↦ integrable_const _
  apply le_antisymm
  · have hle := oceRisk_le_oceObj (bddBelow_range_oceObj hρ (integrable_const c) hint) c
    simpa [oceObj_apply, h0] using hle
  · have hge := integral_le_oceRisk hρ (integrable_const c) hint
    simpa using hge

/-- Cash-translation equivariance of OCE risk whenever `Set.range (oceObj P ρ L)` is bounded
below: `oceRisk P ρ (fun ω ↦ L ω + c) = oceRisk P ρ L + c`. -/
theorem oceRisk_add_const {P : Measure Ω} {ρ : ℝ → ℝ} {L : Ω → ℝ}
    (hbdd : BddBelow (Set.range (oceObj P ρ L))) (c : ℝ) :
    oceRisk P ρ (fun ω ↦ L ω + c) = oceRisk P ρ L + c := by
  have hrange : Set.range (oceObj P ρ (fun ω ↦ L ω + c)) =
      (fun r ↦ r + c) '' Set.range (oceObj P ρ L) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, oceObj_apply]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(t - c) + ∫ ω, ρ (L ω - (t - c)) ∂P, ⟨t - c, rfl⟩, ?_⟩
      have hsub : ∀ ω, L ω + c - t = L ω - (t - c) := fun ω ↦ by ring
      simp only [hsub]
      ring
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t + c, ?_⟩
      have hsub : ∀ ω, L ω + c - (t + c) = L ω - t := fun ω ↦ by ring
      simp only [hsub]
      ring
  rw [oceRisk_apply, hrange, oceRisk_apply]
  exact ((OrderIso.addRight c).map_csInf' (Set.range_nonempty _) hbdd).symm

/-- Monotonicity of OCE risk under almost-everywhere dominance `L₁ ≤ᵐ[P] L₂`. -/
theorem oceRisk_mono_ae {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : IsOCEPenalty ρ) {L₁ L₂ : Ω → ℝ}
    (hL₁ : Integrable L₁ P) (_hL₂ : Integrable L₂ P)
    (hint₁ : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L₁ ω - t)) P)
    (hint₂ : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L₂ ω - t)) P)
    (hle : L₁ ≤ᵐ[P] L₂) :
    oceRisk P ρ L₁ ≤ oceRisk P ρ L₂ := by
  have hbdd₁ := bddBelow_range_oceObj hρ.le_apply hL₁ hint₁
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  refine (oceRisk_le_oceObj hbdd₁ t).trans ?_
  simp only [oceObj_apply, add_le_add_iff_left]
  refine integral_mono_ae (hint₁ t) (hint₂ t) ?_
  exact hle.mono fun ω hω ↦ hρ.monotone (sub_le_sub_right hω t)

/-- Convexity of OCE risk with respect to the loss random variable. -/
theorem oceRisk_convex_le {P : Measure Ω} [IsProbabilityMeasure P] {ρ : ℝ → ℝ}
    (hρ : IsOCEPenalty ρ) {L₁ L₂ : Ω → ℝ}
    (hL₁ : Integrable L₁ P) (hL₂ : Integrable L₂ P)
    (hint₁ : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L₁ ω - t)) P)
    (hint₂ : ∀ t : ℝ, Integrable (fun ω ↦ ρ (L₂ ω - t)) P)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hint_comb : ∀ t : ℝ, Integrable (fun ω ↦ ρ (((1 - lam) * L₁ ω + lam * L₂ ω) - t)) P) :
    oceRisk P ρ (fun ω ↦ (1 - lam) * L₁ ω + lam * L₂ ω) ≤
      (1 - lam) * oceRisk P ρ L₁ + lam * oceRisk P ρ L₂ := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp
  rcases hlam1.eq_or_lt with rfl | hlam_lt_one
  · simp
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
  have hL_comb : Integrable (fun ω ↦ (1 - lam) * L₁ ω + lam * L₂ ω) P :=
    (hL₁.const_mul (1 - lam)).add (hL₂.const_mul lam)
  have hbdd_comb := bddBelow_range_oceObj hρ.le_apply hL_comb hint_comb
  have hpt_pair : ∀ t₁ t₂ : ℝ,
      oceRisk P ρ (fun ω ↦ (1 - lam) * L₁ ω + lam * L₂ ω) ≤
        (1 - lam) * oceObj P ρ L₁ t₁ + lam * oceObj P ρ L₂ t₂ := by
    intro t₁ t₂
    refine (oceRisk_le_oceObj hbdd_comb ((1 - lam) * t₁ + lam * t₂)).trans ?_
    simp only [oceObj_apply]
    have hpt : ∀ ω, ρ (((1 - lam) * L₁ ω + lam * L₂ ω) - ((1 - lam) * t₁ + lam * t₂)) ≤
        (1 - lam) * ρ (L₁ ω - t₁) + lam * ρ (L₂ ω - t₂) := by
      intro ω
      have heq : ((1 - lam) * L₁ ω + lam * L₂ ω) - ((1 - lam) * t₁ + lam * t₂) =
          (1 - lam) * (L₁ ω - t₁) + lam * (L₂ ω - t₂) := by ring
      rw [heq]
      exact hρ.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) h1lam_pos.le hlam_pos.le
        (sub_add_cancel 1 lam)
    have hint_rhs : Integrable (fun ω ↦ (1 - lam) * ρ (L₁ ω - t₁) + lam * ρ (L₂ ω - t₂)) P :=
      ((hint₁ t₁).const_mul (1 - lam)).add ((hint₂ t₂).const_mul lam)
    have hint_le := integral_mono (hint_comb ((1 - lam) * t₁ + lam * t₂)) hint_rhs hpt
    rw [integral_add ((hint₁ t₁).const_mul (1 - lam)) ((hint₂ t₂).const_mul lam),
      integral_const_mul, integral_const_mul] at hint_le
    linarith
  have hstep1 : ∀ t₁ : ℝ,
      oceRisk P ρ (fun ω ↦ (1 - lam) * L₁ ω + lam * L₂ ω) - (1 - lam) * oceObj P ρ L₁ t₁ ≤
        lam * oceRisk P ρ L₂ := by
    intro t₁
    rw [mul_comm lam _, ← div_le_iff₀ hlam_pos, oceRisk_apply]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t₂, rfl⟩
    rw [div_le_iff₀ hlam_pos]
    have h1 := hpt_pair t₁ t₂
    simp only [oceRisk_apply] at h1
    linarith
  have hstep2 : oceRisk P ρ (fun ω ↦ (1 - lam) * L₁ ω + lam * L₂ ω) - lam * oceRisk P ρ L₂ ≤
      (1 - lam) * oceRisk P ρ L₁ := by
    rw [mul_comm (1 - lam) _, ← div_le_iff₀ h1lam_pos, oceRisk_apply]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t₁, rfl⟩
    rw [div_le_iff₀ h1lam_pos]
    have h2 := hstep1 t₁
    simp only [oceRisk_apply] at h2 ⊢
    linarith
  linarith

/-! ### Mean-Variance Specialization -/

/-- Exact quadratic expansion of the mean-variance OCE reserve objective. -/
theorem oceObj_meanVarPenalty_eq_add_variance {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : MemLp L 2 P) (β t : ℝ) :
    oceObj P (meanVarPenalty β) L t =
      (∫ ω, L ω ∂P) + β * (variance L P + ((∫ ω, L ω ∂P) - t) ^ 2) := by
  have hL1 : Integrable L P := hL.integrable one_le_two
  have hL2 : Integrable (fun ω ↦ L ω ^ 2) P := hL.integrable_sq
  have hsub : ∀ ω, meanVarPenalty β (L ω - t) =
      (L ω - t) + β * (L ω ^ 2 - 2 * t * L ω + t ^ 2) := fun ω ↦ by
    simp only [meanVarPenalty_apply]; ring
  have hint1 : Integrable (fun ω ↦ L ω - t) P := hL1.sub (integrable_const t)
  have hint_q : Integrable (fun ω ↦ L ω ^ 2 - 2 * t * L ω) P :=
    hL2.sub (hL1.const_mul (2 * t))
  have hint2 : Integrable (fun ω ↦ β * (L ω ^ 2 - 2 * t * L ω + t ^ 2)) P :=
    (hint_q.add (integrable_const (t ^ 2))).const_mul β
  simp only [oceObj_apply, hsub]
  rw [integral_add hint1 hint2, integral_sub hL1 (integrable_const t), integral_const_mul,
    integral_add (f := fun ω ↦ L ω ^ 2 - 2 * t * L ω) (g := fun _ ↦ t ^ 2)
      hint_q (integrable_const (t ^ 2)),
    integral_sub hL2 (hL1.const_mul (2 * t)), integral_const_mul,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    variance_eq_sub hL]
  change t + (∫ a, L a ∂P - t + β * (∫ a, L a ^ 2 ∂P - 2 * t * ∫ a, L a ∂P + t ^ 2)) =
    ∫ ω, L ω ∂P + β * (∫ x, L x ^ 2 ∂P - (∫ x, L x ∂P) ^ 2 + (∫ ω, L ω ∂P - t) ^ 2)
  ring

/-- Mean-variance risk as an OCE risk: for `0 ≤ β` and `MemLp L 2 P`,
`oceRisk P (meanVarPenalty β) L = (∫ ω, L ω ∂P) + β * variance L P`. -/
theorem oceRisk_meanVarPenalty_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : MemLp L 2 P) {β : ℝ} (hβ : 0 ≤ β) :
    oceRisk P (meanVarPenalty β) L = (∫ ω, L ω ∂P) + β * variance L P := by
  have hbdd : BddBelow (Set.range (oceObj P (meanVarPenalty β) L)) := by
    refine ⟨(∫ ω, L ω ∂P) + β * variance L P, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [oceObj_meanVarPenalty_eq_add_variance hL β t]
    nlinarith [sq_nonneg ((∫ ω, L ω ∂P) - t)]
  apply le_antisymm
  · have hle := oceRisk_le_oceObj hbdd (∫ ω, L ω ∂P)
    rw [oceObj_meanVarPenalty_eq_add_variance hL β (∫ ω, L ω ∂P)] at hle
    simpa using hle
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    rw [oceObj_meanVarPenalty_eq_add_variance hL β t]
    nlinarith [sq_nonneg ((∫ ω, L ω ∂P) - t)]

/-! ### Conditional Value-at-Risk (CVaR) and Smooth CVaR (sCVaR) -/

/-- Identification of the CVaR OCE reserve objective with `rockafellarUryasevObj` at level
`1 - α`. -/
theorem oceObj_cvarPenalty_eq_rockafellarUryasevObj {P : Measure Ω}
    {L : Ω → ℝ} (hL : AEMeasurable L P) (α t : ℝ) :
    oceObj P (cvarPenalty α) L t = rockafellarUryasevObj (P.map L) (1 - α) t := by
  have hmeas : StronglyMeasurable (fun x : ℝ ↦ max (x - t) 0) := by fun_prop
  simp only [oceObj_apply, cvarPenalty_apply, rockafellarUryasevObj_apply, sub_sub_cancel]
  rw [integral_const_mul, integral_map hL hmeas.aestronglyMeasurable]

/-- For `α ∈ Set.Ioo 0 1` and integrable `L`, the OCE risk with penalty `cvarPenalty α` equals
`rvExpectedShortfall P (1 - α) L`. -/
theorem oceRisk_cvarPenalty_eq_rvExpectedShortfall {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Integrable L P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    oceRisk P (cvarPenalty α) L = rvExpectedShortfall P (1 - α) L := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hmapP : IsProbabilityMeasure (P.map L) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hL.aemeasurable MeasurableSet.univ]; simp⟩
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  have hrange : Set.range (oceObj P (cvarPenalty α) L) =
      Set.range (rockafellarUryasevObj (P.map L) (1 - α)) := by
    ext y
    simp only [Set.mem_range, oceObj_cvarPenalty_eq_rockafellarUryasevObj hL.aemeasurable]
  rw [oceRisk_apply, hrange, rvExpectedShortfall_apply]
  exact (isLeast_range_rockafellarUryasevObj hid h1α).csInf_eq

/-- Attainment of the CVaR OCE infimum at `t = rvValueAtRisk P (1 - α) L`. -/
theorem oceObj_cvarPenalty_rvValueAtRisk {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Integrable L P) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    oceObj P (cvarPenalty α) L (rvValueAtRisk P (1 - α) L) = rvExpectedShortfall P (1 - α) L := by
  have h1α : 1 - α ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hmapP : IsProbabilityMeasure (P.map L) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hL.aemeasurable MeasurableSet.univ]; simp⟩
  have hid : Integrable id (P.map L) :=
    (integrable_map_measure aestronglyMeasurable_id hL.aemeasurable).mpr hL
  rw [oceObj_cvarPenalty_eq_rockafellarUryasevObj hL.aemeasurable, rvValueAtRisk_apply,
    rvExpectedShortfall_apply]
  exact rockafellarUryasevObj_valueAtRisk hid h1α

/-- `cvarPenalty α` is an OCE penalty for every `α ∈ Set.Ioc 0 1`. -/
theorem isOCEPenalty_cvarPenalty {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    IsOCEPenalty (cvarPenalty α) := by
  have hαpos : 0 < α := hα.1
  have hinv_ge : 1 ≤ α⁻¹ := (one_le_inv₀ hαpos).mpr hα.2
  refine ⟨?_, ?_, ?_⟩
  · have hmax_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max z 0) :=
      (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
    simpa [cvarPenalty_def] using hmax_conv.smul (inv_nonneg.mpr hαpos.le)
  · intro x y hxy
    simp only [cvarPenalty_apply]
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hxy) (inv_nonneg.mpr hαpos.le)
  · intro z
    simp only [cvarPenalty_apply]
    rcases le_total z 0 with hz | hz
    · have h0 : 0 ≤ α⁻¹ * max z 0 :=
        mul_nonneg (inv_nonneg.mpr hαpos.le) (le_max_right z 0)
      linarith
    · rw [max_eq_left hz]
      nlinarith

/-- `smoothCvarPenalty α τ` is an OCE penalty for `α ∈ Set.Ioc 0 1` and `0 < τ`. -/
theorem isOCEPenalty_smoothCvarPenalty {α τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) :
    IsOCEPenalty (smoothCvarPenalty α τ) := by
  have hαpos : 0 < α := hα.1
  have hcoeff : 0 < τ / α := div_pos hτ hαpos
  have hinv_ge : 1 ≤ α⁻¹ := (one_le_inv₀ hαpos).mpr hα.2
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smoothCvarPenalty_apply, smul_eq_mul]
    have hdiv : (a * x + b * y) / τ = a * (x / τ) + b * (y / τ) := by ring
    rw [hdiv]
    have hsp := Real.convexOn_softplus.2 (Set.mem_univ (x / τ)) (Set.mem_univ (y / τ)) ha hb hab
    simp only [smul_eq_mul] at hsp
    have hmul := mul_le_mul_of_nonneg_left hsp hcoeff.le
    linarith
  · intro x y hxy
    simp only [smoothCvarPenalty_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.strictMono_softplus.monotone (div_le_div_of_nonneg_right hxy hτ.le)) hcoeff.le
  · intro z
    simp only [smoothCvarPenalty_apply]
    rcases le_total z 0 with hz | hz
    · have h0 : 0 ≤ (τ / α) * Real.softplus (z / τ) :=
        mul_nonneg hcoeff.le (Real.softplus_nonneg _)
      linarith
    · have hlt : z / τ ≤ Real.softplus (z / τ) := (Real.lt_softplus (z / τ)).le
      have hmul : α⁻¹ * z ≤ (τ / α) * Real.softplus (z / τ) := by
        have := mul_le_mul_of_nonneg_left hlt hcoeff.le
        have heq : (τ / α) * (z / τ) = α⁻¹ * z := by field_simp [hτ.ne', hαpos.ne']
        linarith
      nlinarith

/-- Derivative of `smoothCvarPenalty α τ` at `z`:
`HasDerivAt (smoothCvarPenalty α τ) (α⁻¹ * logisticSigmoid (z / τ)) z`. -/
theorem hasDerivAt_smoothCvarPenalty {α τ : ℝ} (hα : α ≠ 0) (hτ : τ ≠ 0) (z : ℝ) :
    HasDerivAt (smoothCvarPenalty α τ) (α⁻¹ * logisticSigmoid (z / τ)) z := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / τ) τ⁻¹ z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const τ⁻¹
  have hcomp := (Real.hasDerivAt_softplus (z / τ)).comp z hdiv
  have hmul := hcomp.const_mul (τ / α)
  have hsig : (τ / α) * ((Real.exp (z / τ) / (1 + Real.exp (z / τ))) * τ⁻¹) =
      α⁻¹ * logisticSigmoid (z / τ) := by
    simp only [logisticSigmoid_apply, Real.exp_neg]
    have hpos : 0 < Real.exp (z / τ) := Real.exp_pos _
    have h1 : 1 + (Real.exp (z / τ))⁻¹ ≠ 0 := by positivity
    have h2 : 1 + Real.exp (z / τ) ≠ 0 := by positivity
    field_simp [hα, hτ, hpos.ne', h1, h2]
    ring
  rw [hsig] at hmul
  simpa [smoothCvarPenalty_def, Function.comp] using hmul

/-- Derivative value of `smoothCvarPenalty α τ` at `z`. -/
theorem deriv_smoothCvarPenalty {α τ : ℝ} (hα : α ≠ 0) (hτ : τ ≠ 0) (z : ℝ) :
    deriv (smoothCvarPenalty α τ) z = α⁻¹ * logisticSigmoid (z / τ) :=
  (hasDerivAt_smoothCvarPenalty hα hτ z).deriv

/-- Pointwise lower bound `cvarPenalty α z ≤ smoothCvarPenalty α τ z` for `0 < α` and `0 < τ`. -/
theorem cvarPenalty_le_smoothCvarPenalty {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (z : ℝ) :
    cvarPenalty α z ≤ smoothCvarPenalty α τ z := by
  simp only [cvarPenalty_apply, smoothCvarPenalty_apply]
  have hmax : max (z / τ) 0 ≤ Real.softplus (z / τ) :=
    max_le (Real.lt_softplus (z / τ)).le (Real.softplus_nonneg (z / τ))
  have hmul := mul_le_mul_of_nonneg_left hmax (div_pos hτ hα).le
  have heq : (τ / α) * max (z / τ) 0 = α⁻¹ * max z 0 := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, max_eq_right (div_nonpos_of_nonpos_of_nonneg hz hτ.le), mul_zero,
        mul_zero]
    · rw [max_eq_left hz, max_eq_left (div_nonneg hz hτ.le)]
      field_simp [hτ.ne', hα.ne']
  linarith

/-- Pointwise upper bound `smoothCvarPenalty α τ z ≤ cvarPenalty α z + (τ * Real.log 2) / α`
for `0 < α` and `0 < τ`. -/
theorem smoothCvarPenalty_le_cvarPenalty_add {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (z : ℝ) :
    smoothCvarPenalty α τ z ≤ cvarPenalty α z + (τ * Real.log 2) / α := by
  simp only [cvarPenalty_apply, smoothCvarPenalty_apply, Real.softplus_def]
  have h1 : 1 + Real.exp (z / τ) ≤ 2 * Real.exp (max (z / τ) 0) := by
    have h1le : (1 : ℝ) ≤ Real.exp (max (z / τ) 0) := Real.one_le_exp (le_max_right _ _)
    have hele : Real.exp (z / τ) ≤ Real.exp (max (z / τ) 0) :=
      Real.exp_le_exp.mpr (le_max_left _ _)
    linarith
  have hlog : Real.log (1 + Real.exp (z / τ)) ≤ max (z / τ) 0 + Real.log 2 := by
    have hpos : 0 < 1 + Real.exp (z / τ) := by positivity
    calc
      Real.log (1 + Real.exp (z / τ)) ≤ Real.log (2 * Real.exp (max (z / τ) 0)) :=
        Real.log_le_log hpos h1
      _ = Real.log 2 + Real.log (Real.exp (max (z / τ) 0)) :=
        Real.log_mul two_ne_zero (Real.exp_ne_zero _)
      _ = max (z / τ) 0 + Real.log 2 := by rw [Real.log_exp, add_comm]
  have hmul := mul_le_mul_of_nonneg_left hlog (div_pos hτ hα).le
  have heq : (τ / α) * (max (z / τ) 0 + Real.log 2) =
      α⁻¹ * max z 0 + (τ * Real.log 2) / α := by
    rcases le_total z 0 with hz | hz
    · rw [max_eq_right hz, max_eq_right (div_nonpos_of_nonpos_of_nonneg hz hτ.le)]
      ring
    · rw [max_eq_left hz, max_eq_left (div_nonneg hz hτ.le)]
      field_simp [hτ.ne', hα.ne']
  linarith

/-- Lower bound `oceRisk P (cvarPenalty α) L ≤ oceRisk P (smoothCvarPenalty α τ) L`. -/
theorem oceRisk_cvarPenalty_le_smoothCvarPenalty {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Integrable L P) {α τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) :
    oceRisk P (cvarPenalty α) L ≤ oceRisk P (smoothCvarPenalty α τ) L := by
  have hpen_cvar := isOCEPenalty_cvarPenalty hα
  have hint_cvar : ∀ t : ℝ, Integrable (fun ω ↦ cvarPenalty α (L ω - t)) P := fun t ↦ by
    have h1 : Integrable (fun ω ↦ max (L ω - t) 0) P :=
      (hL.sub (integrable_const t)).sup (integrable_const 0)
    simpa [cvarPenalty_def] using h1.const_mul α⁻¹
  have hint_scvar : ∀ t : ℝ, Integrable (fun ω ↦ smoothCvarPenalty α τ (L ω - t)) P := fun t ↦ by
    have hdom : Integrable (fun ω ↦ cvarPenalty α (L ω - t) + (τ * Real.log 2) / α) P :=
      (hint_cvar t).add (integrable_const _)
    have hcont : Continuous (fun x : ℝ ↦ (τ / α) * Real.softplus (x / τ)) :=
      (Real.continuous_softplus.comp (continuous_id.div_const τ)).const_mul (τ / α)
    have haesm : AEStronglyMeasurable (fun ω ↦ smoothCvarPenalty α τ (L ω - t)) P :=
      (hcont.measurable.comp_aemeasurable (hL.aemeasurable.sub_const t)).aestronglyMeasurable
    refine hdom.mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [smoothCvarPenalty_apply,
      Real.norm_of_nonneg (mul_nonneg (div_pos hτ hα.1).le (Real.softplus_nonneg _))]
    exact smoothCvarPenalty_le_cvarPenalty_add hα.1 hτ (L ω - t)
  have hbdd_cvar := bddBelow_range_oceObj hpen_cvar.le_apply hL hint_cvar
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  refine (oceRisk_le_oceObj hbdd_cvar t).trans ?_
  simp only [oceObj_apply, add_le_add_iff_left]
  exact integral_mono (hint_cvar t) (hint_scvar t)
    fun ω ↦ cvarPenalty_le_smoothCvarPenalty hα.1 hτ (L ω - t)

/-- Upper bound `oceRisk P (smoothCvarPenalty α τ) L ≤ oceRisk P (cvarPenalty α) L +
(τ * Real.log 2) / α`. -/
theorem oceRisk_smoothCvarPenalty_le_cvarPenalty_add {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Integrable L P) {α τ : ℝ} (hα : α ∈ Set.Ioc 0 1) (hτ : 0 < τ) :
    oceRisk P (smoothCvarPenalty α τ) L ≤
      oceRisk P (cvarPenalty α) L + (τ * Real.log 2) / α := by
  have hpen_scvar := isOCEPenalty_smoothCvarPenalty hα hτ
  have hint_cvar : ∀ t : ℝ, Integrable (fun ω ↦ cvarPenalty α (L ω - t)) P := fun t ↦ by
    have h1 : Integrable (fun ω ↦ max (L ω - t) 0) P :=
      (hL.sub (integrable_const t)).sup (integrable_const 0)
    simpa [cvarPenalty_def] using h1.const_mul α⁻¹
  have hint_scvar : ∀ t : ℝ, Integrable (fun ω ↦ smoothCvarPenalty α τ (L ω - t)) P := fun t ↦ by
    have hdom : Integrable (fun ω ↦ cvarPenalty α (L ω - t) + (τ * Real.log 2) / α) P :=
      (hint_cvar t).add (integrable_const _)
    have hcont : Continuous (fun x : ℝ ↦ (τ / α) * Real.softplus (x / τ)) :=
      (Real.continuous_softplus.comp (continuous_id.div_const τ)).const_mul (τ / α)
    have haesm : AEStronglyMeasurable (fun ω ↦ smoothCvarPenalty α τ (L ω - t)) P :=
      (hcont.measurable.comp_aemeasurable (hL.aemeasurable.sub_const t)).aestronglyMeasurable
    refine hdom.mono' haesm (ae_of_all P fun ω ↦ ?_)
    rw [smoothCvarPenalty_apply,
      Real.norm_of_nonneg (mul_nonneg (div_pos hτ hα.1).le (Real.softplus_nonneg _))]
    exact smoothCvarPenalty_le_cvarPenalty_add hα.1 hτ (L ω - t)
  have hbdd_scvar := bddBelow_range_oceObj hpen_scvar.le_apply hL hint_scvar
  suffices h : ∀ t : ℝ, oceRisk P (smoothCvarPenalty α τ) L - (τ * Real.log 2) / α ≤
      oceObj P (cvarPenalty α) L t by
    have hinf : oceRisk P (smoothCvarPenalty α τ) L - (τ * Real.log 2) / α ≤
        oceRisk P (cvarPenalty α) L := by
      rw [oceRisk_apply]
      exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact h t)
    linarith
  intro t
  have hle := oceRisk_le_oceObj hbdd_scvar t
  have hint_le : ∫ ω, smoothCvarPenalty α τ (L ω - t) ∂P ≤
      (∫ ω, cvarPenalty α (L ω - t) ∂P) + (τ * Real.log 2) / α := by
    have hconst_int : Integrable (fun _ : Ω ↦ (τ * Real.log 2) / α) P := integrable_const _
    have h1 := integral_mono (hint_scvar t) ((hint_cvar t).add hconst_int)
      fun ω ↦ smoothCvarPenalty_le_cvarPenalty_add hα.1 hτ (L ω - t)
    have h2 : ∫ ω, (cvarPenalty α (L ω - t) + (τ * Real.log 2) / α) ∂P =
        (∫ ω, cvarPenalty α (L ω - t) ∂P) + (τ * Real.log 2) / α := by
      rw [integral_add (hint_cvar t) hconst_int, integral_const, probReal_univ, one_smul]
    exact h1.trans_eq h2
  simp only [oceObj_apply] at hle ⊢
  linarith

/-- Zero-temperature convergence of smooth CVaR (`sCVaR`) to CVaR as `τ → 0⁺`. -/
theorem tendsto_oceRisk_smoothCvarPenalty {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → ℝ} (hL : Integrable L P) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    Tendsto (fun τ ↦ oceRisk P (smoothCvarPenalty α τ) L)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oceRisk P (cvarPenalty α) L)) := by
  have hupper : Tendsto (fun τ : ℝ ↦ oceRisk P (cvarPenalty α) L + (τ * Real.log 2) / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oceRisk P (cvarPenalty α) L)) := by
    have h0 : Tendsto (fun τ : ℝ ↦ oceRisk P (cvarPenalty α) L + (τ * Real.log 2) / α)
        (nhds 0) (nhds (oceRisk P (cvarPenalty α) L + (0 * Real.log 2) / α)) :=
      tendsto_const_nhds.add ((tendsto_id.mul tendsto_const_nhds).div_const α)
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact oceRisk_cvarPenalty_le_smoothCvarPenalty hL hα hτ
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact oceRisk_smoothCvarPenalty_le_cvarPenalty_add hL hα hτ

end GeneralOCE

end ProbabilityTheory
