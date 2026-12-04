module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Mean-Semideviation Risk Measures and Dual Representation

This module formalizes the order-1 mean-upper-semideviation risk functional
`ProbabilityTheory.meanSemideviation`, its lift `ProbabilityTheory.l1MeanSemideviation` to
`Lp ℝ 1 P`, the dual ambiguity set `ProbabilityTheory.meanSemideviationAmbiguity`, and the exact
Kusuoka/Shapiro–Dentcheva–Ruszczyński dual representation both as a supremum over density
multipliers (for all $\kappa \ge 0$) and as a supremum over absolutely continuous probability
measures via Radon–Nikodym derivatives (for $\kappa \in [0, 1]$).

It also establishes the exact parameter thresholds for risk axioms: cash-translation equivariance
and nonnegative positive homogeneity hold for all $\kappa \in \mathbb{R}$, subadditivity and
convexity hold for all $\kappa \ge 0$ (and fail on a fair binary coin for every $\kappa < 0$),
almost-everywhere monotonicity and the monetary property hold for all $\kappa \in [-1, 1]$ (and
fail on biased binary spaces for every $\kappa > 1$ and every $\kappa < -1$), and coherence holds
precisely on $\kappa \in [0, 1]$.

## Main declarations

* `ProbabilityTheory.meanSemideviation`, `ProbabilityTheory.l1MeanSemideviation`: order-1
  mean-upper-semideviation on measurable functions and on `Lp ℝ 1 P`.
* `ProbabilityTheory.meanSemideviation_congr_ae`, `ProbabilityTheory.meanSemideviation_zero`,
  `ProbabilityTheory.meanSemideviation_const`, `ProbabilityTheory.meanSemideviation_add_const`,
  `ProbabilityTheory.meanSemideviation_const_smul_of_nonneg`,
  `ProbabilityTheory.meanSemideviation_add_le`, `ProbabilityTheory.meanSemideviation_convex_le`,
  `ProbabilityTheory.integral_le_meanSemideviation`,
  `ProbabilityTheory.meanSemideviation_mono_ae`: calculus, subadditivity, convexity, and
  $[-1, 1]$-monotonicity.
* `ProbabilityTheory.isMonetaryRiskMeasure_l1MeanSemideviation`,
  `ProbabilityTheory.isCoherentRiskMeasure_l1MeanSemideviation`,
  `ProbabilityTheory.isConvexRiskMeasure_l1MeanSemideviation`: monetary property on $[-1, 1]$ and
  coherence/convexity on $[0, 1]$.
* `ProbabilityTheory.meanSemideviationAmbiguity`,
  `ProbabilityTheory.convex_meanSemideviationAmbiguity`,
  `ProbabilityTheory.nonneg_of_mem_meanSemideviationAmbiguity`,
  `ProbabilityTheory.integral_eq_one_of_mem_meanSemideviationAmbiguity`: dual ambiguity set,
  convexity, nonnegativity for $\kappa \le 1$, and unit normalization.
* `ProbabilityTheory.integral_mul_le_meanSemideviation`,
  `ProbabilityTheory.exists_mem_meanSemideviationAmbiguity_integral_eq`,
  `ProbabilityTheory.isGreatest_meanSemideviation`,
  `ProbabilityTheory.meanSemideviation_eq_sSup_integral_mul`,
  `ProbabilityTheory.isGreatest_meanSemideviation_withDensity`,
  `ProbabilityTheory.meanSemideviation_eq_sSup_withDensity`: dual representation and Radon–Nikodym
  supremum over probability measures.
* `ProbabilityTheory.integral_lt_meanSemideviation_bool`,
  `ProbabilityTheory.isCoherentRiskMeasure_l1MeanSemideviation_bool`,
  `ProbabilityTheory.not_monotone_meanSemideviation_bool_of_one_lt`,
  `ProbabilityTheory.not_monotone_meanSemideviation_bool_of_lt_neg_one`,
  `ProbabilityTheory.not_convex_meanSemideviation_bool_of_neg`: sharp `Bool` witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Mean-semideviation definition and algebraic calculus -/

section MeanSemideviationCalculus
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Mean-upper-semideviation risk functional** of order 1 with weight `κ : ℝ`,
`∫ ω, X ω ∂P + κ * ∫ ω, max 0 (X ω - ∫ z, X z ∂P) ∂P`. -/
noncomputable def meanSemideviation (P : Measure Ω) (κ : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P + κ * ∫ ω, max 0 (X ω - ∫ z, X z ∂P) ∂P

/-- Definitional equality for `ProbabilityTheory.meanSemideviation`. -/
lemma meanSemideviation_def (P : Measure Ω) (κ : ℝ) :
    meanSemideviation P κ = fun X ↦ ∫ ω, X ω ∂P + κ * ∫ ω, max 0 (X ω - ∫ z, X z ∂P) ∂P := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.meanSemideviation`. -/
@[simp, grind =] lemma meanSemideviation_apply (P : Measure Ω) (κ : ℝ) (X : Ω → ℝ) :
    meanSemideviation P κ X = ∫ ω, X ω ∂P + κ * ∫ ω, max 0 (X ω - ∫ z, X z ∂P) ∂P := by
  rfl

/-- `meanSemideviation` is invariant under `P`-almost-everywhere equality. -/
theorem meanSemideviation_congr_ae {P : Measure Ω} {κ : ℝ} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    meanSemideviation P κ X = meanSemideviation P κ Y := by
  have hmean : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := integral_congr_ae hXY
  rw [meanSemideviation_apply, meanSemideviation_apply, hmean]
  congr 2
  exact integral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])

/-- Mean-semideviation of `0` vanishes for every measure `P` and weight `κ`. -/
theorem meanSemideviation_zero (P : Measure Ω) (κ : ℝ) : meanSemideviation P κ 0 = 0 := by
  simp [meanSemideviation_apply]

/-- On any probability space, mean-semideviation of a deterministic constant `c` equals `c`. -/
theorem meanSemideviation_const (P : Measure Ω) [IsProbabilityMeasure P] (κ c : ℝ) :
    meanSemideviation P κ (fun _ ↦ c) = c := by
  simp [meanSemideviation_apply]

/-- **Cash-translation equivariance of `meanSemideviation`** for integrable `X`. -/
theorem meanSemideviation_add_const {P : Measure Ω} [IsProbabilityMeasure P] (κ : ℝ)
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    meanSemideviation P κ (fun ω ↦ X ω + c) = meanSemideviation P κ X + c := by
  have hmean : ∫ ω, (X ω + c) ∂P = ∫ ω, X ω ∂P + c := by
    rw [integral_add hX (integrable_const c), integral_const, probReal_univ, one_smul]
  rw [meanSemideviation_apply, meanSemideviation_apply, hmean]
  have hsub : (fun ω ↦ max 0 (X ω + c - (∫ z, X z ∂P + c))) =
      fun ω ↦ max 0 (X ω - ∫ z, X z ∂P) := by ext ω; ring_nf
  rw [hsub]; ring

/-- **Nonnegative positive homogeneity of `meanSemideviation`**. -/
theorem meanSemideviation_const_smul_of_nonneg {P : Measure Ω} {κ : ℝ} {X : Ω → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    meanSemideviation P κ (c • X) = c * meanSemideviation P κ X := by
  have hmean : ∫ z, (c • X) z ∂P = c * ∫ z, X z ∂P := by
    simpa only [Pi.smul_apply, smul_eq_mul] using integral_const_mul c X
  have hmax : (fun ω ↦ max 0 ((c • X) ω - ∫ z, (c • X) z ∂P)) =
      fun ω ↦ c * max 0 (X ω - ∫ z, X z ∂P) := by
    ext ω
    rw [hmean]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  rw [meanSemideviation_apply, meanSemideviation_apply, hmax, integral_const_mul,
    show ∫ ω, (c • X) ω ∂P = c * ∫ ω, X ω ∂P from hmean]
  ring

private lemma integrable_max_zero_sub {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (c : ℝ) :
    Integrable (fun ω ↦ max 0 (X ω - c)) P :=
  (integrable_zero Ω ℝ P).sup (hX.sub (integrable_const c))

/-- **Subadditivity of `meanSemideviation`** for `0 ≤ κ` on `L¹(P)`. -/
theorem meanSemideviation_add_le {P : Measure Ω} [IsFiniteMeasure P] {κ : ℝ} (hκ : 0 ≤ κ)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    meanSemideviation P κ (X + Y) ≤ meanSemideviation P κ X + meanSemideviation P κ Y := by
  have hmean : ∫ z, (X + Y) z ∂P = ∫ z, X z ∂P + ∫ z, Y z ∂P := integral_add hX hY
  have hpt : ∀ ω, max 0 ((X + Y) ω - ∫ z, (X + Y) z ∂P) ≤
      max 0 (X ω - ∫ z, X z ∂P) + max 0 (Y ω - ∫ z, Y z ∂P) := fun ω ↦ by
    rw [hmean]
    refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
    calc (X + Y) ω - (∫ z, X z ∂P + ∫ z, Y z ∂P)
        = (X ω - ∫ z, X z ∂P) + (Y ω - ∫ z, Y z ∂P) := by simp only [Pi.add_apply]; ring
      _ ≤ max 0 (X ω - ∫ z, X z ∂P) + max 0 (Y ω - ∫ z, Y z ∂P) :=
          add_le_add (le_max_right _ _) (le_max_right _ _)
  have hiX := integrable_max_zero_sub hX (∫ z, X z ∂P)
  have hiY := integrable_max_zero_sub hY (∫ z, Y z ∂P)
  have hiXY := integrable_max_zero_sub (hX.add hY) (∫ z, (X + Y) z ∂P)
  have hint := (integral_mono hiXY (hiX.add hiY) hpt).trans_eq (integral_add hiX hiY)
  rw [hmean] at hint
  rw [meanSemideviation_apply, meanSemideviation_apply, meanSemideviation_apply, hmean]
  linarith [mul_le_mul_of_nonneg_left hint hκ]

/-- **Convexity of `meanSemideviation`** for `0 ≤ κ` on `L¹(P)`. -/
theorem meanSemideviation_convex_le {P : Measure Ω} [IsFiniteMeasure P] {κ : ℝ} (hκ : 0 ≤ κ)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    meanSemideviation P κ ((1 - t) • X + t • Y) ≤
      (1 - t) * meanSemideviation P κ X + t * meanSemideviation P κ Y := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc meanSemideviation P κ ((1 - t) • X + t • Y)
      ≤ meanSemideviation P κ ((1 - t) • X) + meanSemideviation P κ (t • Y) :=
        meanSemideviation_add_le hκ (hX.smul (1 - t)) (hY.smul t)
    _ = (1 - t) * meanSemideviation P κ X + t * meanSemideviation P κ Y := by
        rw [meanSemideviation_const_smul_of_nonneg h1t,
          meanSemideviation_const_smul_of_nonneg ht0]

/-- When `0 ≤ κ`, `meanSemideviation` dominates the expectation `∫ ω, X ω ∂P`. -/
theorem integral_le_meanSemideviation (P : Measure Ω) {κ : ℝ} (hκ : 0 ≤ κ) (X : Ω → ℝ) :
    ∫ ω, X ω ∂P ≤ meanSemideviation P κ X := by
  rw [meanSemideviation_apply]
  exact le_add_of_nonneg_right
    (mul_nonneg hκ (integral_nonneg fun _ ↦ le_max_left _ _))

private lemma meanSemideviation_eq_convex_max {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : ℝ) {X : Ω → ℝ} (hX : Integrable X P) :
    meanSemideviation P κ X =
      (1 - κ) * ∫ ω, X ω ∂P + κ * ∫ ω, max (∫ z, X z ∂P) (X ω) ∂P := by
  set m := ∫ z, X z ∂P
  have hpt : (fun ω ↦ max m (X ω)) = fun ω ↦ m + max 0 (X ω - m) := by
    ext ω; rcases le_total m (X ω) with h | h <;> simp [h]
  have hint : ∫ ω, max m (X ω) ∂P = m + ∫ ω, max 0 (X ω - m) ∂P := by
    rw [hpt, integral_add (integrable_const m) (integrable_max_zero_sub hX m),
      integral_const, probReal_univ, one_smul]
  rw [meanSemideviation_apply, hint]
  ring

private lemma integral_max_zero_sub_symm {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, max 0 (X ω - ∫ z, X z ∂P) ∂P = ∫ ω, max 0 ((∫ z, X z ∂P) - X ω) ∂P := by
  set m := ∫ z, X z ∂P
  have h1 := integrable_max_zero_sub hX m
  have h2 : Integrable (fun ω ↦ max 0 (m - X ω)) P := by
    have hpt2 : (fun ω ↦ max 0 (m - X ω)) = fun ω ↦ max 0 ((-X) ω - -m) := by
      ext ω; simp only [Pi.neg_apply]; congr 1; ring
    rw [hpt2]
    exact integrable_max_zero_sub hX.neg (-m)
  have hpt : (fun ω ↦ max 0 (X ω - m) - max 0 (m - X ω)) = fun ω ↦ X ω - m := by
    ext ω; rcases le_total m (X ω) with h | h <;> simp [h]
  have hz : ∫ ω, (max 0 (X ω - m) - max 0 (m - X ω)) ∂P = 0 := by
    rw [hpt, integral_sub hX (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  rw [integral_sub h1 h2, sub_eq_zero] at hz
  exact hz

private lemma meanSemideviation_eq_convex_min {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : ℝ) {X : Ω → ℝ} (hX : Integrable X P) :
    meanSemideviation P κ X =
      (1 + κ) * ∫ ω, X ω ∂P + (-κ) * ∫ ω, min (∫ z, X z ∂P) (X ω) ∂P := by
  set m := ∫ z, X z ∂P
  have h2 : Integrable (fun ω ↦ max 0 (m - X ω)) P := by
    have hpt2 : (fun ω ↦ max 0 (m - X ω)) = fun ω ↦ max 0 ((-X) ω - -m) := by
      ext ω; simp only [Pi.neg_apply]; congr 1; ring
    rw [hpt2]
    exact integrable_max_zero_sub hX.neg (-m)
  have hpt : (fun ω ↦ min m (X ω)) = fun ω ↦ m - max 0 (m - X ω) := by
    ext ω; rcases le_total m (X ω) with h | h <;> simp [h]
  have hint : ∫ ω, min m (X ω) ∂P = m - ∫ ω, max 0 (X ω - m) ∂P := by
    rw [hpt, integral_sub (integrable_const m) h2, integral_const, probReal_univ, one_smul,
      integral_max_zero_sub_symm hX]
  rw [meanSemideviation_apply, hint]
  ring

/-- **Almost-everywhere monotonicity of `meanSemideviation`** for `κ ∈ Set.Icc (-1) 1`. -/
theorem meanSemideviation_mono_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (-1 : ℝ) 1) {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY : Integrable Y P) (hXY : X ≤ᵐ[P] Y) :
    meanSemideviation P κ X ≤ meanSemideviation P κ Y := by
  have hmean : ∫ z, X z ∂P ≤ ∫ z, Y z ∂P := integral_mono_ae hX hY hXY
  rcases le_total 0 κ with hκ0 | hκ0
  · rw [meanSemideviation_eq_convex_max κ hX, meanSemideviation_eq_convex_max κ hY]
    have hmax : ∫ ω, max (∫ z, X z ∂P) (X ω) ∂P ≤ ∫ ω, max (∫ z, Y z ∂P) (Y ω) ∂P :=
      integral_mono_ae ((integrable_const _).sup hX) ((integrable_const _).sup hY)
        (hXY.mono fun _ hω ↦ max_le_max hmean hω)
    exact add_le_add (mul_le_mul_of_nonneg_left hmean (sub_nonneg.mpr hκ.2))
      (mul_le_mul_of_nonneg_left hmax hκ0)
  · rw [meanSemideviation_eq_convex_min κ hX, meanSemideviation_eq_convex_min κ hY]
    have hmin : ∫ ω, min (∫ z, X z ∂P) (X ω) ∂P ≤ ∫ ω, min (∫ z, Y z ∂P) (Y ω) ∂P :=
      integral_mono_ae ((integrable_const _).inf hX) ((integrable_const _).inf hY)
        (hXY.mono fun _ hω ↦ min_le_min hmean hω)
    exact add_le_add (mul_le_mul_of_nonneg_left hmean (by linarith [hκ.1]))
      (mul_le_mul_of_nonneg_left hmin (neg_nonneg.mpr hκ0))

end MeanSemideviationCalculus

/-! ### Mean-semideviation on `L¹(P)` and risk-measure axioms -/

section L1MeanSemideviation
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Mean-upper-semideviation on `L¹(P)`** (`Lp ℝ 1 P`), well-defined on `P`-a.e. classes. -/
noncomputable def l1MeanSemideviation (P : Measure Ω) (κ : ℝ) (f : Lp ℝ 1 P) : ℝ :=
  meanSemideviation P κ f

/-- Definitional equality for `ProbabilityTheory.l1MeanSemideviation`. -/
lemma l1MeanSemideviation_def (P : Measure Ω) (κ : ℝ) :
    l1MeanSemideviation P κ = fun f : Lp ℝ 1 P ↦ meanSemideviation P κ f := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.l1MeanSemideviation`. -/
@[simp, grind =] lemma l1MeanSemideviation_apply (P : Measure Ω) (κ : ℝ) (f : Lp ℝ 1 P) :
    l1MeanSemideviation P κ f = meanSemideviation P κ f := by
  rfl

/-- `l1MeanSemideviation P κ` is a monetary risk measure on `Lp ℝ 1 P` for
`κ ∈ Set.Icc (-1) 1`. -/
theorem isMonetaryRiskMeasure_l1MeanSemideviation {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (-1 : ℝ) 1) :
    IsMonetaryRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) := by
  rw [isMonetaryRiskMeasure_iff]
  refine ⟨fun f g hfg ↦ meanSemideviation_mono_ae hκ (L1.integrable_coeFn f)
      (L1.integrable_coeFn g) ((Lp.coeFn_le f g).mpr hfg), fun f c ↦ ?_⟩
  have hae : ((f + c • Lp.const 1 P (1 : ℝ) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
    filter_upwards [Lp.coeFn_add f (c • Lp.const 1 P (1 : ℝ)),
      Lp.coeFn_smul c (Lp.const 1 P (1 : ℝ)), Lp.coeFn_const 1 P (1 : ℝ)] with ω hadd hsmul hconst
    simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
      smul_eq_mul, mul_one]
  rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply, meanSemideviation_congr_ae hae,
    meanSemideviation_add_const κ (L1.integrable_coeFn f) c]

/-- `l1MeanSemideviation P κ` is a coherent risk measure on `Lp ℝ 1 P` for `κ ∈ Set.Icc 0 1`. -/
theorem isCoherentRiskMeasure_l1MeanSemideviation {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) := by
  rw [isCoherentRiskMeasure_iff]
  refine ⟨isMonetaryRiskMeasure_l1MeanSemideviation ⟨by linarith [hκ.1], hκ.2⟩,
    fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply,
      meanSemideviation_congr_ae (Lp.coeFn_smul c f),
      meanSemideviation_const_smul_of_nonneg hc]
  · rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply, l1MeanSemideviation_apply,
      meanSemideviation_congr_ae (Lp.coeFn_add f g)]
    exact meanSemideviation_add_le hκ.1 (L1.integrable_coeFn f) (L1.integrable_coeFn g)

/-- `l1MeanSemideviation P κ` is a convex risk measure on `Lp ℝ 1 P` for `κ ∈ Set.Icc 0 1`. -/
theorem isConvexRiskMeasure_l1MeanSemideviation {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) :=
  (isCoherentRiskMeasure_l1MeanSemideviation hκ).isConvexRiskMeasure

end L1MeanSemideviation

/-! ### Dual ambiguity set and variational representation -/

section MeanSemideviationDuality
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dual ambiguity set of density multipliers `μ = fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P` generated by
measurable `ξ : Ω → ℝ` satisfying `0 ≤ ξ ω ≤ κ`. -/
noncomputable def meanSemideviationAmbiguity (P : Measure Ω) (κ : ℝ) : Set (Ω → ℝ) :=
  {μ : Ω → ℝ | ∃ ξ : Ω → ℝ, Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧ (∀ ω, ξ ω ≤ κ) ∧
    μ = fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P}

/-- Definitional equality for `ProbabilityTheory.meanSemideviationAmbiguity`. -/
lemma meanSemideviationAmbiguity_def (P : Measure Ω) (κ : ℝ) :
    meanSemideviationAmbiguity P κ =
      {μ : Ω → ℝ | ∃ ξ : Ω → ℝ, Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧ (∀ ω, ξ ω ≤ κ) ∧
        μ = fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P} := by
  rfl

/-- Membership characterization for `ProbabilityTheory.meanSemideviationAmbiguity`. -/
@[simp, grind =] lemma mem_meanSemideviationAmbiguity_iff {P : Measure Ω} {κ : ℝ} {μ : Ω → ℝ} :
    μ ∈ meanSemideviationAmbiguity P κ ↔
      ∃ ξ : Ω → ℝ, Measurable ξ ∧ (∀ ω, 0 ≤ ξ ω) ∧ (∀ ω, ξ ω ≤ κ) ∧
        μ = fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P :=
  Iff.rfl

/-- For `0 ≤ κ`, the constant unit density `fun _ ↦ 1` lies in
`meanSemideviationAmbiguity P κ`. -/
lemma const_one_mem_meanSemideviationAmbiguity (P : Measure Ω) {κ : ℝ} (hκ : 0 ≤ κ) :
    (fun _ : Ω ↦ (1 : ℝ)) ∈ meanSemideviationAmbiguity P κ :=
  ⟨0, measurable_zero, fun _ ↦ le_rfl, fun _ ↦ hκ, by ext ω; simp⟩

private lemma integrable_of_bounds (P : Measure Ω) [IsFiniteMeasure P] {ξ : Ω → ℝ}
    (hξ_meas : Measurable ξ) (hξ_nn : ∀ ω, 0 ≤ ξ ω) {κ : ℝ} (hξ_le : ∀ ω, ξ ω ≤ κ) :
    Integrable ξ P :=
  .of_bound hξ_meas.aestronglyMeasurable κ
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hξ_nn ω)]; exact hξ_le ω)

/-- On any finite measure space, `meanSemideviationAmbiguity P κ` is convex in `Ω → ℝ`. -/
theorem convex_meanSemideviationAmbiguity (P : Measure Ω) [IsFiniteMeasure P] (κ : ℝ) :
    Convex ℝ (meanSemideviationAmbiguity P κ) := by
  rintro μ₁ ⟨ξ₁, hm₁, hnn₁, hle₁, rfl⟩ μ₂ ⟨ξ₂, hm₂, hnn₂, hle₂, rfl⟩ a b ha hb hab
  have hi₁ := integrable_of_bounds P hm₁ hnn₁ hle₁
  have hi₂ := integrable_of_bounds P hm₂ hnn₂ hle₂
  refine ⟨fun ω ↦ a * ξ₁ ω + b * ξ₂ ω, (hm₁.const_mul a).add (hm₂.const_mul b),
    fun ω ↦ add_nonneg (mul_nonneg ha (hnn₁ ω)) (mul_nonneg hb (hnn₂ ω)), fun ω ↦ ?_, ?_⟩
  · calc a * ξ₁ ω + b * ξ₂ ω ≤ a * κ + b * κ :=
          add_le_add (mul_le_mul_of_nonneg_left (hle₁ ω) ha)
            (mul_le_mul_of_nonneg_left (hle₂ ω) hb)
      _ = κ := by rw [← add_mul, hab, one_mul]
  · have hint : ∫ z, (a * ξ₁ z + b * ξ₂ z) ∂P = a * ∫ z, ξ₁ z ∂P + b * ∫ z, ξ₂ z ∂P := by
      rw [integral_add (hi₁.const_mul a) (hi₂.const_mul b), integral_const_mul,
        integral_const_mul]
    ext ω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hint]
    calc a * (1 + ξ₁ ω - ∫ z, ξ₁ z ∂P) + b * (1 + ξ₂ ω - ∫ z, ξ₂ z ∂P)
        = (a + b) * 1 + (a * ξ₁ ω + b * ξ₂ ω) - (a * ∫ z, ξ₁ z ∂P + b * ∫ z, ξ₂ z ∂P) := by ring
      _ = 1 + (a * ξ₁ ω + b * ξ₂ ω) - (a * ∫ z, ξ₁ z ∂P + b * ∫ z, ξ₂ z ∂P) := by
          rw [hab, one_mul]

/-- Lower bound `1 - κ ≤ μ ω` for every multiplier `μ ∈ meanSemideviationAmbiguity P κ`. -/
theorem one_sub_le_of_mem_meanSemideviationAmbiguity {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} {μ : Ω → ℝ} (hμ : μ ∈ meanSemideviationAmbiguity P κ) (ω : Ω) :
    1 - κ ≤ μ ω := by
  rcases hμ with ⟨ξ, hm, hnn, hle, rfl⟩
  have hint : ∫ z, ξ z ∂P ≤ κ := by
    calc ∫ z, ξ z ∂P ≤ ∫ _ : Ω, κ ∂P :=
          integral_mono (integrable_of_bounds P hm hnn hle) (integrable_const κ) hle
      _ = κ := by simp
  linarith [hnn ω]

/-- Nonnegativity of dual multipliers `μ ∈ meanSemideviationAmbiguity P κ` whenever `κ ≤ 1`. -/
theorem nonneg_of_mem_meanSemideviationAmbiguity {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ≤ 1) {μ : Ω → ℝ} (hμ : μ ∈ meanSemideviationAmbiguity P κ) (ω : Ω) :
    0 ≤ μ ω :=
  (sub_nonneg.mpr hκ).trans (one_sub_le_of_mem_meanSemideviationAmbiguity hμ ω)

/-- Every multiplier `μ ∈ meanSemideviationAmbiguity P κ` integrates to `1` under `P`. -/
theorem integral_eq_one_of_mem_meanSemideviationAmbiguity {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} {μ : Ω → ℝ} (hμ : μ ∈ meanSemideviationAmbiguity P κ) :
    ∫ ω, μ ω ∂P = 1 := by
  rcases hμ with ⟨ξ, hm, hnn, hle, rfl⟩
  have hi := integrable_of_bounds P hm hnn hle
  have hi1 : Integrable (fun ω ↦ 1 + ξ ω) P := (integrable_const 1).add hi
  change ∫ ω, (1 + ξ ω - ∫ z, ξ z ∂P) ∂P = 1
  rw [integral_sub hi1 (integrable_const _), integral_add (integrable_const 1) hi,
    integral_const, integral_const, probReal_univ, one_smul]
  ring

private lemma integral_mul_eq_add_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) (hξ_nn : ∀ ω, 0 ≤ ξ ω) {κ : ℝ} (hξ_le : ∀ ω, ξ ω ≤ κ)
    {X : Ω → ℝ} (hX : Integrable X P) :
    ∫ ω, (1 + ξ ω - ∫ z, ξ z ∂P) * X ω ∂P =
      ∫ z, X z ∂P + ∫ ω, ξ ω * (X ω - ∫ z, X z ∂P) ∂P := by
  set m := ∫ z, X z ∂P
  set c := ∫ z, ξ z ∂P
  have hξ_bdd : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ κ :=
    ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hξ_nn ω)]; exact hξ_le ω
  have h1 : Integrable (fun ω ↦ (1 - c) * X ω) P := hX.const_mul (1 - c)
  have h2 : Integrable (fun ω ↦ ξ ω * (X ω - m)) P :=
    (hX.sub (integrable_const m)).bdd_mul hξ_meas.aestronglyMeasurable hξ_bdd
  have h12 : Integrable (fun ω ↦ (1 - c) * X ω + ξ ω * (X ω - m)) P := h1.add h2
  have h3 : Integrable (fun ω ↦ ξ ω * m) P :=
    (integrable_of_bounds P hξ_meas hξ_nn hξ_le).mul_const m
  have hpt : (fun ω ↦ (1 + ξ ω - c) * X ω) =
      fun ω ↦ ((1 - c) * X ω + ξ ω * (X ω - m)) + ξ ω * m := by
    ext ω; ring
  rw [hpt, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_mul_const]
  change (1 - c) * m + ∫ ω, ξ ω * (X ω - m) ∂P + c * m = m + ∫ ω, ξ ω * (X ω - m) ∂P
  ring

/-- **Weak duality for `meanSemideviation`**: for `0 ≤ κ` and
`μ ∈ meanSemideviationAmbiguity P κ`, `∫ ω, μ ω * X ω ∂P ≤ meanSemideviation P κ X`. -/
theorem integral_mul_le_meanSemideviation {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : 0 ≤ κ) {X : Ω → ℝ} (hX : Integrable X P)
    {μ : Ω → ℝ} (hμ : μ ∈ meanSemideviationAmbiguity P κ) :
    ∫ ω, μ ω * X ω ∂P ≤ meanSemideviation P κ X := by
  rcases hμ with ⟨ξ, hξ_meas, hξ_nn, hξ_le, rfl⟩
  set m := ∫ z, X z ∂P
  have hξ_bdd : ∀ᵐ ω ∂P, ‖ξ ω‖ ≤ κ :=
    ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hξ_nn ω)]; exact hξ_le ω
  have hi_lhs : Integrable (fun ω ↦ ξ ω * (X ω - m)) P :=
    (hX.sub (integrable_const m)).bdd_mul hξ_meas.aestronglyMeasurable hξ_bdd
  have hi_rhs : Integrable (fun ω ↦ κ * max 0 (X ω - m)) P :=
    (integrable_max_zero_sub hX m).const_mul κ
  have hpt : ∀ ω, ξ ω * (X ω - m) ≤ κ * max 0 (X ω - m) := fun ω ↦ by
    rcases le_total (X ω - m) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (hξ_nn ω) h).trans
        (mul_nonneg hκ (le_max_left _ _))
    · rw [max_eq_right h]
      exact mul_le_mul_of_nonneg_right (hξ_le ω) h
  rw [integral_mul_eq_add_sub hξ_meas hξ_nn hξ_le hX, meanSemideviation_apply]
  have hint := (integral_mono hi_lhs hi_rhs hpt).trans_eq (integral_const_mul κ _)
  linarith

/-- **Dual attainment for `meanSemideviation`**: for `0 ≤ κ` and `Integrable X P`, there exists
`μ ∈ meanSemideviationAmbiguity P κ` with `∫ ω, μ ω * X ω ∂P = meanSemideviation P κ X`. -/
theorem exists_mem_meanSemideviationAmbiguity_integral_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : 0 ≤ κ) {X : Ω → ℝ} (hX : Integrable X P) :
    ∃ μ ∈ meanSemideviationAmbiguity P κ, ∫ ω, μ ω * X ω ∂P = meanSemideviation P κ X := by
  let X' : Ω → ℝ := hX.aestronglyMeasurable.mk X
  have hXX' : X =ᵐ[P] X' := hX.aestronglyMeasurable.ae_eq_mk
  have hX'_meas : Measurable X' := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hX'_int : Integrable X' P := hX.congr hXX'
  set m := ∫ z, X' z ∂P
  let ξ : Ω → ℝ := fun ω ↦ if m < X' ω then κ else 0
  have hξ_meas : Measurable ξ :=
    Measurable.ite (hX'_meas measurableSet_Ioi) measurable_const measurable_const
  have hξ_nn : ∀ ω, 0 ≤ ξ ω := fun ω ↦ by dsimp only [ξ]; split_ifs <;> [exact hκ; exact le_rfl]
  have hξ_le : ∀ ω, ξ ω ≤ κ := fun ω ↦ by dsimp only [ξ]; split_ifs <;> [exact le_rfl; exact hκ]
  let μ : Ω → ℝ := fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P
  refine ⟨μ, ⟨ξ, hξ_meas, hξ_nn, hξ_le, rfl⟩, ?_⟩
  have hpt : (fun ω ↦ ξ ω * (X' ω - m)) = fun ω ↦ κ * max 0 (X' ω - m) := by
    ext ω
    dsimp only [ξ]
    split_ifs with hlt
    · rw [max_eq_right (sub_pos.mpr hlt).le]
    · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hlt)), zero_mul, mul_zero]
  have hcongr : ∫ ω, μ ω * X ω ∂P = ∫ ω, μ ω * X' ω ∂P :=
    integral_congr_ae (hXX'.mono fun _ hω ↦ by dsimp only; rw [hω])
  rw [hcongr, integral_mul_eq_add_sub hξ_meas hξ_nn hξ_le hX'_int, hpt, integral_const_mul,
    ← meanSemideviation_apply, meanSemideviation_congr_ae hXX'.symm]

/-- **Dual `IsGreatest` representation** of `meanSemideviation` for `0 ≤ κ`. -/
theorem isGreatest_meanSemideviation {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : 0 ≤ κ) {X : Ω → ℝ} (hX : Integrable X P) :
    IsGreatest ((fun μ : Ω → ℝ ↦ ∫ ω, μ ω * X ω ∂P) '' meanSemideviationAmbiguity P κ)
      (meanSemideviation P κ X) :=
  ⟨by obtain ⟨μ, hμ, heq⟩ := exists_mem_meanSemideviationAmbiguity_integral_eq hκ hX
      exact ⟨μ, hμ, heq⟩,
    by rintro _ ⟨μ, hμ, rfl⟩; exact integral_mul_le_meanSemideviation hκ hX hμ⟩

/-- **Dual `sSup` representation** of `meanSemideviation` over density multipliers for `0 ≤ κ`. -/
theorem meanSemideviation_eq_sSup_integral_mul {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : 0 ≤ κ) {X : Ω → ℝ} (hX : Integrable X P) :
    meanSemideviation P κ X =
      sSup ((fun μ : Ω → ℝ ↦ ∫ ω, μ ω * X ω ∂P) '' meanSemideviationAmbiguity P κ) :=
  (isGreatest_meanSemideviation hκ hX).csSup_eq.symm

/-- **Radon–Nikodym `IsGreatest` dual representation** of `meanSemideviation` over probability
measures `Q ≪ P` for `κ ∈ Set.Icc 0 1`. -/
theorem isGreatest_meanSemideviation_withDensity {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    IsGreatest ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) ''
      {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
        ∃ μ ∈ meanSemideviationAmbiguity P κ, ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = μ ω})
      (meanSemideviation P κ X) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hμ_mem, hμ_eq⟩ := exists_mem_meanSemideviationAmbiguity_integral_eq hκ.1 hX
    rcases hμ_mem with ⟨ξ, hξ_meas, hξ_nn, hξ_le, rfl⟩
    have hμ_mem' : (fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P) ∈ meanSemideviationAmbiguity P κ :=
      ⟨ξ, hξ_meas, hξ_nn, hξ_le, rfl⟩
    have hμ_meas : Measurable (fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P) :=
      (measurable_const.add hξ_meas).sub measurable_const
    have hμ_nn : ∀ ω, 0 ≤ 1 + ξ ω - ∫ z, ξ z ∂P :=
      nonneg_of_mem_meanSemideviationAmbiguity hκ.2 hμ_mem'
    have hμ_int : Integrable (fun ω ↦ 1 + ξ ω - ∫ z, ξ z ∂P) P :=
      ((integrable_const 1).add (integrable_of_bounds P hξ_meas hξ_nn hξ_le)).sub
        (integrable_const _)
    have hμ_sum : ∫ ω, (1 + ξ ω - ∫ z, ξ z ∂P) ∂P = 1 :=
      integral_eq_one_of_mem_meanSemideviationAmbiguity hμ_mem'
    set Q : Measure Ω := P.withDensity (fun ω ↦ ENNReal.ofReal (1 + ξ ω - ∫ z, ξ z ∂P))
    have hQ_prob : IsProbabilityMeasure Q :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            ← ofReal_integral_eq_lintegral_ofReal hμ_int (ae_of_all _ hμ_nn), hμ_sum,
            ENNReal.ofReal_one]⟩
    have hQP : Q ≪ P := withDensity_absolutelyContinuous P _
    have hrn : ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = 1 + ξ ω - ∫ z, ξ z ∂P :=
      (Measure.rnDeriv_withDensity P hμ_meas.ennreal_ofReal).mono fun ω hω ↦ by
        rw [hω, ENNReal.toReal_ofReal (hμ_nn ω)]
    refine ⟨Q, ⟨hQ_prob, hQP, _, hμ_mem', hrn⟩, ?_⟩
    dsimp only
    rw [← integral_toReal_rnDeriv_mul hQP]
    exact (integral_congr_ae (hrn.mono fun ω hω ↦ by dsimp only; rw [hω])).trans hμ_eq
  · rintro _ ⟨Q, ⟨hQ_prob, hQP, μ, hμ_mem, hrn⟩, rfl⟩
    let _ := hQ_prob
    dsimp only
    have hcongr : ∫ ω, (Q.rnDeriv P ω).toReal * X ω ∂P = ∫ ω, μ ω * X ω ∂P :=
      integral_congr_ae (hrn.mono fun ω hω ↦ by dsimp only; rw [hω])
    rw [← integral_toReal_rnDeriv_mul hQP, hcongr]
    exact integral_mul_le_meanSemideviation hκ.1 hX hμ_mem

/-- **Radon–Nikodym `sSup` dual representation** of `meanSemideviation` over probability measures
`Q ≪ P` for `κ ∈ Set.Icc 0 1`. -/
theorem meanSemideviation_eq_sSup_withDensity {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) {X : Ω → ℝ} (hX : Integrable X P) :
    meanSemideviation P κ X =
      sSup ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) ''
        {Q : Measure Ω | IsProbabilityMeasure Q ∧ Q ≪ P ∧
          ∃ μ ∈ meanSemideviationAmbiguity P κ, ∀ᵐ ω ∂P, (Q.rnDeriv P ω).toReal = μ ω}) :=
  (isGreatest_meanSemideviation_withDensity hκ hX).csSup_eq.symm

end MeanSemideviationDuality

/-! ### Nontrivial `Bool` witnesses and boundary counterexamples -/

section BoolWitnesses

private lemma integral_uniformOn_bool (f : Bool → ℝ) :
    ∫ ω, f ω ∂uniformOn (Set.univ : Set Bool) = (f true + f false) / 2 := by
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool, Fintype.sum_bool]
  simp only [Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma meanSemideviation_uniformOn_bool (κ : ℝ) :
    meanSemideviation (uniformOn (Set.univ : Set Bool)) κ (fun b ↦ if b then 1 else 0) =
      1 / 2 + κ / 4 := by
  have hm : ∫ ω, (if ω then (1 : ℝ) else 0) ∂uniformOn (Set.univ : Set Bool) = 1 / 2 := by
    rw [integral_uniformOn_bool]; norm_num
  rw [meanSemideviation_apply, hm, integral_uniformOn_bool]
  norm_num; ring

/-- On the fair binary space `Bool`, `meanSemideviation` strictly exceeds the mean for `0 < κ`. -/
theorem integral_lt_meanSemideviation_bool {κ : ℝ} (hκ : 0 < κ) :
    let P := uniformOn (Set.univ : Set Bool)
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    ∫ ω, X ω ∂P < meanSemideviation P κ X := by
  intro P X
  have hm : ∫ ω, X ω ∂P = 1 / 2 := by rw [integral_uniformOn_bool]; simp [X]
  rw [hm, meanSemideviation_uniformOn_bool κ]
  linarith

/-- On the fair binary space `Bool`, `l1MeanSemideviation` is coherent for every `κ ∈ [0, 1]`. -/
theorem isCoherentRiskMeasure_l1MeanSemideviation_bool {κ : ℝ} (hκ : κ ∈ Set.Icc (0 : ℝ) 1) :
    let P := uniformOn (Set.univ : Set Bool)
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) :=
  isCoherentRiskMeasure_l1MeanSemideviation hκ

private lemma not_monotone_bernoulli_data {κ : ℝ} (hκ : 1 < κ) :
    let p : unitInterval := ⟨(1 + κ⁻¹) / 2,
      by constructor <;> [have := inv_pos.mpr (zero_lt_one.trans hκ);
        have := inv_lt_one_of_one_lt₀ hκ] <;> linarith⟩
    let P : Measure Bool := bernoulliMeasure true false p
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Y : Bool → ℝ := fun _ ↦ 1
    X ≤ Y ∧ meanSemideviation P κ Y < meanSemideviation P κ X := by
  intro p P X Y
  refine ⟨fun b ↦ by cases b <;> norm_num [X, Y], ?_⟩
  have hmX : ∫ ω, X ω ∂P = (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp [X]
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hmaxX : ∫ ω, max 0 (X ω - (p : ℝ)) ∂P = (p : ℝ) * (1 - (p : ℝ)) := by
    rw [integral_bernoulliMeasure]
    simp only [X, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    rw [max_eq_right (sub_nonneg.mpr hp1), max_eq_left (by linarith [p.2.1]), mul_zero, add_zero]
  rw [meanSemideviation_const, meanSemideviation_apply, hmX, hmaxX]
  have h1p : 0 < 1 - (p : ℝ) := by
    have hinv : κ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hκ
    change 0 < 1 - (1 + κ⁻¹) / 2; linarith
  have hkp : 0 < κ * (p : ℝ) - 1 := by
    change 0 < κ * ((1 + κ⁻¹) / 2) - 1
    rw [mul_div_assoc', mul_add, mul_one, mul_inv_cancel₀ (zero_lt_one.trans hκ).ne']
    linarith
  nlinarith

/-- For every `κ > 1`, monotonicity of `meanSemideviation` fails on a biased `Bool` space. -/
theorem not_monotone_meanSemideviation_bool_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      ∃ X Y : Bool → ℝ, X ≤ Y ∧ meanSemideviation P κ Y < meanSemideviation P κ X := by
  let p : unitInterval := ⟨(1 + κ⁻¹) / 2,
    by constructor <;> [have := inv_pos.mpr (zero_lt_one.trans hκ);
      have := inv_lt_one_of_one_lt₀ hκ] <;> linarith⟩
  exact ⟨bernoulliMeasure true false p, inferInstance, _, _, not_monotone_bernoulli_data hκ⟩

/-- For every `κ > 1`, `l1MeanSemideviation` fails to be monetary on a biased `Bool` space. -/
theorem not_isMonetaryRiskMeasure_l1MeanSemideviation_bool_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    let p : unitInterval := ⟨(1 + κ⁻¹) / 2,
      by constructor <;> [have := inv_pos.mpr (zero_lt_one.trans hκ);
        have := inv_lt_one_of_one_lt₀ hκ] <;> linarith⟩
    let P : Measure Bool := bernoulliMeasure true false p
    ¬ IsMonetaryRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) := by
  intro p P hmon
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Y : Bool → ℝ := fun _ ↦ 1
  obtain ⟨hXY, hlt⟩ := not_monotone_bernoulli_data hκ
  have hfX : MemLp X 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hfY : MemLp Y 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hle : hfX.toLp X ≤ hfY.toLp Y :=
    (Lp.coeFn_le _ _).mp
      ((hfX.coeFn_toLp.trans_le (ae_of_all _ hXY)).trans_eq hfY.coeFn_toLp.symm)
  have hmono := hmon.monotone hle
  rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply,
    meanSemideviation_congr_ae hfX.coeFn_toLp, meanSemideviation_congr_ae hfY.coeFn_toLp] at hmono
  exact hlt.not_ge hmono

private lemma not_monotone_bernoulli_neg_data {κ : ℝ} (hκ : κ < -1) :
    let p : unitInterval := ⟨(1 - (-κ)⁻¹) / 2,
      by constructor <;> [have := inv_lt_one_of_one_lt₀ (by linarith : 1 < -κ);
        have := inv_pos.mpr (by linarith : 0 < -κ)] <;> linarith⟩
    let P : Measure Bool := bernoulliMeasure true false p
    let X : Bool → ℝ := fun _ ↦ 0
    let Y : Bool → ℝ := fun b ↦ if b then 1 else 0
    X ≤ Y ∧ meanSemideviation P κ Y < meanSemideviation P κ X := by
  intro p P X Y
  refine ⟨fun b ↦ by cases b <;> norm_num [X, Y], ?_⟩
  have hmY : ∫ ω, Y ω ∂P = (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp [Y]
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hmaxY : ∫ ω, max 0 (Y ω - (p : ℝ)) ∂P = (p : ℝ) * (1 - (p : ℝ)) := by
    rw [integral_bernoulliMeasure]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    rw [max_eq_right (sub_nonneg.mpr hp1), max_eq_left (by linarith [p.2.1]), mul_zero, add_zero]
  rw [show X = (0 : Bool → ℝ) from rfl, meanSemideviation_zero, meanSemideviation_apply, hmY,
    hmaxY]
  have hp_pos : 0 < (p : ℝ) := by
    have hinv : (-κ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    change 0 < (1 - (-κ)⁻¹) / 2; linarith
  have hk_neg : 1 + κ * (1 - (p : ℝ)) < 0 := by
    change 1 + κ * (1 - (1 - (-κ)⁻¹) / 2) < 0
    have hk_eq : κ * (1 - (1 - (-κ)⁻¹) / 2) = -((-κ) * ((1 + (-κ)⁻¹) / 2)) := by ring
    rw [hk_eq, mul_div_assoc', mul_add, mul_one, mul_inv_cancel₀ (by linarith : -κ ≠ 0)]
    linarith
  nlinarith

/-- For every `κ < -1`, monotonicity of `meanSemideviation` fails on a biased `Bool` space. -/
theorem not_monotone_meanSemideviation_bool_of_lt_neg_one {κ : ℝ} (hκ : κ < -1) :
    ∃ P : Measure Bool, IsProbabilityMeasure P ∧
      ∃ X Y : Bool → ℝ, X ≤ Y ∧ meanSemideviation P κ Y < meanSemideviation P κ X := by
  let p : unitInterval := ⟨(1 - (-κ)⁻¹) / 2,
    by constructor <;> [have := inv_lt_one_of_one_lt₀ (by linarith : 1 < -κ);
      have := inv_pos.mpr (by linarith : 0 < -κ)] <;> linarith⟩
  exact ⟨bernoulliMeasure true false p, inferInstance, _, _, not_monotone_bernoulli_neg_data hκ⟩

/-- For every `κ < -1`, `l1MeanSemideviation` fails to be monetary on a biased `Bool` space. -/
theorem not_isMonetaryRiskMeasure_l1MeanSemideviation_bool_of_lt_neg_one {κ : ℝ} (hκ : κ < -1) :
    let p : unitInterval := ⟨(1 - (-κ)⁻¹) / 2,
      by constructor <;> [have := inv_lt_one_of_one_lt₀ (by linarith : 1 < -κ);
        have := inv_pos.mpr (by linarith : 0 < -κ)] <;> linarith⟩
    let P : Measure Bool := bernoulliMeasure true false p
    ¬ IsMonetaryRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) := by
  intro p P hmon
  let X : Bool → ℝ := fun _ ↦ 0
  let Y : Bool → ℝ := fun b ↦ if b then 1 else 0
  obtain ⟨hXY, hlt⟩ := not_monotone_bernoulli_neg_data hκ
  have hfX : MemLp X 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hfY : MemLp Y 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hle : hfX.toLp X ≤ hfY.toLp Y :=
    (Lp.coeFn_le _ _).mp
      ((hfX.coeFn_toLp.trans_le (ae_of_all _ hXY)).trans_eq hfY.coeFn_toLp.symm)
  have hmono := hmon.monotone hle
  rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply,
    meanSemideviation_congr_ae hfX.coeFn_toLp, meanSemideviation_congr_ae hfY.coeFn_toLp] at hmono
  exact hlt.not_ge hmono

/-- For every `κ < 0`, convexity of `meanSemideviation` fails on the fair binary space `Bool`. -/
theorem not_convex_meanSemideviation_bool_of_neg {κ : ℝ} (hκ : κ < 0) :
    let P := uniformOn (Set.univ : Set Bool)
    let X : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Y : Bool → ℝ := fun b ↦ if b then 0 else 1
    (1 / 2 : ℝ) * meanSemideviation P κ X + (1 / 2 : ℝ) * meanSemideviation P κ Y <
      meanSemideviation P κ ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) := by
  intro P X Y
  have hY : meanSemideviation P κ Y = 1 / 2 + κ / 4 := by
    have hm : ∫ ω, Y ω ∂P = 1 / 2 := by rw [integral_uniformOn_bool]; simp [Y]
    rw [meanSemideviation_apply, hm, integral_uniformOn_bool]
    simp [Y]; norm_num; ring
  have hmid : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y = fun _ ↦ 1 / 2 := by
    ext b; cases b <;> norm_num [X, Y]
  rw [meanSemideviation_uniformOn_bool κ, hY, hmid, meanSemideviation_const]
  linarith

/-- For every `κ < 0`, `l1MeanSemideviation` fails to be a convex risk measure on `Bool`. -/
theorem not_isConvexRiskMeasure_l1MeanSemideviation_bool_of_neg {κ : ℝ} (hκ : κ < 0) :
    let P := uniformOn (Set.univ : Set Bool)
    ¬ IsConvexRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) := by
  intro P hconv
  let X : Bool → ℝ := fun b ↦ if b then 1 else 0
  let Y : Bool → ℝ := fun b ↦ if b then 0 else 1
  have hfX : MemLp X 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hfY : MemLp Y 1 P := memLp_one_iff_integrable.mpr Integrable.of_finite
  have hc := hconv.convexOn.2 (mem_univ (hfX.toLp X)) (mem_univ (hfY.toLp Y))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : ((1 / 2 : ℝ) • hfX.toLp X + (1 / 2 : ℝ) • hfY.toLp Y : Lp ℝ 1 P) =ᵐ[P]
      (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := by
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • hfX.toLp X) ((1 / 2 : ℝ) • hfY.toLp Y),
      Lp.coeFn_smul (1 / 2 : ℝ) (hfX.toLp X), Lp.coeFn_smul (1 / 2 : ℝ) (hfY.toLp Y),
      hfX.coeFn_toLp, hfY.coeFn_toLp] with ω hadd hsX hsY hX hY
    simp only [hadd, Pi.add_apply, hsX, hsY, Pi.smul_apply, smul_eq_mul, hX, hY]
  rw [l1MeanSemideviation_apply, l1MeanSemideviation_apply, l1MeanSemideviation_apply,
    meanSemideviation_congr_ae hmid, meanSemideviation_congr_ae hfX.coeFn_toLp,
    meanSemideviation_congr_ae hfY.coeFn_toLp, smul_eq_mul, smul_eq_mul] at hc
  exact (not_convex_meanSemideviation_bool_of_neg hκ).not_ge hc

/-- For every `κ < 0`, `l1MeanSemideviation` fails to be coherent on the fair binary
space `Bool`. -/
theorem not_isCoherentRiskMeasure_l1MeanSemideviation_bool_of_neg {κ : ℝ} (hκ : κ < 0) :
    let P := uniformOn (Set.univ : Set Bool)
    ¬ IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ)) (l1MeanSemideviation P κ) :=
  fun hcoh ↦ not_isConvexRiskMeasure_l1MeanSemideviation_bool_of_neg hκ hcoh.isConvexRiskMeasure

end BoolWitnesses

end ProbabilityTheory
