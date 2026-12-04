module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Long-Tailed and Subexponential Right Tails on the Real Line

Whole-line heavy-tail classes for Borel probability measures on `ℝ` following the classical theory
of Foss, Korshunov, and Zachary (*An Introduction to Heavy-Tailed and Subexponential
Distributions*, Chapters 2–3) and Embrechts, Klüppelberg, and Mikosch (*Modelling Extremal Events*,
Chapter 1), proved under standard Lean axioms.

Unlike positive-half-line formulations assuming vanishing mass on `(-∞, 0]`, both classes here are
formulated for arbitrary probability laws on `ℝ`:
* `ProbabilityTheory.HasLongRightTail μ` requires `IsProbabilityMeasure μ`, strict positivity of
  every upper tail `μ.real (Set.Ioi x) > 0`, and asymptotic shift invariance
  `μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x) → 1` as `x → +∞` for all `t > 0`.
* `ProbabilityTheory.HasSubexponentialRightTail μ` strengthens `HasLongRightTail μ` with the
  single-big-jump convolution asymptotic
  `(μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} ~[Filter.atTop] 2 * μ.real (Set.Ioi x)`.

## Main declarations

* `ProbabilityTheory.HasLongRightTail`: long-tailed right-tail predicate on `Measure ℝ`, shift
  invariance for arbitrary real shifts (`HasLongRightTail.tendsto_div`,
  `HasLongRightTail.isEquivalent_shift`), upper-tail decay to zero, and exponential moment
  divergence (`HasLongRightTail.tendsto_exp_mul_atTop`,
  `HasLongRightTail.not_integrable_exp_mul`).
* `ProbabilityTheory.HasSubexponentialRightTail`: whole-line subexponential right-tail predicate
  on `Measure ℝ` and its i.i.d. random-variable form
  (`HasSubexponentialRightTail.isEquivalent_add_self`).
* `ProbabilityTheory.HasLongRightTail.of_isRegularlyVarying`,
  `ProbabilityTheory.HasSubexponentialRightTail.of_isRegularlyVarying`: every probability measure
  whose upper survival function `x ↦ μ.real (Set.Ioi x)` is regularly varying at `+∞` of any index
  `ρ : ℝ` (including negative indices `-α` and slowly varying index `0`) has a long and
  subexponential right tail.
* `ProbabilityTheory.hasSubexponentialRightTail_paretoMeasure`,
  `ProbabilityTheory.not_hasLongRightTail_dirac`,
  `ProbabilityTheory.not_hasLongRightTail_gaussianReal`,
  `ProbabilityTheory.not_hasSubexponentialRightTail_gaussianReal`: canonical positive and negative
  distribution benchmarks.
* `ProbabilityTheory.HasSubexponentialRightTail.isEquivalent_prod_add_of_isLittleO`,
  `ProbabilityTheory.HasSubexponentialRightTail.isEquivalent_measureReal_add_gt`: the
  Foss–Korshunov–Zachary subexponential perturbation theorem for independent nonnegative `o`-tail
  perturbations in both product-measure and random-variable forms.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Private Measure-Theoretic Tail Helpers -/

private lemma measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Set.Ioi x) = 1 - cdf μ x := by
  have hunion : μ.real (Set.Iic x ∪ Set.Ioi x) = μ.real (Set.Iic x) + μ.real (Set.Ioi x) :=
    measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  rw [Set.Iic_union_Ioi, probReal_univ] at hunion
  have hcdf : cdf μ x = μ.real (Set.Iic x) := cdf_eq_real μ x
  linarith

private lemma tendsto_measureReal_Ioi_atTop_nhds_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x)) Filter.atTop (nhds 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ)
  rw [sub_self] at h
  exact h.congr fun x ↦ (measureReal_Ioi_eq_one_sub_cdf μ x).symm

private lemma tendsto_measureReal_Ioi_neg_atTop_nhds_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Filter.Tendsto (fun B : ℝ ↦ μ.real (Set.Ioi (-B))) Filter.atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_cdf_atBot μ).comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h
  exact h.congr fun B ↦ (measureReal_Ioi_eq_one_sub_cdf μ (-B)).symm

private lemma measurableSet_sum_gt (x : ℝ) :
    MeasurableSet {p : ℝ × ℝ | x < p.1 + p.2} :=
  (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).measurableSet

/-! ### Long-Tailed Right Tails -/

/-- A Borel measure `μ` on `ℝ` has a *long right tail* (`μ ∈ ℒ`) if `μ` is a probability measure,
every upper half-line `(x, ∞)` has strictly positive measure, and
`μ(x + t, ∞) / μ(x, ∞) → 1` as `x → +∞` for every positive shift `t > 0`. -/
def HasLongRightTail (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ x : ℝ, 0 < μ.real (Set.Ioi x)) ∧
    ∀ t : ℝ, 0 < t →
      Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x))
        Filter.atTop (nhds 1)

/-- Definitional unfolding of `ProbabilityTheory.HasLongRightTail`. -/
theorem hasLongRightTail_def (μ : Measure ℝ) :
    HasLongRightTail μ =
      (IsProbabilityMeasure μ ∧ (∀ x : ℝ, 0 < μ.real (Set.Ioi x)) ∧
        ∀ t : ℝ, 0 < t →
          Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x))
            Filter.atTop (nhds 1)) :=
  propext Iff.rfl

/-- Characterization of `ProbabilityTheory.HasLongRightTail` by probability normalization,
everywhere positive upper survival, and positive-shift ratio convergence. -/
theorem hasLongRightTail_iff {μ : Measure ℝ} :
    HasLongRightTail μ ↔
      IsProbabilityMeasure μ ∧ (∀ x : ℝ, 0 < μ.real (Set.Ioi x)) ∧
        ∀ t : ℝ, 0 < t →
          Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x))
            Filter.atTop (nhds 1) := Iff.rfl

/-- Every measure with a long right tail is a probability measure. -/
theorem HasLongRightTail.isProbabilityMeasure {μ : Measure ℝ} (h : HasLongRightTail μ) :
    IsProbabilityMeasure μ := h.1

/-- For a measure with a long right tail, every upper open ray `(x, ∞)` has positive real
measure. -/
theorem HasLongRightTail.measureReal_Ioi_pos {μ : Measure ℝ} (h : HasLongRightTail μ) (x : ℝ) :
    0 < μ.real (Set.Ioi x) := h.2.1 x

/-- Positive-shift ratio limit `μ(x + t, ∞) / μ(x, ∞) → 1` as `x → +∞` for `t > 0`. -/
theorem HasLongRightTail.tendsto_div_pos {μ : Measure ℝ} (h : HasLongRightTail μ) {t : ℝ}
    (ht : 0 < t) :
    Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x))
      Filter.atTop (nhds 1) := h.2.2 t ht

/-- Shift invariance of a long right tail for arbitrary real shifts `c : ℝ` (positive, zero, or
negative): `μ(x + c, ∞) / μ(x, ∞) → 1` as `x → +∞`. -/
theorem HasLongRightTail.tendsto_div {μ : Measure ℝ} (h : HasLongRightTail μ) (c : ℝ) :
    Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x + c)) / μ.real (Set.Ioi x))
      Filter.atTop (nhds 1) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hneg : Filter.Tendsto
        (fun x ↦ μ.real (Set.Ioi ((x + c) + -c)) / μ.real (Set.Ioi (x + c)))
        Filter.atTop (nhds 1) :=
      (h.tendsto_div_pos (neg_pos.mpr hc)).comp (tendsto_atTop_add_const_right _ c tendsto_id)
    have hinv := hneg.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun x ↦ by
      rw [add_neg_cancel_right, inv_div]
  · exact tendsto_const_nhds.congr fun x ↦ by
      rw [add_zero, div_self (h.measureReal_Ioi_pos x).ne']
  · exact h.tendsto_div_pos hc

/-- Subtracted-shift ratio limit `μ(x - c, ∞) / μ(x, ∞) → 1` as `x → +∞` for every `c : ℝ`. -/
theorem HasLongRightTail.tendsto_sub_div {μ : Measure ℝ} (h : HasLongRightTail μ) (c : ℝ) :
    Filter.Tendsto (fun x ↦ μ.real (Set.Ioi (x - c)) / μ.real (Set.Ioi x))
      Filter.atTop (nhds 1) := by
  simpa only [sub_eq_add_neg] using h.tendsto_div (-c)

/-- Asymptotic equivalence `μ(x + c, ∞) ~ μ(x, ∞)` as `x → +∞` for every shift `c : ℝ`. -/
theorem HasLongRightTail.isEquivalent_shift {μ : Measure ℝ} (h : HasLongRightTail μ) (c : ℝ) :
    (fun x ↦ μ.real (Set.Ioi (x + c))) ~[Filter.atTop] (fun x ↦ μ.real (Set.Ioi x)) :=
  (Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun x ↦ (h.measureReal_Ioi_pos x).ne')).mpr (h.tendsto_div c)

/-- Asymptotic equivalence `μ(x - c, ∞) ~ μ(x, ∞)` as `x → +∞` for every shift `c : ℝ`. -/
theorem HasLongRightTail.isEquivalent_sub {μ : Measure ℝ} (h : HasLongRightTail μ) (c : ℝ) :
    (fun x ↦ μ.real (Set.Ioi (x - c))) ~[Filter.atTop] (fun x ↦ μ.real (Set.Ioi x)) := by
  simpa only [sub_eq_add_neg] using h.isEquivalent_shift (-c)

/-- For a measure with a long right tail, the upper survival `μ(x, ∞)` vanishes as `x → +∞`. -/
theorem HasLongRightTail.tendsto_measureReal_Ioi_zero {μ : Measure ℝ} (h : HasLongRightTail μ) :
    Filter.Tendsto (fun x ↦ μ.real (Set.Ioi x)) Filter.atTop (nhds 0) := by
  have := h.isProbabilityMeasure
  exact tendsto_measureReal_Ioi_atTop_nhds_zero μ

/-- Every long-tailed distribution is heavy-tailed: for every `c > 0`,
`exp (c * x) * μ.real (Set.Ioi x) → +∞` as `x → +∞`. -/
theorem HasLongRightTail.tendsto_exp_mul_atTop {μ : Measure ℝ} (h : HasLongRightTail μ) {c : ℝ}
    (hc : 0 < c) :
    Filter.Tendsto (fun x ↦ Real.exp (c * x) * μ.real (Set.Ioi x)) Filter.atTop Filter.atTop := by
  have := h.isProbabilityMeasure
  have hlt1 : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hev : ∀ᶠ x in Filter.atTop,
      Real.exp (-(c / 2)) < μ.real (Set.Ioi (x + 1)) / μ.real (Set.Ioi x) :=
    (h.tendsto_div_pos one_pos).eventually (Ioi_mem_nhds hlt1)
  rcases Filter.eventually_atTop.mp hev with ⟨x₀, hx₀⟩
  have hstep : ∀ n : ℕ,
      Real.exp (-(n : ℝ) * (c / 2)) * μ.real (Set.Ioi x₀) ≤
        μ.real (Set.Ioi (x₀ + (n : ℝ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : x₀ ≤ x₀ + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have hrat := hx₀ (x₀ + (n : ℝ)) hxn
      have hpos : 0 < μ.real (Set.Ioi (x₀ + (n : ℝ))) := h.measureReal_Ioi_pos _
      have hmul : Real.exp (-(c / 2)) * μ.real (Set.Ioi (x₀ + (n : ℝ))) ≤
          μ.real (Set.Ioi (x₀ + (n : ℝ) + 1)) := (lt_div_iff₀ hpos).mp hrat |>.le
      have hcast : x₀ + ((n + 1 : ℕ) : ℝ) = x₀ + (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      calc Real.exp (-((n + 1 : ℕ) : ℝ) * (c / 2)) * μ.real (Set.Ioi x₀)
          = Real.exp (-(c / 2)) * (Real.exp (-(n : ℝ) * (c / 2)) * μ.real (Set.Ioi x₀)) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        _ ≤ Real.exp (-(c / 2)) * μ.real (Set.Ioi (x₀ + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ ≤ μ.real (Set.Ioi (x₀ + (n : ℝ) + 1)) := hmul
  let K : ℝ := Real.exp ((x₀ - 1) * (c / 2)) * μ.real (Set.Ioi x₀)
  have hK : 0 < K := mul_pos (Real.exp_pos _) (h.measureReal_Ioi_pos x₀)
  have hgrowth : Filter.Tendsto (fun x : ℝ ↦ K * Real.exp ((c / 2) * x))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hK
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (half_pos hc)))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hgrowth
  filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
  let n : ℕ := ⌊x - x₀⌋₊ + 1
  have hxn_gt : x ≤ x₀ + (n : ℝ) := by
    dsimp [n]
    push_cast
    linarith [Nat.lt_floor_add_one (x - x₀)]
  have hxn_le : (n : ℝ) ≤ x - x₀ + 1 := by
    dsimp [n]
    push_cast
    linarith [Nat.floor_le (sub_nonneg.mpr hx)]
  have hmono : μ.real (Set.Ioi (x₀ + (n : ℝ))) ≤ μ.real (Set.Ioi x) :=
    measureReal_mono (Set.Ioi_subset_Ioi hxn_gt)
  have hexp_le : Real.exp (-(x - x₀ + 1) * (c / 2)) ≤ Real.exp (-(n : ℝ) * (c / 2)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hexp_eq : Real.exp ((x₀ - 1) * (c / 2)) * Real.exp ((c / 2) * x) =
      Real.exp (c * x) * Real.exp (-(x - x₀ + 1) * (c / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc K * Real.exp ((c / 2) * x)
      = Real.exp (c * x) * (Real.exp (-(x - x₀ + 1) * (c / 2)) * μ.real (Set.Ioi x₀)) := by
        dsimp only [K]
        linear_combination μ.real (Set.Ioi x₀) * hexp_eq
    _ ≤ Real.exp (c * x) * (Real.exp (-(n : ℝ) * (c / 2)) * μ.real (Set.Ioi x₀)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hexp_le (h.measureReal_Ioi_pos x₀).le) (Real.exp_pos _).le
    _ ≤ Real.exp (c * x) * μ.real (Set.Ioi (x₀ + (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (hstep n) (Real.exp_pos _).le
    _ ≤ Real.exp (c * x) * μ.real (Set.Ioi x) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le

/-- Every measure with a long right tail has infinite exponential moments for all positive
exponents `c > 0`. -/
theorem HasLongRightTail.not_integrable_exp_mul {μ : Measure ℝ} (h : HasLongRightTail μ) {c : ℝ}
    (hc : 0 < c) : ¬ Integrable (fun x ↦ Real.exp (c * x)) μ := by
  have := h.isProbabilityMeasure
  intro hint
  let M : ℝ := ∫ y, Real.exp (c * y) ∂μ
  have hbound : ∀ x : ℝ, Real.exp (c * x) * μ.real (Set.Ioi x) ≤ M := by
    intro x
    have hconst :
        ∫ _ in Set.Ioi x, Real.exp (c * x) ∂μ = Real.exp (c * x) * μ.real (Set.Ioi x) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hint.integrableOn
      measurableSet_Ioi fun y hy ↦ ?_).trans
      (setIntegral_le_integral hint (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy) hc.le)
  rcases Filter.eventually_atTop.mp
      ((h.tendsto_exp_mul_atTop hc).eventually_gt_atTop M) with ⟨x, hx⟩
  exact (hx x le_rfl).not_ge (hbound x)

/-! ### Subexponential Right Tails -/

/-- A Borel probability measure `μ` on `ℝ` has a *subexponential right tail* (`μ ∈ 𝒮`) if `μ` has
a long right tail and the two-fold sum tail satisfies the single-big-jump asymptotic
`(μ.prod μ){(x₁, x₂) | x < x₁ + x₂} ~ 2 μ(x, ∞)` as `x → +∞`. -/
def HasSubexponentialRightTail (μ : Measure ℝ) : Prop :=
  HasLongRightTail μ ∧
    Asymptotics.IsEquivalent Filter.atTop
      (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2})
      (fun x : ℝ ↦ 2 * μ.real (Set.Ioi x))

/-- Definitional unfolding of `ProbabilityTheory.HasSubexponentialRightTail`. -/
theorem hasSubexponentialRightTail_def (μ : Measure ℝ) :
    HasSubexponentialRightTail μ =
      (HasLongRightTail μ ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2})
          (fun x : ℝ ↦ 2 * μ.real (Set.Ioi x))) :=
  propext Iff.rfl

/-- Characterization of `ProbabilityTheory.HasSubexponentialRightTail` by `HasLongRightTail` and
product-measure convolution tail equivalence. -/
theorem hasSubexponentialRightTail_iff {μ : Measure ℝ} :
    HasSubexponentialRightTail μ ↔
      HasLongRightTail μ ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2})
          (fun x : ℝ ↦ 2 * μ.real (Set.Ioi x)) := Iff.rfl

/-- Every subexponential right tail is long-tailed. -/
theorem HasSubexponentialRightTail.hasLongRightTail {μ : Measure ℝ}
    (h : HasSubexponentialRightTail μ) : HasLongRightTail μ := h.1

/-- Product-measure convolution tail equivalence for a subexponential right tail. -/
theorem HasSubexponentialRightTail.isEquivalent_prod {μ : Measure ℝ}
    (h : HasSubexponentialRightTail μ) :
    (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2}) ~[Filter.atTop]
      (fun x : ℝ ↦ 2 * μ.real (Set.Ioi x)) := h.2

private lemma HasSubexponentialRightTail.tendsto_prod_div {μ : Measure ℝ}
    (h : HasSubexponentialRightTail μ) :
    Filter.Tendsto
      (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x))
      Filter.atTop (nhds 2) := by
  have hne : ∀ x : ℝ, 2 * μ.real (Set.Ioi x) ≠ 0 :=
    fun x ↦ mul_ne_zero two_ne_zero (h.hasLongRightTail.measureReal_Ioi_pos x).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall hne)).mp h.isEquivalent_prod
  have h2 := h1.const_mul (2 : ℝ)
  rw [mul_one] at h2
  refine h2.congr fun x ↦ ?_
  dsimp only [Pi.div_apply]
  have hp : μ.real (Set.Ioi x) ≠ 0 := (h.hasLongRightTail.measureReal_Ioi_pos x).ne'
  field_simp [hp]

/-- Single-big-jump tail equivalence `P(X + Y > x) ~ 2 P(X > x)` for independent identically
distributed random variables `X` and `Y` with subexponential law `μ`. -/
theorem HasSubexponentialRightTail.isEquivalent_add_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    (hμ : HasSubexponentialRightTail μ) {X Y : Ω → ℝ}
    (hindep : X ⟂ᵢ[P] Y) (hX : HasLaw X μ P) (hY : HasLaw Y μ P) :
    (fun x : ℝ ↦ P.real {ω | x < X ω + Y ω}) ~[Filter.atTop]
      (fun x : ℝ ↦ 2 * P.real {ω | x < X ω}) := by
  have := hμ.hasLongRightTail.isProbabilityMeasure
  have := hX.isProbabilityMeasure
  have hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod μ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hindep
  have hsum : ∀ x : ℝ,
      P.real {ω | x < X ω + Y ω} = (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} :=
    fun x ↦ hXY.measureReal_eq (p := fun p : ℝ × ℝ ↦ x < p.1 + p.2) (measurableSet_sum_gt x)
  have htail : ∀ x : ℝ, P.real {ω | x < X ω} = μ.real (Set.Ioi x) :=
    fun x ↦ hX.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi
  simpa only [hsum, htail] using hμ.isEquivalent_prod

/-! ### Regular Variation Implies Subexponentiality -/

/-- Any Borel probability measure `μ` on `ℝ` whose upper survival `x ↦ μ.real (Set.Ioi x)` is
regularly varying of index `ρ : ℝ` has a long right tail. -/
theorem HasLongRightTail.of_isRegularlyVarying {μ : Measure ℝ} [IsProbabilityMeasure μ] {ρ : ℝ}
    (hrv : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Set.Ioi x)) ρ) :
    HasLongRightTail μ := by
  have hpos : ∀ x : ℝ, 0 < μ.real (Set.Ioi x) := by
    intro x
    rcases (hrv.eventually_pos.and (Filter.eventually_ge_atTop x)).exists with ⟨y, hy_pos, hxy⟩
    exact hy_pos.trans_le (measureReal_mono (Set.Ioi_subset_Ioi hxy))
  refine ⟨inferInstance, hpos, fun t ht ↦ tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩⟩
  · have hcont : ContinuousAt (fun δ : ℝ ↦ (1 + δ) ^ ρ) 0 := by
      refine ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const ?_
      left; norm_num
    have hlim : Filter.Tendsto (fun δ : ℝ ↦ (1 + δ) ^ ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using hcont.continuousWithinAt.tendsto
    have hevδ := hlim.eventually (Ioi_mem_nhds ha)
    rcases (hevδ.and self_mem_nhdsWithin).exists with ⟨δ, haδ, hδ : 0 < δ⟩
    have h1δ : 0 < 1 + δ := by linarith
    filter_upwards [(hrv.tendsto_div h1δ).eventually (Ioi_mem_nhds haδ),
      Filter.eventually_ge_atTop (t / δ)] with x hrat hx
    have hxt : x + t ≤ (1 + δ) * x := by
      have htx : t ≤ x * δ := (div_le_iff₀ hδ).mp hx
      linarith
    have hmono : μ.real (Set.Ioi ((1 + δ) * x)) ≤ μ.real (Set.Ioi (x + t)) :=
      measureReal_mono (Set.Ioi_subset_Ioi hxt)
    exact hrat.trans_le (div_le_div_of_nonneg_right hmono (hpos x).le)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hle : μ.real (Set.Ioi (x + t)) / μ.real (Set.Ioi x) ≤ 1 :=
      (div_le_one (hpos x)).mpr
        (measureReal_mono (Set.Ioi_subset_Ioi (le_add_of_nonneg_right ht.le)))
    exact hle.trans_lt hb

private lemma HasLongRightTail.eventually_gt_prod_div {μ : Measure ℝ} (hlong : HasLongRightTail μ)
    {a : ℝ} (ha : a < 2) :
    ∀ᶠ x in Filter.atTop,
      a < (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x) := by
  have := hlong.isProbabilityMeasure
  let m : ℝ := (a + 2) / 2
  have ham : a < m := by dsimp [m]; linarith
  have hm2 : m < 2 := by dsimp [m]; linarith
  have hB_lim : Filter.Tendsto (fun B : ℝ ↦ 2 * μ.real (Set.Ioi (-B))) Filter.atTop (nhds 2) := by
    simpa only [mul_one] using (tendsto_measureReal_Ioi_neg_atTop_nhds_one μ).const_mul (2 : ℝ)
  rcases ((hB_lim.eventually (Ioi_mem_nhds hm2)).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
    with ⟨B, hmB, hB : 0 < B⟩
  have hlim_x : Filter.Tendsto
      (fun x : ℝ ↦ (μ.real (Set.Ioi (x + B)) / μ.real (Set.Ioi x)) *
        (2 * μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B))))
      Filter.atTop (nhds (2 * μ.real (Set.Ioi (-B)))) := by
    have h1 := hlong.tendsto_div B
    have h2 : Filter.Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi (x + B))) Filter.atTop (nhds 0) :=
      hlong.tendsto_measureReal_Ioi_zero.comp (tendsto_atTop_add_const_right _ B tendsto_id)
    simpa using h1.mul (tendsto_const_nhds.sub h2)
  filter_upwards [hlim_x.eventually (Ioi_mem_nhds (ham.trans hmB)),
    Filter.eventually_ge_atTop (0 : ℝ)] with x hxl hx0
  refine hxl.trans_le ?_
  let E₁ : Set (ℝ × ℝ) := Set.Ioi (x + B) ×ˢ Set.Ioi (-B)
  let E₂ : Set (ℝ × ℝ) := Set.Ioc (-B) (x + B) ×ˢ Set.Ioi (x + B)
  have hdisj : Disjoint E₁ E₂ :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp1.1.not_ge hp2.1.2
  have hsub : E₁ ∪ E₂ ⊆ {p : ℝ × ℝ | x < p.1 + p.2} := by
    rintro ⟨u, v⟩ (⟨hu, hv⟩ | ⟨⟨hu1, _⟩, hv⟩)
    · simp only [Set.mem_Ioi, Set.mem_ofPred] at hu hv ⊢; linarith
    · simp only [Set.mem_Ioi, Set.mem_ofPred] at hv ⊢; linarith
  have hE1 : (μ.prod μ).real E₁ = μ.real (Set.Ioi (x + B)) * μ.real (Set.Ioi (-B)) := by
    simp only [E₁, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hE2 : (μ.prod μ).real E₂ = μ.real (Set.Ioc (-B) (x + B)) * μ.real (Set.Ioi (x + B)) := by
    simp only [E₂, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hIoc : μ.real (Set.Ioc (-B) (x + B)) =
      μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B)) := by
    have hunion : Set.Ioc (-B) (x + B) ∪ Set.Ioi (x + B) = Set.Ioi (-B) :=
      Set.Ioc_union_Ioi_eq_Ioi (by linarith)
    have hmu : μ.real (Set.Ioc (-B) (x + B) ∪ Set.Ioi (x + B)) =
        μ.real (Set.Ioc (-B) (x + B)) + μ.real (Set.Ioi (x + B)) :=
      measureReal_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    rw [hunion] at hmu
    linarith
  have hge : μ.real (Set.Ioi (x + B)) * (2 * μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B))) ≤
      (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} := by
    calc μ.real (Set.Ioi (x + B)) * (2 * μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B)))
        = (μ.prod μ).real E₁ + (μ.prod μ).real E₂ := by rw [hE1, hE2, hIoc]; ring
      _ = (μ.prod μ).real (E₁ ∪ E₂) :=
          (measureReal_union hdisj (measurableSet_Ioc.prod measurableSet_Ioi)).symm
      _ ≤ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} := measureReal_mono hsub
  have hdiv : (μ.real (Set.Ioi (x + B)) / μ.real (Set.Ioi x)) *
      (2 * μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B))) =
      (μ.real (Set.Ioi (x + B)) * (2 * μ.real (Set.Ioi (-B)) - μ.real (Set.Ioi (x + B)))) /
        μ.real (Set.Ioi x) := div_mul_eq_mul_div _ _ _
  rw [hdiv]
  exact div_le_div_of_nonneg_right hge (hlong.measureReal_Ioi_pos x).le

/-- Every Borel probability measure `μ` on `ℝ` whose upper survival `x ↦ μ.real (Set.Ioi x)` is
regularly varying of index `ρ : ℝ` has a subexponential right tail. -/
theorem HasSubexponentialRightTail.of_isRegularlyVarying {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hrv : Asymptotics.IsRegularlyVarying (fun x ↦ μ.real (Set.Ioi x)) ρ) :
    HasSubexponentialRightTail μ := by
  have hlong : HasLongRightTail μ := HasLongRightTail.of_isRegularlyVarying hrv
  refine ⟨hlong, ?_⟩
  have hne : ∀ x : ℝ, 2 * μ.real (Set.Ioi x) ≠ 0 :=
    fun x ↦ mul_ne_zero two_ne_zero (hlong.measureReal_Ioi_pos x).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall hne)]
  suffices h2 : Filter.Tendsto
      (fun x : ℝ ↦ (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x))
      Filter.atTop (nhds 2) by
    have hhalf := h2.div_const (2 : ℝ)
    rw [div_self two_ne_zero] at hhalf
    exact hhalf.congr fun x ↦ by dsimp only [Pi.div_apply]; rw [div_div, mul_comm]
  refine tendsto_order.mpr ⟨fun a ha ↦ hlong.eventually_gt_prod_div ha, fun b hb ↦ ?_⟩
  have hcont : ContinuousAt (fun δ : ℝ ↦ 2 * (1 - δ) ^ ρ) 0 := by
    refine continuousAt_const.mul
      (ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const ?_)
    left; norm_num
  have hlimδ : Filter.Tendsto (fun δ : ℝ ↦ 2 * (1 - δ) ^ ρ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h0 : 2 * (1 - (0 : ℝ)) ^ ρ = 2 := by simp
    simpa [h0] using hcont.continuousWithinAt.tendsto
  have hevδ := (hlimδ.eventually (Iio_mem_nhds hb)).and
    (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  rcases hevδ.exists with ⟨δ, hδb, hδ0 : 0 < δ, hδhalf : δ < 1 / 2⟩
  have h1δ : 0 < 1 - δ := by linarith
  have hrhs_lim : Filter.Tendsto
      (fun x : ℝ ↦ 2 * (μ.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x)) +
        (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * μ.real (Set.Ioi (δ * x)))
      Filter.atTop (nhds (2 * (1 - δ) ^ ρ)) := by
    have h1 := (hrv.tendsto_div h1δ).const_mul (2 : ℝ)
    have h2 := hrv.tendsto_div hδ0
    have h3 : Filter.Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi (δ * x))) Filter.atTop (nhds 0) :=
      hlong.tendsto_measureReal_Ioi_zero.comp (tendsto_id.const_mul_atTop hδ0)
    simpa using h1.add (h2.mul h3)
  filter_upwards [hrhs_lim.eventually (Iio_mem_nhds hδb),
    Filter.eventually_gt_atTop (0 : ℝ)] with x hxlt hx0
  refine lt_of_le_of_lt ?_ hxlt
  let A₁ : Set (ℝ × ℝ) := Set.Ioi ((1 - δ) * x) ×ˢ Set.univ
  let A₂ : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi ((1 - δ) * x)
  let A₃ : Set (ℝ × ℝ) := Set.Ioi (δ * x) ×ˢ Set.Ioi (δ * x)
  have hsub : {p : ℝ × ℝ | x < p.1 + p.2} ⊆ (A₁ ∪ A₂) ∪ A₃ := by
    rintro ⟨u, v⟩ (huv : x < u + v)
    by_cases hu : (1 - δ) * x < u
    · exact Or.inl (Or.inl ⟨hu, trivial⟩)
    · by_cases hv : (1 - δ) * x < v
      · exact Or.inl (Or.inr ⟨trivial, hv⟩)
      · push Not at hu hv
        exact Or.inr ⟨Set.mem_Ioi.mpr (by nlinarith), Set.mem_Ioi.mpr (by nlinarith)⟩
  have hA1 : (μ.prod μ).real A₁ = μ.real (Set.Ioi ((1 - δ) * x)) := by
    simp only [A₁, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  have hA2 : (μ.prod μ).real A₂ = μ.real (Set.Ioi ((1 - δ) * x)) := by
    simp only [A₂, Measure.real, Measure.prod_prod, measure_univ, one_mul]
  have hA3 : (μ.prod μ).real A₃ = μ.real (Set.Ioi (δ * x)) * μ.real (Set.Ioi (δ * x)) := by
    simp only [A₃, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  have hub : (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} ≤
      2 * μ.real (Set.Ioi ((1 - δ) * x)) +
        μ.real (Set.Ioi (δ * x)) * μ.real (Set.Ioi (δ * x)) := by
    have h12 : (μ.prod μ).real (A₁ ∪ A₂) ≤ (μ.prod μ).real A₁ + (μ.prod μ).real A₂ :=
      measureReal_union_le A₁ A₂
    have h123 : (μ.prod μ).real ((A₁ ∪ A₂) ∪ A₃) ≤
        (μ.prod μ).real (A₁ ∪ A₂) + (μ.prod μ).real A₃ :=
      measureReal_union_le (A₁ ∪ A₂) A₃
    have hsub' : (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} ≤
        (μ.prod μ).real ((A₁ ∪ A₂) ∪ A₃) := measureReal_mono hsub
    linarith [hA1, hA2, hA3]
  calc (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x)
      ≤ (2 * μ.real (Set.Ioi ((1 - δ) * x)) +
          μ.real (Set.Ioi (δ * x)) * μ.real (Set.Ioi (δ * x))) / μ.real (Set.Ioi x) :=
        div_le_div_of_nonneg_right hub (hlong.measureReal_Ioi_pos x).le
    _ = 2 * (μ.real (Set.Ioi ((1 - δ) * x)) / μ.real (Set.Ioi x)) +
          (μ.real (Set.Ioi (δ * x)) / μ.real (Set.Ioi x)) * μ.real (Set.Ioi (δ * x)) := by
        have hp : μ.real (Set.Ioi x) ≠ 0 := (hlong.measureReal_Ioi_pos x).ne'
        field_simp [hp]

/-! ### Canonical Distribution Benchmarks -/

/-- Every Pareto distribution `paretoMeasure x₀ α` (`x₀ > 0`, `α > 0`) has a subexponential right
tail. -/
theorem hasSubexponentialRightTail_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    HasSubexponentialRightTail (paretoMeasure x₀ α) := by
  have : IsProbabilityMeasure (paretoMeasure x₀ α) := isProbabilityMeasure_paretoMeasure hx₀ hα
  have hrv₀ : Asymptotics.IsRegularlyVarying (fun x : ℝ ↦ x₀ ^ α * x ^ (-α)) (-α) := by
    have hc := (Asymptotics.isSlowlyVarying_const (Real.rpow_pos_of_pos hx₀ α)).isRegularlyVarying
    simpa only [zero_add] using hc.mul (Asymptotics.isRegularlyVarying_rpow (-α))
  have heq : (fun x : ℝ ↦ x₀ ^ α * x ^ (-α)) =ᶠ[Filter.atTop]
      (fun x : ℝ ↦ (paretoMeasure x₀ α).real (Set.Ioi x)) := by
    filter_upwards [Filter.eventually_ge_atTop x₀] with x hx
    have hx_pos : 0 < x := hx₀.trans_le hx
    rw [measureReal_Ioi_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq hx₀ hα,
      ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hx), sub_sub_cancel,
      Real.div_rpow hx₀.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
  exact HasSubexponentialRightTail.of_isRegularlyVarying (hrv₀.congr heq)

/-- Every Pareto distribution `paretoMeasure x₀ α` (`x₀ > 0`, `α > 0`) has a long right tail. -/
theorem hasLongRightTail_paretoMeasure {x₀ α : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) :
    HasLongRightTail (paretoMeasure x₀ α) :=
  (hasSubexponentialRightTail_paretoMeasure hx₀ hα).hasLongRightTail

/-- No Dirac point mass `Measure.dirac a` has a long right tail. -/
theorem not_hasLongRightTail_dirac (a : ℝ) : ¬ HasLongRightTail (Measure.dirac a) := by
  intro h
  have hpos := h.measureReal_Ioi_pos a
  simp [Measure.real] at hpos

/-- No univariate Gaussian law `gaussianReal m v` (including degenerate variance `v = 0`) has a
long right tail. -/
theorem not_hasLongRightTail_gaussianReal (m : ℝ) (v : NNReal) :
    ¬ HasLongRightTail (gaussianReal m v) :=
  fun h ↦ h.not_integrable_exp_mul one_pos (integrable_exp_mul_gaussianReal 1)

/-- No univariate Gaussian law `gaussianReal m v` has a subexponential right tail. -/
theorem not_hasSubexponentialRightTail_gaussianReal (m : ℝ) (v : NNReal) :
    ¬ HasSubexponentialRightTail (gaussianReal m v) :=
  fun h ↦ not_hasLongRightTail_gaussianReal m v h.hasLongRightTail

/-! ### Foss–Korshunov–Zachary Subexponential Perturbation Theorem -/

/-- **Foss–Korshunov–Zachary Subexponential Perturbation Theorem** (product-measure form): if `μ`
has a subexponential right tail and `ν` is a probability measure supported on `[0, ∞)` whose upper
tail is negligible relative to `μ` (`ν(x, ∞) = o(μ(x, ∞))`), then
`(μ.prod ν){(x₁, x₂) | x < x₁ + x₂} ~ μ(x, ∞)` as `x → +∞`. -/
theorem HasSubexponentialRightTail.isEquivalent_prod_add_of_isLittleO
    {μ ν : Measure ℝ} (hμ : HasSubexponentialRightTail μ) [IsProbabilityMeasure ν]
    (hν_nonneg : ν (Set.Iio 0) = 0)
    (ho : (fun x ↦ ν.real (Set.Ioi x)) =o[Filter.atTop] (fun x ↦ μ.real (Set.Ioi x))) :
    (fun x ↦ (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2}) ~[Filter.atTop]
      (fun x ↦ μ.real (Set.Ioi x)) := by
  have := hμ.hasLongRightTail.isProbabilityMeasure
  have hpos : ∀ x : ℝ, 0 < μ.real (Set.Ioi x) := hμ.hasLongRightTail.measureReal_Ioi_pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall fun x ↦ (hpos x).ne')]
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine Filter.Eventually.of_forall fun x ↦ ha.trans_le ?_
    have hIci : ν.real (Set.Ici (0 : ℝ)) = 1 := by
      have hunion : ν.real (Set.Iio (0 : ℝ) ∪ Set.Ici 0) =
          ν.real (Set.Iio (0 : ℝ)) + ν.real (Set.Ici (0 : ℝ)) :=
        measureReal_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2) measurableSet_Ici
      rw [Set.Iio_union_Ici, probReal_univ, Measure.real, hν_nonneg, ENNReal.toReal_zero,
        zero_add] at hunion
      exact hunion.symm
    have hsub : Set.Ioi x ×ˢ Set.Ici (0 : ℝ) ⊆ {p : ℝ × ℝ | x < p.1 + p.2} := by
      rintro ⟨u, v⟩ ⟨hu : x < u, hv : 0 ≤ v⟩
      simp only [Set.mem_ofPred]
      linarith
    have hlb : μ.real (Set.Ioi x) ≤ (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2} := by
      calc μ.real (Set.Ioi x)
          = μ.real (Set.Ioi x) * ν.real (Set.Ici (0 : ℝ)) := by rw [hIci, mul_one]
        _ = (μ.prod ν).real (Set.Ioi x ×ˢ Set.Ici (0 : ℝ)) := by
            simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
        _ ≤ (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2} := measureReal_mono hsub
    exact (one_le_div (hpos x)).mpr hlb
  · let ε : ℝ := (b - 1) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have h12ε : 1 + ε * 2 < b := by dsimp [ε]; linarith
    rcases Filter.eventually_atTop.mp (ho.bound hε) with ⟨A, hA⟩
    have hA_le : ∀ t : ℝ, A ≤ t → ν.real (Set.Ioi t) ≤ ε * μ.real (Set.Ioi t) := by
      intro t ht
      have hbnd := hA t ht
      rwa [Real.norm_of_nonneg measureReal_nonneg,
        Real.norm_of_nonneg measureReal_nonneg] at hbnd
    have hrhs : Filter.Tendsto
        (fun x : ℝ ↦ μ.real (Set.Ioi (x - A)) / μ.real (Set.Ioi x) +
          ε * ((μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x)))
        Filter.atTop (nhds (1 + ε * 2)) :=
      (hμ.hasLongRightTail.tendsto_sub_div A).add (hμ.tendsto_prod_div.const_mul ε)
    filter_upwards [hrhs.eventually (Iio_mem_nhds h12ε)] with x hxlt
    refine lt_of_le_of_lt ?_ hxlt
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | A < p.2 ∧ x < p.1 + p.2}
    have hE_meas : MeasurableSet E :=
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd))).measurableSet
    have hsub : {p : ℝ × ℝ | x < p.1 + p.2} ⊆ (Set.Ioi (x - A) ×ˢ Set.univ) ∪ E := by
      rintro ⟨u, v⟩ (huv : x < u + v)
      by_cases hv : A < v
      · exact Or.inr ⟨hv, huv⟩
      · push Not at hv
        exact Or.inl ⟨Set.mem_Ioi.mpr (by linarith), trivial⟩
    have hfiber : ∀ y₁ : ℝ, Prod.mk y₁ ⁻¹' E = Set.Ioi (max A (x - y₁)) := by
      intro y₁
      ext y₂
      simp only [E, Set.mem_preimage, Set.mem_ofPred, Set.mem_Ioi, max_lt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    have hE_enn : (μ.prod ν) E ≤ ENNReal.ofReal ε * (μ.prod μ) {p : ℝ × ℝ | x < p.1 + p.2} := by
      rw [Measure.prod_apply hE_meas]
      calc ∫⁻ y₁, ν (Prod.mk y₁ ⁻¹' E) ∂μ
          ≤ ∫⁻ y₁, ENNReal.ofReal ε * μ (Prod.mk y₁ ⁻¹' E) ∂μ := by
            refine lintegral_mono fun y₁ ↦ ?_
            rw [hfiber y₁, ← ENNReal.ofReal_toReal (measure_ne_top ν _),
              ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_mul hε.le]
            exact ENNReal.ofReal_le_ofReal (hA_le (max A (x - y₁)) (le_max_left A (x - y₁)))
        _ = ENNReal.ofReal ε * (μ.prod μ) E := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.prod_apply hE_meas]
        _ ≤ ENNReal.ofReal ε * (μ.prod μ) {p : ℝ × ℝ | x < p.1 + p.2} := by
            gcongr
            exact fun _ hp ↦ hp.2
    have hE_real : (μ.prod ν).real E ≤ ε * (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} := by
      have htop : ENNReal.ofReal ε * (μ.prod μ) {p : ℝ × ℝ | x < p.1 + p.2} ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      have hle := (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mpr hE_enn
      simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le] using hle
    have hS1_real : (μ.prod ν).real (Set.Ioi (x - A) ×ˢ Set.univ) = μ.real (Set.Ioi (x - A)) := by
      simp only [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    have htot : (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2} ≤
        μ.real (Set.Ioi (x - A)) + ε * (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} := by
      calc (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2}
          ≤ (μ.prod ν).real ((Set.Ioi (x - A) ×ˢ Set.univ) ∪ E) := measureReal_mono hsub
        _ ≤ (μ.prod ν).real (Set.Ioi (x - A) ×ˢ Set.univ) + (μ.prod ν).real E :=
            measureReal_union_le _ _
        _ ≤ μ.real (Set.Ioi (x - A)) + ε * (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} := by
            rw [hS1_real]; linarith
    dsimp only [Pi.div_apply]
    calc (μ.prod ν).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x)
        ≤ (μ.real (Set.Ioi (x - A)) + ε * (μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2}) /
            μ.real (Set.Ioi x) := div_le_div_of_nonneg_right htot (hpos x).le
      _ = μ.real (Set.Ioi (x - A)) / μ.real (Set.Ioi x) +
            ε * ((μ.prod μ).real {p : ℝ × ℝ | x < p.1 + p.2} / μ.real (Set.Ioi x)) := by
          rw [add_div, mul_div_assoc]

/-- **Foss–Korshunov–Zachary Subexponential Perturbation Theorem** (random-variable form): if `X`
has a subexponential right tail under `P` and `Z` is an independent almost surely nonnegative
random variable with `P(Z > x) = o(P(X > x))` as `x → +∞`, then `P(X + Z > x) ~ P(X > x)` as
`x → +∞`. -/
theorem HasSubexponentialRightTail.isEquivalent_measureReal_add_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → ℝ} (hX_meas : AEMeasurable X P) (hZ_meas : AEMeasurable Z P)
    (hμ : HasSubexponentialRightTail (P.map X)) (hindep : X ⟂ᵢ[P] Z)
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω)
    (ho : (fun x ↦ P.real {ω | x < Z ω}) =o[Filter.atTop] (fun x ↦ P.real {ω | x < X ω})) :
    (fun x ↦ P.real {ω | x < X ω + Z ω}) ~[Filter.atTop] (fun x ↦ P.real {ω | x < X ω}) := by
  have hX : HasLaw X (P.map X) P := hasLaw_map hX_meas
  have hZ : HasLaw Z (P.map Z) P := hasLaw_map hZ_meas
  have : IsProbabilityMeasure (P.map Z) := hZ.isProbabilityMeasure_iff.mp inferInstance
  have hZ_Iio : (P.map Z) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hZ_meas measurableSet_Iio]
    exact measure_mono_null (fun ω (hω : Z ω < 0) ↦ hω.not_ge) (ae_iff.mp hZ_nonneg)
  have hX_tail : ∀ x : ℝ, P.real {ω | x < X ω} = (P.map X).real (Set.Ioi x) :=
    fun x ↦ hX.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi
  have hZ_tail : ∀ x : ℝ, P.real {ω | x < Z ω} = (P.map Z).real (Set.Ioi x) :=
    fun x ↦ hZ.measureReal_eq (p := fun y : ℝ ↦ x < y) measurableSet_Ioi
  have ho_map : (fun x ↦ (P.map Z).real (Set.Ioi x)) =o[Filter.atTop]
      (fun x ↦ (P.map X).real (Set.Ioi x)) := by
    simpa only [← hZ_tail, ← hX_tail] using ho
  have hXZ : HasLaw (fun ω ↦ (X ω, Z ω)) ((P.map X).prod (P.map Z)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hZ).mp hindep
  have hsum : ∀ x : ℝ,
      P.real {ω | x < X ω + Z ω} = ((P.map X).prod (P.map Z)).real {p : ℝ × ℝ | x < p.1 + p.2} :=
    fun x ↦ hXZ.measureReal_eq (p := fun p : ℝ × ℝ ↦ x < p.1 + p.2) (measurableSet_sum_gt x)
  simpa only [← hsum, ← hX_tail] using hμ.isEquivalent_prod_add_of_isLittleO hZ_Iio ho_map

end ProbabilityTheory
