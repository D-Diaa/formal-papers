module

public import PaperLib.Probability.LargeDeviations.EuclideanMDP
public import PaperLib.Probability.LargeDeviations.QuadraticRate
public import PaperLib.Probability.LargeDeviations.Sanov
public import PaperLib.Probability.LargeDeviations.SequentialSpeed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Finite-Alphabet Moderate Deviation Principle

Moderate deviation principles for the empirical distribution deviation `P̂_n - μ` on a finite
measurable alphabet `α` at subexponential diverging speeds `a : ℕ → ℝ` satisfying `a n → +∞` and
`a n / (n + 1) → 0`:

1. **Zero-mass hyperplane, local ellipsoidal norm, and rate functional**:
   `zeroMassHyperplane α := {Δ : α → ℝ | ∑ a, Δ a = 0}` as a closed `Submodule ℝ (α → ℝ)`,
   `localEllipsoidNormSq μ Δ := (1 / 2) * ∑ a, Δ a ^ 2 / μ.real {a}`, and
   `finiteMDPRate μ Δ`, which equals `ENNReal.ofReal (localEllipsoidNormSq μ Δ)` when
   `Δ ∈ zeroMassHyperplane α` and `(μ : Measure α) {a} = 0 → Δ a = 0`, and `∞` otherwise.
2. **Empirical deviations and dilation scaling**:
   `empiricalDeviation μ ν` and `scaledEmpiricalDeviation a μ n ν`, with continuity under a discrete
   topology on `α`, measurability for any `[MeasurableSingletonClass α]`, and exact equivalence
   `scaledEmpiricalDeviation a μ n ν ∈ Γ ↔ empiricalDeviation μ ν ∈ √(a n / (n + 1)) • Γ`.
3. **Bridge to Dembo–Zeitouni Theorem 3.7.1**:
   identifying `quadraticRate ((μ : Measure α).map (oneHot μ))` with `finiteMDPRate μ` on all of
   `α → ℝ` (including degenerate/singular `μ`) and pushing back along the closed embeddings
   `zeroMassHyperplane α → (α → ℝ) → EuclideanSpace ℝ α`.
4. **Main Finite-Alphabet MDP theorems**:
   `hasLDP_scaledEmpiricalDeviation_amb_pi`, `hasLDP_scaledEmpiricalDeviation_amb`,
   `hasLDP_scaledEmpiricalDeviation_pi`, `hasLDP_scaledEmpiricalDeviation`, full-support
   simplifications `hasLDP_scaledEmpiricalDeviation_pi_of_pos` and
   `hasLDP_scaledEmpiricalDeviation_of_pos`,
   and the arbitrary-set `liminf`/`limsup` dilation sandwich
   `liminf_and_limsup_empiricalDeviation_dilation_of_pos`.
5. **Non-vacuity and sharpness witnesses**:
   fair `Bool` Bernoulli at `a n = Real.sqrt (n + 1)` with explicit rate `2 * δ ^ 2`, exponential
   speed discrepancy `log 2 > 1 / 2` at `a n = n + 1`, and off-hyperplane / null-atom infinities.

## Main declarations

- `ProbabilityTheory.zeroMassHyperplane`, `ProbabilityTheory.localEllipsoidNormSq`,
  `ProbabilityTheory.finiteMDPRate`, `ProbabilityTheory.empiricalDeviation`,
  `ProbabilityTheory.scaledEmpiricalDeviation`
- `ProbabilityTheory.isGoodRateFunction_finiteMDPRate`,
  `ProbabilityTheory.isGoodRateFunction_finiteMDPRate_hyperplane`,
  `ProbabilityTheory.scaledEmpiricalDeviation_mem_iff_mem_sqrt_smul`
- `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_amb_pi`,
  `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_amb`,
  `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_pi`,
  `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation`,
  `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_pi_of_pos`,
  `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_of_pos`,
  `ProbabilityTheory.liminf_and_limsup_empiricalDeviation_dilation_of_pos`
- `ProbabilityTheory.hasLDP_scaledEmpiricalDeviation_fairBool`,
  `ProbabilityTheory.not_mdp_rate_at_linear_speed_fairBool`

## Implementation notes

Monotonicity of `(a n)` is not required (`a n → +∞` and `a n / (n + 1) → 0` suffice), and the
arbitrary-set dilation sandwich holds for every subset `Γ` of `zeroMassHyperplane α` without
assuming measurability of `Γ`.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Pointwise ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Zero-mass hyperplane, local ellipsoidal norm, and finite-alphabet rate -/

section HyperplaneAndRate

variable (α : Type*) [Fintype α]

/-- The tangent hyperplane `{Δ : α → ℝ | ∑ a, Δ a = 0}` of zero-sum signed perturbations on a
finite alphabet `α`. -/
def zeroMassHyperplane : Submodule ℝ (α → ℝ) where
  carrier := {Δ : α → ℝ | ∑ a : α, Δ a = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change ∑ a : α, (x a + y a) = 0
    rw [Finset.sum_add_distrib]
    change ∑ a : α, x a = 0 at hx
    change ∑ a : α, y a = 0 at hy
    linarith
  smul_mem' c {x} hx := by
    change ∑ a : α, (c * x a) = 0
    rw [← Finset.mul_sum]
    change ∑ a : α, x a = 0 at hx
    rw [hx, mul_zero]

/-- Definitional carrier of `zeroMassHyperplane α`. -/
theorem zeroMassHyperplane_def :
    (zeroMassHyperplane α : Set (α → ℝ)) = {Δ : α → ℝ | ∑ a : α, Δ a = 0} := rfl

variable {α}

/-- Membership characterization of `zeroMassHyperplane α`. -/
@[simp, grind =] theorem mem_zeroMassHyperplane_iff {Δ : α → ℝ} :
    Δ ∈ zeroMassHyperplane α ↔ ∑ a : α, Δ a = 0 := Iff.rfl

/-- `zeroMassHyperplane α` is closed in `α → ℝ`. -/
theorem isClosed_zeroMassHyperplane :
    IsClosed (zeroMassHyperplane α : Set (α → ℝ)) :=
  isClosed_singleton.preimage (by fun_prop : Continuous fun Δ : α → ℝ ↦ ∑ a : α, Δ a)

/-- The canonical coercion `zeroMassHyperplane α → (α → ℝ)` is a closed embedding. -/
theorem isClosedEmbedding_zeroMassHyperplane_coe :
    IsClosedEmbedding (Subtype.val : zeroMassHyperplane α → (α → ℝ)) :=
  (isClosed_zeroMassHyperplane (α := α)).isClosedEmbedding_subtypeVal

section NormAndRate

variable [MeasurableSpace α]

/-- Squared local ellipsoidal (`χ²`) norm `(1 / 2) * ∑ a, Δ a ^ 2 / (μ : Measure α).real {a}`
associated with a probability measure `μ` on a finite alphabet `α`. -/
def localEllipsoidNormSq (μ : ProbabilityMeasure α) (Δ : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, Δ a ^ 2 / (μ : Measure α).real {a}

/-- Definitional expansion of `localEllipsoidNormSq`. -/
theorem localEllipsoidNormSq_def (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    localEllipsoidNormSq μ Δ = (1 / 2 : ℝ) * ∑ a : α, Δ a ^ 2 / (μ : Measure α).real {a} := rfl

/-- `localEllipsoidNormSq μ Δ` is nonnegative. -/
theorem localEllipsoidNormSq_nonneg (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    0 ≤ localEllipsoidNormSq μ Δ :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)

/-- `localEllipsoidNormSq μ` vanishes at `0`. -/
@[simp, grind =] theorem localEllipsoidNormSq_zero (μ : ProbabilityMeasure α) :
    localEllipsoidNormSq μ 0 = 0 := by
  simp [localEllipsoidNormSq_def]

/-- `localEllipsoidNormSq μ` is even. -/
@[simp] theorem localEllipsoidNormSq_neg (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    localEllipsoidNormSq μ (-Δ) = localEllipsoidNormSq μ Δ := by
  simp [localEllipsoidNormSq_def]

/-- `localEllipsoidNormSq μ` is homogeneous of degree `2`. -/
@[simp] theorem localEllipsoidNormSq_smul (μ : ProbabilityMeasure α) (c : ℝ) (Δ : α → ℝ) :
    localEllipsoidNormSq μ (c • Δ) = c ^ 2 * localEllipsoidNormSq μ Δ := by
  simp only [localEllipsoidNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, div_eq_mul_inv]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- `localEllipsoidNormSq μ` is continuous on `α → ℝ`. -/
theorem continuous_localEllipsoidNormSq (μ : ProbabilityMeasure α) :
    Continuous (localEllipsoidNormSq μ) := by
  rw [funext (localEllipsoidNormSq_def μ)]; fun_prop

/-- `localEllipsoidNormSq μ` is convex on `α → ℝ`. -/
theorem convexOn_localEllipsoidNormSq (μ : ProbabilityMeasure α) :
    ConvexOn ℝ univ (localEllipsoidNormSq μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, localEllipsoidNormSq_def, Pi.add_apply, Pi.smul_apply]
  have hterm : ∀ i : α,
      (a * x i + b * y i) ^ 2 / (μ : Measure α).real {i} ≤
        a * (x i ^ 2 / (μ : Measure α).real {i}) + b * (y i ^ 2 / (μ : Measure α).real {i}) :=
    fun i ↦ by
      have hdiff :
          a * (x i ^ 2 / (μ : Measure α).real {i}) + b * (y i ^ 2 / (μ : Measure α).real {i}) -
            (a * x i + b * y i) ^ 2 / (μ : Measure α).real {i} =
            a * b * (x i - y i) ^ 2 / (μ : Measure α).real {i} := by
        have h1 : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 =
            a * b * (x i - y i) ^ 2 := by
          calc a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2
              = (a + b) * (a * x i ^ 2 + b * y i ^ 2) - (a * x i + b * y i) ^ 2 := by
                rw [hab, one_mul]
            _ = a * b * (x i - y i) ^ 2 := by ring
        by_cases h0 : (μ : Measure α).real {i} = 0
        · simp [h0]
        · rw [mul_div_assoc', mul_div_assoc', ← add_div, ← sub_div, h1]
      rw [← sub_nonneg, hdiff]
      exact div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) measureReal_nonneg
  calc (1 / 2 : ℝ) * ∑ i : α, (a * x i + b * y i) ^ 2 / (μ : Measure α).real {i}
      ≤ (1 / 2 : ℝ) * ∑ i : α,
          (a * (x i ^ 2 / (μ : Measure α).real {i}) + b * (y i ^ 2 / (μ : Measure α).real {i})) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
    _ = a * ((1 / 2 : ℝ) * ∑ i : α, x i ^ 2 / (μ : Measure α).real {i}) +
          b * ((1 / 2 : ℝ) * ∑ i : α, y i ^ 2 / (μ : Measure α).real {i}) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- When `μ` assigns strictly positive mass to every atom,
`localEllipsoidNormSq μ Δ = 0 ↔ Δ = 0`. -/
theorem localEllipsoidNormSq_eq_zero_iff {μ : ProbabilityMeasure α}
    (hpos : ∀ a : α, 0 < (μ : Measure α) {a}) {Δ : α → ℝ} :
    localEllipsoidNormSq μ Δ = 0 ↔ Δ = 0 := by
  refine ⟨fun h0 ↦ funext fun a ↦ ?_, fun h ↦ h ▸ localEllipsoidNormSq_zero μ⟩
  rw [localEllipsoidNormSq_def, mul_eq_zero] at h0
  have hsum0 : ∑ i : α, Δ i ^ 2 / (μ : Measure α).real {i} = 0 :=
    h0.resolve_left (by norm_num)
  have hterm0 : Δ a ^ 2 / (μ : Measure α).real {a} = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) measureReal_nonneg).mp hsum0 a (Finset.mem_univ a)
  have hμa_pos : 0 < (μ : Measure α).real {a} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (hpos a).ne' (measure_ne_top _ _)
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm0).resolve_right hμa_pos.ne')

/-- Finite-alphabet moderate deviation rate functional `finiteMDPRate μ Δ : ℝ≥0∞` on `α → ℝ`.
It equals `ENNReal.ofReal (localEllipsoidNormSq μ Δ)` when `∑ a, Δ a = 0` and
`∀ a, (μ : Measure α) {a} = 0 → Δ a = 0`, and `∞` otherwise. -/
def finiteMDPRate (μ : ProbabilityMeasure α) (Δ : α → ℝ) : ℝ≥0∞ :=
  if (∑ a : α, Δ a = 0) ∧ (∀ a : α, (μ : Measure α) {a} = 0 → Δ a = 0) then
    ENNReal.ofReal (localEllipsoidNormSq μ Δ)
  else ∞

/-- Definitional expansion of `finiteMDPRate`. -/
theorem finiteMDPRate_def (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    finiteMDPRate μ Δ =
      if (∑ a : α, Δ a = 0) ∧ (∀ a : α, (μ : Measure α) {a} = 0 → Δ a = 0) then
        ENNReal.ofReal (localEllipsoidNormSq μ Δ)
      else ∞ := rfl

/-- Evaluation of `finiteMDPRate` on zero-sum, `μ`-absolutely-continuous perturbations. -/
@[simp, grind =] theorem finiteMDPRate_of_mem_of_ac {μ : ProbabilityMeasure α} {Δ : α → ℝ}
    (hsum : Δ ∈ zeroMassHyperplane α) (hac : ∀ a : α, (μ : Measure α) {a} = 0 → Δ a = 0) :
    finiteMDPRate μ Δ = ENNReal.ofReal (localEllipsoidNormSq μ Δ) := by
  rw [finiteMDPRate_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨mem_zeroMassHyperplane_iff.mp hsum, hac⟩ h

/-- Evaluation of `finiteMDPRate` under full support `∀ a, 0 < (μ : Measure α) {a}`. -/
@[simp, grind =] theorem finiteMDPRate_of_pos {μ : ProbabilityMeasure α}
    (hpos : ∀ a : α, 0 < (μ : Measure α) {a}) {Δ : α → ℝ} (hsum : Δ ∈ zeroMassHyperplane α) :
    finiteMDPRate μ Δ = ENNReal.ofReal (localEllipsoidNormSq μ Δ) :=
  finiteMDPRate_of_mem_of_ac hsum fun a ha ↦ absurd ha (hpos a).ne'

/-- `finiteMDPRate μ Δ = ∞` off `zeroMassHyperplane α`. -/
theorem finiteMDPRate_eq_top_of_sum_ne_zero {μ : ProbabilityMeasure α} {Δ : α → ℝ}
    (hne : Δ ∉ zeroMassHyperplane α) : finiteMDPRate μ Δ = ∞ := by
  simp [finiteMDPRate_def, mem_zeroMassHyperplane_iff.not.mp hne]

/-- `finiteMDPRate μ Δ = ∞` when `Δ` puts nonzero mass on a `μ`-null singleton. -/
theorem finiteMDPRate_eq_top_of_zero_atom {μ : ProbabilityMeasure α} {Δ : α → ℝ} {a : α}
    (hμ0 : (μ : Measure α) {a} = 0) (hΔ : Δ a ≠ 0) : finiteMDPRate μ Δ = ∞ := by
  rw [finiteMDPRate_def]
  split_ifs with h
  · exact absurd (h.2 a hμ0) hΔ
  · rfl

/-- `finiteMDPRate μ` vanishes at `0`. -/
theorem finiteMDPRate_zero (μ : ProbabilityMeasure α) :
    finiteMDPRate μ 0 = 0 := by
  rw [finiteMDPRate_of_mem_of_ac (zeroMassHyperplane α).zero_mem (fun _ _ ↦ rfl),
    localEllipsoidNormSq_zero, ENNReal.ofReal_zero]

/-- `finiteMDPRate μ Δ = 0 ↔ Δ = 0` for every probability measure `μ` on a finite space. -/
@[simp] theorem finiteMDPRate_eq_zero_iff (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    finiteMDPRate μ Δ = 0 ↔ Δ = 0 := by
  refine ⟨fun h0 ↦ funext fun a ↦ ?_, fun h ↦ h ▸ finiteMDPRate_zero μ⟩
  have hcond : (∑ b : α, Δ b = 0) ∧ (∀ b : α, (μ : Measure α) {b} = 0 → Δ b = 0) := by
    by_contra hnc
    rw [finiteMDPRate_def, ite_eq_right hnc] at h0
    exact ENNReal.top_ne_zero h0
  by_cases hμa : (μ : Measure α) {a} = 0
  · exact hcond.2 a hμa
  · have hμa_pos : 0 < (μ : Measure α).real {a} := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hμa (measure_ne_top _ _)
    rw [finiteMDPRate_def, ite_eq_left hcond, ENNReal.ofReal_eq_zero] at h0
    have hnorm0 : localEllipsoidNormSq μ Δ = 0 :=
      le_antisymm h0 (localEllipsoidNormSq_nonneg μ Δ)
    rw [localEllipsoidNormSq_def, mul_eq_zero] at hnorm0
    have hsum0 : ∑ b : α, Δ b ^ 2 / (μ : Measure α).real {b} = 0 :=
      hnorm0.resolve_left (by norm_num)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) measureReal_nonneg).mp hsum0 a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hterm0).resolve_right hμa_pos.ne')

/-- `finiteMDPRate μ` is lower semicontinuous on `α → ℝ`. -/
theorem lowerSemicontinuous_finiteMDPRate (μ : ProbabilityMeasure α) :
    LowerSemicontinuous (finiteMDPRate μ) := by
  let S : Set (α → ℝ) := {Δ | (∑ a : α, Δ a = 0) ∧ ∀ a : α, (μ : Measure α) {a} = 0 → Δ a = 0}
  have hS_closed : IsClosed S := by
    have hS_eq : S =
        (fun Δ : α → ℝ ↦ ∑ a : α, Δ a) ⁻¹' {0} ∩
          ⋂ a : α, ⋂ (_ : (μ : Measure α) {a} = 0), (fun Δ : α → ℝ ↦ Δ a) ⁻¹' {0} := by
      ext Δ; simp [S]
    rw [hS_eq]
    exact IsClosed.inter
      ((isClosed_singleton (x := (0 : ℝ))).preimage
        (by fun_prop : Continuous fun Δ : α → ℝ ↦ ∑ a : α, Δ a))
      (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
        (isClosed_singleton (x := (0 : ℝ))).preimage (continuous_apply a))
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_ne c ∞ with rfl | hc
  · simp [isClosed_univ]
  · have hpre : finiteMDPRate μ ⁻¹' Iic c =
        S ∩ {Δ : α → ℝ | ENNReal.ofReal (localEllipsoidNormSq μ Δ) ≤ c} := by
      ext Δ
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, mem_ofPred_eq, S]
      rw [finiteMDPRate_def]
      split_ifs with h
      · exact ⟨fun hle ↦ ⟨h, hle⟩, fun hle ↦ hle.2⟩
      · simp [h, hc]
    rw [hpre]
    exact hS_closed.inter ((ENNReal.continuous_ofReal.comp
      (continuous_localEllipsoidNormSq μ)).lowerSemicontinuous.isClosed_preimage c)

/-- `finiteMDPRate μ` is a good rate function on `α → ℝ`. -/
theorem isGoodRateFunction_finiteMDPRate (μ : ProbabilityMeasure α) :
    IsGoodRateFunction (finiteMDPRate μ) := by
  refine ⟨lowerSemicontinuous_finiteMDPRate μ, fun c hc ↦ ?_⟩
  let R : ℝ := Real.sqrt (2 * c.toReal)
  have hsub : {Δ : α → ℝ | finiteMDPRate μ Δ ≤ c} ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (-R) R := by
    intro Δ hΔ a _
    dsimp only [mem_ofPred_eq] at hΔ
    have hlt_top : finiteMDPRate μ Δ < ∞ := lt_of_le_of_lt hΔ (lt_top_iff_ne_top.mpr hc)
    have hcond : (∑ b : α, Δ b = 0) ∧ (∀ b : α, (μ : Measure α) {b} = 0 → Δ b = 0) := by
      by_contra hnc
      rw [finiteMDPRate_def, ite_eq_right hnc] at hlt_top
      exact lt_irrefl ∞ hlt_top
    by_cases hμa : (μ : Measure α) {a} = 0
    · have h0 := hcond.2 a hμa
      rw [h0]; exact ⟨neg_nonpos.mpr (Real.sqrt_nonneg _), Real.sqrt_nonneg _⟩
    · have hμa_le : (μ : Measure α).real {a} ≤ 1 := by
        rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]; exact_mod_cast μ.apply_le_one {a}
      have hμa_pos : 0 < (μ : Measure α).real {a} := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hμa (measure_ne_top _ _)
      rw [finiteMDPRate_def, ite_eq_left hcond] at hΔ
      have hle_real : localEllipsoidNormSq μ Δ ≤ c.toReal :=
        ENNReal.ofReal_le_iff_le_toReal hc |>.mp hΔ
      have hterm : Δ a ^ 2 / (μ : Measure α).real {a} ≤ 2 * c.toReal := by
        have hs := Finset.single_le_sum (f := fun b : α ↦ Δ b ^ 2 / (μ : Measure α).real {b})
          (fun _ _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg) (Finset.mem_univ a)
        rw [localEllipsoidNormSq_def] at hle_real
        linarith
      have hsq_le : Δ a ^ 2 ≤ 2 * c.toReal := by
        calc Δ a ^ 2 = (Δ a ^ 2 / (μ : Measure α).real {a}) * (μ : Measure α).real {a} := by
              field_simp [hμa_pos.ne']
          _ ≤ (2 * c.toReal) * 1 :=
              mul_le_mul hterm hμa_le measureReal_nonneg (by positivity)
          _ = 2 * c.toReal := mul_one _
      exact abs_le.mp (Real.abs_le_sqrt hsq_le)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    ((lowerSemicontinuous_finiteMDPRate μ).isClosed_preimage c) hsub

/-- `fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ` is a good rate function on
`zeroMassHyperplane α`. -/
theorem isGoodRateFunction_finiteMDPRate_hyperplane (μ : ProbabilityMeasure α) :
    IsGoodRateFunction (fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ) :=
  (isGoodRateFunction_finiteMDPRate μ).comp_isClosedEmbedding
    isClosedEmbedding_zeroMassHyperplane_coe

end NormAndRate

end HyperplaneAndRate

/-! ### 2. Empirical deviations and dilation scaling -/

section EmpiricalDeviation

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- Signed empirical deviation `ν - μ` in `zeroMassHyperplane α`. -/
def empiricalDeviation [MeasurableSingletonClass α] (μ ν : ProbabilityMeasure α) :
    zeroMassHyperplane α :=
  ⟨fun b ↦ (ν : Measure α).real {b} - (μ : Measure α).real {b}, by
    rw [mem_zeroMassHyperplane_iff, Finset.sum_sub_distrib]
    have hsum : ∀ ρ : ProbabilityMeasure α, ∑ b : α, (ρ : Measure α).real {b} = 1 := fun ρ ↦ by
      rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, measureReal_def]
      simp
    rw [hsum ν, hsum μ, sub_self]⟩

/-- Definitional coordinate function of `empiricalDeviation μ ν`. -/
theorem empiricalDeviation_def [MeasurableSingletonClass α] (μ ν : ProbabilityMeasure α) :
    (empiricalDeviation μ ν : α → ℝ) =
      fun b ↦ (ν : Measure α).real {b} - (μ : Measure α).real {b} :=
  rfl

/-- Definitional coordinate evaluation of `empiricalDeviation μ ν`. -/
@[simp, grind =] theorem empiricalDeviation_apply [MeasurableSingletonClass α]
    (μ ν : ProbabilityMeasure α) (b : α) :
    (empiricalDeviation μ ν : α → ℝ) b = (ν : Measure α).real {b} - (μ : Measure α).real {b} :=
  rfl

/-- `empiricalDeviation μ` is continuous for the weak topology on `ProbabilityMeasure α` when `α`
is discrete and `OpensMeasurableSpace α`. -/
theorem continuous_empiricalDeviation [TopologicalSpace α] [DiscreteTopology α]
    [OpensMeasurableSpace α] [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) :
    Continuous (empiricalDeviation μ) := by
  refine Continuous.subtype_mk (continuous_pi fun b ↦ ?_) _
  refine Continuous.sub ?_ continuous_const
  let f : C(α, ℝ) := ⟨Set.indicator {b} (fun _ ↦ (1 : ℝ)), continuous_of_discreteTopology⟩
  have heq : (fun ν : ProbabilityMeasure α ↦ (ν : Measure α).real {b}) =
      fun ν : ProbabilityMeasure α ↦ ∫ a, f a ∂(ν : Measure α) := by
    ext ν; simp [f]
  rw [heq]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

/-- `empiricalDeviation μ` is Giry-measurable on `ProbabilityMeasure α`. -/
theorem measurable_empiricalDeviation [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) :
    Measurable (empiricalDeviation μ) := by
  apply Measurable.subtype_mk
  refine measurable_pi_iff.mpr fun b ↦ ?_
  have hm_coe : Measurable fun ν : ProbabilityMeasure α ↦ (ν : Measure α) :=
    measurable_subtype_coe
  exact (Measurable.ennreal_toReal
    ((Measure.measurable_coe (measurableSet_singleton b)).comp hm_coe)).sub_const _

/-- Moderately scaled empirical deviation `√((n + 1) / a n) • (ν - μ)` in `zeroMassHyperplane α`. -/
def scaledEmpiricalDeviation [MeasurableSingletonClass α] (a : ℕ → ℝ) (μ : ProbabilityMeasure α)
    (n : ℕ) (ν : ProbabilityMeasure α) : zeroMassHyperplane α :=
  Real.sqrt ((n + 1 : ℝ) / a n) • empiricalDeviation μ ν

/-- Definitional expansion of `scaledEmpiricalDeviation`. -/
theorem scaledEmpiricalDeviation_def [MeasurableSingletonClass α] (a : ℕ → ℝ)
    (μ : ProbabilityMeasure α) (n : ℕ) (ν : ProbabilityMeasure α) :
    scaledEmpiricalDeviation a μ n ν = Real.sqrt ((n + 1 : ℝ) / a n) • empiricalDeviation μ ν :=
  rfl

/-- Coordinate evaluation of `scaledEmpiricalDeviation`. -/
@[simp, grind =] theorem scaledEmpiricalDeviation_apply [MeasurableSingletonClass α] (a : ℕ → ℝ)
    (μ : ProbabilityMeasure α) (n : ℕ) (ν : ProbabilityMeasure α) (b : α) :
    (scaledEmpiricalDeviation a μ n ν : α → ℝ) b =
      Real.sqrt ((n + 1 : ℝ) / a n) * ((ν : Measure α).real {b} - (μ : Measure α).real {b}) :=
  rfl

/-- Continuity of `scaledEmpiricalDeviation a μ n` under a discrete topology on `α`. -/
theorem continuous_scaledEmpiricalDeviation [TopologicalSpace α] [DiscreteTopology α]
    [OpensMeasurableSpace α] [MeasurableSingletonClass α] (a : ℕ → ℝ) (μ : ProbabilityMeasure α)
    (n : ℕ) : Continuous (scaledEmpiricalDeviation a μ n) := by
  refine Continuous.subtype_mk (f := fun ν : ProbabilityMeasure α ↦
    Real.sqrt ((n + 1 : ℝ) / a n) • (empiricalDeviation μ ν : α → ℝ)) ?_ _
  exact (continuous_subtype_val.comp (continuous_empiricalDeviation μ)).const_smul
    (Real.sqrt ((n + 1 : ℝ) / a n))

/-- Giry measurability of `scaledEmpiricalDeviation a μ n`. -/
theorem measurable_scaledEmpiricalDeviation [MeasurableSingletonClass α] (a : ℕ → ℝ)
    (μ : ProbabilityMeasure α) (n : ℕ) : Measurable (scaledEmpiricalDeviation a μ n) := by
  apply Measurable.subtype_mk
  exact (measurable_subtype_coe.comp (measurable_empiricalDeviation μ)).const_smul
    (Real.sqrt ((n + 1 : ℝ) / a n))

/-- Exact dilation equivalence between scaled deviations in `Γ` and unscaled deviations in
`Real.sqrt (a n / (n + 1 : ℝ)) • Γ`. -/
theorem scaledEmpiricalDeviation_mem_iff_mem_sqrt_smul [MeasurableSingletonClass α]
    {a : ℕ → ℝ} {n : ℕ} (ha : 0 < a n) (μ ν : ProbabilityMeasure α)
    (Γ : Set (zeroMassHyperplane α)) :
    scaledEmpiricalDeviation a μ n ν ∈ Γ ↔
      empiricalDeviation μ ν ∈ Real.sqrt (a n / (n + 1 : ℝ)) • Γ := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let s : ℝ := Real.sqrt ((n + 1 : ℝ) / a n)
  let t : ℝ := Real.sqrt (a n / (n + 1 : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hn ha)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos ha hn)
  have hst : s * t = 1 := by
    dsimp only [s, t]
    rw [← Real.sqrt_mul (div_nonneg hn.le ha.le)]
    rw [show ((n + 1 : ℝ) / a n) * (a n / (n + 1 : ℝ)) = 1 from by field_simp [hn.ne', ha.ne'],
      Real.sqrt_one]
  have hts : t * s = 1 := mul_comm s t ▸ hst
  constructor
  · intro h
    refine ⟨scaledEmpiricalDeviation a μ n ν, h, ?_⟩
    dsimp only
    rw [scaledEmpiricalDeviation_def, smul_smul, hts, one_smul]
  · rintro ⟨Δ, hΔ, hEq⟩
    change s • empiricalDeviation μ ν ∈ Γ
    rw [← hEq, smul_smul, hst, one_smul]
    exact hΔ

end EmpiricalDeviation

/-! ### 3. Bridge to Dembo–Zeitouni Theorem 3.7.1 via centered one-hot embedding -/

section OneHotBridge

private def ambToEuclidean (α : Type*) :
    (α → ℝ) ≃L[ℝ] EuclideanSpace ℝ α :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α ↦ ℝ)).symm

variable {α : Type*} [Fintype α] [MeasurableSpace α]

private def oneHot [DecidableEq α] (b : α) : EuclideanSpace ℝ α :=
  EuclideanSpace.single b (1 : ℝ)

omit [MeasurableSpace α] [Fintype α] in
private lemma ambToEuclidean_apply (x : α → ℝ) (b : α) :
    (ambToEuclidean α x) b = x b := rfl

omit [MeasurableSpace α] in
private lemma inner_ambToEuclidean (θ : EuclideanSpace ℝ α) (x : α → ℝ) :
    ⟪θ, ambToEuclidean α x⟫_ℝ = ∑ b : α, θ b * x b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp [ambToEuclidean_apply, mul_comm]

omit [MeasurableSpace α] in
private lemma inner_oneHot [DecidableEq α] (θ : EuclideanSpace ℝ α) (b : α) :
    ⟪θ, oneHot b⟫_ℝ = θ b := by
  have heq : oneHot b = ambToEuclidean α (Pi.single b (1 : ℝ)) := by
    ext c; simp [oneHot, ambToEuclidean_apply, PiLp.single_apply, Pi.single_apply]
  rw [heq, inner_ambToEuclidean]
  rw [Finset.sum_eq_single b (fun c _ hc ↦ by simp [Pi.single_eq_of_ne hc])
    (fun h ↦ absurd (Finset.mem_univ b) h), Pi.single_eq_same, mul_one]

private lemma integral_oneHot [MeasurableSingletonClass α] [DecidableEq α]
    (μ : ProbabilityMeasure α) :
    ∫ y, y ∂((μ : Measure α).map (oneHot : α → EuclideanSpace ℝ α)) =
      ambToEuclidean α (fun b ↦ (μ : Measure α).real {b}) := by
  have hm : Measurable (oneHot : α → EuclideanSpace ℝ α) := measurable_of_countable _
  change ∫ y, id y ∂((μ : Measure α).map oneHot) = _
  rw [integral_map hm.aemeasurable aestronglyMeasurable_id,
    integral_fintype Integrable.of_finite]
  dsimp only [id_eq]
  have hsingle : ∀ c : α, (μ : Measure α).real {c} • oneHot c =
      ambToEuclidean α (Pi.single c ((μ : Measure α).real {c})) := fun c ↦ by
    ext b; simp [oneHot, ambToEuclidean_apply, PiLp.single_apply, Pi.single_apply]
  simp_rw [hsingle, ← map_sum]
  congr 1; ext b; simp [Finset.sum_apply, Pi.single_apply]

private lemma variance_inner_map_oneHot [MeasurableSingletonClass α] [DecidableEq α]
    (μ : ProbabilityMeasure α) (θ : EuclideanSpace ℝ α) :
    Var[fun y : EuclideanSpace ℝ α ↦ ⟪θ, y⟫_ℝ; (μ : Measure α).map oneHot] =
      ∑ b : α, (μ : Measure α).real {b} *
        (θ b - ∑ c : α, (μ : Measure α).real {c} * θ c) ^ 2 := by
  have hm : Measurable (oneHot : α → EuclideanSpace ℝ α) := measurable_of_countable _
  rw [variance_map (by fun_prop) hm.aemeasurable]
  have hcomp : ((fun y : EuclideanSpace ℝ α ↦ ⟪θ, y⟫_ℝ) ∘ oneHot) = fun b ↦ θ b := by
    ext b; exact inner_oneHot θ b
  rw [hcomp, variance_eq_integral (Integrable.of_finite.aemeasurable)]
  have hint : ∫ c : α, θ c ∂(μ : Measure α) = ∑ c : α, (μ : Measure α).real {c} * θ c := by
    simpa [smul_eq_mul] using integral_fintype (μ := (μ : Measure α)) (f := fun c ↦ θ c)
      Integrable.of_finite
  rw [hint]
  simpa [smul_eq_mul] using
    integral_fintype (μ := (μ : Measure α))
      (f := fun b ↦ (θ b - ∑ c : α, (μ : Measure α).real {c} * θ c) ^ 2) Integrable.of_finite

private lemma quadraticRate_map_oneHot_eq_finiteMDPRate [MeasurableSingletonClass α]
    [DecidableEq α] (μ : ProbabilityMeasure α) (Δ : α → ℝ) :
    quadraticRate ((μ : Measure α).map (oneHot : α → EuclideanSpace ℝ α))
        (ambToEuclidean α Δ) =
      finiteMDPRate μ Δ := by
  let law := (μ : Measure α).map (oneHot : α → EuclideanSpace ℝ α)
  let p : α → ℝ := fun b ↦ (μ : Measure α).real {b}
  have hp_sum : ∑ b : α, p b = 1 := by
    change (∑ b ∈ (Finset.univ : Finset α), (μ : Measure α).real {b}) = 1
    rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, measureReal_def]; simp
  by_cases hsum : ∑ b : α, Δ b = 0
  · by_cases hac : ∀ b : α, (μ : Measure α) {b} = 0 → Δ b = 0
    · have hac_real : ∀ b : α, p b = 0 → Δ b = 0 := fun b hb ↦ by
        apply hac b
        by_contra hne
        have hpos : 0 < p b := by
          dsimp only [p]; rw [measureReal_def]
          exact ENNReal.toReal_pos hne (measure_ne_top _ _)
        exact hpos.ne' hb
      rw [finiteMDPRate_of_mem_of_ac (mem_zeroMassHyperplane_iff.mpr hsum) hac]
      let θ₀ : EuclideanSpace ℝ α :=
        ambToEuclidean α (fun b ↦ if p b = 0 then 0 else Δ b / p b)
      have hθ₀_mean : ∑ c : α, p c * θ₀ c = 0 := by
        simp only [θ₀, ambToEuclidean_apply]
        calc ∑ c : α, p c * (if p c = 0 then 0 else Δ c / p c)
            = ∑ c : α, Δ c := Finset.sum_congr rfl fun c _ ↦ by
                by_cases hc : p c = 0
                · simp [hc, hac_real c hc]
                · simp [hc, mul_div_cancel₀]
          _ = 0 := hsum
      have hθ₀_var : Var[fun y : EuclideanSpace ℝ α ↦ ⟪θ₀, y⟫_ℝ; law] =
          2 * localEllipsoidNormSq μ Δ := by
        dsimp only [law]
        rw [variance_inner_map_oneHot]
        change ∑ b : α, p b * (θ₀ b - ∑ c : α, p c * θ₀ c) ^ 2 = _
        rw [hθ₀_mean]
        simp only [sub_zero, localEllipsoidNormSq_def]
        have hsum_eq : ∑ b : α, p b * θ₀ b ^ 2 = ∑ b : α, Δ b ^ 2 / p b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [θ₀, ambToEuclidean_apply]
          by_cases hb : p b = 0
          · simp [hb, hac_real b hb]
          · simp [hb]; field_simp [hb]
        rw [hsum_eq]; ring
      have hθ₀_in : ⟪θ₀, ambToEuclidean α Δ⟫_ℝ = 2 * localEllipsoidNormSq μ Δ := by
        rw [inner_ambToEuclidean, localEllipsoidNormSq_def]
        have hsum_eq : ∑ b : α, θ₀ b * Δ b = ∑ b : α, Δ b ^ 2 / p b := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [θ₀, ambToEuclidean_apply]
          by_cases hb : p b = 0
          · simp [hb, hac_real b hb]
          · simp [hb]; ring
        rw [hsum_eq]; ring
      refine le_antisymm ?_ ?_
      · rw [quadraticRate_def]
        refine iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal ?_
        rw [inner_ambToEuclidean, variance_inner_map_oneHot]
        let mθ : ℝ := ∑ c : α, p c * θ c
        have hinner_shift : ∑ b : α, θ b * Δ b = ∑ b : α, (θ b - mθ) * Δ b := by
          have : ∑ b : α, (θ b - mθ) * Δ b = ∑ b : α, θ b * Δ b - mθ * ∑ b : α, Δ b := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [this, hsum, mul_zero, sub_zero]
        have hidentity : ∑ b : α, (θ b - mθ) * Δ b - (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ) ^ 2 =
            localEllipsoidNormSq μ Δ -
              (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ - θ₀ b) ^ 2 := by
          rw [localEllipsoidNormSq_def]
          have hterm : ∀ b : α,
              (θ b - mθ) * Δ b - (1 / 2 : ℝ) * (p b * (θ b - mθ) ^ 2) =
                (1 / 2 : ℝ) * (Δ b ^ 2 / p b) -
                  (1 / 2 : ℝ) * (p b * (θ b - mθ - θ₀ b) ^ 2) := fun b ↦ by
            dsimp only [θ₀, ambToEuclidean_apply]
            by_cases hb : p b = 0
            · simp [hb, hac_real b hb]
            · simp [hb]; field_simp [hb]; ring
          calc ∑ b : α, (θ b - mθ) * Δ b - (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ) ^ 2
              = ∑ b : α, ((θ b - mθ) * Δ b - (1 / 2 : ℝ) * (p b * (θ b - mθ) ^ 2)) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            _ = ∑ b : α, ((1 / 2 : ℝ) * (Δ b ^ 2 / p b) -
                  (1 / 2 : ℝ) * (p b * (θ b - mθ - θ₀ b) ^ 2)) :=
                Finset.sum_congr rfl fun b _ ↦ hterm b
            _ = (1 / 2 : ℝ) * ∑ b : α, Δ b ^ 2 / p b -
                  (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ - θ₀ b) ^ 2 := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ - θ₀ b) ^ 2 :=
          mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        change ∑ b : α, θ b * Δ b - (1 / 2 : ℝ) * ∑ b : α, p b * (θ b - mθ) ^ 2 ≤ _
        rw [hinner_shift, hidentity]
        linarith
      · refine le_trans ?_ (le_quadraticRate law θ₀ (ambToEuclidean α Δ))
        rw [hθ₀_in, hθ₀_var]
        exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · push Not at hac
      obtain ⟨b₀, hb₀_zero, hb₀_ne⟩ := hac
      rw [finiteMDPRate_eq_top_of_zero_atom hb₀_zero hb₀_ne]
      by_contra! hne
      have hlt_top : quadraticRate law (ambToEuclidean α Δ) < ⊤ := lt_top_iff_ne_top.mpr hne
      let M : ℝ≥0 := (quadraticRate law (ambToEuclidean α Δ)).toNNReal
      let t : ℝ := ((M : ℝ) + 1) / Δ b₀
      let θ : EuclideanSpace ℝ α := t • oneHot b₀
      have hvar0 : Var[fun y : EuclideanSpace ℝ α ↦ ⟪θ, y⟫_ℝ; law] = 0 := by
        dsimp only [law]; rw [variance_inner_map_oneHot]
        have hp0 : p b₀ = 0 := by simp [p, measureReal_def, hb₀_zero]
        have hmean0 : ∑ c : α, p c * θ c = 0 := Finset.sum_eq_zero fun c _ ↦ by
          by_cases hc : c = b₀
          · subst hc; simp [hp0]
          · simp [θ, oneHot, hc]
        change ∑ b : α, p b * (θ b - ∑ c : α, p c * θ c) ^ 2 = 0
        rw [hmean0]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        by_cases hb : b = b₀
        · subst hb; simp [hp0]
        · simp [θ, oneHot, hb]
      have hle := le_quadraticRate law θ (ambToEuclidean α Δ)
      have hinner : ⟪θ, ambToEuclidean α Δ⟫_ℝ = (M : ℝ) + 1 := by
        rw [inner_smul_left, conj_trivial, inner_ambToEuclidean]
        have hsum1 : ∑ b : α, oneHot b₀ b * Δ b = Δ b₀ := by
          simp [oneHot, PiLp.single_apply]
        rw [hsum1, div_mul_cancel₀ _ hb₀_ne]
      rw [hvar0, mul_zero, sub_zero, hinner, ← ENNReal.coe_toNNReal hlt_top.ne] at hle
      have hle_real := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hle
      simp only [ENNReal.coe_toReal] at hle_real
      linarith
  · rw [finiteMDPRate_eq_top_of_sum_ne_zero (mem_zeroMassHyperplane_iff.not.mpr hsum)]
    by_contra! hne
    have hlt_top : quadraticRate law (ambToEuclidean α Δ) < ⊤ := lt_top_iff_ne_top.mpr hne
    let M : ℝ≥0 := (quadraticRate law (ambToEuclidean α Δ)).toNNReal
    let t : ℝ := ((M : ℝ) + 1) / ∑ b : α, Δ b
    let θ : EuclideanSpace ℝ α := t • ambToEuclidean α (fun _ ↦ (1 : ℝ))
    have hvar0 : Var[fun y : EuclideanSpace ℝ α ↦ ⟪θ, y⟫_ℝ; law] = 0 := by
      dsimp only [law]; rw [variance_inner_map_oneHot]
      have hmean_t : ∑ c : α, p c * θ c = t := by
        simp only [θ, PiLp.smul_apply, smul_eq_mul, ambToEuclidean_apply, mul_one,
          ← Finset.sum_mul, hp_sum, one_mul]
      change ∑ b : α, p b * (θ b - ∑ c : α, p c * θ c) ^ 2 = 0
      rw [hmean_t]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [θ, ambToEuclidean_apply]
    have hle := le_quadraticRate law θ (ambToEuclidean α Δ)
    have hinner : ⟪θ, ambToEuclidean α Δ⟫_ℝ = (M : ℝ) + 1 := by
      rw [inner_ambToEuclidean]
      have hsum1 : ∑ b : α, θ b * Δ b = t * ∑ b : α, Δ b := by
        simp [θ, ambToEuclidean_apply, Finset.mul_sum]
      rw [hsum1, div_mul_cancel₀ _ hsum]
    rw [hvar0, mul_zero, sub_zero, hinner, ← ENNReal.coe_toNNReal hlt_top.ne] at hle
    have hle_real := (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mp hle
    simp only [ENNReal.coe_toReal] at hle_real
    linarith

omit [Fintype α] in
private lemma empiricalMeasureOfFintype_real_singleton [MeasurableSingletonClass α]
    [DecidableEq α] {n : ℕ} (x : Fin (n + 1) → α) (b : α) :
    (empiricalMeasureOfFintype x : Measure α).real {b} =
      ((n + 1 : ℝ))⁻¹ * ∑ i : Fin (n + 1), if x i = b then (1 : ℝ) else 0 := by
  rw [measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton b),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_add, Nat.cast_one, ENNReal.toReal_sum]
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : x i = b <;> simp [h]
  · intro i _; by_cases h : x i ∈ ({b} : Set α) <;> simp [h]

private lemma ambToEuclidean_scaledEmpiricalDeviation_eq [MeasurableSingletonClass α]
    [DecidableEq α] (a : ℕ → ℝ) (μ : ProbabilityMeasure α) (n : ℕ) (x : Fin (n + 1) → α) :
    ambToEuclidean α (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ) =
      scaledSampleMean a n (fun i : Fin (n + 1) ↦
        oneHot (x i) - ambToEuclidean α (fun b ↦ (μ : Measure α).real {b})) := by
  let p : EuclideanSpace ℝ α := ambToEuclidean α (fun b ↦ (μ : Measure α).real {b})
  have hsum_eq : ∑ i : Fin (n + 1), (oneHot (x i) - p) =
      ambToEuclidean α (fun b ↦ (∑ i : Fin (n + 1), if x i = b then (1 : ℝ) else 0) -
        ((n + 1 : ℝ) * (μ : Measure α).real {b})) := by
    have hsingle : ∀ i : Fin (n + 1),
        oneHot (x i) - p =
          ambToEuclidean α ((Pi.single (x i) (1 : ℝ) : α → ℝ) - fun b ↦ (μ : Measure α).real {b}) :=
      fun i ↦ by rw [map_sub]; congr 1
    simp_rw [hsingle, ← map_sum]
    congr 1; ext b
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Pi.single_apply, eq_comm]
  rw [scaledSampleMean_def, hsum_eq, ← map_smul, ← map_smul]
  congr 1; ext b
  rw [scaledEmpiricalDeviation_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    empiricalMeasureOfFintype_real_singleton]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hn]

omit [Fintype α] in
private lemma empiricalMeasure_eq_empiricalMeasureOfFintype (x : ℕ → α) (n : ℕ) :
    empiricalMeasure x n = empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) :=
  ProbabilityMeasure.toMeasure_injective <| by
    rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range
      (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (x i)) (n + 1)).symm

end OneHotBridge

/-! ### 4. Finite-Alphabet Moderate Deviation Principle -/

section FiniteAlphabetMDP

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Ambient `α → ℝ` Moderate Deviation Principle for the product measure on `Fin (n + 1) → α`. -/
theorem hasLDP_scaledEmpiricalDeviation_amb_pi (μ : ProbabilityMeasure α) {a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ)))
      (finiteMDPRate μ) := by
  classical
  let law : Measure (EuclideanSpace ℝ α) := (μ : Measure α).map (oneHot : α → EuclideanSpace ℝ α)
  have hm_oneHot : Measurable (oneHot : α → EuclideanSpace ℝ α) := measurable_of_countable _
  have hprob_law : IsProbabilityMeasure law :=
    (Measure.isProbabilityMeasure_map_iff hm_oneHot.aemeasurable).mpr inferInstance
  have h0_law : (0 : EuclideanSpace ℝ α) ∈
      interior {θ : EuclideanSpace ℝ α | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) law} := by
    have huniv : {θ : EuclideanSpace ℝ α | Integrable (fun y ↦ Real.exp ⟪θ, y⟫_ℝ) law} = univ := by
      refine eq_univ_of_forall fun θ ↦ ?_
      dsimp only [mem_ofPred_eq, law]
      rw [integrable_map_measure (g := fun y : EuclideanSpace ℝ α ↦ Real.exp ⟪θ, y⟫_ℝ)
        (Real.continuous_exp.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
        hm_oneHot.aemeasurable]
      exact Integrable.of_finite
    simp [huniv]
  have hLDP_euc := hasLDP_scaledSampleMean_sub_integral h0_law ha_top ha_div
  have hpi_map : ∀ n : ℕ,
      (Measure.pi fun _ : Fin (n + 1) ↦ law).map
          (fun x ↦ scaledSampleMean a n (fun i ↦ x i - ∫ y, y ∂law)) =
        ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
          (fun x ↦ (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ))).map
          (ambToEuclidean α) := fun n ↦ by
    have hm_pi : Measurable (fun x : Fin (n + 1) → α ↦ fun i : Fin (n + 1) ↦ oneHot (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hm_oneHot.comp (measurable_pi_apply i)
    have hpi_oneHot :
        (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map (fun x i ↦ oneHot (x i)) =
          Measure.pi fun _ : Fin (n + 1) ↦ law := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hm_pi (MeasurableSet.univ_pi hs)]
      have hpre : (fun x : Fin (n + 1) → α ↦ fun i ↦ oneHot (x i)) ⁻¹' Set.univ.pi s =
          Set.univ.pi (fun i ↦ oneHot ⁻¹' s i) := by
        ext x; simp
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Measure.map_apply hm_oneHot (hs i)]
    have hm_left : Measurable (fun x : Fin (n + 1) → EuclideanSpace ℝ α ↦
        scaledSampleMean a n (fun i ↦ x i - ∫ y, y ∂law)) :=
      (measurable_scaledSampleMean a n).comp (by fun_prop)
    have hm_dev : Measurable (fun x : Fin (n + 1) → α ↦
        (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ)) :=
      measurable_subtype_coe.comp
        ((measurable_scaledEmpiricalDeviation a μ n).comp measurable_empiricalMeasureOfFintype)
    rw [← hpi_oneHot, Measure.map_map hm_left hm_pi,
      Measure.map_map (ambToEuclidean α).continuous.measurable hm_dev]
    congr 1; ext x
    dsimp only [Function.comp_def]
    rw [ambToEuclidean_scaledEmpiricalDeviation_eq, integral_oneHot]
  have hLDP_amb_push : HasLDP atTop (invSpeed a)
      (fun n ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ))).map
        (ambToEuclidean α))
      (quadraticRate law) := by
    simpa only [hpi_map] using hLDP_euc
  have hLDP_amb := hLDP_amb_push.of_isClosedEmbedding_map
    (ambToEuclidean α).toHomeomorph.isClosedEmbedding
    (ambToEuclidean α).continuous.measurable
    fun y hy ↦ absurd ((ambToEuclidean α).surjective y) hy
  have hrate_eq : (quadraticRate law ∘ (ambToEuclidean α).toHomeomorph) = finiteMDPRate μ := by
    ext Δ; exact quadraticRate_map_oneHot_eq_finiteMDPRate μ Δ
  rwa [hrate_eq] at hLDP_amb

/-- Ambient `α → ℝ` Moderate Deviation Principle for an i.i.d. sequence `X : ℕ → Ω → α`. -/
theorem hasLDP_scaledEmpiricalDeviation_amb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ P.map (fun ω ↦
        (scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n) : α → ℝ)))
      (finiteMDPRate μ) := by
  have hpi : ∀ n : ℕ, P.map (fun ω (i : Fin (n + 1)) ↦ X i ω) =
      Measure.pi (fun _ : Fin (n + 1) ↦ (μ : Measure α)) := fun n ↦ by
    have hind_fin : iIndepFun (fun i : Fin (n + 1) ↦ X i) P :=
      hind.precomp Fin.val_injective
    have hm_fin : ∀ i : Fin (n + 1), AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
    have hpi' := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map hm_fin).mp hind_fin
    refine hpi'.trans ?_
    congr 1; funext i; exact (hX i).map_eq
  have hmap : ∀ n : ℕ,
      P.map (fun ω ↦
        (scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n) : α → ℝ)) =
        (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
          (fun x ↦ (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ)) :=
    fun n ↦ by
      simp_rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
      have hg : Measurable (fun x : Fin (n + 1) → α ↦
          (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ)) :=
        measurable_subtype_coe.comp
          ((measurable_scaledEmpiricalDeviation a μ n).comp measurable_empiricalMeasureOfFintype)
      have hf : AEMeasurable (fun ω (i : Fin (n + 1)) ↦ X i ω) P :=
        AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable
      rw [← hpi n, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf]
      rfl
  simpa only [hmap] using hasLDP_scaledEmpiricalDeviation_amb_pi μ ha_top ha_div

/-- Hyperplane Moderate Deviation Principle for `scaledEmpiricalDeviation` under product
measures. -/
theorem hasLDP_scaledEmpiricalDeviation_pi (μ : ProbabilityMeasure α) {a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x)))
      (fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ) := by
  have hLDP_amb := hasLDP_scaledEmpiricalDeviation_amb_pi μ ha_top ha_div
  have hm_dev : ∀ n : ℕ, Measurable (fun x : Fin (n + 1) → α ↦
      scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x)) := fun n ↦
    (measurable_scaledEmpiricalDeviation a μ n).comp measurable_empiricalMeasureOfFintype
  have hmap_coe : ∀ n : ℕ,
      ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x))).map Subtype.val =
        (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
          (fun x ↦ (scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x) : α → ℝ)) :=
    fun n ↦ Measure.map_map measurable_subtype_coe (hm_dev n)
  have hLDP_push : HasLDP atTop (invSpeed a)
      (fun n ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x))).map Subtype.val)
      (finiteMDPRate μ) := by
    simpa only [hmap_coe] using hLDP_amb
  exact hLDP_push.of_isClosedEmbedding_map isClosedEmbedding_zeroMassHyperplane_coe
    measurable_subtype_coe fun Δ hΔ ↦
      finiteMDPRate_eq_top_of_sum_ne_zero fun hmem ↦ hΔ ⟨⟨Δ, hmem⟩, rfl⟩

/-- **Finite-Alphabet Moderate Deviation Principle**:
for any i.i.d. sequence `X : ℕ → Ω → α` with law `μ : ProbabilityMeasure α` on a finite
measurable space with measurable singletons, and any speed `a n → +∞` with `a n / (n + 1) → 0`,
`scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n)` satisfies a full LDP on
`zeroMassHyperplane α` at speed `invSpeed a` with good rate function `finiteMDPRate μ`. -/
theorem hasLDP_scaledEmpiricalDeviation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ P.map (fun ω ↦
        scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n)))
      (fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ) := by
  have hLDP_amb := hasLDP_scaledEmpiricalDeviation_amb hind hX ha_top ha_div
  have hmap_coe : ∀ n : ℕ,
      (P.map (fun ω ↦ scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n))).map
          Subtype.val =
        P.map (fun ω ↦
          (scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n) : α → ℝ)) :=
    fun n ↦ by
      simp_rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
      have hg : Measurable (fun x : Fin (n + 1) → α ↦
          scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x)) :=
        (measurable_scaledEmpiricalDeviation a μ n).comp measurable_empiricalMeasureOfFintype
      have hf : AEMeasurable (fun ω ↦ scaledEmpiricalDeviation a μ n
          (empiricalMeasureOfFintype fun i : Fin (n + 1) ↦ X i ω)) P :=
        hg.comp_aemeasurable (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
      rw [AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hf]
      rfl
  have hLDP_push : HasLDP atTop (invSpeed a)
      (fun n ↦ (P.map (fun ω ↦
        scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n))).map Subtype.val)
      (finiteMDPRate μ) := by
    simpa only [hmap_coe] using hLDP_amb
  exact hLDP_push.of_isClosedEmbedding_map isClosedEmbedding_zeroMassHyperplane_coe
    measurable_subtype_coe fun Δ hΔ ↦
      finiteMDPRate_eq_top_of_sum_ne_zero fun hmem ↦ hΔ ⟨⟨Δ, hmem⟩, rfl⟩

/-- Full-support product-measure Finite-Alphabet MDP with rate
`ENNReal.ofReal (localEllipsoidNormSq μ Δ)`. -/
theorem hasLDP_scaledEmpiricalDeviation_pi_of_pos {μ : ProbabilityMeasure α}
    (hpos : ∀ b : α, 0 < (μ : Measure α) {b}) {a : ℕ → ℝ}
    (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) ↦ (μ : Measure α)).map
        (fun x ↦ scaledEmpiricalDeviation a μ n (empiricalMeasureOfFintype x)))
      (fun Δ : zeroMassHyperplane α ↦ ENNReal.ofReal (localEllipsoidNormSq μ Δ)) := by
  have hrate : (fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ) =
      fun Δ : zeroMassHyperplane α ↦ ENNReal.ofReal (localEllipsoidNormSq μ Δ) := by
    ext Δ; exact finiteMDPRate_of_pos hpos Δ.2
  simpa only [hrate] using hasLDP_scaledEmpiricalDeviation_pi μ ha_top ha_div

/-- Full-support i.i.d. Finite-Alphabet MDP with rate
`ENNReal.ofReal (localEllipsoidNormSq μ Δ)`. -/
theorem hasLDP_scaledEmpiricalDeviation_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {μ : ProbabilityMeasure α}
    (hpos : ∀ b : α, 0 < (μ : Measure α) {b})
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0)) :
    HasLDP atTop (invSpeed a)
      (fun n ↦ P.map (fun ω ↦
        scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n)))
      (fun Δ : zeroMassHyperplane α ↦ ENNReal.ofReal (localEllipsoidNormSq μ Δ)) := by
  have hrate : (fun Δ : zeroMassHyperplane α ↦ finiteMDPRate μ Δ) =
      fun Δ : zeroMassHyperplane α ↦ ENNReal.ofReal (localEllipsoidNormSq μ Δ) := by
    ext Δ; exact finiteMDPRate_of_pos hpos Δ.2
  simpa only [hrate] using hasLDP_scaledEmpiricalDeviation hind hX ha_top ha_div

/-- **Arbitrary-set dilation sandwich**:
for every (not necessarily measurable) subset `Γ : Set (zeroMassHyperplane α)`, the rescaled
empirical deviation event
`empiricalDeviation μ (empiricalMeasure (fun k ↦ X k ω) n) ∈ Real.sqrt (a n / (n + 1)) • Γ`
satisfies the exact `interior`/`closure` moderate deviation sandwich bounds. -/
theorem liminf_and_limsup_empiricalDeviation_dilation_of_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {μ : ProbabilityMeasure α} (hpos : ∀ b : α, 0 < (μ : Measure α) {b})
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (μ : Measure α) P)
    {a : ℕ → ℝ} (ha_top : Tendsto a atTop atTop)
    (ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0))
    (Γ : Set (zeroMassHyperplane α)) :
    -(↑(⨅ Δ ∈ interior Γ, ENNReal.ofReal (localEllipsoidNormSq μ Δ)) : EReal) ≤
        liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
          ENNReal.log (P {ω | empiricalDeviation μ (empiricalMeasure (fun k ↦ X k ω) n) ∈
            Real.sqrt (a n / (n + 1 : ℝ)) • Γ})) atTop ∧
      limsup (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
          ENNReal.log (P {ω | empiricalDeviation μ (empiricalMeasure (fun k ↦ X k ω) n) ∈
            Real.sqrt (a n / (n + 1 : ℝ)) • Γ})) atTop ≤
        -(↑(⨅ Δ ∈ closure Γ, ENNReal.ofReal (localEllipsoidNormSq μ Δ)) : EReal) := by
  have hLDP := hasLDP_scaledEmpiricalDeviation_of_pos hpos hind hX ha_top ha_div
  have ha_pos : ∀ᶠ n in atTop, 0 < a n := ha_top.eventually_gt_atTop 0
  have hae : ∀ n : ℕ, AEMeasurable (fun ω ↦
      scaledEmpiricalDeviation a μ n (empiricalMeasure (fun k ↦ X k ω) n)) P := fun n ↦ by
    simp_rw [empiricalMeasure_eq_empiricalMeasureOfFintype]
    exact ((measurable_scaledEmpiricalDeviation a μ n).comp
      measurable_empiricalMeasureOfFintype).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ (hX i).aemeasurable)
  have hspd_nn : ∀ n : ℕ, (0 : EReal) ≤ ((invSpeed a n : ℝ) : EReal) := fun n ↦
    EReal.coe_nonneg.mpr (invSpeed a n).coe_nonneg
  have hlb := hLDP.lower_bound (interior Γ) isOpen_interior
  have hub := hLDP.upper_bound (closure Γ) isClosed_closure
  constructor
  · refine hlb.trans (liminf_le_liminf ?_)
    filter_upwards [ha_pos] with n hn_pos
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) (hspd_nn n)
    rw [Measure.map_apply_of_aemeasurable (hae n) isOpen_interior.measurableSet]
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, ← scaledEmpiricalDeviation_mem_iff_mem_sqrt_smul hn_pos]
    exact interior_subset hω
  · refine (limsup_le_limsup ?_).trans hub
    filter_upwards [ha_pos] with n hn_pos
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_) (hspd_nn n)
    rw [Measure.map_apply_of_aemeasurable (hae n) isClosed_closure.measurableSet]
    refine measure_mono fun ω hω ↦ ?_
    rw [Set.mem_ofPred_eq, ← scaledEmpiricalDeviation_mem_iff_mem_sqrt_smul hn_pos] at hω
    exact subset_closure hω

end FiniteAlphabetMDP

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Closed-form local ellipsoidal norm for a fair Bernoulli measure on `Bool`:
`localEllipsoidNormSq (boolBernoulliProbMeasure (1 / 2)) Δ = 2 * (Δ true) ^ 2` for every
`Δ ∈ zeroMassHyperplane Bool`. -/
theorem localEllipsoidNormSq_fairBool (Δ : zeroMassHyperplane Bool) :
    localEllipsoidNormSq (boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩) Δ =
      2 * ((Δ : Bool → ℝ) true) ^ 2 := by
  let μ₀ := boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩
  have hsum : (Δ : Bool → ℝ) true + (Δ : Bool → ℝ) false = 0 := by
    simpa [Fintype.sum_bool] using mem_zeroMassHyperplane_iff.mp Δ.2
  have hfalse : (Δ : Bool → ℝ) false = -((Δ : Bool → ℝ) true) := by linarith
  have hμt : (μ₀ : Measure Bool).real {true} = 1 / 2 := boolBernoulliProbMeasure_real_true _
  have hμf : (μ₀ : Measure Bool).real {false} = 1 / 2 := by
    rw [boolBernoulliProbMeasure_real_false]; norm_num
  rw [localEllipsoidNormSq_def, Fintype.sum_bool]
  change (1 / 2 : ℝ) * (((Δ : Bool → ℝ) true) ^ 2 / (μ₀ : Measure Bool).real {true} +
    ((Δ : Bool → ℝ) false) ^ 2 / (μ₀ : Measure Bool).real {false}) = _
  rw [hμt, hμf, hfalse, neg_sq]; ring

/-- Positive domain-authentic witness on `[Nontrivial Bool]`: empirical deviations from a fair
Bernoulli measure at speed `a n = Real.sqrt (n + 1)` satisfy the Finite-Alphabet MDP with rate
`ENNReal.ofReal (2 * (Δ true) ^ 2)`. -/
theorem hasLDP_scaledEmpiricalDeviation_fairBool :
    let μ₀ : ProbabilityMeasure Bool :=
      boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩
    let a : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1 : ℝ)
    HasLDP atTop (invSpeed a)
      (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)).map
        (fun ω ↦ scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n)))
      (fun Δ : zeroMassHyperplane Bool ↦ ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2)) := by
  intro μ₀ a
  have hpos : ∀ b : Bool, 0 < (μ₀ : Measure Bool) {b} := fun b ↦ by
    have hreal : 0 < (μ₀ : Measure Bool).real {b} := by
      cases b
      · rw [boolBernoulliProbMeasure_real_false]; norm_num
      · rw [boolBernoulliProbMeasure_real_true]; norm_num
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  have ha_top : Tendsto a atTop atTop :=
    tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) |>.congr fun n ↦
        (Real.sqrt_eq_rpow (n + 1 : ℝ)).symm
  have ha_div : Tendsto (fun n : ℕ ↦ a n / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ha_top
    refine hinv.congr fun n ↦ ?_
    have hn : (0 : ℝ) < n + 1 := by positivity
    dsimp only [a]
    rw [inv_eq_one_div, div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' hn.ne',
      one_mul, Real.mul_self_sqrt hn.le]
  have hLDP := hasLDP_scaledEmpiricalDeviation_of_pos hpos
    (P := Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)) (X := fun k ω ↦ ω k)
    (iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ₀ : Measure Bool)) k).hasLaw)
    ha_top ha_div
  convert hLDP using 1
  ext Δ; exact congrArg ENNReal.ofReal (localEllipsoidNormSq_fairBool Δ).symm

/-- Negative speed-ratio witness: at `a n = n + 1` (`a n → +∞` holds, `a n / (n + 1) → 1 ≠ 0`),
the open-set MDP lower bound for `G := {Δ | 1 / 2 < (Δ : Bool → ℝ) true}` fails strictly (`⊥`
versus `-(1 / 2 : EReal)`). -/
theorem not_mdp_rate_at_linear_speed_fairBool :
    let μ₀ : ProbabilityMeasure Bool :=
      boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩
    let a : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)
    let G : Set (zeroMassHyperplane Bool) := {Δ | (1 / 2 : ℝ) < (Δ : Bool → ℝ) true}
    IsOpen G ∧
      -(↑(⨅ Δ ∈ G, ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2)) : EReal) = -(1 / 2 : EReal) ∧
      liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
        ENNReal.log (((Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)).map
          (fun ω ↦ scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n))) G))
        atTop < -(1 / 2 : EReal) := by
  intro μ₀ a G
  have hG : IsOpen G :=
    isOpen_lt continuous_const ((continuous_apply true).comp continuous_subtype_val)
  have hinf : ⨅ Δ ∈ G, ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2) = ENNReal.ofReal (1 / 2) := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      let L : ℝ≥0∞ := ⨅ Δ ∈ G, ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2)
      have hL_le2 : L ≤ ENNReal.ofReal 2 := by
        let Δ₁ : zeroMassHyperplane Bool :=
          ⟨fun b ↦ if b then 1 else -1, by rw [mem_zeroMassHyperplane_iff, Fintype.sum_bool]; simp⟩
        exact (iInf₂_le Δ₁ (by simp [G, Δ₁]; norm_num : Δ₁ ∈ G)).trans (by simp [Δ₁])
      have hL_ne_top : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le2
      have hlt' : ENNReal.ofReal (1 / 2) < L := hlt
      have hL_pos : 0 < L := lt_of_le_of_lt (by positivity) hlt'
      have hlt_real : 1 / 2 < L.toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hL_pos.ne' hL_ne_top),
          ENNReal.ofReal_toReal hL_ne_top]
        exact hlt'
      let δ : ℝ := min (1 / 4) ((L.toReal - 1 / 2) / 4)
      have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
      let Δ : zeroMassHyperplane Bool :=
        ⟨fun b ↦ if b then (1 / 2 + δ) else -(1 / 2 + δ), by
          rw [mem_zeroMassHyperplane_iff, Fintype.sum_bool]; simp⟩
      have hΔ : Δ ∈ G := by simp [G, Δ]; linarith
      have hle_L : L ≤ ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2) := iInf₂_le Δ hΔ
      have hval : 2 * ((Δ : Bool → ℝ) true) ^ 2 < L.toReal := by
        have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
        have hδ2 : δ ≤ (L.toReal - 1 / 2) / 4 := min_le_right _ _
        change 2 * (1 / 2 + δ) ^ 2 < L.toReal
        nlinarith
      have hlt_L : ENNReal.ofReal (2 * ((Δ : Bool → ℝ) true) ^ 2) < L := by
        rw [← ENNReal.ofReal_toReal hL_ne_top]
        exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hL_pos.ne' hL_ne_top) |>.mpr hval
      exact (lt_of_le_of_lt hle_L hlt_L).false
    · refine le_iInf₂ fun Δ hΔ ↦ ENNReal.ofReal_le_ofReal ?_
      have hlt : (1 / 2 : ℝ) < (Δ : Bool → ℝ) true := hΔ
      nlinarith
  have hzero : ∀ n : ℕ,
      ((Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)).map
        (fun ω ↦ scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n))) G = 0 :=
    fun n ↦ by
      have hm_map : Measurable (fun ω : ℕ → Bool ↦
          scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n)) :=
        (measurable_scaledEmpiricalDeviation a μ₀ n).comp
          (measurable_empiricalMeasure n fun i _ ↦ measurable_pi_apply i)
      rw [Measure.map_apply hm_map hG.measurableSet]
      have hemp : (fun ω : ℕ → Bool ↦
          scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n)) ⁻¹' G = ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have hlt : (1 / 2 : ℝ) < (scaledEmpiricalDeviation a μ₀ n
            (empiricalMeasure (fun k ↦ ω k) n) : Bool → ℝ) true := hmem
        have hn_pos : (0 : ℝ) < n + 1 := by positivity
        rw [scaledEmpiricalDeviation_apply, show (n + 1 : ℝ) / a n = 1 by
          simp [a, div_self hn_pos.ne'], Real.sqrt_one, one_mul,
          boolBernoulliProbMeasure_real_true] at hlt
        have hle1 : (empiricalMeasure (fun k ↦ ω k) n : Measure Bool).real {true} ≤ 1 := by
          rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
          exact_mod_cast (empiricalMeasure (fun k ↦ ω k) n).apply_le_one {true}
        linarith
      rw [hemp, measure_empty]
  have hlim_bot : liminf (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
      ENNReal.log (((Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)).map
        (fun ω ↦ scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n))) G))
      atTop = ⊥ := by
    have hconst : (fun n : ℕ ↦ ((invSpeed a n : ℝ) : EReal) *
        ENNReal.log (((Measure.infinitePi fun _ : ℕ ↦ (μ₀ : Measure Bool)).map
          (fun ω ↦ scaledEmpiricalDeviation a μ₀ n (empiricalMeasure (fun k ↦ ω k) n))) G)) =
        fun _ ↦ (⊥ : EReal) := by
      ext n
      have hpos_a : 0 < a n := by dsimp only [a]; positivity
      have hpos_inv : (0 : ℝ) < invSpeed a n := invSpeed_pos hpos_a
      rw [hzero n, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr hpos_inv)]
    rw [hconst, liminf_const]
  refine ⟨hG, ?_, ?_⟩
  · rw [hinf, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num)]
    simp only [one_div, EReal.coe_inv]
    rfl
  · rw [hlim_bot]; exact EReal.bot_lt_coe _

/-- Negative off-hyperplane and null-atom witnesses for `finiteMDPRate`. -/
theorem finiteMDPRate_off_hyperplane_and_zero_atom :
    let μ₀ : ProbabilityMeasure Bool :=
      boolBernoulliProbMeasure ⟨1 / 2, by norm_num, by norm_num⟩
    let δFalse : ProbabilityMeasure Bool := boolBernoulliProbMeasure 0
    finiteMDPRate μ₀ (fun _ : Bool ↦ (1 : ℝ)) = ∞ ∧
      finiteMDPRate δFalse (fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ)) = ∞ := by
  intro μ₀ δFalse
  refine ⟨finiteMDPRate_eq_top_of_sum_ne_zero (by simp [mem_zeroMassHyperplane_iff]), ?_⟩
  have h0 : (δFalse : Measure Bool) {true} = 0 := by
    have hr : (δFalse : Measure Bool).real {true} = 0 := by
      dsimp only [δFalse]; rw [boolBernoulliProbMeasure_real_true]; simp
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hr, ENNReal.ofReal_zero]
  exact finiteMDPRate_eq_top_of_zero_atom h0 (by norm_num)

end Witnesses

end ProbabilityTheory
