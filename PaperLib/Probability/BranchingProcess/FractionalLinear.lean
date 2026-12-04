module

public import PaperLib.Probability.BranchingProcess.Extinction
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Zero.Hurdle

/-!
# Fractional Linear Offspring Laws and Extinction Uniqueness

This file develops the fractional linear (zero-modified geometric) family of discrete probability
distributions on `ℕ` together with a general fixed-point uniqueness theorem for Galton–Watson
extinction probabilities:

1. **Fractional linear weights and measures**:
   `PaperLib.ProbabilityTheory.fractionalLinearWeightReal`,
   `PaperLib.ProbabilityTheory.fractionalLinearWeight`, and
   `PaperLib.ProbabilityTheory.fractionalLinearMeasure` on the valid parameter rectangle
   $0 \le p_0 \le 1$, $0 \le \rho < 1$, explicitly totalized to `0` outside, together with
   singleton masses, exact support, boundary realizations ($\delta_0$ at $p_0 = 1$ and
   $p_0 \delta_0 + (1 - p_0) \delta_1$ at $\rho = 0$), and exact equivalence with TauCeti's
   zero-hurdle geometric laws when $0 < \rho < 1$.
2. **Generating functions, moments, and criticality**: exact convergence domain $|\rho t| < 1$ and
   Möbius closed form $(p_0 + (1 - p_0 - \rho) t) / (1 - \rho t)$, finite offspring mean
   $(1 - p_0) / (1 - \rho)$, and sharp characterizations of subcritical ($\rho < p_0$), critical
   ($p_0 = \rho$), and supercritical ($p_0 < \rho$) offspring regimes.
3. **Extinction uniqueness and closed-form extinction**: general uniqueness of generating-function
   fixed points in $[0, 1)$ whenever some $k \ge 2$ carries positive mass (in particular for every
   supercritical law), and exact closed-form `ProbabilityTheory.gwExtinctionProb` and
   `ProbabilityTheory.gwSurvivalProb` across all fractional linear parameters, together with
   non-vacuity and boundary witnesses.

## Main declarations

- `PaperLib.ProbabilityTheory.fractionalLinearWeightReal`,
  `PaperLib.ProbabilityTheory.fractionalLinearWeight`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure`: fractional linear weights and measure on
  `ℕ`.
- `PaperLib.ProbabilityTheory.fractionalLinearMeasure_eq_zero_of_invalid`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_fractionalLinearMeasure`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_singleton`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_real_singleton`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_singleton_ne_zero_iff`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_one_left`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_zero_right`,
  `PaperLib.ProbabilityTheory.fractionalLinearMeasure_eq_atomMixture_geometricMeasure`: basic
  measure API and zero-hurdle geometric equivalence.
- `PaperLib.ProbabilityTheory.integrable_pow_fractionalLinearMeasure_iff`,
  `PaperLib.ProbabilityTheory.pgf_fractionalLinearMeasure`,
  `PaperLib.ProbabilityTheory.pgf_fractionalLinearMeasure_eq_add`: probability generating function
  and exact convergence domain.
- `PaperLib.ProbabilityTheory.hasFiniteOffspringMean_fractionalLinearMeasure`,
  `PaperLib.ProbabilityTheory.offspringMean_fractionalLinearMeasure`,
  `PaperLib.ProbabilityTheory.isSubcriticalOffspring_fractionalLinearMeasure_iff`,
  `PaperLib.ProbabilityTheory.isCriticalOffspring_fractionalLinearMeasure_iff`,
  `PaperLib.ProbabilityTheory.isSupercriticalOffspring_fractionalLinearMeasure_iff`: offspring mean
  and criticality classification.
- `PaperLib.ProbabilityTheory.gwExtinctionProb_eq_of_pgf_eq_self`,
  `PaperLib.ProbabilityTheory.gwExtinctionProb_eq_of_isSupercriticalOffspring`,
  `PaperLib.ProbabilityTheory.gwExtinctionProb_fractionalLinearMeasure`,
  `PaperLib.ProbabilityTheory.gwSurvivalProb_fractionalLinearMeasure`: extinction uniqueness on
  $[0, 1)$ and closed-form fractional linear extinction.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definitions, normalization, singletons, and boundary realizations -/

section Definitions

/-- The real mass weight of a fractional linear law with zero-atom probability `p₀` and geometric
ratio `ρ` evaluated at `k : ℕ`: `p₀` at `k = 0` and `(1 - p₀) * (1 - ρ) * ρ ^ (k - 1)` for
`k ≥ 1`. -/
def fractionalLinearWeightReal (p₀ ρ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then p₀ else (1 - p₀) * (1 - ρ) * ρ ^ (k - 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fractionalLinearWeightReal`. -/
theorem fractionalLinearWeightReal_def (p₀ ρ : ℝ) (k : ℕ) :
    fractionalLinearWeightReal p₀ ρ k =
      if k = 0 then p₀ else (1 - p₀) * (1 - ρ) * ρ ^ (k - 1) := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.fractionalLinearWeightReal` at `k = 0`. -/
@[simp, grind =]
theorem fractionalLinearWeightReal_zero (p₀ ρ : ℝ) :
    fractionalLinearWeightReal p₀ ρ 0 = p₀ := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.fractionalLinearWeightReal` at `k + 1`. -/
@[simp, grind =]
theorem fractionalLinearWeightReal_succ (p₀ ρ : ℝ) (k : ℕ) :
    fractionalLinearWeightReal p₀ ρ (k + 1) = (1 - p₀) * (1 - ρ) * ρ ^ k := by
  simp [fractionalLinearWeightReal_def]

/-- The `ℝ≥0∞`-valued mass weight of a fractional linear law at `k : ℕ`. -/
def fractionalLinearWeight (p₀ ρ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (fractionalLinearWeightReal p₀ ρ k)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fractionalLinearWeight`. -/
theorem fractionalLinearWeight_def (p₀ ρ : ℝ) (k : ℕ) :
    fractionalLinearWeight p₀ ρ k = ENNReal.ofReal (fractionalLinearWeightReal p₀ ρ k) := by rfl

/-- The fractional linear probability measure on `ℕ` with zero-atom probability `p₀` and
geometric ratio `ρ`, defined on `0 ≤ p₀ ≤ 1`, `0 ≤ ρ < 1` and totalized to `0` outside. -/
def fractionalLinearMeasure (p₀ ρ : ℝ) : Measure ℕ :=
  if 0 ≤ p₀ ∧ p₀ ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 then
    Measure.sum fun k : ℕ ↦ fractionalLinearWeight p₀ ρ k • Measure.dirac k
  else 0

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.fractionalLinearMeasure`. -/
theorem fractionalLinearMeasure_def (p₀ ρ : ℝ) :
    fractionalLinearMeasure p₀ ρ =
      if 0 ≤ p₀ ∧ p₀ ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1 then
        Measure.sum fun k : ℕ ↦ fractionalLinearWeight p₀ ρ k • Measure.dirac k
      else 0 := by rfl

/-- Outside the parameter rectangle `0 ≤ p₀ ≤ 1`, `0 ≤ ρ < 1`,
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` is explicitly totalized to `0`. -/
@[simp, grind =]
theorem fractionalLinearMeasure_eq_zero_of_invalid {p₀ ρ : ℝ}
    (h : ¬ (0 ≤ p₀ ∧ p₀ ≤ 1 ∧ 0 ≤ ρ ∧ ρ < 1)) :
    fractionalLinearMeasure p₀ ρ = 0 := by
  rw [fractionalLinearMeasure_def, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- Inside the valid parameter rectangle, `PaperLib.ProbabilityTheory.fractionalLinearMeasure` is a
weighted Dirac sum. -/
theorem fractionalLinearMeasure_eq_sum_dirac {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    fractionalLinearMeasure p₀ ρ =
      Measure.sum fun k : ℕ ↦ fractionalLinearWeight p₀ ρ k • Measure.dirac k := by
  rw [fractionalLinearMeasure_def, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hp₀0, hp₀1, hρ0, hρ1⟩).elim]

private lemma fractionalLinearWeightReal_nonneg {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    0 ≤ fractionalLinearWeightReal p₀ ρ k := by
  rcases k with _ | k
  · simpa using hp₀0
  · rw [fractionalLinearWeightReal_succ]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp₀1) (sub_nonneg.mpr hρ1.le)) (pow_nonneg hρ0 k)

/-- Inside the valid parameter rectangle, `(fractionalLinearWeight p₀ ρ k).toReal` agrees with
`fractionalLinearWeightReal p₀ ρ k`. -/
theorem fractionalLinearWeight_toReal {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (fractionalLinearWeight p₀ ρ k).toReal = fractionalLinearWeightReal p₀ ρ k := by
  rw [fractionalLinearWeight_def,
    ENNReal.toReal_ofReal (fractionalLinearWeightReal_nonneg hp₀0 hp₀1 hρ0 hρ1 k)]

private lemma hasSum_fractionalLinearWeightReal {p₀ ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun k : ℕ ↦ fractionalLinearWeightReal p₀ ρ k) 1 := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, fractionalLinearWeightReal_zero]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - p₀) * (1 - ρ) * ρ ^ k)
      ((1 - p₀) * (1 - ρ) * (1 - ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left ((1 - p₀) * (1 - ρ))
  have hval : (1 - p₀) * (1 - ρ) * (1 - ρ)⁻¹ = 1 - p₀ := by
    have hne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
    field_simp [hne]
  rw [hval] at hgeom
  simp_rw [fractionalLinearWeightReal_succ]
  exact hgeom

/-- Inside its valid parameter rectangle `0 ≤ p₀ ≤ 1` and `0 ≤ ρ < 1`,
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsProbabilityMeasure (fractionalLinearMeasure p₀ ρ) := by
  rw [fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1 hρ0 hρ1]
  refine (hasSum_fractionalLinearWeightReal hρ0 hρ1).isProbabilityMeasure_sum_dirac ?_
  exact fractionalLinearWeightReal_nonneg hp₀0 hp₀1 hρ0 hρ1

/-- The `ℝ≥0∞` singleton mass of a valid fractional linear law. -/
@[simp, grind =]
theorem fractionalLinearMeasure_singleton {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    fractionalLinearMeasure p₀ ρ {k} = fractionalLinearWeight p₀ ρ k := by
  rw [fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1 hρ0 hρ1, Measure.sum_smul_dirac_singleton]

/-- The real singleton mass of a valid fractional linear law. -/
theorem fractionalLinearMeasure_real_singleton {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (fractionalLinearMeasure p₀ ρ).real {k} = fractionalLinearWeightReal p₀ ρ k := by
  rw [measureReal_def, fractionalLinearMeasure_singleton hp₀0 hp₀1 hρ0 hρ1,
    fractionalLinearWeight_toReal hp₀0 hp₀1 hρ0 hρ1]

/-- At `k = 0`, a valid fractional linear law has real mass `p₀`. -/
@[simp, grind =]
theorem fractionalLinearMeasure_real_singleton_zero {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (fractionalLinearMeasure p₀ ρ).real {0} = p₀ := by
  rw [fractionalLinearMeasure_real_singleton hp₀0 hp₀1 hρ0 hρ1 0, fractionalLinearWeightReal_zero]

/-- At `k + 1`, a valid fractional linear law has real mass `(1 - p₀) * (1 - ρ) * ρ ^ k`. -/
@[simp, grind =]
theorem fractionalLinearMeasure_real_singleton_succ {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    (fractionalLinearMeasure p₀ ρ).real {k + 1} = (1 - p₀) * (1 - ρ) * ρ ^ k := by
  rw [fractionalLinearMeasure_real_singleton hp₀0 hp₀1 hρ0 hρ1 (k + 1),
    fractionalLinearWeightReal_succ]

/-- Characterization of the support of a valid fractional linear law on `ℕ`. -/
theorem fractionalLinearMeasure_singleton_ne_zero_iff {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    fractionalLinearMeasure p₀ ρ {k} ≠ 0 ↔
      (k = 0 ∧ 0 < p₀) ∨ (k = 1 ∧ p₀ < 1) ∨ (2 ≤ k ∧ p₀ < 1 ∧ 0 < ρ) := by
  let _ := isProbabilityMeasure_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  rw [← measureReal_ne_zero_iff, fractionalLinearMeasure_real_singleton hp₀0 hp₀1 hρ0 hρ1 k]
  have hp1_iff : 1 - p₀ ≠ 0 ↔ p₀ < 1 := by
    rw [sub_ne_zero, ne_comm]
    exact ⟨fun h ↦ hp₀1.lt_of_ne h, fun h ↦ h.ne⟩
  have hρne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  rcases k with _ | _ | k
  · simp [hp₀0.lt_iff_ne']
  · simp [hρne, hp1_iff]
  · simp [hρne, hp1_iff, hρ0.lt_iff_ne']

/-- At `p₀ = 1` with `0 ≤ ρ < 1`, `PaperLib.ProbabilityTheory.fractionalLinearMeasure 1 ρ` is the
point mass at zero `Measure.dirac 0`. -/
@[simp, grind =]
theorem fractionalLinearMeasure_one_left {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    fractionalLinearMeasure 1 ρ = Measure.dirac 0 := by
  let _ := isProbabilityMeasure_fractionalLinearMeasure zero_le_one le_rfl hρ0 hρ1
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [fractionalLinearMeasure_real_singleton zero_le_one le_rfl hρ0 hρ1 k]
  rcases k with _ | k <;> simp

/-- At `ρ = 0` with `0 ≤ p₀ ≤ 1`, `PaperLib.ProbabilityTheory.fractionalLinearMeasure p₀ 0` reduces
to the Bernoulli law `binaryOffspringMeasure p₀ (1 - p₀) 0`. -/
theorem fractionalLinearMeasure_zero_right {p₀ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) :
    fractionalLinearMeasure p₀ 0 = binaryOffspringMeasure p₀ (1 - p₀) 0 := by
  let _ := isProbabilityMeasure_fractionalLinearMeasure hp₀0 hp₀1 le_rfl zero_lt_one
  let _ := isProbabilityMeasure_binaryOffspringMeasure hp₀0 (sub_nonneg.mpr hp₀1) le_rfl
    (by ring)
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [fractionalLinearMeasure_real_singleton hp₀0 hp₀1 le_rfl zero_lt_one k, Measure.real,
    binaryOffspringMeasure_apply]
  rcases k with _ | _ | k <;> simp [ENNReal.toReal_ofReal, hp₀0, sub_nonneg.mpr hp₀1]

/-- For `0 ≤ p₀ ≤ 1` and `0 < ρ < 1`, `PaperLib.ProbabilityTheory.fractionalLinearMeasure p₀ ρ`
equals the zero-hurdle modification of the geometric law with success probability `1 - ρ` and zero
weight `p₀`. -/
theorem fractionalLinearMeasure_eq_atomMixture_geometricMeasure {p₀ ρ : ℝ}
    (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    fractionalLinearMeasure p₀ ρ =
      ((geometricMeasure ⟨1 - ρ, sub_nonneg.mpr hρ1.le, by linarith⟩)[|{0}ᶜ]).atomMixture
        0 ⟨p₀, hp₀0, hp₀1⟩ := by
  let p : unitInterval := ⟨1 - ρ, sub_nonneg.mpr hρ1.le, by linarith⟩
  let w : unitInterval := ⟨p₀, hp₀0, hp₀1⟩
  have hp0 : p ≠ 0 := by
    intro hp
    have : (p : ℝ) = 0 := congrArg Subtype.val hp
    dsimp [p] at this
    linarith
  have h0ne : geometricMeasure p {0} ≠ 1 := by
    intro h1
    have hr : (geometricMeasure p).real {0} = 1 := by simp [Measure.real, h1]
    rw [geometricMeasure_real_singleton hp0 0] at hr
    dsimp [p] at hr
    linarith
  let _ := isProbabilityMeasure_fractionalLinearMeasure hp₀0 hp₀1 hρ0.le hρ1
  let _ := (Measure.isProbabilityMeasure_cond_compl_zero_atomMixture_zero_iff
    (geometricMeasure p) w).mpr (Or.inl h0ne)
  change fractionalLinearMeasure p₀ ρ = ((geometricMeasure p)[|{0}ᶜ]).atomMixture 0 w
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rcases k with _ | k
  · rw [fractionalLinearMeasure_real_singleton_zero hp₀0 hp₀1 hρ0.le hρ1,
      Measure.cond_compl_zero_atomMixture_zero_real_singleton_zero]
  · rw [fractionalLinearMeasure_real_singleton_succ hp₀0 hp₀1 hρ0.le hρ1 k,
      Measure.cond_compl_zero_atomMixture_zero_real_singleton _ _ (Nat.succ_ne_zero k),
      geometricMeasure_real_singleton hp0 (k + 1), geometricMeasure_real_singleton hp0 0]
    dsimp [p, w]
    rw [pow_zero, one_mul, pow_succ]
    field_simp [hρ0.ne']
    ring

end Definitions

/-! ### 2. Generating functions, offspring mean, and criticality classification -/

section TransformsAndMoments

/-- Integrability of `k ↦ t ^ k` under a non-degenerate fractional linear law (`p₀ < 1`) holds if
and only if `|ρ * t| < 1`. -/
theorem integrable_pow_fractionalLinearMeasure_iff {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℝ) :
    Integrable (fun k : ℕ ↦ t ^ k) (fractionalLinearMeasure p₀ ρ) ↔ |ρ * t| < 1 := by
  rw [fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1.le hρ0 hρ1,
    integrable_sum_dirac_iff (by simp [fractionalLinearWeight])]
  simp_rw [fractionalLinearWeight_toReal hp₀0 hp₀1.le hρ0 hρ1, Real.norm_eq_abs, abs_pow]
  rw [← summable_nat_add_iff 1]
  simp_rw [fractionalLinearWeightReal_succ, pow_succ]
  have hfun : (fun k : ℕ ↦ (1 - p₀) * (1 - ρ) * ρ ^ k * (|t| ^ k * |t|)) =
      fun k : ℕ ↦ ((1 - p₀) * (1 - ρ) * |t|) * (ρ * |t|) ^ k := by
    funext k
    rw [mul_pow]
    ring
  rw [hfun]
  by_cases ht : t = 0
  · subst ht
    simp [summable_zero]
  · have hc : (1 - p₀) * (1 - ρ) * |t| ≠ 0 :=
      mul_ne_zero (mul_ne_zero (sub_pos.mpr hp₀1).ne' (sub_pos.mpr hρ1).ne') (abs_ne_zero.mpr ht)
    have hnorm : ‖ρ * |t|‖ = |ρ * t| := by
      rw [Real.norm_eq_abs, abs_mul, abs_abs, ← abs_mul]
    rw [summable_mul_left_iff hc, summable_geometric_iff_norm_lt_one, hnorm]

/-- Inside the convergence disk `|ρ * t| < 1`, the monomial `k ↦ t ^ k` is integrable under any
valid fractional linear law (including the point mass boundary `p₀ = 1`). -/
theorem integrable_pow_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t : ℝ} (ht : |ρ * t| < 1) :
    Integrable (fun k : ℕ ↦ t ^ k) (fractionalLinearMeasure p₀ ρ) := by
  rcases hp₀1.eq_or_lt with rfl | hp₀_lt
  · rw [fractionalLinearMeasure_one_left hρ0 hρ1]
    exact integrable_dirac (by simp)
  · exact (integrable_pow_fractionalLinearMeasure_iff hp₀0 hp₀_lt hρ0 hρ1 t).mpr ht

/-- Closed-form probability generating function of
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` on `|ρ * t| < 1`:
`G(t) = (p₀ + (1 - p₀ - ρ) * t) / (1 - ρ * t)`. -/
theorem pgf_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t : ℝ} (ht : |ρ * t| < 1) :
    TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) t =
      (p₀ + (1 - p₀ - ρ) * t) / (1 - ρ * t) := by
  have hden : 1 - ρ * t ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) ht)).ne'
  rw [TauCeti.Probability.pgf_def, fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1 hρ0 hρ1,
    integral_sum_dirac (by simp [fractionalLinearWeight])]
  simp_rw [id_eq, smul_eq_mul, fractionalLinearWeight_toReal hp₀0 hp₀1 hρ0 hρ1]
  have hgeom : HasSum (fun k : ℕ ↦ (1 - p₀) * (1 - ρ) * t * (ρ * t) ^ k)
      ((1 - p₀) * (1 - ρ) * t / (1 - ρ * t)) := by
    simpa [div_eq_mul_inv] using
      (hasSum_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs] using ht)).mul_left
        ((1 - p₀) * (1 - ρ) * t)
  have hhas : HasSum (fun k : ℕ ↦ fractionalLinearWeightReal p₀ ρ k * t ^ k)
      (p₀ + (1 - p₀) * (1 - ρ) * t / (1 - ρ * t)) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, pow_zero, mul_one,
      fractionalLinearWeightReal_zero]
    have hshift : (fun k : ℕ ↦ fractionalLinearWeightReal p₀ ρ (k + 1) * t ^ (k + 1)) =
        fun k : ℕ ↦ (1 - p₀) * (1 - ρ) * t * (ρ * t) ^ k := by
      funext k
      rw [fractionalLinearWeightReal_succ, pow_succ, mul_pow]
      ring
    rw [hshift]
    simpa [add_sub_cancel_right] using hgeom
  rw [hhas.tsum_eq]
  field_simp [hden]
  ring

/-- Additive decomposed form of the fractional linear generating function:
`G(t) = p₀ + (1 - p₀) * (1 - ρ) * t / (1 - ρ * t)`. -/
theorem pgf_fractionalLinearMeasure_eq_add {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {t : ℝ} (ht : |ρ * t| < 1) :
    TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) t =
      p₀ + (1 - p₀) * (1 - ρ) * t / (1 - ρ * t) := by
  have hden : 1 - ρ * t ≠ 0 := (sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) ht)).ne'
  rw [pgf_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 ht]
  field_simp [hden]
  ring

private lemma hasSum_fractionalLinear_natCast {p₀ ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasSum (fun k : ℕ ↦ fractionalLinearWeightReal p₀ ρ k * (k : ℝ))
      ((1 - p₀) / (1 - ρ)) := by
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have hρn : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0]
  have hlin := (hasSum_coe_mul_geometric_of_norm_lt_one hρn).add
    (hasSum_geometric_of_lt_one hρ0 hρ1)
  have hmul := hlin.mul_left ((1 - p₀) * (1 - ρ))
  have hval : (1 - p₀) * (1 - ρ) * (ρ / (1 - ρ) ^ 2 + (1 - ρ)⁻¹) = (1 - p₀) / (1 - ρ) := by
    have hne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
    field_simp [hne]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [fractionalLinearWeightReal_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Inside the valid parameter rectangle `0 ≤ p₀ ≤ 1` and `0 ≤ ρ < 1`,
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` has finite offspring mean. -/
theorem hasFiniteOffspringMean_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀)
    (hp₀1 : p₀ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    HasFiniteOffspringMean (fractionalLinearMeasure p₀ ρ) where
  toIsProbabilityMeasure := isProbabilityMeasure_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  integrable_natCast := by
    rw [fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1 hρ0 hρ1,
      integrable_sum_dirac_iff (by simp [fractionalLinearWeight])]
    simp_rw [fractionalLinearWeight_toReal hp₀0 hp₀1 hρ0 hρ1,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (hasSum_fractionalLinear_natCast hρ0 hρ1).summable

/-- Offspring mean of a valid fractional linear law: `m(λ_{p₀, ρ}) = (1 - p₀) / (1 - ρ)`. -/
@[simp, grind =]
theorem offspringMean_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    offspringMean (fractionalLinearMeasure p₀ ρ) = (1 - p₀) / (1 - ρ) := by
  rw [offspringMean_def, fractionalLinearMeasure_eq_sum_dirac hp₀0 hp₀1 hρ0 hρ1,
    integral_sum_dirac (by simp [fractionalLinearWeight])]
  simp_rw [smul_eq_mul, fractionalLinearWeight_toReal hp₀0 hp₀1 hρ0 hρ1]
  exact (hasSum_fractionalLinear_natCast hρ0 hρ1).tsum_eq

/-- A valid fractional linear law is subcritical if and only if `ρ < p₀`. -/
theorem isSubcriticalOffspring_fractionalLinearMeasure_iff {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀)
    (hp₀1 : p₀ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsSubcriticalOffspring (fractionalLinearMeasure p₀ ρ) ↔ ρ < p₀ := by
  let _ := hasFiniteOffspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  rw [isSubcriticalOffspring_iff, offspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1,
    div_lt_one (sub_pos.mpr hρ1)]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨inferInstance, by linarith⟩⟩

/-- A valid fractional linear law is critical if and only if `p₀ = ρ`. -/
theorem isCriticalOffspring_fractionalLinearMeasure_iff {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀)
    (hp₀1 : p₀ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsCriticalOffspring (fractionalLinearMeasure p₀ ρ) ↔ p₀ = ρ := by
  let _ := hasFiniteOffspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  have hne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ1).ne'
  rw [isCriticalOffspring_iff, offspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1,
    div_eq_one_iff_eq hne]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨inferInstance, by linarith⟩⟩

/-- A valid fractional linear law is supercritical if and only if `p₀ < ρ`. -/
theorem isSupercriticalOffspring_fractionalLinearMeasure_iff {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀)
    (hp₀1 : p₀ ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    IsSupercriticalOffspring (fractionalLinearMeasure p₀ ρ) ↔ p₀ < ρ := by
  let _ := hasFiniteOffspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  rw [isSupercriticalOffspring_iff, offspringMean_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1,
    one_lt_div (sub_pos.mpr hρ1)]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨inferInstance, by linarith⟩⟩

end TransformsAndMoments

/-! ### 3. Extinction fixed-point uniqueness and closed-form fractional linear extinction -/

section ExtinctionUniqueness

/-- Uniqueness of generating-function fixed points on `[0, 1)`: if a probability measure `μ` on `ℕ`
assigns nonzero mass to at least one `k ≥ 2`, then any fixed point `q ∈ [0, 1)` of
`TauCeti.Probability.pgf id μ` equals `ProbabilityTheory.gwExtinctionProb μ`. -/
theorem gwExtinctionProb_eq_of_pgf_eq_self (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hsupp : ∃ k : ℕ, 2 ≤ k ∧ μ {k} ≠ 0) {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (hfix : TauCeti.Probability.pgf id μ q = q) :
    gwExtinctionProb μ = q := by
  set q₀ := gwExtinctionProb μ
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.le⟩
  have hq₀_le : q₀ ≤ q := gwExtinctionProb_le_of_pgf_le μ hq_mem hfix.le
  refine le_antisymm hq₀_le (le_of_not_gt fun hlt ↦ ?_)
  have hq₀0 : 0 ≤ q₀ := (gwExtinctionProb_mem_Icc μ).1
  have hq₀1 : q₀ < 1 := hlt.trans hq.2
  have hs1 : HasSum (fun k : ℕ ↦ μ.real {k} * (1 : ℝ) ^ k) 1 := by
    simpa [TauCeti.Probability.pgf_one] using
      TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
  have hsq : HasSum (fun k : ℕ ↦ μ.real {k} * q ^ k) q := by
    have h := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hq.1], hq.2.le⟩)
    rwa [hfix] at h
  have hsq₀ : HasSum (fun k : ℕ ↦ μ.real {k} * q₀ ^ k) q₀ := by
    have h := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith, hq₀1.le⟩)
    have hpgf0 : TauCeti.Probability.pgf id μ q₀ = q₀ := pgf_gwExtinctionProb μ
    rwa [hpgf0] at h
  have hd1 : 0 < 1 - q := sub_pos.mpr hq.2
  have hdq : 0 < q - q₀ := sub_pos.mpr hlt
  have hdiff1 : HasSum (fun k : ℕ ↦ μ.real {k} * ((1 - q ^ k) / (1 - q))) 1 := by
    have hraw := (hs1.sub hsq).div_const (1 - q)
    rw [div_self hd1.ne'] at hraw
    refine hraw.congr_fun fun k ↦ ?_
    simp only [one_pow, mul_one]
    ring
  have hdiff2 : HasSum (fun k : ℕ ↦ μ.real {k} * ((q ^ k - q₀ ^ k) / (q - q₀))) 1 := by
    have hraw := (hsq.sub hsq₀).div_const (q - q₀)
    rw [div_self hdq.ne'] at hraw
    refine hraw.congr_fun fun k ↦ ?_
    ring
  have hzero : HasSum
      (fun k : ℕ ↦ μ.real {k} * ((1 - q ^ k) / (1 - q) - (q ^ k - q₀ ^ k) / (q - q₀))) 0 := by
    simpa [mul_sub, sub_self] using hdiff1.sub hdiff2
  have hterm : ∀ k : ℕ,
      (1 - q ^ k) / (1 - q) - (q ^ k - q₀ ^ k) / (q - q₀) =
        ∑ j ∈ Finset.range k, q ^ j * (1 - q₀ ^ (k - 1 - j)) := fun k ↦ by
    have hA : (1 - q ^ k) / (1 - q) = ∑ j ∈ Finset.range k, q ^ j :=
      (div_eq_of_eq_mul hd1.ne' (geom_sum_mul_neg q k).symm)
    have hB : (q ^ k - q₀ ^ k) / (q - q₀) =
        ∑ j ∈ Finset.range k, q ^ j * q₀ ^ (k - 1 - j) :=
      (div_eq_of_eq_mul hdq.ne' (geom_sum₂_mul q q₀ k).symm)
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hnn : ∀ k : ℕ, 0 ≤ μ.real {k} * ((1 - q ^ k) / (1 - q) - (q ^ k - q₀ ^ k) / (q - q₀)) :=
    fun k ↦ by
      rw [hterm k]
      refine mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (pow_nonneg hq.1 j) (sub_nonneg.mpr (pow_le_one₀ hq₀0 hq₀1.le))
  obtain ⟨k₀, hk₀2, hk₀nz⟩ := hsupp
  have hk₀pos : 0 < μ.real {k₀} *
      ((1 - q ^ k₀) / (1 - q) - (q ^ k₀ - q₀ ^ k₀) / (q - q₀)) := by
    rw [hterm k₀]
    refine mul_pos (by rw [measureReal_def]; exact ENNReal.toReal_pos hk₀nz (measure_ne_top μ _)) ?_
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · exact mul_nonneg (pow_nonneg hq.1 j) (sub_nonneg.mpr (pow_le_one₀ hq₀0 hq₀1.le))
    · simp only [pow_zero, Nat.sub_zero, one_mul, sub_pos]
      exact pow_lt_one₀ hq₀0 hq₀1 (by omega)
  exact hk₀pos.not_ge (le_hasSum hzero k₀ fun k _ ↦ hnn k)

/-- Uniqueness of sub-unit generating-function fixed points for supercritical offspring laws: any
`q ∈ [0, 1)` with `TauCeti.Probability.pgf id μ q = q` equals `gwExtinctionProb μ`. -/
theorem gwExtinctionProb_eq_of_isSupercriticalOffspring (μ : Measure ℕ)
    [hμ : IsSupercriticalOffspring μ] {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (hfix : TauCeti.Probability.pgf id μ q = q) :
    gwExtinctionProb μ = q := by
  refine gwExtinctionProb_eq_of_pgf_eq_self μ ?_ hq hfix
  by_contra! hall
  have hmean : offspringMean μ = μ.real {1} := by
    rw [offspringMean_def, integral_countable hμ.toHasFiniteOffspringMean.integrable_natCast,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [Measure.real, hall k hk]
  have hle : μ.real {1} ≤ 1 := measureReal_le_one
  linarith [hμ.one_lt_offspringMean]

/-- Closed-form Galton–Watson extinction probability for
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` across its entire valid parameter rectangle
`0 ≤ p₀ ≤ 1`, `0 ≤ ρ < 1`. -/
theorem gwExtinctionProb_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    gwExtinctionProb (fractionalLinearMeasure p₀ ρ) =
      if ρ = 0 then (if p₀ = 0 then 0 else 1) else min 1 (p₀ / ρ) := by
  let _ := isProbabilityMeasure_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1
  split_ifs with hρ hp₀
  · subst hρ hp₀
    have hdirac : fractionalLinearMeasure 0 0 = Measure.dirac 1 := by
      rw [fractionalLinearMeasure_zero_right le_rfl zero_le_one]
      refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
      have := isProbabilityMeasure_binaryOffspringMeasure le_rfl one_pos.le le_rfl (by ring)
      rw [Measure.real, binaryOffspringMeasure_apply]
      rcases k with _ | _ | k <;> simp
    rw [hdirac, gwExtinctionProb_dirac_one]
  · have hp₀pos : 0 < p₀ := hp₀0.lt_of_ne' hp₀
    have hsub : IsSubcriticalOffspring (fractionalLinearMeasure p₀ ρ) :=
      (isSubcriticalOffspring_fractionalLinearMeasure_iff hp₀0 hp₀1 hρ0 hρ1).mpr
        (by rwa [hρ])
    exact gwExtinctionProb_eq_one_of_isSubcriticalOffspring (fractionalLinearMeasure p₀ ρ)
  · have hρpos : 0 < ρ := hρ0.lt_of_ne' hρ
    rcases le_or_gt ρ p₀ with hle | hlt
    · rw [min_eq_left ((one_le_div hρpos).mpr hle)]
      rcases hle.eq_or_lt with heq | hlt'
      · have hcrit : IsCriticalOffspring (fractionalLinearMeasure p₀ ρ) :=
          (isCriticalOffspring_fractionalLinearMeasure_iff hp₀0 hp₀1 hρ0 hρ1).mpr heq.symm
        refine gwExtinctionProb_eq_one_of_isCriticalOffspring (fractionalLinearMeasure p₀ ρ) ?_
        rw [fractionalLinearMeasure_real_singleton_succ hp₀0 hp₀1 hρ0 hρ1 0, pow_zero, mul_one,
          ← heq]
        nlinarith
      · have hsub : IsSubcriticalOffspring (fractionalLinearMeasure p₀ ρ) :=
          (isSubcriticalOffspring_fractionalLinearMeasure_iff hp₀0 hp₀1 hρ0 hρ1).mpr hlt'
        exact gwExtinctionProb_eq_one_of_isSubcriticalOffspring (fractionalLinearMeasure p₀ ρ)
    · rw [min_eq_right ((div_le_one hρpos).mpr hlt.le)]
      have hsup : IsSupercriticalOffspring (fractionalLinearMeasure p₀ ρ) :=
        (isSupercriticalOffspring_fractionalLinearMeasure_iff hp₀0 hp₀1 hρ0 hρ1).mpr hlt
      have hqmem : p₀ / ρ ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hp₀0 hρ0, (div_lt_one hρpos).mpr hlt⟩
      have hdom : |ρ * (p₀ / ρ)| < 1 := by
        rw [mul_div_cancel₀ _ hρpos.ne', abs_of_nonneg hp₀0]
        exact hlt.trans hρ1
      have hfix : TauCeti.Probability.pgf id (fractionalLinearMeasure p₀ ρ) (p₀ / ρ) = p₀ / ρ := by
        rw [pgf_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1 hdom]
        have hden : 1 - p₀ ≠ 0 := (sub_pos.mpr (hlt.trans hρ1)).ne'
        field_simp [hρpos.ne', hden]
        ring
      exact gwExtinctionProb_eq_of_isSupercriticalOffspring _ hqmem hfix

/-- Closed-form Galton–Watson survival probability for
`PaperLib.ProbabilityTheory.fractionalLinearMeasure` across its entire valid parameter rectangle
`0 ≤ p₀ ≤ 1`, `0 ≤ ρ < 1`. -/
theorem gwSurvivalProb_fractionalLinearMeasure {p₀ ρ : ℝ} (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    gwSurvivalProb (fractionalLinearMeasure p₀ ρ) =
      1 - if ρ = 0 then (if p₀ = 0 then 0 else 1) else min 1 (p₀ / ρ) := by
  rw [gwSurvivalProb_def, gwExtinctionProb_fractionalLinearMeasure hp₀0 hp₀1 hρ0 hρ1]

/-! ### 4. Non-vacuity and boundary witnesses -/

-- Supercritical, zero-geometric boundary, and invalid-parameter witnesses for
-- `PaperLib.ProbabilityTheory.fractionalLinearMeasure`.
example :
    IsSupercriticalOffspring (fractionalLinearMeasure (1 / 3) (2 / 3)) ∧
      gwExtinctionProb (fractionalLinearMeasure (1 / 3) (2 / 3)) = 1 / 2 ∧
      gwExtinctionProb (fractionalLinearMeasure (1 / 2) 0) = 1 ∧
      fractionalLinearMeasure (-1) (1 / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isSupercriticalOffspring_fractionalLinearMeasure_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  · rw [gwExtinctionProb_fractionalLinearMeasure
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [gwExtinctionProb_fractionalLinearMeasure
      (by norm_num) (by norm_num) le_rfl (by norm_num)]
    norm_num
  · exact fractionalLinearMeasure_eq_zero_of_invalid (by norm_num)

end ExtinctionUniqueness

end PaperLib.ProbabilityTheory
