module

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Product

/-!
# Beta–Bernoulli Hesitant-Record Markov Chains and Record Counts

This module develops the general Beta–Bernoulli record-indicator independence theorem, the
Stirling-first record-count probability mass function (Zabinsky–Bulger–Khompatraporn 2010,
Proposition 5), and the digamma expected record count (Proposition 6), together with the
canonical Ionescu–Tulcea Markov chain realization:

1. **Algebraic Pochhammer–Stirling and digamma identities**:
   `ascPochhammer_mul_stirlingFirst_poly` expands
   `X * ∏ i ∈ Finset.range (j - 1), (C (i + 1 : ℝ) + C theta * X)` in terms of unsigned Stirling
   numbers of the first kind, yielding `sum_stirlingFirst_mul_rpow_gamma_ratio`,
   `mul_digamma_add_nat_sub_eq_sum`, `mul_digamma_add_nat_sub_le`,
   `mul_digamma_add_nat_sub_one`, and `mul_digamma_add_nat_sub_lt`.
2. **Boolean Bernoulli measure**:
   `bernoulliBoolMeasure` defines the clamped Bernoulli probability measure on `Bool` with full
   measurability, singleton, and integration API.
3. **General Beta–Bernoulli hesitant-record Markov theorem**:
   under `HasBetaHesitantTransitions P V B theta` with `0 < theta`, induction on `n` via Euler's
   Beta product law `TauCeti.Probability.map_mul_prod_betaMeasure` proves
   `hasLaw_prefixBool_prod_beta`, implying mutual independence `iIndepFun_betaHesitantBool`,
   marginal probabilities `probReal_betaHesitantBool_true`, the probability generating function
   `pgf_betaRecordCount`, the Stirling-first PMF `probReal_betaRecordCount_eq`, and the digamma
   mean `integral_betaRecordCount`.
4. **Canonical Markov-chain witness**:
   `betaHesitantChainMeasure` constructs the canonical trajectory law via `Kernel.trajMeasure`,
   proves `hasBetaHesitantTransitions_betaHesitantChainMeasure`, and evaluates the concrete
   `theta = 2, j = 2, k = 1` witness `1 / 3`.

## Main declarations

- `PaperLib.ProbabilityTheory.ascPochhammer_mul_stirlingFirst_poly`,
  `PaperLib.ProbabilityTheory.sum_stirlingFirst_mul_rpow_gamma_ratio`,
  `PaperLib.ProbabilityTheory.mul_digamma_add_nat_sub_eq_sum`,
  `PaperLib.ProbabilityTheory.mul_digamma_add_nat_sub_le`,
  `PaperLib.ProbabilityTheory.mul_digamma_add_nat_sub_one`,
  `PaperLib.ProbabilityTheory.mul_digamma_add_nat_sub_lt`.
- `PaperLib.ProbabilityTheory.bernoulliBoolMeasure`,
  `PaperLib.ProbabilityTheory.bernoulliBoolMeasure_singleton_true`,
  `PaperLib.ProbabilityTheory.bernoulliBoolMeasure_singleton_false`.
- `PaperLib.ProbabilityTheory.HasBetaHesitantTransitions`,
  `PaperLib.ProbabilityTheory.hasLaw_prefixBool_prod_beta`,
  `PaperLib.ProbabilityTheory.iIndepFun_betaHesitantBool`,
  `PaperLib.ProbabilityTheory.probReal_betaHesitantBool_true`.
- `PaperLib.ProbabilityTheory.betaRecordCount`, `PaperLib.ProbabilityTheory.pgf_betaRecordCount`,
  `PaperLib.ProbabilityTheory.probReal_betaRecordCount_eq`,
  `PaperLib.ProbabilityTheory.integral_betaRecordCount`.
- `PaperLib.ProbabilityTheory.betaHesitantStepKernel`,
  `PaperLib.ProbabilityTheory.betaHesitantTrajKernel`,
  `PaperLib.ProbabilityTheory.betaHesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.hasBetaHesitantTransitions_betaHesitantChainMeasure`,
  `PaperLib.ProbabilityTheory.probReal_betaRecordCount_chain_two_two_one`.

## References

* Z. B. Zabinsky, D. W. Bulger, and C. Khompatraporn, *Stopping and restarting strategy for
  stochastic sequential search in global optimization*, Journal of Global Optimization 46 (2010),
  273–286.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Pure Algebraic and Special-Function Identities -/

section AlgebraicSpecialFunctions

private lemma ascPochhammer_succ_eq_X_mul_prod (n : ℕ) :
    ascPochhammer ℝ (n + 1) =
      Polynomial.X * ∏ i ∈ Finset.range n, (Polynomial.X + Polynomial.C ((i + 1 : ℝ))) := by
  induction n with
  | zero => simp [ascPochhammer_one]
  | succ n ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, mul_assoc]
    congr 2
    simp [Nat.cast_add, Nat.cast_one]

/-- Rising-factorial polynomial identity: for `1 ≤ j` and any real `theta`,
`X * ∏ i ∈ range (j - 1), (C (i + 1 : ℝ) + C theta * X)` expands as
`∑ k ∈ Icc 1 j, C (theta ^ (k - 1) * Nat.stirlingFirst j k) * X ^ k`. -/
theorem ascPochhammer_mul_stirlingFirst_poly (theta : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Polynomial.X * ∏ i ∈ Finset.range (j - 1),
        (Polynomial.C ((i + 1 : ℝ)) + Polynomial.C theta * Polynomial.X) =
      ∑ k ∈ Finset.Icc 1 j,
        Polynomial.C (theta ^ (k - 1) * (Nat.stirlingFirst j k : ℝ)) * Polynomial.X ^ k := by
  cases j with
  | zero => exact absurd hj (by omega)
  | succ n =>
    simp only [Nat.add_sub_cancel]
    by_cases htheta : theta = 0
    · subst htheta
      have hprod : (∏ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n.factorial : ℝ) := by
        rw [← Finset.prod_range_add_one_eq_factorial n, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
      have hlhs :
          Polynomial.X * ∏ i ∈ Finset.range n,
              (Polynomial.C ((i + 1 : ℝ)) + Polynomial.C (0 : ℝ) * Polynomial.X) =
            Polynomial.C (n.factorial : ℝ) * Polynomial.X := by
        simp only [map_zero, zero_mul, add_zero, ← map_prod, hprod, mul_comm]
      have hrhs :
          ∑ k ∈ Finset.Icc 1 (n + 1),
              Polynomial.C ((0 : ℝ) ^ (k - 1) * (Nat.stirlingFirst (n + 1) k : ℝ)) *
                Polynomial.X ^ k =
            Polynomial.C (n.factorial : ℝ) * Polynomial.X := by
        rw [Finset.sum_eq_single 1]
        · simp [Nat.stirlingFirst_one_right]
        · intro k hk hne
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          simp [zero_pow (by omega : k - 1 ≠ 0)]
        · intro hmem
          exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 n⟩) hmem
      exact hlhs.trans hrhs.symm
    · refine mul_left_cancel₀ (Polynomial.C_ne_zero.mpr htheta) ?_
      have hcomp_lhs :
          Polynomial.C theta *
              (Polynomial.X * ∏ i ∈ Finset.range n,
                (Polynomial.C ((i + 1 : ℝ)) + Polynomial.C theta * Polynomial.X)) =
            (ascPochhammer ℝ (n + 1)).comp (Polynomial.C theta * Polynomial.X) := by
        rw [ascPochhammer_succ_eq_X_mul_prod, Polynomial.mul_comp, Polynomial.X_comp,
          Polynomial.prod_comp, ← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
        ring
      have hcomp_rhs :
          (ascPochhammer ℝ (n + 1)).comp (Polynomial.C theta * Polynomial.X) =
            Polynomial.C theta *
              ∑ k ∈ Finset.Icc 1 (n + 1),
                Polynomial.C (theta ^ (k - 1) * (Nat.stirlingFirst (n + 1) k : ℝ)) *
                  Polynomial.X ^ k := by
        rw [ascPochhammer_eq_sum_C_stirlingFirst ℝ (n + 1), Polynomial.sum_comp, Finset.mul_sum]
        have hrange : Finset.range (n + 2) = insert 0 (Finset.Icc 1 (n + 1)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hrange, Finset.sum_insert (by simp), Polynomial.mul_comp, Polynomial.C_comp,
          Nat.stirlingFirst_succ_zero, Nat.cast_zero, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpow : theta ^ k = theta * theta ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        calc
          (Polynomial.C (Nat.stirlingFirst (n + 1) k : ℝ) * Polynomial.X ^ k).comp
              (Polynomial.C theta * Polynomial.X)
              = Polynomial.C (Nat.stirlingFirst (n + 1) k : ℝ) *
                  (Polynomial.C theta * Polynomial.X) ^ k := by
                rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
                  Polynomial.X_comp]
          _ = Polynomial.C ((Nat.stirlingFirst (n + 1) k : ℝ) * theta ^ k) * Polynomial.X ^ k := by
                rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
          _ = Polynomial.C (theta * (theta ^ (k - 1) * (Nat.stirlingFirst (n + 1) k : ℝ))) *
                Polynomial.X ^ k := by
                rw [hpow]; ring_nf
          _ = Polynomial.C theta *
                (Polynomial.C (theta ^ (k - 1) * (Nat.stirlingFirst (n + 1) k : ℝ)) *
                  Polynomial.X ^ k) := by
                rw [map_mul, mul_assoc]
      exact hcomp_lhs.trans hcomp_rhs

private lemma prod_range_add_one_add_eq_gamma_div {theta : ℝ} (htheta : 0 < theta)
    {j : ℕ} (hj : 1 ≤ j) :
    ∏ i ∈ Finset.range (j - 1), ((i + 1 : ℝ) + theta) =
      Real.Gamma (j + theta) / Real.Gamma (1 + theta) := by
  have h1θ : 0 < 1 + theta := by positivity
  have hgam := Real.prod_range_add_mul_Gamma h1θ (j - 1)
  have hj_cast : (1 + theta) + ((j - 1 : ℕ) : ℝ) = (j : ℝ) + theta := by
    rw [Nat.cast_sub hj, Nat.cast_one]; ring
  rw [hj_cast] at hgam
  have hprod : ∏ i ∈ Finset.range (j - 1), ((i + 1 : ℝ) + theta) =
      ∏ i ∈ Finset.range (j - 1), (1 + theta + (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hprod, eq_div_iff (Real.Gamma_pos_of_pos h1θ).ne']
  exact hgam

/-- Stirling-first normalization identity: for `0 < theta` and `1 ≤ j`,
`∑ k ∈ Icc 1 j, theta ^ (k - 1) * Nat.stirlingFirst j k * Γ(1 + theta) / Γ(j + theta) = 1`. -/
theorem sum_stirlingFirst_mul_rpow_gamma_ratio {theta : ℝ} (htheta : 0 < theta)
    {j : ℕ} (hj : 1 ≤ j) :
    ∑ k ∈ Finset.Icc 1 j,
      theta ^ (k - 1) * (Nat.stirlingFirst j k : ℝ) *
        Real.Gamma (1 + theta) / Real.Gamma (j + theta) = 1 := by
  have heval := congrArg (Polynomial.eval (1 : ℝ)) (ascPochhammer_mul_stirlingFirst_poly theta hj)
  simp only [Polynomial.eval_mul, Polynomial.eval_X, one_mul, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_C, mul_one, Polynomial.eval_finsetSum,
    Polynomial.eval_pow, one_pow] at heval
  rw [prod_range_add_one_add_eq_gamma_div htheta hj] at heval
  have hsum :
      ∑ k ∈ Finset.Icc 1 j,
          theta ^ (k - 1) * (Nat.stirlingFirst j k : ℝ) *
            Real.Gamma (1 + theta) / Real.Gamma (j + theta) =
        (∑ k ∈ Finset.Icc 1 j, theta ^ (k - 1) * (Nat.stirlingFirst j k : ℝ)) *
          (Real.Gamma (1 + theta) / Real.Gamma (j + theta)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum, ← heval]
  have h1θ : Real.Gamma (1 + theta) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hjθ : Real.Gamma ((j : ℝ) + theta) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [h1θ, hjθ]

/-- Digamma harmonic sum identity: for `0 < theta` and `j : ℕ`,
`theta * (Real.digamma (j + theta) - Real.digamma theta) = ∑ i ∈ range j, theta / (theta + i)`. -/
theorem mul_digamma_add_nat_sub_eq_sum {theta : ℝ} (htheta : 0 < theta) (j : ℕ) :
    theta * (Real.digamma (j + theta) - Real.digamma theta) =
      ∑ i ∈ Finset.range j, theta / (theta + i) := by
  have hreg : ∀ m : ℕ, theta ≠ -(m : ℝ) := fun m hm ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [add_comm (j : ℝ) theta, Real.digamma_apply_add_nat hreg j, add_sub_cancel_left,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Upper bound `theta * (Real.digamma (j + theta) - Real.digamma theta) ≤ j` for `0 < theta`. -/
theorem mul_digamma_add_nat_sub_le {theta : ℝ} (htheta : 0 < theta) (j : ℕ) :
    theta * (Real.digamma (j + theta) - Real.digamma theta) ≤ j := by
  rw [mul_digamma_add_nat_sub_eq_sum htheta j]
  calc
    ∑ i ∈ Finset.range j, theta / (theta + i) ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦
        (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) i])).mpr
          (by linarith [Nat.cast_nonneg (α := ℝ) i])
    _ = j := by simp

/-- Unit-step digamma identity `theta * (Real.digamma (1 + theta) - Real.digamma theta) = 1` for
`0 < theta`. -/
theorem mul_digamma_add_nat_sub_one {theta : ℝ} (htheta : 0 < theta) :
    theta * (Real.digamma (1 + theta) - Real.digamma theta) = 1 := by
  simpa using (mul_digamma_add_nat_sub_eq_sum htheta 1).trans (by
    rw [Finset.sum_range_one, Nat.cast_zero, add_zero, div_self htheta.ne'])

/-- Strict upper bound `theta * (Real.digamma (j + theta) - Real.digamma theta) < j` for
`0 < theta` and `2 ≤ j`. -/
theorem mul_digamma_add_nat_sub_lt {theta : ℝ} (htheta : 0 < theta) {j : ℕ} (hj : 2 ≤ j) :
    theta * (Real.digamma (j + theta) - Real.digamma theta) < j := by
  rw [mul_digamma_add_nat_sub_eq_sum htheta j]
  have hlt : ∑ i ∈ Finset.range j, theta / (theta + i) < ∑ _i ∈ Finset.range j, (1 : ℝ) := by
    refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    · intro i _
      exact (div_le_one (by linarith [Nat.cast_nonneg (α := ℝ) i])).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) i])
    · rw [Nat.cast_one]
      exact (div_lt_one (by linarith)).mpr (by linarith)
  simpa using hlt

end AlgebraicSpecialFunctions

/-! ### 2. Clamped Boolean Bernoulli Measure -/

section BernoulliBoolMeasure

/-- Bernoulli probability measure on `Bool` with success probability clamped to `[0, 1]` via
`max 0 (min 1 p)`. -/
def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac false +
    ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac true

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal (1 - max 0 (min 1 p)) • Measure.dirac false +
        ENNReal.ofReal (max 0 (min 1 p)) • Measure.dirac true := (rfl)

private lemma max_zero_min_one_nonneg (p : ℝ) : 0 ≤ max 0 (min 1 p) :=
  le_max_left 0 (min 1 p)

private lemma max_zero_min_one_le_one (p : ℝ) : max 0 (min 1 p) ≤ 1 :=
  max_le zero_le_one (min_le_left 1 p)

private lemma max_zero_min_one_eq_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    max 0 (min 1 p) = p := by
  rw [min_eq_right hp1, max_eq_right hp0]

/-- Probability measure instance for `PaperLib.ProbabilityTheory.bernoulliBoolMeasure`. -/
instance instIsProbabilityMeasureBernoulliBoolMeasure (p : ℝ) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  have h0 : 0 ≤ max 0 (min 1 p) := max_zero_min_one_nonneg p
  have h1 : 0 ≤ 1 - max 0 (min 1 p) := sub_nonneg.mpr (max_zero_min_one_le_one p)
  simp only [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add h1 h0, sub_add_cancel, ENNReal.ofReal_one]

/-- Extended measure of `{true}` under `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_true (p : ℝ) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal (max 0 (min 1 p)) := by
  simp [bernoulliBoolMeasure_def]

/-- Extended measure of `{false}` under `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_singleton_false (p : ℝ) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - max 0 (min 1 p)) := by
  simp [bernoulliBoolMeasure_def]

/-- Real probability of `{true}` under `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_real_singleton_true (p : ℝ) :
    (bernoulliBoolMeasure p).real {true} = max 0 (min 1 p) := by
  rw [measureReal_def, bernoulliBoolMeasure_singleton_true,
    ENNReal.toReal_ofReal (max_zero_min_one_nonneg p)]

/-- Real probability of `{false}` under `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_real_singleton_false (p : ℝ) :
    (bernoulliBoolMeasure p).real {false} = 1 - max 0 (min 1 p) := by
  rw [measureReal_def, bernoulliBoolMeasure_singleton_false,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (max_zero_min_one_le_one p))]

/-- Extended measure of `{true}` when `p ∈ [0, 1]`. -/
theorem bernoulliBoolMeasure_singleton_true_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal p := by
  rw [bernoulliBoolMeasure_singleton_true, max_zero_min_one_eq_self hp0 hp1]

/-- Extended measure of `{false}` when `p ∈ [0, 1]`. -/
theorem bernoulliBoolMeasure_singleton_false_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliBoolMeasure_singleton_false, max_zero_min_one_eq_self hp0 hp1]

/-- Lebesgue integral against `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
theorem lintegral_bernoulliBoolMeasure (p : ℝ) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂bernoulliBoolMeasure p =
      ENNReal.ofReal (1 - max 0 (min 1 p)) * f false +
        ENNReal.ofReal (max 0 (min 1 p)) * f true := by
  simp [bernoulliBoolMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac]

/-- Bochner integral against `PaperLib.ProbabilityTheory.bernoulliBoolMeasure p`. -/
theorem integral_bernoulliBoolMeasure (p : ℝ) (f : Bool → ℝ) :
    ∫ b, f b ∂bernoulliBoolMeasure p =
      (1 - max 0 (min 1 p)) * f false + max 0 (min 1 p) * f true := by
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool, smul_eq_mul, smul_eq_mul,
    bernoulliBoolMeasure_real_singleton_true, bernoulliBoolMeasure_real_singleton_false, add_comm]

/-- `PaperLib.ProbabilityTheory.bernoulliBoolMeasure` is measurable as a map `ℝ → Measure Bool`. -/
@[fun_prop]
theorem measurable_bernoulliBoolMeasure : Measurable bernoulliBoolMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have heq : (fun p : ℝ ↦ bernoulliBoolMeasure p s) = fun p ↦
      ENNReal.ofReal (1 - max 0 (min 1 p)) * s.indicator 1 false +
        ENNReal.ofReal (max 0 (min 1 p)) * s.indicator 1 true := by
    funext p; simp [bernoulliBoolMeasure_def]
  rw [heq]
  have hm : Measurable (fun p : ℝ ↦ max 0 (min 1 p)) :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  exact ((measurable_const.sub hm).ennreal_ofReal.mul measurable_const).add
    (hm.ennreal_ofReal.mul measurable_const)

end BernoulliBoolMeasure

/-! ### 3. General Beta–Bernoulli Hesitant-Record Markov Theorem -/

section HesitantRecordMarkov

/-- Transition predicate for a Beta–Bernoulli hesitant-record Markov process `(V, B)` with
shape parameter `theta`: each `V n` and `B n` is measurable, `V 0` has law `betaMeasure theta 1`,
and conditional on `(B 1, …, B n)` and `V n`, step `n + 1` remains at `V n` (`B (n + 1) = false`)
with probability `1 - V n` and moves to `V n * W` (`B (n + 1) = true`, `W ~ betaMeasure theta 1`)
with probability `V n`. -/
def HasBetaHesitantTransitions {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (B : ℕ → Ω → Bool) (theta : ℝ) : Prop :=
  (∀ n, Measurable (V n)) ∧ (∀ n, Measurable (B n)) ∧
    HasLaw (V 0) (betaMeasure theta 1) P ∧
    (∀ (n : ℕ) (φ : (Fin n → Bool) → ℝ≥0∞) (g : ℝ → ℝ≥0∞),
      Measurable φ → Measurable g →
        (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
            (if B (n + 1) ω = false then g (V (n + 1) ω) else 0) ∂P =
          ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
            (ENNReal.ofReal (1 - V n ω) * g (V n ω)) ∂P) ∧
        (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
            (if B (n + 1) ω = true then g (V (n + 1) ω) else 0) ∂P =
          ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
            (ENNReal.ofReal (V n ω) * ∫⁻ w, g (V n ω * w) ∂betaMeasure theta 1) ∂P))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.HasBetaHesitantTransitions`. -/
theorem hasBetaHesitantTransitions_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (B : ℕ → Ω → Bool) (theta : ℝ) :
    HasBetaHesitantTransitions P V B theta =
      ((∀ n, Measurable (V n)) ∧ (∀ n, Measurable (B n)) ∧
        HasLaw (V 0) (betaMeasure theta 1) P ∧
        (∀ (n : ℕ) (φ : (Fin n → Bool) → ℝ≥0∞) (g : ℝ → ℝ≥0∞),
          Measurable φ → Measurable g →
            (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (if B (n + 1) ω = false then g (V (n + 1) ω) else 0) ∂P =
              ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (ENNReal.ofReal (1 - V n ω) * g (V n ω)) ∂P) ∧
            (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (if B (n + 1) ω = true then g (V (n + 1) ω) else 0) ∂P =
              ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (ENNReal.ofReal (V n ω) *
                  ∫⁻ w, g (V n ω * w) ∂betaMeasure theta 1) ∂P))) := (rfl)

/-- Characterization of `PaperLib.ProbabilityTheory.HasBetaHesitantTransitions`. -/
@[grind =]
theorem hasBetaHesitantTransitions_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (B : ℕ → Ω → Bool) (theta : ℝ) :
    HasBetaHesitantTransitions P V B theta ↔
      ((∀ n, Measurable (V n)) ∧ (∀ n, Measurable (B n)) ∧
        HasLaw (V 0) (betaMeasure theta 1) P ∧
        (∀ (n : ℕ) (φ : (Fin n → Bool) → ℝ≥0∞) (g : ℝ → ℝ≥0∞),
          Measurable φ → Measurable g →
            (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (if B (n + 1) ω = false then g (V (n + 1) ω) else 0) ∂P =
              ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (ENNReal.ofReal (1 - V n ω) * g (V n ω)) ∂P) ∧
            (∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (if B (n + 1) ω = true then g (V (n + 1) ω) else 0) ∂P =
              ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
                (ENNReal.ofReal (V n ω) *
                  ∫⁻ w, g (V n ω * w) ∂betaMeasure theta 1) ∂P))) := Iff.rfl

section TransitionProjections

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ}

/-- Every value coordinate `V n` of a hesitant-record process is measurable. -/
theorem HasBetaHesitantTransitions.measurable_val
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ) : Measurable (V n) :=
  hT.1 n

/-- Every Boolean indicator `B n` of a hesitant-record process is measurable. -/
theorem HasBetaHesitantTransitions.measurable_bool
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ) : Measurable (B n) :=
  hT.2.1 n

/-- The initial value `V 0` has law `betaMeasure theta 1`. -/
theorem HasBetaHesitantTransitions.hasLaw_zero
    (hT : HasBetaHesitantTransitions P V B theta) :
    HasLaw (V 0) (betaMeasure theta 1) P :=
  hT.2.2.1

/-- Rejection transition integral identity under `HasBetaHesitantTransitions`. -/
theorem HasBetaHesitantTransitions.lintegral_false
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ)
    {φ : (Fin n → Bool) → ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
        (if B (n + 1) ω = false then g (V (n + 1) ω) else 0) ∂P =
      ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) * (ENNReal.ofReal (1 - V n ω) * g (V n ω)) ∂P :=
  (hT.2.2.2 n φ g hφ hg).1

/-- Acceptance transition integral identity under `HasBetaHesitantTransitions`. -/
theorem HasBetaHesitantTransitions.lintegral_true
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ)
    {φ : (Fin n → Bool) → ℝ≥0∞} {g : ℝ → ℝ≥0∞} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
        (if B (n + 1) ω = true then g (V (n + 1) ω) else 0) ∂P =
      ∫⁻ ω, φ (fun i ↦ B (i.1 + 1) ω) *
        (ENNReal.ofReal (V n ω) * ∫⁻ w, g (V n ω * w) ∂betaMeasure theta 1) ∂P :=
  (hT.2.2.2 n φ g hφ hg).2

/-- Any measure satisfying `HasBetaHesitantTransitions` with `0 < theta` is a probability
measure. -/
theorem HasBetaHesitantTransitions.isProbabilityMeasure
    (htheta : 0 < theta) (hT : HasBetaHesitantTransitions P V B theta) :
    IsProbabilityMeasure P := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  exact hT.hasLaw_zero.isProbabilityMeasure

end TransitionProjections

private lemma one_sub_mul_betaPDFReal {theta : ℝ} (htheta : 0 < theta) (n : ℕ) (v : ℝ) :
    (1 - v) * betaPDFReal theta (n + 1) v =
      (((n : ℝ) + 1) / (theta + (n : ℝ) + 1)) * betaPDFReal theta (n + 2) v := by
  have hbeta : beta theta ((n : ℝ) + 2) =
      (((n : ℝ) + 1) / (theta + (n : ℝ) + 1)) * beta theta ((n : ℝ) + 1) := by
    rw [beta_comm theta ((n : ℝ) + 2), show (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 by ring,
      beta_add_one_left (by positivity) (by positivity), beta_comm ((n : ℝ) + 1) theta]
    congr 1; ring
  simp only [betaPDFReal]
  split_ifs with hv
  · have h1v : 0 < 1 - v := sub_pos.mpr hv.2
    have hpow : (1 - v) * (1 - v) ^ (((n : ℝ) + 1) - 1) = (1 - v) ^ (((n : ℝ) + 2) - 1) := by
      rw [show (((n : ℝ) + 2) - 1) = 1 + (((n : ℝ) + 1) - 1) by ring, Real.rpow_add h1v,
        Real.rpow_one]
    have hb1 : beta theta ((n : ℝ) + 1) ≠ 0 := (beta_pos htheta (by positivity)).ne'
    have hb2 : beta theta ((n : ℝ) + 2) ≠ 0 := (beta_pos htheta (by positivity)).ne'
    calc
      (1 - v) * (1 / beta theta ((n : ℝ) + 1) * v ^ (theta - 1) *
          (1 - v) ^ (((n : ℝ) + 1) - 1))
          = (1 / beta theta ((n : ℝ) + 1)) * v ^ (theta - 1) *
              ((1 - v) * (1 - v) ^ (((n : ℝ) + 1) - 1)) := by ring
      _ = (((n : ℝ) + 1) / (theta + (n : ℝ) + 1)) *
            (1 / beta theta ((n : ℝ) + 2) * v ^ (theta - 1) *
              (1 - v) ^ (((n : ℝ) + 2) - 1)) := by
          rw [hpow, hbeta]; field_simp [hb1, hb2]
  · simp

private lemma mul_betaPDFReal {theta : ℝ} (htheta : 0 < theta) (n : ℕ) (v : ℝ) :
    v * betaPDFReal theta (n + 1) v =
      (theta / (theta + (n : ℝ) + 1)) * betaPDFReal (theta + 1) (n + 1) v := by
  rw [TauCeti.Probability.betaPDFReal_add_one_left (β := (n : ℝ) + 1) htheta.ne' (by positivity) v]
  have hden : theta + ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [htheta.ne', hden]
  ring

private lemma lintegral_one_sub_mul_betaMeasure {theta : ℝ} (htheta : 0 < theta) (n : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, ENNReal.ofReal (1 - v) * g v ∂betaMeasure theta (n + 1) =
      bernoulliBoolMeasure (theta / (theta + n + 1)) {false} *
        ∫⁻ v, g v ∂betaMeasure theta (n + 2) := by
  have h0 : 0 ≤ theta / (theta + (n : ℝ) + 1) := by positivity
  have h1 : theta / (theta + (n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h1sub : 1 - theta / (theta + (n : ℝ) + 1) = ((n : ℝ) + 1) / (theta + (n : ℝ) + 1) := by
    have hden : theta + (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hm1 : Measurable (fun v : ℝ ↦ ENNReal.ofReal (1 - v) * g v) :=
    (measurable_const.sub measurable_id).ennreal_ofReal.mul hg
  rw [bernoulliBoolMeasure_singleton_false_of_mem_Icc h0 h1, h1sub,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_betaPDFReal theta _).ennreal_ofReal hm1,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_betaPDFReal theta _).ennreal_ofReal hg,
    ← lintegral_const_mul _ ((measurable_betaPDFReal theta _).ennreal_ofReal.mul hg)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : 0 < v ∧ v < 1
  · have hv_nn : 0 ≤ betaPDFReal theta (n + 1) v :=
      TauCeti.Probability.betaPDFReal_nonneg htheta (by positivity) v
    have hc_nn : 0 ≤ ((n : ℝ) + 1) / (theta + (n : ℝ) + 1) := by positivity
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hv_nn, ← ENNReal.ofReal_mul hc_nn,
      mul_comm (betaPDFReal theta (n + 1) v), one_sub_mul_betaPDFReal htheta n v]
  · have hz1 : betaPDFReal theta (n + 1) v = 0 := by simp [betaPDFReal, hv]
    have hz2 : betaPDFReal theta (n + 2) v = 0 := by simp [betaPDFReal, hv]
    simp [hz1, hz2]

private lemma lintegral_self_mul_betaMeasure {theta : ℝ} (htheta : 0 < theta) (n : ℕ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v, ENNReal.ofReal v * ∫⁻ w, g (v * w) ∂betaMeasure theta 1 ∂betaMeasure theta (n + 1) =
      bernoulliBoolMeasure (theta / (theta + n + 1)) {true} *
        ∫⁻ v, g v ∂betaMeasure theta (n + 2) := by
  have h0 : 0 ≤ theta / (theta + (n : ℝ) + 1) := by positivity
  have h1 : theta / (theta + (n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure (betaMeasure (theta + 1) (n + 1)) :=
    isProbabilityMeasureBeta (by positivity) (by positivity)
  have hinner_meas : Measurable (fun v : ℝ ↦ ∫⁻ w, g (v * w) ∂betaMeasure theta 1) :=
    Measurable.lintegral_prod_right (hg.comp (measurable_fst.mul measurable_snd))
  have hm1 : Measurable (fun v : ℝ ↦ ENNReal.ofReal v * ∫⁻ w, g (v * w) ∂betaMeasure theta 1) :=
    measurable_id.ennreal_ofReal.mul hinner_meas
  have hstep1 :
      ∫⁻ v, ENNReal.ofReal v * ∫⁻ w, g (v * w) ∂betaMeasure theta 1
          ∂betaMeasure theta (n + 1) =
        ENNReal.ofReal (theta / (theta + (n : ℝ) + 1)) *
          ∫⁻ v, ∫⁻ w, g (v * w) ∂betaMeasure theta 1 ∂betaMeasure (theta + 1) (n + 1) := by
    have hβ1 : betaMeasure theta (n + 1) =
        volume.withDensity fun x ↦ ENNReal.ofReal (betaPDFReal theta (n + 1) x) :=
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal theta ((n : ℝ) + 1)
    have hβ2 : betaMeasure (theta + 1) (n + 1) =
        volume.withDensity fun x ↦ ENNReal.ofReal (betaPDFReal (theta + 1) (n + 1) x) :=
      TauCeti.Probability.betaMeasure_eq_withDensity_ofReal (theta + 1) ((n : ℝ) + 1)
    rw [hβ1, hβ2,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_betaPDFReal theta _).ennreal_ofReal hm1,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_betaPDFReal (theta + 1) _).ennreal_ofReal
        hinner_meas,
      ← lintegral_const_mul _ ((measurable_betaPDFReal (theta + 1) _).ennreal_ofReal.mul
        hinner_meas)]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv : 0 < v ∧ v < 1
    · have hv_nn : 0 ≤ betaPDFReal theta (n + 1) v :=
        TauCeti.Probability.betaPDFReal_nonneg htheta (by positivity) v
      have hc_nn : 0 ≤ theta / (theta + (n : ℝ) + 1) := by positivity
      simp only [Pi.mul_apply]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hv_nn, ← ENNReal.ofReal_mul hc_nn,
        mul_comm (betaPDFReal theta (n + 1) v), mul_betaPDFReal htheta n v]
    · have hz1 : betaPDFReal theta (n + 1) v = 0 := by simp [betaPDFReal, hv]
      have hz2 : betaPDFReal (theta + 1) (n + 1) v = 0 := by simp [betaPDFReal, hv]
      simp [hz1, hz2]
  have hprod_swap :
      ∫⁻ v, ∫⁻ w, g (v * w) ∂betaMeasure theta 1 ∂betaMeasure (theta + 1) (n + 1) =
        ∫⁻ z : ℝ × ℝ, g (z.1 * z.2)
          ∂((betaMeasure theta 1).prod (betaMeasure (theta + 1) (n + 1))) := by
    rw [lintegral_prod_symm (fun z : ℝ × ℝ ↦ g (z.1 * z.2))
      (hg.comp (measurable_fst.mul measurable_snd)).aemeasurable]
    congr 1; funext v; congr 1; funext w; rw [mul_comm]
  rw [bernoulliBoolMeasure_singleton_true_of_mem_Icc h0 h1, hstep1, hprod_swap,
    ← lintegral_map hg (show Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) from
      measurable_fst.mul measurable_snd),
    TauCeti.Probability.map_mul_prod_betaMeasure htheta zero_lt_one (by positivity),
    show (1 : ℝ) + ((n : ℝ) + 1) = (n : ℝ) + 2 by ring]

private lemma pi_fin_zero_eq_dirac (μ : Fin 0 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi μ = Measure.dirac default := by
  have huniq : ∀ x : Fin 0 → Bool, x = default := fun x ↦ funext fun i ↦ Fin.elim0 i
  ext s _
  by_cases hs : default ∈ s
  · have hs_eq : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by rwa [huniq x]
    rw [hs_eq, measure_univ, measure_univ]
  · have hs_eq : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rw [huniq x] at hx; exact hs hx
    rw [hs_eq, measure_empty, measure_empty]

private lemma hasLaw_prefixBool_prod_beta_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ)
    (ih : HasLaw (fun ω ↦ (fun i : Fin n ↦ B (i.1 + 1) ω, V n ω))
      ((Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))).prod
        (betaMeasure theta (n + 1))) P) :
    HasLaw (fun ω ↦ (fun i : Fin (n + 1) ↦ B (i.1 + 1) ω, V (n + 1) ω))
      ((Measure.pi fun i : Fin (n + 1) ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))).prod
        (betaMeasure theta ((n + 1 : ℕ) + 1))) P := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  let μn : Measure (Fin n → Bool) :=
    Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))
  let βn : Measure ℝ := betaMeasure theta (n + 1)
  let βn1 : Measure ℝ := betaMeasure theta (n + 2)
  let pn : ℝ := theta / (theta + n + 1)
  let Xn : Ω → Fin n → Bool := fun ω i ↦ B (i.1 + 1) ω
  have hXn_meas : Measurable Xn := measurable_pi_iff.mpr fun i ↦ hT.measurable_bool (i.1 + 1)
  have hBn1_meas : Measurable (B (n + 1)) := hT.measurable_bool (n + 1)
  have hVn1_meas : Measurable (V (n + 1)) := hT.measurable_val (n + 1)
  have _ : IsProbabilityMeasure βn := isProbabilityMeasureBeta htheta (by positivity)
  have _ : IsProbabilityMeasure βn1 := isProbabilityMeasureBeta htheta (by positivity)
  have hpair :
      P.map (fun ω ↦ (Xn ω, (B (n + 1) ω, V (n + 1) ω))) =
        μn.prod ((bernoulliBoolMeasure pn).prod βn1) := by
    refine (Measure.prod_eq fun A C hA hC ↦ ?_).symm
    rw [Measure.map_apply (hXn_meas.prodMk (hBn1_meas.prodMk hVn1_meas)) (hA.prod hC),
      ← lintegral_indicator_one ((hXn_meas.prodMk (hBn1_meas.prodMk hVn1_meas)) (hA.prod hC))]
    let Cf : Set ℝ := {v : ℝ | (false, v) ∈ C}
    let Ct : Set ℝ := {v : ℝ | (true, v) ∈ C}
    have hCf : MeasurableSet Cf := hC.preimage (measurable_const.prodMk measurable_id)
    have hCt : MeasurableSet Ct := hC.preimage (measurable_const.prodMk measurable_id)
    let φ : (Fin n → Bool) → ℝ≥0∞ := A.indicator 1
    let gf : ℝ → ℝ≥0∞ := Cf.indicator 1
    let gt : ℝ → ℝ≥0∞ := Ct.indicator 1
    have hφ : Measurable φ := measurable_one.indicator hA
    have hgf : Measurable gf := measurable_one.indicator hCf
    have hgt : Measurable gt := measurable_one.indicator hCt
    have hind_eq :
        ((fun ω ↦ (Xn ω, (B (n + 1) ω, V (n + 1) ω))) ⁻¹' (A ×ˢ C)).indicator
            (1 : Ω → ℝ≥0∞) =
          fun ω ↦ φ (Xn ω) * (if B (n + 1) ω = false then gf (V (n + 1) ω) else 0) +
            φ (Xn ω) * (if B (n + 1) ω = true then gt (V (n + 1) ω) else 0) := by
      funext ω
      cases hB : B (n + 1) ω <;> by_cases hXA : Xn ω ∈ A
      · by_cases hCmem : (false, V (n + 1) ω) ∈ C <;> simp [φ, gf, Cf, hB, hXA, hCmem]
      · simp [φ, hB, hXA]
      · by_cases hCmem : (true, V (n + 1) ω) ∈ C <;> simp [φ, gt, Ct, hB, hXA, hCmem]
      · simp [φ, hB, hXA]
    have hf_meas : Measurable fun ω ↦
        φ (Xn ω) * (if B (n + 1) ω = false then gf (V (n + 1) ω) else 0) :=
      (hφ.comp hXn_meas).mul
        (Measurable.ite (hBn1_meas (measurableSet_singleton false)) (hgf.comp hVn1_meas)
          measurable_const)
    rw [hind_eq, lintegral_add_left hf_meas, hT.lintegral_false n hφ hgf,
      hT.lintegral_true n hφ hgt]
    have hf_ih :
        ∫⁻ ω, φ (Xn ω) * (ENNReal.ofReal (1 - V n ω) * gf (V n ω)) ∂P =
          μn A * (bernoulliBoolMeasure pn {false} * βn1 Cf) := by
      have hm_f : Measurable (fun p : (Fin n → Bool) × ℝ ↦
          φ p.1 * (ENNReal.ofReal (1 - p.2) * gf p.2)) := by fun_prop
      rw [ih.lintegral_comp hm_f.aemeasurable, lintegral_prod _ hm_f.aemeasurable]
      have hinner :
          (fun u : Fin n → Bool ↦ ∫⁻ v, φ u * (ENNReal.ofReal (1 - v) * gf v) ∂βn) =
            fun u ↦ φ u * (bernoulliBoolMeasure pn {false} * βn1 Cf) := by
        funext u
        rw [lintegral_const_mul _ (by fun_prop : Measurable (fun v : ℝ ↦
          ENNReal.ofReal (1 - v) * gf v))]
        congr 1
        rw [show βn = betaMeasure theta (n + 1) from rfl,
          lintegral_one_sub_mul_betaMeasure htheta n hgf, lintegral_indicator_one hCf]
      rw [hinner, lintegral_mul_const _ hφ, lintegral_indicator_one hA]
    have ht_ih :
        ∫⁻ ω, φ (Xn ω) * (ENNReal.ofReal (V n ω) * ∫⁻ w, gt (V n ω * w) ∂betaMeasure theta 1)
            ∂P =
          μn A * (bernoulliBoolMeasure pn {true} * βn1 Ct) := by
      have hm_inner : Measurable (fun v : ℝ ↦ ∫⁻ w, gt (v * w) ∂betaMeasure theta 1) :=
        Measurable.lintegral_prod_right (hgt.comp (measurable_fst.mul measurable_snd))
      have hm_t : Measurable (fun p : (Fin n → Bool) × ℝ ↦
          φ p.1 * (ENNReal.ofReal p.2 * ∫⁻ w, gt (p.2 * w) ∂betaMeasure theta 1)) := by fun_prop
      rw [ih.lintegral_comp hm_t.aemeasurable, lintegral_prod _ hm_t.aemeasurable]
      have hinner :
          (fun u : Fin n → Bool ↦
              ∫⁻ v, φ u * (ENNReal.ofReal v * ∫⁻ w, gt (v * w) ∂betaMeasure theta 1) ∂βn) =
            fun u ↦ φ u * (bernoulliBoolMeasure pn {true} * βn1 Ct) := by
        funext u
        rw [lintegral_const_mul _ (by fun_prop : Measurable (fun v : ℝ ↦
          ENNReal.ofReal v * ∫⁻ w, gt (v * w) ∂betaMeasure theta 1))]
        congr 1
        rw [show βn = betaMeasure theta (n + 1) from rfl,
          lintegral_self_mul_betaMeasure htheta n hgt, lintegral_indicator_one hCt]
      rw [hinner, lintegral_mul_const _ hφ, lintegral_indicator_one hA]
    rw [hf_ih, ht_ih, ← mul_add, Measure.prod_apply hC, lintegral_bernoulliBoolMeasure,
      bernoulliBoolMeasure_singleton_false, bernoulliBoolMeasure_singleton_true]
    rfl
  let eBool := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) (Fin.last n)).symm
  let eTot : (Fin n → Bool) × (Bool × ℝ) ≃ᵐ (Fin (n + 1) → Bool) × ℝ :=
    (MeasurableEquiv.prodAssoc).symm.trans
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm.trans eBool) (MeasurableEquiv.refl ℝ))
  have he_mp : MeasurePreserving eTot
      (μn.prod ((bernoulliBoolMeasure pn).prod βn1))
      ((Measure.pi fun i : Fin (n + 1) ↦
        bernoulliBoolMeasure (theta / (theta + i.1 + 1))).prod βn1) := by
    have mp1 := (measurePreserving_prodAssoc μn (bernoulliBoolMeasure pn) βn1).symm
    have mp_swap : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin n → Bool) (β := Bool))
        (μn.prod (bernoulliBoolMeasure pn)) ((bernoulliBoolMeasure pn).prod μn) :=
      ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
    have mp_pi : MeasurePreserving eBool ((bernoulliBoolMeasure pn).prod μn)
        (Measure.pi fun i : Fin (n + 1) ↦
          bernoulliBoolMeasure (theta / (theta + i.1 + 1))) := by
      have hmp := (measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1)))
        (Fin.last n)).symm
      simpa [eBool, pn, μn, Fin.val_last, Fin.succAbove_last, Fin.val_castSucc] using hmp
    exact ((mp_pi.comp mp_swap).prod (MeasurePreserving.id βn1)).comp mp1
  have hcomp :
      (fun ω ↦ (fun i : Fin (n + 1) ↦ B (i.1 + 1) ω, V (n + 1) ω)) =
        eTot ∘ (fun ω ↦ (Xn ω, (B (n + 1) ω, V (n + 1) ω))) := by
    funext ω
    change (fun i : Fin (n + 1) ↦ B (i.1 + 1) ω, V (n + 1) ω) =
      (eBool (B (n + 1) ω, Xn ω), V (n + 1) ω)
    refine Prod.ext (funext fun i ↦ ?_) rfl
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [eBool, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp only [eBool, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk]
      rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
      simp [Xn, Fin.val_castSucc]
  have hm_succ : Measurable (fun ω ↦ (fun i : Fin (n + 1) ↦ B (i.1 + 1) ω, V (n + 1) ω)) :=
    (measurable_pi_iff.mpr fun (i : Fin (n + 1)) ↦ hT.measurable_bool (i.1 + 1)).prodMk hVn1_meas
  refine ⟨hm_succ.aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map eTot.measurable (hXn_meas.prodMk (hBn1_meas.prodMk hVn1_meas)),
    hpair, he_mp.map_eq]
  simp only [βn1, Nat.cast_succ]
  congr 2; ring

/-- **Beta–Bernoulli inductive joint law**: for `0 < theta` and any process `(V, B)` satisfying
`HasBetaHesitantTransitions P V B theta`, the prefix of Boolean record indicators
`(B 1, …, B n)` and the current level `V n` are independent with joint law
`(Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))).prod
  (betaMeasure theta (n + 1))`. -/
theorem hasLaw_prefixBool_prod_beta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ) :
    HasLaw (fun ω ↦ (fun i : Fin n ↦ B (i.1 + 1) ω, V n ω))
      ((Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))).prod
        (betaMeasure theta (n + 1))) P := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure htheta
  induction n with
  | zero =>
    have hm : Measurable (fun ω ↦ (fun i : Fin 0 ↦ B (i.1 + 1) ω, V 0 ω)) :=
      (measurable_pi_iff.mpr fun i ↦ Fin.elim0 i).prodMk (hT.measurable_val 0)
    refine ⟨hm.aemeasurable, ?_⟩
    have hfun : (fun ω ↦ (fun i : Fin 0 ↦ B (i.1 + 1) ω, V 0 ω)) =
        (fun v : ℝ ↦ ((default : Fin 0 → Bool), v)) ∘ V 0 := by
      funext ω; exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [hfun, ← Measure.map_map (by fun_prop) (hT.measurable_val 0), hT.hasLaw_zero.map_eq,
      pi_fin_zero_eq_dirac, Nat.cast_zero, zero_add, Measure.dirac_prod]
  | succ n ih => exact hasLaw_prefixBool_prod_beta_succ htheta hT n ih

private lemma hasLaw_prefixBool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ B (i.1 + 1) ω)
      (Measure.pi fun i : Fin n ↦ bernoulliBoolMeasure (theta / (theta + i.1 + 1))) P := by
  have _ : IsProbabilityMeasure (betaMeasure theta ((n : ℝ) + 1)) :=
    isProbabilityMeasureBeta htheta (by positivity)
  have h := (hasLaw_map measurable_fst.aemeasurable).comp (hasLaw_prefixBool_prod_beta htheta hT n)
  simpa [Function.comp_def, Measure.map_fst_prod] using h

/-- **Beta–Bernoulli record-indicator independence theorem**: for `0 < theta` and any process
`(V, B)` satisfying `HasBetaHesitantTransitions P V B theta`, the Boolean record indicators
`j ↦ (fun ω ↦ B (j + 1) ω)` are mutually independent under `P`. -/
theorem iIndepFun_betaHesitantBool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) :
    iIndepFun (fun j ω ↦ B (j + 1) ω) P := by
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure htheta
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  let n : ℕ := s.sup id + 1
  have hpref := hasLaw_prefixBool htheta hT n
  have hmarg (k : Fin n) : HasLaw (fun ω ↦ B (k.1 + 1) ω)
      (bernoulliBoolMeasure (theta / (theta + k.1 + 1))) P :=
    (measurePreserving_eval (fun i : Fin n ↦
      bernoulliBoolMeasure (theta / (theta + i.1 + 1))) k).fun_comp_hasLaw hpref
  have hindFin : iIndepFun (fun (k : Fin n) ω ↦ B (k.1 + 1) ω) P :=
    (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpref
  let emb : s → Fin n := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hemb : Function.Injective emb := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
  exact hindFin.precomp (g := emb) hemb

/-- Marginal law of `ω ↦ B (j + 1) ω`: `B (j + 1)` is Bernoulli with parameter
`theta / (theta + j + 1)`. -/
theorem hasLaw_betaHesitantBool {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) (j : ℕ) :
    HasLaw (fun ω ↦ B (j + 1) ω) (bernoulliBoolMeasure (theta / (theta + j + 1))) P := by
  have hpref := hasLaw_prefixBool htheta hT (j + 1)
  simpa [Fin.val_last] using (measurePreserving_eval (fun i : Fin (j + 1) ↦
    bernoulliBoolMeasure (theta / (theta + i.1 + 1))) (Fin.last j)).fun_comp_hasLaw hpref

/-- Marginal probability that step `j + 1` produces a record:
`P.real {ω | B (j + 1) ω = true} = theta / (theta + j + 1)`. -/
theorem probReal_betaHesitantBool_true {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) (j : ℕ) :
    P.real {ω | B (j + 1) ω = true} = theta / (theta + j + 1) := by
  have hmarg := hasLaw_betaHesitantBool htheta hT j
  have h0 : 0 ≤ theta / (theta + (j : ℝ) + 1) := by positivity
  have h1 : theta / (theta + (j : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [hmarg.measureReal_eq (p := fun b ↦ b = true) (measurableSet_singleton true),
    show {b : Bool | b = true} = {true} by ext b; simp,
    bernoulliBoolMeasure_real_singleton_true, max_zero_min_one_eq_self h0 h1]

end HesitantRecordMarkov

/-! ### 4. Record Count Generating Function, Stirling-First PMF, and Digamma Mean -/

section BetaRecordCount

/-- Total number of records observed up to step `j` (0-indexed horizon: `0` for `j = 0`, and
`1 + ∑ i ∈ range (j - 1), (B (i + 1)).toNat` for `1 ≤ j`). -/
def betaRecordCount (B : ℕ → Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + ∑ i ∈ Finset.range (j - 1), (B (i + 1)).toNat

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.betaRecordCount`. -/
theorem betaRecordCount_def (B : ℕ → Bool) (j : ℕ) :
    betaRecordCount B j =
      if j = 0 then 0 else 1 + ∑ i ∈ Finset.range (j - 1), (B (i + 1)).toNat := (rfl)

/-- At horizon `j = 0`, `betaRecordCount B 0 = 0`. -/
@[simp, grind =]
theorem betaRecordCount_zero (B : ℕ → Bool) : betaRecordCount B 0 = 0 := (rfl)

/-- At horizon `j = 1`, `betaRecordCount B 1 = 1`. -/
@[grind =]
theorem betaRecordCount_one (B : ℕ → Bool) : betaRecordCount B 1 = 1 := by
  simp [betaRecordCount_def]

/-- Successor evaluation of `PaperLib.ProbabilityTheory.betaRecordCount`. -/
@[simp, grind =]
theorem betaRecordCount_succ (B : ℕ → Bool) (j : ℕ) :
    betaRecordCount B (j + 1) = 1 + ∑ i ∈ Finset.range j, (B (i + 1)).toNat := by
  simp [betaRecordCount_def]

/-- One-step recurrence for `PaperLib.ProbabilityTheory.betaRecordCount` at positive horizons. -/
theorem betaRecordCount_succ_succ (B : ℕ → Bool) (j : ℕ) :
    betaRecordCount B (j + 2) = betaRecordCount B (j + 1) + (B (j + 1)).toNat := by
  rw [betaRecordCount_succ, betaRecordCount_succ, Finset.sum_range_succ, add_assoc]

/-- For `1 ≤ j`, at least `1` record is always counted. -/
theorem one_le_betaRecordCount (B : ℕ → Bool) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ betaRecordCount B j := by
  rw [betaRecordCount_def, ite_eq_right (by omega)]
  exact Nat.le_add_right 1 _

/-- At horizon `j`, `betaRecordCount B j ≤ j`. -/
theorem betaRecordCount_le (B : ℕ → Bool) (j : ℕ) : betaRecordCount B j ≤ j := by
  cases j with
  | zero => simp
  | succ n =>
    rw [betaRecordCount_succ]
    have hsum : ∑ i ∈ Finset.range n, (B (i + 1)).toNat ≤ n := by
      calc
        ∑ i ∈ Finset.range n, (B (i + 1)).toNat ≤ ∑ _i ∈ Finset.range n, 1 :=
          Finset.sum_le_sum fun i _ ↦ by cases B (i + 1) <;> simp
        _ = n := by simp
    omega

/-- Measurability of `ω ↦ betaRecordCount (fun m ↦ B m ω) j` when each `B m` is measurable. -/
@[fun_prop]
theorem measurable_betaRecordCount {Ω : Type*} [MeasurableSpace Ω] {B : ℕ → Ω → Bool}
    (hB : ∀ n, Measurable (B n)) (j : ℕ) :
    Measurable (fun ω ↦ betaRecordCount (fun m ↦ B m ω) j) := by
  cases j with
  | zero => simp [measurable_const]
  | succ n =>
    simp only [betaRecordCount_succ]
    refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (Measurable.of_discrete (f := fun b : Bool ↦ b.toNat)).comp (hB (i + 1))

/-- **Probability generating function of the Beta–Bernoulli record count**: for `0 < theta`,
`1 ≤ j`, and `x : ℝ`,
`∫ ω, x ^ betaRecordCount (fun m ↦ B m ω) j ∂P =
  x * ∏ i ∈ range (j - 1), (((i + 1 : ℝ) + theta * x) / ((i + 1 : ℝ) + theta))`. -/
theorem pgf_betaRecordCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ∫ ω, x ^ betaRecordCount (fun m ↦ B m ω) j ∂P =
      x * ∏ i ∈ Finset.range (j - 1), (((i + 1 : ℝ) + theta * x) / ((i + 1 : ℝ) + theta)) := by
  have hpref := hasLaw_prefixBool htheta hT (j - 1)
  have heq :
      (fun ω ↦ x ^ betaRecordCount (fun m ↦ B m ω) j) =
        fun ω ↦ x * ∏ i : Fin (j - 1), x ^ (B (i.1 + 1) ω).toNat := by
    funext ω
    rw [betaRecordCount_def, ite_eq_right (by omega), pow_add, pow_one,
      Fin.prod_univ_eq_prod_range (fun i ↦ x ^ (B (i + 1) ω).toNat), Finset.prod_pow_eq_pow_sum]
  rw [heq, integral_const_mul]
  congr 1
  have hcomp :
      (fun ω ↦ ∏ i : Fin (j - 1), x ^ (B (i.1 + 1) ω).toNat) =
        (fun b : Fin (j - 1) → Bool ↦ ∏ i : Fin (j - 1), x ^ (b i).toNat) ∘
          (fun ω (i : Fin (j - 1)) ↦ B (i.1 + 1) ω) := rfl
  rw [hcomp, hpref.integral_comp AEStronglyMeasurable.of_discrete,
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin (j - 1)) (b : Bool) ↦ x ^ b.toNat),
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_bernoulliBoolMeasure]
  have h0 : 0 ≤ theta / (theta + (i.1 : ℝ) + 1) := by positivity
  have h1 : theta / (theta + (i.1 : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i.1])
  rw [max_zero_min_one_eq_self h0 h1]
  simp only [Bool.toNat_false, pow_zero, mul_one, Bool.toNat_true, pow_one]
  have hden : (i.1 : ℝ) + 1 + theta ≠ 0 := by positivity
  have hden' : theta + (i.1 : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden, hden']
  ring

/-- **Stirling-first record-count probability mass function** (Zabinsky–Bulger–Khompatraporn 2010,
Proposition 5): for `0 < theta`, `1 ≤ j`, and `k : ℕ`,
`P.real {ω | betaRecordCount (fun m ↦ B m ω) j = k} =
  if k = 0 then 0 else theta ^ (k - 1) * Nat.stirlingFirst j k * Γ(1 + theta) / Γ(j + theta)`. -/
theorem probReal_betaRecordCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    P.real {ω | betaRecordCount (fun m ↦ B m ω) j = k} =
      if k = 0 then 0
      else theta ^ (k - 1) * (Nat.stirlingFirst j k : ℝ) *
        Real.Gamma (1 + theta) / Real.Gamma (j + theta) := by
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure htheta
  let K : Ω → ℕ := fun ω ↦ betaRecordCount (fun m ↦ B m ω) j
  have hK_meas : Measurable K := measurable_betaRecordCount hT.measurable_bool j
  have hK_range : ∀ ω, K ω ∈ Finset.Icc 1 j := fun ω ↦
    Finset.mem_Icc.mpr ⟨one_le_betaRecordCount _ hj, betaRecordCount_le _ j⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {ω | K ω = 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      have h1 := (Finset.mem_Icc.mp (hK_range ω)).1
      change K ω = 0 at hω
      omega
    simp [K, hempty]
  · by_cases hjk : j < k
    · have hempty : {ω | K ω = k} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have h2 := (Finset.mem_Icc.mp (hK_range ω)).2
        change K ω = k at hω
        omega
      simp [K, hempty, hk0, Nat.stirlingFirst_eq_zero_of_lt hjk]
    · have hk_mem : k ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let pProb : ℝ[X] := ∑ m ∈ Finset.Icc 1 j,
        Polynomial.C (P.real {ω | K ω = m}) * Polynomial.X ^ m
      let pTarget : ℝ[X] := ∑ m ∈ Finset.Icc 1 j,
        Polynomial.C (theta ^ (m - 1) * (Nat.stirlingFirst j m : ℝ) *
          Real.Gamma (1 + theta) / Real.Gamma (j + theta)) * Polynomial.X ^ m
      have hpoly_eq : pProb = pTarget := by
        refine Polynomial.funext fun x ↦ ?_
        have hdecomp : (fun ω ↦ x ^ K ω) =
            fun ω ↦ ∑ m ∈ Finset.Icc 1 j, {ω | K ω = m}.indicator (fun _ ↦ x ^ m) ω := by
          funext ω
          symm
          rw [Finset.sum_eq_single (K ω)]
          · simp
          · intro m _ hm; simp [Ne.symm hm]
          · intro hnot; exact absurd (hK_range ω) hnot
        have hint : ∀ m ∈ Finset.Icc 1 j,
            Integrable (fun ω ↦ {ω | K ω = m}.indicator (fun _ ↦ x ^ m) ω) P := fun m _ ↦
          (integrable_const (x ^ m)).indicator (hK_meas (measurableSet_singleton m))
        have heval_lhs : pProb.eval x = ∫ ω, x ^ K ω ∂P := by
          rw [hdecomp, MeasureTheory.integral_finsetSum _ hint]
          simp only [pProb, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [show {ω | K ω = m} = K ⁻¹' {m} from rfl,
            integral_indicator (hK_meas (measurableSet_singleton m)), setIntegral_const,
            smul_eq_mul, mul_comm]
        have hprod_den := prod_range_add_one_add_eq_gamma_div htheta hj
        have h1θ : Real.Gamma (1 + theta) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hjθ : Real.Gamma ((j : ℝ) + theta) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        have hpg := pgf_betaRecordCount htheta hT hj x
        have heval_rhs : pTarget.eval x = ∫ ω, x ^ K ω ∂P := by
          have hpoly_st := congrArg (Polynomial.eval x)
            (ascPochhammer_mul_stirlingFirst_poly theta hj)
          simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
            Polynomial.eval_pow] at hpoly_st
          have hmul_c :
              pTarget.eval x =
                (Real.Gamma (1 + theta) / Real.Gamma (j + theta)) *
                  ∑ m ∈ Finset.Icc 1 j,
                    theta ^ (m - 1) * (Nat.stirlingFirst j m : ℝ) * x ^ m := by
            simp only [pTarget, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [hmul_c, ← hpoly_st, hpg, Finset.prod_div_distrib, hprod_den]
          field_simp [h1θ, hjθ]
        exact heval_lhs.trans heval_rhs.symm
      have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hpoly_eq
      simp only [pProb, pTarget, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk_mem,
        ↓reduceIte] at hcoeff
      simpa [K, hk0] using hcoeff

/-- **Digamma expected record count** (Zabinsky–Bulger–Khompatraporn 2010, Proposition 6): for
`0 < theta` and `1 ≤ j`,
`∫ ω, (betaRecordCount (fun m ↦ B m ω) j : ℝ) ∂P =
  theta * (Real.digamma (j + theta) - Real.digamma theta)`. -/
theorem integral_betaRecordCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {B : ℕ → Ω → Bool} {theta : ℝ} (htheta : 0 < theta)
    (hT : HasBetaHesitantTransitions P V B theta) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ω, (betaRecordCount (fun m ↦ B m ω) j : ℝ) ∂P =
      theta * (Real.digamma (j + theta) - Real.digamma theta) := by
  have _ : IsProbabilityMeasure P := hT.isProbabilityMeasure htheta
  have hcast :
      (fun ω ↦ (betaRecordCount (fun m ↦ B m ω) j : ℝ)) =
        fun ω ↦ 1 + ∑ i ∈ Finset.range (j - 1), ((B (i + 1) ω).toNat : ℝ) := by
    funext ω; rw [betaRecordCount_def, ite_eq_right (by omega)]; push_cast; rfl
  have hint : ∀ i ∈ Finset.range (j - 1),
      Integrable (fun ω ↦ ((B (i + 1) ω).toNat : ℝ)) P := by
    intro i _
    have hm : AEMeasurable (fun ω ↦ ((B (i + 1) ω).toNat : ℝ)) P :=
      ((Measurable.of_discrete (f := fun b : Bool ↦ (b.toNat : ℝ))).comp
        (hT.measurable_bool (i + 1))).aemeasurable
    exact Integrable.of_mem_Icc 0 1 hm (ae_of_all P fun ω ↦ by cases B (i + 1) ω <;> simp)
  have hterm (i : ℕ) :
      ∫ ω, ((B (i + 1) ω).toNat : ℝ) ∂P = theta / (theta + i + 1) := by
    have hind_eq : (fun ω ↦ ((B (i + 1) ω).toNat : ℝ)) =
        (B (i + 1) ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext ω; cases hB : B (i + 1) ω <;> simp [hB]
    rw [hind_eq, integral_indicator ((hT.measurable_bool (i + 1)) (measurableSet_singleton true)),
      setIntegral_const, smul_eq_mul, mul_one]
    exact probReal_betaHesitantBool_true htheta hT i
  rw [hcast, integral_add (integrable_const 1) (MeasureTheory.integrable_finsetSum _ hint),
    integral_const, probReal_univ, one_smul, MeasureTheory.integral_finsetSum _ hint]
  simp_rw [hterm]
  have hj_succ : (j - 1) + 1 = j := Nat.sub_add_cancel hj
  have hsum :
      1 + ∑ i ∈ Finset.range (j - 1), theta / (theta + i + 1) =
        ∑ i ∈ Finset.range j, theta / (theta + i) := by
    rw [← hj_succ, Finset.sum_range_succ', Nat.cast_zero, add_zero, div_self htheta.ne', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_succ]; ring_nf
  rw [hsum, mul_digamma_add_nat_sub_eq_sum htheta j]

end BetaRecordCount

/-! ### 5. Canonical Beta–Bernoulli Hesitant-Record Markov Chain and Witness -/

section CanonicalChain

private def betaStepSampleMeasure (theta : ℝ) : Measure ℝ :=
  if 0 < theta then betaMeasure theta 1 else Measure.dirac 1

private instance instIsProbabilityMeasureBetaStepSampleMeasure (theta : ℝ) :
    IsProbabilityMeasure (betaStepSampleMeasure theta) := by
  by_cases htheta : 0 < theta
  · simp only [betaStepSampleMeasure, ite_eq_left htheta]
    exact isProbabilityMeasureBeta htheta zero_lt_one
  · simp only [betaStepSampleMeasure, ite_eq_right htheta]
    infer_instance

private def bernoulliBoolKernel : Kernel ℝ Bool where
  toFun := bernoulliBoolMeasure
  measurable' := measurable_bernoulliBoolMeasure

private instance : IsMarkovKernel bernoulliBoolKernel :=
  ⟨fun p ↦ instIsProbabilityMeasureBernoulliBoolMeasure p⟩

private def stepValKernel (theta : ℝ) : Kernel (ℝ × Bool) ℝ where
  toFun p := if p.2 then (betaStepSampleMeasure theta).map (fun w ↦ p.1 * w)
    else Measure.dirac p.1
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hm_map : Measurable (fun v : ℝ ↦ (betaStepSampleMeasure theta).map (fun w ↦ v * w) s) := by
      have heq : (fun v : ℝ ↦ (betaStepSampleMeasure theta).map (fun w ↦ v * w) s) =
          fun v ↦ ∫⁻ w, s.indicator 1 (v * w) ∂betaStepSampleMeasure theta := by
        funext v
        have hvm : Measurable (fun w : ℝ ↦ v * w) := measurable_const.mul measurable_id
        rw [Measure.map_apply hvm hs, ← lintegral_indicator_one (hvm hs)]
        congr 1
      rw [heq]
      exact Measurable.lintegral_prod_right ((measurable_one.indicator hs).comp
        (measurable_fst.mul measurable_snd))
    have hdir : Measurable (fun p : ℝ × Bool ↦ Measure.dirac p.1 s) := by
      have heq : (fun p : ℝ × Bool ↦ Measure.dirac p.1 s) = fun p ↦ s.indicator 1 p.1 := by
        funext p; rw [Measure.dirac_apply' _ hs]
      rw [heq]
      exact (measurable_one.indicator hs).comp measurable_fst
    have heq : (fun p : ℝ × Bool ↦
        (if p.2 then (betaStepSampleMeasure theta).map (fun w ↦ p.1 * w)
          else Measure.dirac p.1) s) =
        fun p : ℝ × Bool ↦
          if p.2 = true then (betaStepSampleMeasure theta).map (fun w ↦ p.1 * w) s
          else Measure.dirac p.1 s := by
      funext p; cases p.2 <;> simp
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true))
      (hm_map.comp measurable_fst) hdir

private instance (theta : ℝ) : IsMarkovKernel (stepValKernel theta) := by
  refine ⟨fun p ↦ ?_⟩
  by_cases hp : p.2 = true
  · simp only [stepValKernel, Kernel.coe_mk, ite_eq_left hp]
    have hvm : Measurable (fun w : ℝ ↦ p.1 * w) := measurable_const.mul measurable_id
    exact (Measure.isProbabilityMeasure_map_iff (μ := betaStepSampleMeasure theta)
      hvm.aemeasurable).mpr inferInstance
  · simp only [stepValKernel, Kernel.coe_mk, ite_eq_right hp]
    infer_instance

/-- One-step Markov kernel on `ℝ × Bool` for the Beta–Bernoulli hesitant-record chain: from state
level `v`, the next indicator `B` is drawn from `bernoulliBoolMeasure v`, with `V' = v` when
`B = false` and `V' = v * W` (`W ~ betaMeasure theta 1` for `0 < theta`, totalized to `dirac 1`
for `theta ≤ 0`) when `B = true`. -/
def betaHesitantStepKernel (theta : ℝ) : Kernel ℝ (ℝ × Bool) :=
  (bernoulliBoolKernel ⊗ₖ stepValKernel theta).map Prod.swap

/-- Markov kernel instance for `PaperLib.ProbabilityTheory.betaHesitantStepKernel`. -/
instance instIsMarkovKernelBetaHesitantStepKernel (theta : ℝ) :
    IsMarkovKernel (betaHesitantStepKernel theta) := by
  rw [betaHesitantStepKernel]
  exact Kernel.IsMarkovKernel.map _ measurable_swap

/-- Trajectory step kernel at time `n` for the canonical Beta–Bernoulli hesitant-record chain. -/
def betaHesitantTrajKernel (theta : ℝ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, ℝ × Bool) (ℝ × Bool) :=
  (betaHesitantStepKernel theta).comap (fun x ↦ (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) (by fun_prop)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.betaHesitantTrajKernel`. -/
theorem betaHesitantTrajKernel_def (theta : ℝ) (n : ℕ) :
    betaHesitantTrajKernel theta n =
      (betaHesitantStepKernel theta).comap (fun x ↦ (x ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)
        (by fun_prop) := (rfl)

/-- Markov kernel instance for `PaperLib.ProbabilityTheory.betaHesitantTrajKernel`. -/
instance instIsMarkovKernelBetaHesitantTrajKernel (theta : ℝ) (n : ℕ) :
    IsMarkovKernel (betaHesitantTrajKernel theta n) := by
  rw [betaHesitantTrajKernel_def]; infer_instance

/-- Canonical Beta–Bernoulli hesitant-record Markov chain measure on `ℕ → ℝ × Bool`, constructed via
Ionescu–Tulcea `Kernel.trajMeasure` starting from `(betaMeasure theta 1).prod (Measure.dirac true)`
and iterating `betaHesitantTrajKernel theta`. -/
def betaHesitantChainMeasure (theta : ℝ) : Measure (ℕ → ℝ × Bool) :=
  Kernel.trajMeasure ((betaMeasure theta 1).prod (Measure.dirac true))
    (betaHesitantTrajKernel theta)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.betaHesitantChainMeasure`. -/
theorem betaHesitantChainMeasure_def (theta : ℝ) :
    betaHesitantChainMeasure theta =
      Kernel.trajMeasure ((betaMeasure theta 1).prod (Measure.dirac true))
        (betaHesitantTrajKernel theta) := (rfl)

/-- When `0 < theta`, `PaperLib.ProbabilityTheory.betaHesitantChainMeasure theta` is a probability
measure. -/
theorem isProbabilityMeasure_betaHesitantChainMeasure {theta : ℝ} (htheta : 0 < theta) :
    IsProbabilityMeasure (betaHesitantChainMeasure theta) := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure ((betaMeasure theta 1).prod (Measure.dirac true)) :=
    inferInstance
  rw [betaHesitantChainMeasure_def]; infer_instance

/-- Lebesgue integration against the one-step hesitant-record Markov kernel
`betaHesitantStepKernel theta v` for `0 < theta`. -/
theorem lintegral_betaHesitantStepKernel {theta : ℝ} (htheta : 0 < theta) (v : ℝ)
    {f : ℝ × Bool → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂betaHesitantStepKernel theta v =
      ENNReal.ofReal (1 - max 0 (min 1 v)) * f (v, false) +
        ENNReal.ofReal (max 0 (min 1 v)) * ∫⁻ w, f (v * w, true) ∂betaMeasure theta 1 := by
  rw [betaHesitantStepKernel, Kernel.map_apply _ measurable_swap,
    lintegral_map hf measurable_swap,
    Kernel.lintegral_compProd (κ := bernoulliBoolKernel) (η := stepValKernel theta) v
      (f := fun bc : Bool × ℝ ↦ f bc.swap) (hf.comp measurable_swap)]
  have hinner :
      (fun b : Bool ↦ ∫⁻ r, f (Prod.swap (b, r)) ∂stepValKernel theta (v, b)) =
        fun b : Bool ↦ if b = false then f (v, false)
          else ∫⁻ w, f (v * w, true) ∂betaMeasure theta 1 := by
    funext b
    cases b
    · simp [stepValKernel, lintegral_dirac]
    · simp only [stepValKernel, Kernel.coe_mk, ↓reduceIte, betaStepSampleMeasure,
        ite_eq_left htheta, Prod.swap_prod_mk]
      exact lintegral_map (hf.comp (measurable_id.prodMk measurable_const))
        (measurable_const.mul measurable_id)
  rw [hinner]
  change ∫⁻ b, _ ∂bernoulliBoolMeasure v = _
  rw [lintegral_bernoulliBoolMeasure]
  simp

private lemma map_eval_zero_fst_betaHesitantChainMeasure {theta : ℝ} (htheta : 0 < theta) :
    (betaHesitantChainMeasure theta).map (fun x : ℕ → ℝ × Bool ↦ (x 0).1) =
      betaMeasure theta 1 := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure ((betaMeasure theta 1).prod (Measure.dirac true)) :=
    inferInstance
  let e0 := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) ↦ ℝ × Bool)
  have hf0 : (fun x : ℕ → ℝ × Bool ↦ x 0) = e0 ∘ Preorder.frestrictLe 0 := rfl
  have h0 : (betaHesitantChainMeasure theta).map (fun x : ℕ → ℝ × Bool ↦ x 0) =
      (betaMeasure theta 1).prod (Measure.dirac true) := by
    rw [hf0, ← Measure.map_map e0.measurable (Preorder.measurable_frestrictLe 0),
      betaHesitantChainMeasure_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e0.measurable e0.symm.measurable]
    simp [MeasurableEquiv.self_comp_symm]
  rw [← Function.comp_def Prod.fst (fun x : ℕ → ℝ × Bool ↦ x 0),
    ← Measure.map_map measurable_fst (measurable_pi_apply 0), h0, Measure.map_fst_prod,
    measure_univ, one_smul]

private lemma ae_mem_Ioo_betaHesitantChainMeasure {theta : ℝ} (htheta : 0 < theta) (n : ℕ) :
    ∀ᵐ x ∂betaHesitantChainMeasure theta, (x n).1 ∈ Set.Ioo (0 : ℝ) 1 := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure ((betaMeasure theta 1).prod (Measure.dirac true)) :=
    inferInstance
  have _ : IsProbabilityMeasure (betaHesitantChainMeasure theta) :=
    isProbabilityMeasure_betaHesitantChainMeasure htheta
  induction n with
  | zero =>
    refine ae_of_ae_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable ?_
    change ∀ᵐ y ∂(betaHesitantChainMeasure theta).map (fun x : ℕ → ℝ × Bool ↦ (x 0).1),
      y ∈ Set.Ioo (0 : ℝ) 1
    rw [map_eval_zero_fst_betaHesitantChainMeasure htheta]
    exact TauCeti.Probability.ae_mem_Ioo_betaMeasure theta 1
  | succ n ih =>
    let S : Set ℝ := Set.Ioo (0 : ℝ) 1
    have hS : MeasurableSet S := measurableSet_Ioo
    have hnull : (betaHesitantChainMeasure theta) {x | (x (n + 1)).1 ∉ S} = 0 := by
      let f : (Π _ : Finset.Iic n, ℝ × Bool) × (ℝ × Bool) → ℝ≥0∞ :=
        fun p ↦ Sᶜ.indicator 1 p.2.1
      have hf : Measurable f := (measurable_one.indicator hS.compl).comp
        (measurable_fst.comp measurable_snd)
      have hmap_eq :
          (betaHesitantChainMeasure theta) {x | (x (n + 1)).1 ∉ S} =
            ∫⁻ p, f p ∂((betaHesitantChainMeasure theta).map
              (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
        have hm1 : Measurable (fun x : ℕ → ℝ × Bool ↦ (x (n + 1)).1) :=
          measurable_fst.comp (measurable_pi_apply (n + 1))
        have hset : {x : ℕ → ℝ × Bool | (x (n + 1)).1 ∉ S} =
            (fun x : ℕ → ℝ × Bool ↦ (x (n + 1)).1) ⁻¹' Sᶜ := rfl
        have hmap_l :
            ∫⁻ p, f p ∂((betaHesitantChainMeasure theta).map
                (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) =
              ∫⁻ x, f (Preorder.frestrictLe n x, x (n + 1)) ∂betaHesitantChainMeasure theta :=
          lintegral_map hf
            ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))
        rw [hmap_l, hset, ← lintegral_indicator_one (hm1 hS.compl)]
        rfl
      rw [hmap_eq, betaHesitantChainMeasure_def,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
        Measure.lintegral_compProd hf]
      have hae_u : ∀ᵐ u ∂((betaHesitantChainMeasure theta).map (Preorder.frestrictLe n)),
          (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 ∈ S :=
        ae_map_iff (Preorder.measurable_frestrictLe n).aemeasurable
          (hS.preimage (measurable_fst.comp (measurable_pi_apply _))) |>.mpr ih
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae_u] with u hu
      change ∫⁻ z, Sᶜ.indicator 1 z.1 ∂(betaHesitantStepKernel theta
        (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) = 0
      have hf_ind : Measurable (fun z : ℝ × Bool ↦ Sᶜ.indicator (1 : ℝ → ℝ≥0∞) z.1) :=
        (measurable_one.indicator hS.compl).comp measurable_fst
      rw [lintegral_betaHesitantStepKernel htheta _ hf_ind]
      have hfalse0 :
          Sᶜ.indicator (1 : ℝ → ℝ≥0∞) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 = 0 := by simp [hu]
      have htrue0 : ∫⁻ w, Sᶜ.indicator (1 : ℝ → ℝ≥0∞)
          ((u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 * w) ∂betaMeasure theta 1 = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure theta 1] with w hw
        have hmul_lt : (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 * w < 1 :=
          (mul_lt_mul_of_pos_right hu.2 hw.1).trans (by linarith [hw.2])
        have hmem : (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 * w ∈ S := ⟨mul_pos hu.1 hw.1, hmul_lt⟩
        simp [hmem]
      rw [hfalse0, htrue0, mul_zero, mul_zero, add_zero]
    exact ae_iff.mpr hnull

/-- For `0 < theta`, the canonical Ionescu–Tulcea chain `betaHesitantChainMeasure theta`
satisfies `HasBetaHesitantTransitions` with coordinates `V n x := (x n).1` and `B n x := (x n).2`.
-/
theorem hasBetaHesitantTransitions_betaHesitantChainMeasure {theta : ℝ} (htheta : 0 < theta) :
    HasBetaHesitantTransitions (betaHesitantChainMeasure theta)
      (fun n x ↦ (x n).1) (fun n x ↦ (x n).2) theta := by
  have _ : IsProbabilityMeasure (betaMeasure theta 1) :=
    isProbabilityMeasureBeta htheta zero_lt_one
  have _ : IsProbabilityMeasure ((betaMeasure theta 1).prod (Measure.dirac true)) :=
    inferInstance
  have hV_meas : ∀ n, Measurable (fun x : ℕ → ℝ × Bool ↦ (x n).1) := fun n ↦
    measurable_fst.comp (measurable_pi_apply n)
  have hB_meas : ∀ n, Measurable (fun x : ℕ → ℝ × Bool ↦ (x n).2) := fun n ↦
    measurable_snd.comp (measurable_pi_apply n)
  refine ⟨hV_meas, hB_meas,
    ⟨(hV_meas 0).aemeasurable, map_eval_zero_fst_betaHesitantChainMeasure htheta⟩, ?_⟩
  intro n φ g hφ hg
  dsimp only
  let P := betaHesitantChainMeasure theta
  let Φ : (Π _ : Finset.Iic n, ℝ × Bool) → ℝ≥0∞ :=
    fun u ↦ φ (fun i ↦ (u ⟨i.1 + 1, Finset.mem_Iic.2 (by omega)⟩).2)
  have hΦ : Measurable Φ :=
    hφ.comp (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply _))
  have hΦ_pt (x : ℕ → ℝ × Bool) :
      φ (fun i ↦ (x (i.1 + 1)).2) = Φ (Preorder.frestrictLe n x) := rfl
  have hVn_pt (x : ℕ → ℝ × Bool) :
      (x n).1 = ((Preorder.frestrictLe n x) ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 := rfl
  have hfrestrict_step (ψ : ℝ × Bool → ℝ≥0∞) (hψ : Measurable ψ) :
      ∫⁻ x, Φ (Preorder.frestrictLe n x) * ψ (x (n + 1)) ∂P =
        ∫⁻ u, Φ u * ∫⁻ z, ψ z ∂betaHesitantStepKernel theta
          (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 ∂(P.map (Preorder.frestrictLe n)) := by
    have hm : Measurable (fun p : (Π _ : Finset.Iic n, ℝ × Bool) × (ℝ × Bool) ↦
        Φ p.1 * ψ p.2) := (hΦ.comp measurable_fst).mul (hψ.comp measurable_snd)
    have hmap_l :
        ∫⁻ x, Φ (Preorder.frestrictLe n x) * ψ (x (n + 1)) ∂P =
          ∫⁻ p, Φ p.1 * ψ p.2 ∂(P.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) :=
      (lintegral_map hm (f := fun p : (Π _ : Finset.Iic n, ℝ × Bool) × (ℝ × Bool) ↦ Φ p.1 * ψ p.2)
        (g := fun x : ℕ → ℝ × Bool ↦ (Preorder.frestrictLe n x, x (n + 1)))
        ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))).symm
    rw [hmap_l, show P = betaHesitantChainMeasure theta from rfl, betaHesitantChainMeasure_def,
      ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure,
      Measure.lintegral_compProd hm]
    refine lintegral_congr fun u ↦ ?_
    dsimp only
    rw [betaHesitantTrajKernel_def, Kernel.comap_apply, lintegral_const_mul _ hψ]
  constructor
  · let ψf : ℝ × Bool → ℝ≥0∞ := fun z ↦ if z.2 = false then g z.1 else 0
    have hψf : Measurable ψf :=
      Measurable.ite (measurable_snd (measurableSet_singleton false))
        (hg.comp measurable_fst) measurable_const
    have hlv : Measurable (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
        (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) := measurable_fst.comp (measurable_pi_apply _)
    have hm_rhs : Measurable (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
        Φ u * (ENNReal.ofReal (1 - max 0 (min 1 (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)) *
          g (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)) :=
      hΦ.mul (((measurable_const.sub (measurable_const.max
        (measurable_const.min hlv))).ennreal_ofReal).mul (hg.comp hlv))
    simp_rw [hΦ_pt]
    change ∫⁻ x, Φ (Preorder.frestrictLe n x) * ψf (x (n + 1)) ∂P = _
    rw [hfrestrict_step ψf hψf,
      show (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
          Φ u * ∫⁻ z, ψf z ∂betaHesitantStepKernel theta
            (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) =
        fun u ↦ Φ u * (ENNReal.ofReal (1 - max 0 (min 1 (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)) *
          g (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) from funext fun u ↦ by
        congr 1; rw [lintegral_betaHesitantStepKernel htheta _ hψf]; simp [ψf],
      lintegral_map hm_rhs (Preorder.measurable_frestrictLe n)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaHesitantChainMeasure htheta n] with x hx
    rw [← hVn_pt]
    simp [max_zero_min_one_eq_self hx.1.le hx.2.le]
  · let ψt : ℝ × Bool → ℝ≥0∞ := fun z ↦ if z.2 = true then g z.1 else 0
    have hψt : Measurable ψt :=
      Measurable.ite (measurable_snd (measurableSet_singleton true))
        (hg.comp measurable_fst) measurable_const
    have hlv : Measurable (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
        (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) := measurable_fst.comp (measurable_pi_apply _)
    have hm_int : Measurable (fun v : ℝ ↦ ∫⁻ w, g (v * w) ∂betaMeasure theta 1) :=
      Measurable.lintegral_prod_right (hg.comp (measurable_fst.mul measurable_snd))
    have hm_rhs : Measurable (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
        Φ u * (ENNReal.ofReal (max 0 (min 1 (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)) *
          ∫⁻ w, g ((u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 * w) ∂betaMeasure theta 1)) :=
      hΦ.mul (((measurable_const.max (measurable_const.min hlv)).ennreal_ofReal).mul
        (hm_int.comp hlv))
    simp_rw [hΦ_pt]
    change ∫⁻ x, Φ (Preorder.frestrictLe n x) * ψt (x (n + 1)) ∂P = _
    rw [hfrestrict_step ψt hψt,
      show (fun u : Π _ : Finset.Iic n, ℝ × Bool ↦
          Φ u * ∫⁻ z, ψt z ∂betaHesitantStepKernel theta
            (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1) =
        fun u ↦ Φ u * (ENNReal.ofReal (max 0 (min 1 (u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1)) *
          ∫⁻ w, g ((u ⟨n, Finset.mem_Iic.2 le_rfl⟩).1 * w) ∂betaMeasure theta 1) from
        funext fun u ↦ by
          congr 1; rw [lintegral_betaHesitantStepKernel htheta _ hψt]; simp [ψt],
      lintegral_map hm_rhs (Preorder.measurable_frestrictLe n)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_betaHesitantChainMeasure htheta n] with x hx
    rw [← hVn_pt]
    simp [max_zero_min_one_eq_self hx.1.le hx.2.le]

/-- Concrete witness on `betaHesitantChainMeasure 2` at horizon `j = 2` and count `k = 1`:
`P.real {x | betaRecordCount (fun m ↦ (x m).2) 2 = 1} = 1 / 3`. -/
theorem probReal_betaRecordCount_chain_two_two_one :
    (betaHesitantChainMeasure 2).real
        {x : ℕ → ℝ × Bool | betaRecordCount (fun m ↦ (x m).2) 2 = 1} =
      1 / 3 := by
  have hT := hasBetaHesitantTransitions_betaHesitantChainMeasure (theta := 2) (by norm_num)
  rw [probReal_betaRecordCount_eq (by norm_num) hT (j := 2) (by omega) 1,
    ite_eq_right one_ne_zero]
  have hst : Nat.stirlingFirst 2 1 = 1 := by simp [Nat.stirlingFirst]
  have hg3 : Real.Gamma (1 + (2 : ℝ)) = 2 := by
    rw [show (1 : ℝ) + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hg4 : Real.Gamma ((2 : ℕ) + (2 : ℝ)) = 6 := by
    rw [show ((2 : ℕ) : ℝ) + 2 = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hst, hg3, hg4]
  norm_num

/-- Concrete expected-record-count witness on `betaHesitantChainMeasure 2` at horizon `j = 2`:
`∫ x, (betaRecordCount (fun m ↦ (x m).2) 2 : ℝ) ∂betaHesitantChainMeasure 2 = 5 / 3`. -/
theorem integral_betaRecordCount_chain_two_two :
    ∫ x, (betaRecordCount (fun m ↦ (x m).2) 2 : ℝ) ∂betaHesitantChainMeasure 2 = 5 / 3 := by
  have hT := hasBetaHesitantTransitions_betaHesitantChainMeasure (theta := 2) (by norm_num)
  rw [integral_betaRecordCount (by norm_num) hT (j := 2) (by omega),
    mul_digamma_add_nat_sub_eq_sum (by norm_num : (0 : ℝ) < 2) 2, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num

end CanonicalChain

end PaperLib.ProbabilityTheory

end
