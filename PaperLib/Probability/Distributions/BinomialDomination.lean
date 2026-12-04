module

public import Mathlib.Probability.Distributions.Binomial

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Binomial Stochastic Order, Partition Averaging, and Conditional Binomial Domination

This module lifts the real-cast binomial first-order stochastic order from
`TauCeti.Probability.Distributions.Binomial.StochasticOrder` onto the native discrete binomial
law `ProbabilityTheory.binomial` (`Bin(n, p)` on `ℕ`) without requiring callers to cast to `ℝ`,
develops countable-partition conditional averaging and complement-splitting bounds for
`ProbabilityTheory.cond`, and proves conditional and unconditional binomial domination theorems
along with bridges to `PaperLib.Probability.Concentration.MultiplicativeChernoff` and
nontrivial mixed-binomial and sharpness witnesses:

- **Native binomial stochastic order**: monotonicity and antitonicity of `Bin(n, p)` in both the
  trial count `n` and the success probability `p` across `Set.Iic`, `Set.Ici`, `Set.Iio`,
  `Set.Ioi`, and real-valued threshold sets `{k : ℕ | (k : ℝ) ≤ x}`, `{k : ℕ | x ≤ (k : ℝ)}`,
  `{k : ℕ | (k : ℝ) < x}`, and `{k : ℕ | x < (k : ℝ)}`, in both `ℝ≥0∞` and `.real` forms.
- **Partition averaging & complement splitting**: upper bounds on `P[A | B]` from uniform bounds
  on a countable measurable partition `(s i)` of `B` (including `P B = 0` via `cond_eq_zero`),
  plus unconditional probability splitting `P.real A ≤ (P[|B]).real A + P.real Bᶜ` without
  measurability assumptions on `A` or `B`.
- **Conditional binomial domination & Chernoff bridges**: if `X` conditioned on each non-null cell
  of a partition (or fiber `Y ⁻¹' {y}` for `y ∈ E`) has law `Bin(f y, q y)` with `n ≤ f y` and
  `p ≤ q y` (resp. `f y ≤ n` and `q y ≤ p`), then `P[|Y ⁻¹' E]` is dominated in the lower (resp.
  upper) tail by `Bin(n, p)`, specializing to `X | Y ~ Bin(Y, p)` on `{ω | t₂ ≤ Y ω}` and
  `{ω | Y ω ≤ t₂}` and bridging directly to multiplicative Chernoff bounds.
- **Witness & sharpness**: a concrete `Bin(Y, 1/2)` mixture over `Y ~ Unif {1, 2, 3}` on `ℕ × ℕ`
  exhibiting strict nontrivial conditional lower- and upper-tail domination alongside explicit
  sharpness counterexamples when the trial-count bounds fail.

## Main declarations

- `ProbabilityTheory.binomial_real_Iic_antitone_trials`,
  `ProbabilityTheory.binomial_Iic_antitone_trials`,
  `ProbabilityTheory.binomial_real_Iic_antitone_prob`,
  `ProbabilityTheory.binomial_Iic_antitone_prob`,
  `ProbabilityTheory.binomial_real_Iic_anti`,
  `ProbabilityTheory.binomial_Iic_anti`: lower-tail antitonicity of `Bin(n, p)`.
- `ProbabilityTheory.binomial_real_Ici_mono_trials`,
  `ProbabilityTheory.binomial_Ici_mono_trials`,
  `ProbabilityTheory.binomial_real_Ici_monotone_prob`,
  `ProbabilityTheory.binomial_Ici_mono_prob`,
  `ProbabilityTheory.binomial_real_Ici_mono`,
  `ProbabilityTheory.binomial_Ici_mono`: upper-tail monotonicity of `Bin(n, p)`.
- `ProbabilityTheory.binomial_real_Iio_anti`,
  `ProbabilityTheory.binomial_Iio_anti`,
  `ProbabilityTheory.binomial_real_Ioi_mono`,
  `ProbabilityTheory.binomial_Ioi_mono`,
  `ProbabilityTheory.binomial_real_le_cast_anti`,
  `ProbabilityTheory.binomial_le_cast_anti`,
  `ProbabilityTheory.binomial_real_cast_le_mono`,
  `ProbabilityTheory.binomial_cast_le_mono`,
  `ProbabilityTheory.binomial_real_lt_cast_anti`,
  `ProbabilityTheory.binomial_lt_cast_anti`,
  `ProbabilityTheory.binomial_real_cast_lt_mono`,
  `ProbabilityTheory.binomial_cast_lt_mono`: strict and real-threshold native binomial order.
- `ProbabilityTheory.cond_le_of_partition`,
  `ProbabilityTheory.cond_real_le_of_partition`,
  `ProbabilityTheory.measure_inter_le_cond`,
  `ProbabilityTheory.measureReal_inter_le_cond`,
  `ProbabilityTheory.measure_le_cond_mul_add_compl`,
  `ProbabilityTheory.measure_le_cond_add_compl`,
  `ProbabilityTheory.measureReal_le_cond_real_add_compl`: partition averaging and unconditional
  complement splitting.
- `ProbabilityTheory.cond_apply_le_binomial_of_partition`,
  `ProbabilityTheory.cond_real_le_binomial_of_partition`,
  `ProbabilityTheory.cond_apply_ge_binomial_of_partition`,
  `ProbabilityTheory.cond_real_ge_binomial_of_partition`,
  `ProbabilityTheory.cond_real_le_cast_binomial_of_partition`,
  `ProbabilityTheory.cond_real_cast_le_binomial_of_partition`: general countable-partition
  conditional binomial domination.
- `ProbabilityTheory.cond_le_le_binomial_of_forall_hasLaw`,
  `ProbabilityTheory.cond_real_le_le_binomial_of_forall_hasLaw`,
  `ProbabilityTheory.cond_real_le_cast_le_binomial_of_forall_hasLaw`,
  `ProbabilityTheory.cond_ge_le_binomial_of_forall_hasLaw`,
  `ProbabilityTheory.cond_real_ge_le_binomial_of_forall_hasLaw`,
  `ProbabilityTheory.cond_real_cast_le_le_binomial_of_forall_hasLaw`: fiberwise `Y ⁻¹' E`
  conditional binomial domination.
- `ProbabilityTheory.cond_le_le_binomial_of_hasLaw`,
  `ProbabilityTheory.cond_ge_le_binomial_of_hasLaw`,
  `ProbabilityTheory.cond_real_le_cast_binomial_of_hasLaw`,
  `ProbabilityTheory.cond_real_cast_le_binomial_of_hasLaw`,
  `ProbabilityTheory.cond_real_le_one_sub_mul_le_exp_of_hasLaw`,
  `ProbabilityTheory.cond_real_ge_one_add_mul_le_exp_of_hasLaw`,
  `ProbabilityTheory.cond_real_ge_one_add_mul_le_exp_div_three_of_hasLaw`,
  `ProbabilityTheory.measureReal_le_one_sub_mul_le_exp_add_compl_of_hasLaw`,
  `ProbabilityTheory.measureReal_ge_one_add_mul_le_exp_div_three_add_compl_of_hasLaw`:
  `ℕ`-valued conditioning specializations and multiplicative Chernoff bridges.
- `ProbabilityTheory.exists_nontrivial_conditional_binomialDomination_witness`: nontrivial
  three-component mixed-binomial witness and sharpness counterexamples.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Private Helpers -/

private lemma measure_le_of_measureReal_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t : Set α}
    (h : μ.real s ≤ ν.real t) : μ s ≤ ν t :=
  (ENNReal.toReal_le_toReal (measure_ne_top μ s) (measure_ne_top ν t)).1 h

private lemma binomial_real_Iic_eq_cdf (n : ℕ) (p : unitInterval) (t : ℕ) :
    Bin(n, p).real (Set.Iic t) = cdf Bin(ℝ, n, p) (t : ℝ) := by
  rw [Measure.cdf_map_natCast _ (Nat.cast_nonneg t), Nat.floor_natCast]

private lemma binomial_real_Ici_mono_of_Iic_anti {n m : ℕ} {p q : unitInterval}
    (h : ∀ k : ℕ, Bin(m, q).real (Set.Iic k) ≤ Bin(n, p).real (Set.Iic k)) (t : ℕ) :
    Bin(n, p).real (Set.Ici t) ≤ Bin(m, q).real (Set.Ici t) := by
  rcases t with _ | k
  · have h0 : (Set.Ici (0 : ℕ) : Set ℕ) = Set.univ := by ext j; simp
    rw [h0, probReal_univ, probReal_univ]
  · have hcompl (r : ℕ) (s : unitInterval) :
        Bin(r, s).real (Set.Ici (k + 1)) = 1 - Bin(r, s).real (Set.Iic k) := by
      rw [show (Set.Ici (k + 1) : Set ℕ) = (Set.Iic k)ᶜ by
          ext j; simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_Iic, not_le]; omega,
        probReal_compl_eq_one_sub measurableSet_Iic]
    rw [hcompl, hcompl]
    linarith [h k]

private lemma setOf_natCast_le_eq (x : ℝ) :
    {k : ℕ | (k : ℝ) ≤ x} = if 0 ≤ x then Set.Iic ⌊x⌋₊ else ∅ := by
  split_ifs with hx
  · ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; exact (Nat.le_floor_iff hx).symm
  · ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le (not_le.1 hx) (Nat.cast_nonneg k)

private lemma setOf_le_natCast_eq (x : ℝ) : {k : ℕ | x ≤ (k : ℝ)} = Set.Ici ⌈x⌉₊ := by
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ici]; exact Nat.ceil_le.symm

/-! ### Native Binomial First-Order Stochastic Order -/

section NativeBinomialOrder

/-- Increasing the trial count decreases the lower cumulative probability `Bin(n, p).real (Iic t)`
on `ℕ`. -/
theorem binomial_real_Iic_antitone_trials {n m : ℕ} (hnm : n ≤ m) (p : unitInterval) (t : ℕ) :
    Bin(m, p).real (Set.Iic t) ≤ Bin(n, p).real (Set.Iic t) := by
  rw [binomial_real_Iic_eq_cdf, binomial_real_Iic_eq_cdf]
  exact TauCeti.Probability.cdf_map_cast_binomial_le_of_le_trials hnm p (t : ℝ)

/-- Increasing the trial count decreases the lower cumulative `ℝ≥0∞`-measure `Bin(n, p) (Iic t)`. -/
theorem binomial_Iic_antitone_trials {n m : ℕ} (hnm : n ≤ m) (p : unitInterval) (t : ℕ) :
    Bin(m, p) (Set.Iic t) ≤ Bin(n, p) (Set.Iic t) :=
  measure_le_of_measureReal_le (binomial_real_Iic_antitone_trials hnm p t)

/-- Increasing the success probability decreases the lower cumulative probability
`Bin(n, p).real (Iic t)` on `ℕ`. -/
theorem binomial_real_Iic_antitone_prob (n : ℕ) {p q : unitInterval} (hpq : p ≤ q) (t : ℕ) :
    Bin(n, q).real (Set.Iic t) ≤ Bin(n, p).real (Set.Iic t) := by
  rw [binomial_real_Iic_eq_cdf, binomial_real_Iic_eq_cdf]
  exact TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob n hpq (t : ℝ)

/-- Increasing the success probability decreases the lower cumulative `ℝ≥0∞`-measure
`Bin(n, p) (Iic t)`. -/
theorem binomial_Iic_antitone_prob (n : ℕ) {p q : unitInterval} (hpq : p ≤ q) (t : ℕ) :
    Bin(n, q) (Set.Iic t) ≤ Bin(n, p) (Set.Iic t) :=
  measure_le_of_measureReal_le (binomial_real_Iic_antitone_prob n hpq t)

/-- Increasing both the trial count and the success probability decreases the lower cumulative
probability `Bin(n, p).real (Iic t)`. -/
theorem binomial_real_Iic_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (t : ℕ) : Bin(m, q).real (Set.Iic t) ≤ Bin(n, p).real (Set.Iic t) := by
  rw [binomial_real_Iic_eq_cdf, binomial_real_Iic_eq_cdf]
  exact TauCeti.Probability.cdf_map_cast_binomial_le hnm hpq (t : ℝ)

/-- Increasing both the trial count and the success probability decreases the lower cumulative
`ℝ≥0∞`-measure `Bin(n, p) (Iic t)`. -/
theorem binomial_Iic_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q) (t : ℕ) :
    Bin(m, q) (Set.Iic t) ≤ Bin(n, p) (Set.Iic t) :=
  measure_le_of_measureReal_le (binomial_real_Iic_anti hnm hpq t)

/-- Increasing the trial count increases the upper tail probability `Bin(n, p).real (Ici t)`
on `ℕ`. -/
theorem binomial_real_Ici_mono_trials {n m : ℕ} (hnm : n ≤ m) (p : unitInterval) (t : ℕ) :
    Bin(n, p).real (Set.Ici t) ≤ Bin(m, p).real (Set.Ici t) :=
  binomial_real_Ici_mono_of_Iic_anti (binomial_real_Iic_antitone_trials hnm p) t

/-- Increasing the trial count increases the upper tail `ℝ≥0∞`-measure `Bin(n, p) (Ici t)`. -/
theorem binomial_Ici_mono_trials {n m : ℕ} (hnm : n ≤ m) (p : unitInterval) (t : ℕ) :
    Bin(n, p) (Set.Ici t) ≤ Bin(m, p) (Set.Ici t) :=
  measure_le_of_measureReal_le (binomial_real_Ici_mono_trials hnm p t)

/-- Increasing the success probability increases the upper tail probability
`Bin(n, p).real (Ici t)` on `ℕ`. -/
theorem binomial_real_Ici_monotone_prob (n : ℕ) {p q : unitInterval} (hpq : p ≤ q) (t : ℕ) :
    Bin(n, p).real (Set.Ici t) ≤ Bin(n, q).real (Set.Ici t) :=
  binomial_real_Ici_mono_of_Iic_anti (binomial_real_Iic_antitone_prob n hpq) t

/-- Increasing the success probability increases the upper tail `ℝ≥0∞`-measure
`Bin(n, p) (Ici t)`. -/
theorem binomial_Ici_mono_prob (n : ℕ) {p q : unitInterval} (hpq : p ≤ q) (t : ℕ) :
    Bin(n, p) (Set.Ici t) ≤ Bin(n, q) (Set.Ici t) :=
  measure_le_of_measureReal_le (binomial_real_Ici_monotone_prob n hpq t)

/-- Increasing both the trial count and the success probability increases the upper tail probability
`Bin(n, p).real (Ici t)`. -/
theorem binomial_real_Ici_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (t : ℕ) : Bin(n, p).real (Set.Ici t) ≤ Bin(m, q).real (Set.Ici t) :=
  binomial_real_Ici_mono_of_Iic_anti (binomial_real_Iic_anti hnm hpq) t

/-- Increasing both the trial count and the success probability increases the upper tail
`ℝ≥0∞`-measure `Bin(n, p) (Ici t)`. -/
theorem binomial_Ici_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q) (t : ℕ) :
    Bin(n, p) (Set.Ici t) ≤ Bin(m, q) (Set.Ici t) :=
  measure_le_of_measureReal_le (binomial_real_Ici_mono hnm hpq t)

/-- Strict lower-tail antitonicity of `Bin(n, p).real (Iio t)` in both parameters. -/
theorem binomial_real_Iio_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (t : ℕ) : Bin(m, q).real (Set.Iio t) ≤ Bin(n, p).real (Set.Iio t) := by
  rcases t with _ | k
  · rw [show (Set.Iio (0 : ℕ) : Set ℕ) = ∅ by ext j; simp]
    simp
  · rw [show (Set.Iio (k + 1) : Set ℕ) = Set.Iic k by
      ext j; simp only [Set.mem_Iio, Set.mem_Iic]; omega]
    exact binomial_real_Iic_anti hnm hpq k

/-- Strict lower-tail antitonicity of `Bin(n, p) (Iio t)` in both parameters. -/
theorem binomial_Iio_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q) (t : ℕ) :
    Bin(m, q) (Set.Iio t) ≤ Bin(n, p) (Set.Iio t) :=
  measure_le_of_measureReal_le (binomial_real_Iio_anti hnm hpq t)

/-- Strict upper-tail monotonicity of `Bin(n, p).real (Ioi t)` in both parameters. -/
theorem binomial_real_Ioi_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (t : ℕ) : Bin(n, p).real (Set.Ioi t) ≤ Bin(m, q).real (Set.Ioi t) := by
  rw [show (Set.Ioi t : Set ℕ) = Set.Ici (t + 1) by
    ext j; simp only [Set.mem_Ioi, Set.mem_Ici]; omega]
  exact binomial_real_Ici_mono hnm hpq (t + 1)

/-- Strict upper-tail monotonicity of `Bin(n, p) (Ioi t)` in both parameters. -/
theorem binomial_Ioi_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q) (t : ℕ) :
    Bin(n, p) (Set.Ioi t) ≤ Bin(m, q) (Set.Ioi t) :=
  measure_le_of_measureReal_le (binomial_real_Ioi_mono hnm hpq t)

/-- Real-threshold lower-tail antitonicity `Bin(m, q).real {k | (k : ℝ) ≤ x} ≤
Bin(n, p).real {k | (k : ℝ) ≤ x}`. -/
theorem binomial_real_le_cast_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(m, q).real {k : ℕ | (k : ℝ) ≤ x} ≤ Bin(n, p).real {k : ℕ | (k : ℝ) ≤ x} := by
  rw [setOf_natCast_le_eq]
  split_ifs with hx
  · exact binomial_real_Iic_anti hnm hpq ⌊x⌋₊
  · simp

/-- Real-threshold lower-tail antitonicity `Bin(m, q) {k | (k : ℝ) ≤ x} ≤
Bin(n, p) {k | (k : ℝ) ≤ x}`. -/
theorem binomial_le_cast_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(m, q) {k : ℕ | (k : ℝ) ≤ x} ≤ Bin(n, p) {k : ℕ | (k : ℝ) ≤ x} :=
  measure_le_of_measureReal_le (binomial_real_le_cast_anti hnm hpq x)

/-- Real-threshold upper-tail monotonicity `Bin(n, p).real {k | x ≤ (k : ℝ)} ≤
Bin(m, q).real {k | x ≤ (k : ℝ)}`. -/
theorem binomial_real_cast_le_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(n, p).real {k : ℕ | x ≤ (k : ℝ)} ≤ Bin(m, q).real {k : ℕ | x ≤ (k : ℝ)} := by
  rw [setOf_le_natCast_eq]
  exact binomial_real_Ici_mono hnm hpq ⌈x⌉₊

/-- Real-threshold upper-tail monotonicity `Bin(n, p) {k | x ≤ (k : ℝ)} ≤
Bin(m, q) {k | x ≤ (k : ℝ)}`. -/
theorem binomial_cast_le_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(n, p) {k : ℕ | x ≤ (k : ℝ)} ≤ Bin(m, q) {k : ℕ | x ≤ (k : ℝ)} :=
  measure_le_of_measureReal_le (binomial_real_cast_le_mono hnm hpq x)

/-- Strict real-threshold lower-tail antitonicity `Bin(m, q).real {k | (k : ℝ) < x} ≤
Bin(n, p).real {k | (k : ℝ) < x}`. -/
theorem binomial_real_lt_cast_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(m, q).real {k : ℕ | (k : ℝ) < x} ≤ Bin(n, p).real {k : ℕ | (k : ℝ) < x} := by
  have hset : {k : ℕ | (k : ℝ) < x} = ({k : ℕ | x ≤ (k : ℝ)})ᶜ := by ext k; simp
  rw [hset, probReal_compl_eq_one_sub .of_discrete, probReal_compl_eq_one_sub .of_discrete]
  linarith [binomial_real_cast_le_mono hnm hpq x]

/-- Strict real-threshold lower-tail antitonicity `Bin(m, q) {k | (k : ℝ) < x} ≤
Bin(n, p) {k | (k : ℝ) < x}`. -/
theorem binomial_lt_cast_anti {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(m, q) {k : ℕ | (k : ℝ) < x} ≤ Bin(n, p) {k : ℕ | (k : ℝ) < x} :=
  measure_le_of_measureReal_le (binomial_real_lt_cast_anti hnm hpq x)

/-- Strict real-threshold upper-tail monotonicity `Bin(n, p).real {k | x < (k : ℝ)} ≤
Bin(m, q).real {k | x < (k : ℝ)}`. -/
theorem binomial_real_cast_lt_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(n, p).real {k : ℕ | x < (k : ℝ)} ≤ Bin(m, q).real {k : ℕ | x < (k : ℝ)} := by
  have hset : {k : ℕ | x < (k : ℝ)} = ({k : ℕ | (k : ℝ) ≤ x})ᶜ := by ext k; simp
  rw [hset, probReal_compl_eq_one_sub .of_discrete, probReal_compl_eq_one_sub .of_discrete]
  linarith [binomial_real_le_cast_anti hnm hpq x]

/-- Strict real-threshold upper-tail monotonicity `Bin(n, p) {k | x < (k : ℝ)} ≤
Bin(m, q) {k | x < (k : ℝ)}`. -/
theorem binomial_cast_lt_mono {n m : ℕ} {p q : unitInterval} (hnm : n ≤ m) (hpq : p ≤ q)
    (x : ℝ) : Bin(n, p) {k : ℕ | x < (k : ℝ)} ≤ Bin(m, q) {k : ℕ | x < (k : ℝ)} :=
  measure_le_of_measureReal_le (binomial_real_cast_lt_mono hnm hpq x)

end NativeBinomialOrder

/-! ### Partition Averaging and Unconditional Complement Splitting -/

section PartitionAndSplitting

/-- **Countable-partition conditional averaging**: if `(s i)` is a countable measurable pairwise
disjoint partition of `B` under a finite measure `P` and `P[A | s i] ≤ c` holds on every
non-null piece, then `P[A | B] ≤ c` (including when `P B = 0`, where `P[|B] = 0`). -/
theorem cond_le_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {B A : Set Ω} {s : ι → Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B) {c : ℝ≥0∞} (hbound : ∀ i, P (s i) ≠ 0 → P[A | s i] ≤ c) :
    P[A | B] ≤ c := by
  by_cases hPB : P B = 0
  · simp [cond_eq_zero_of_meas_eq_zero hPB]
  · have hBm : MeasurableSet B := hB ▸ MeasurableSet.iUnion hs
    have hrest : P.restrict B A = ∑' i, P.restrict (s i) A := by
      rw [← hB, Measure.restrict_iUnion hdisj hs, Measure.sum_apply_of_countable]
    have hterm : ∀ i, P.restrict (s i) A ≤ P (s i) * c := fun i ↦ by
      rw [Measure.restrict_apply' (hs i), Set.inter_comm]
      by_cases hsi : P (s i) = 0
      · have hnull : P (s i ∩ A) = 0 := measure_mono_null Set.inter_subset_left hsi
        simp [hsi, hnull]
      · rw [← cond_mul_eq_inter (hs i) A P, mul_comm]
        exact mul_le_mul_of_nonneg_left (hbound i hsi) bot_le
    have hsum : P (B ∩ A) ≤ P B * c := by
      calc
        P (B ∩ A) = P.restrict B A := by rw [Measure.restrict_apply' hBm, Set.inter_comm]
        _ = ∑' i, P.restrict (s i) A := hrest
        _ ≤ ∑' i, P (s i) * c := tsum_le_tsum hterm
        _ = (∑' i, P (s i)) * c := ENNReal.tsum_mul_right
        _ = P B * c := by rw [← hB, measure_iUnion hdisj hs]
    calc
      P[A | B] = (P B)⁻¹ * P (B ∩ A) := cond_apply hBm P A
      _ ≤ (P B)⁻¹ * (P B * c) := mul_le_mul_of_nonneg_left hsum bot_le
      _ = c := by rw [← mul_assoc, ENNReal.inv_mul_cancel hPB (measure_ne_top P B), one_mul]

/-- Real-valued version of `ProbabilityTheory.cond_le_of_partition` (requiring `0 ≤ c` to guard
the `P B = 0` branch where `(P[|B]).real A = 0`). -/
theorem cond_real_le_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {B A : Set Ω} {s : ι → Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i, P (s i) ≠ 0 → (P[|s i]).real A ≤ c) :
    (P[|B]).real A ≤ c := by
  have hle : P[A | B] ≤ ENNReal.ofReal c := by
    refine cond_le_of_partition hs hdisj hB fun i hsi ↦ ?_
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P[|s i] A) hc).2 (hbound i hsi)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hc hle

/-- Under a zero-or-probability measure `P` (covering every `IsProbabilityMeasure P` and every
conditional measure `P[|C]`), `P (A ∩ B) ≤ P[A | B]` without measurability assumptions. -/
theorem measure_inter_le_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] (B A : Set Ω) : P (A ∩ B) ≤ P[A | B] := by
  by_cases hPB : P B = 0
  · exact le_trans (measure_mono Set.inter_subset_right) (by simp [hPB])
  · calc
      P (A ∩ B) ≤ P (toMeasurable P B ∩ A) := by
        rw [Set.inter_comm A B]
        exact measure_mono (Set.inter_subset_inter_left A (subset_toMeasurable P B))
      _ = P[A | toMeasurable P B] * P (toMeasurable P B) :=
        (cond_mul_eq_inter (measurableSet_toMeasurable P B) A P).symm
      _ = P[A | B] * P B := by rw [cond_toMeasurable_eq, measure_toMeasurable]
      _ ≤ P[A | B] * 1 := mul_le_mul_of_nonneg_left prob_le_one bot_le
      _ = P[A | B] := mul_one _

/-- Real-valued version of `ProbabilityTheory.measure_inter_le_cond`. -/
theorem measureReal_inter_le_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] (B A : Set Ω) : P.real (A ∩ B) ≤ (P[|B]).real A :=
  ENNReal.toReal_mono (measure_ne_top P[|B] A) (measure_inter_le_cond B A)

/-- For any finite measure `P`, `P A ≤ P[A | B] * P B + P Bᶜ` without measurability assumptions. -/
theorem measure_le_cond_mul_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (B A : Set Ω) : P A ≤ P[A | B] * P B + P Bᶜ := by
  have hcover : A ⊆ (A ∩ B) ∪ (Bᶜ ∩ A) := fun ω hω ↦ by
    by_cases hB : ω ∈ B
    · exact Or.inl ⟨hω, hB⟩
    · exact Or.inr ⟨hB, hω⟩
  have hfst : P (A ∩ B) ≤ P[A | B] * P B := by
    by_cases hPB : P B = 0
    · exact le_trans (measure_mono Set.inter_subset_right) (by simp [hPB])
    · calc
        P (A ∩ B) ≤ P (toMeasurable P B ∩ A) := by
          rw [Set.inter_comm A B]
          exact measure_mono (Set.inter_subset_inter_left A (subset_toMeasurable P B))
        _ = P[A | toMeasurable P B] * P (toMeasurable P B) :=
          (cond_mul_eq_inter (measurableSet_toMeasurable P B) A P).symm
        _ = P[A | B] * P B := by rw [cond_toMeasurable_eq, measure_toMeasurable]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add hfst (measure_mono Set.inter_subset_left)))

/-- For any zero-or-probability measure `P`, `P A ≤ P[A | B] + P Bᶜ` without measurability
assumptions on `A` or `B`. -/
theorem measure_le_cond_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] (B A : Set Ω) : P A ≤ P[A | B] + P Bᶜ := by
  refine (measure_le_cond_mul_add_compl B A).trans (add_le_add_left ?_ _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (prob_le_one (μ := P) (s := B)) bot_le

/-- Unconditional complement splitting in `ℝ`: for any zero-or-probability measure `P` (including
every `IsProbabilityMeasure P` and every conditional measure `P[|C]`),
`P.real A ≤ (P[|B]).real A + P.real Bᶜ` without measurability assumptions on `A` or `B`. -/
theorem measureReal_le_cond_real_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] (B A : Set Ω) :
    P.real A ≤ (P[|B]).real A + P.real Bᶜ := by
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top P[|B] A, measure_ne_top P Bᶜ⟩) (measure_le_cond_add_compl B A)
  rwa [ENNReal.toReal_add (measure_ne_top P[|B] A) (measure_ne_top P Bᶜ)] at hle

end PartitionAndSplitting

/-! ### Conditional Binomial Domination -/

section ConditionalDomination

private lemma cond_apply_le_binomial_of_partition_gen {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {S : Set ℕ} (hS : MeasurableSet S)
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    {μ : Measure ℕ} (hdom : ∀ i, P (s i) ≠ 0 → Bin(f i, q i) S ≤ μ S) :
    P[{ω | X ω ∈ S} | B] ≤ μ S := by
  refine cond_le_of_partition hs hdisj hB fun i hsi ↦ ?_
  have heq : P[{ω | X ω ∈ S} | s i] = Bin(f i, q i) S :=
    (hlaw i hsi).measure_eq (p := fun k ↦ k ∈ S) hS
  rw [heq]
  exact hdom i hsi

/-- Lower-tail conditional binomial domination over an arbitrary countable measurable partition
`(s i)` of `B`: if on every non-null piece `s i`, `X` has law `Bin(f i, q i)` with `n ≤ f i` and
`p ≤ q i`, then `P[{ω | X ω ≤ t₁} | B] ≤ Bin(n, p) (Set.Iic t₁)`. -/
theorem cond_apply_le_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → n ≤ f i) (hq : ∀ i, P (s i) ≠ 0 → p ≤ q i) (t₁ : ℕ) :
    P[{ω | X ω ≤ t₁} | B] ≤ Bin(n, p) (Set.Iic t₁) :=
  cond_apply_le_binomial_of_partition_gen measurableSet_Iic hs hdisj hB hlaw
    fun i hsi ↦ binomial_Iic_anti (hf i hsi) (hq i hsi) t₁

/-- Real-valued version of `ProbabilityTheory.cond_apply_le_binomial_of_partition`. -/
theorem cond_real_le_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → n ≤ f i) (hq : ∀ i, P (s i) ≠ 0 → p ≤ q i) (t₁ : ℕ) :
    (P[|B]).real {ω | X ω ≤ t₁} ≤ Bin(n, p).real (Set.Iic t₁) :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (cond_apply_le_binomial_of_partition hs hdisj hB hlaw hf hq t₁)

/-- Upper-tail conditional binomial domination over an arbitrary countable measurable partition
`(s i)` of `B`: if on every non-null piece `s i`, `X` has law `Bin(f i, q i)` with `f i ≤ n` and
`q i ≤ p`, then `P[{ω | t₁ ≤ X ω} | B] ≤ Bin(n, p) (Set.Ici t₁)`. -/
theorem cond_apply_ge_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → f i ≤ n) (hq : ∀ i, P (s i) ≠ 0 → q i ≤ p) (t₁ : ℕ) :
    P[{ω | t₁ ≤ X ω} | B] ≤ Bin(n, p) (Set.Ici t₁) :=
  cond_apply_le_binomial_of_partition_gen measurableSet_Ici hs hdisj hB hlaw
    fun i hsi ↦ binomial_Ici_mono (hf i hsi) (hq i hsi) t₁

/-- Real-valued version of `ProbabilityTheory.cond_apply_ge_binomial_of_partition`. -/
theorem cond_real_ge_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → f i ≤ n) (hq : ∀ i, P (s i) ≠ 0 → q i ≤ p) (t₁ : ℕ) :
    (P[|B]).real {ω | t₁ ≤ X ω} ≤ Bin(n, p).real (Set.Ici t₁) :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (cond_apply_ge_binomial_of_partition hs hdisj hB hlaw hf hq t₁)

/-- Real-threshold lower-tail conditional binomial domination over a countable partition. -/
theorem cond_real_le_cast_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → n ≤ f i) (hq : ∀ i, P (s i) ≠ 0 → p ≤ q i) (x : ℝ) :
    (P[|B]).real {ω | (X ω : ℝ) ≤ x} ≤ Bin(n, p).real {k : ℕ | (k : ℝ) ≤ x} := by
  have hpre : {ω : Ω | (X ω : ℝ) ≤ x} = X ⁻¹' {k : ℕ | (k : ℝ) ≤ x} := rfl
  rw [hpre, setOf_natCast_le_eq]
  split_ifs with hx
  · exact cond_real_le_binomial_of_partition hs hdisj hB hlaw hf hq ⌊x⌋₊
  · simp

/-- Real-threshold upper-tail conditional binomial domination over a countable partition. -/
theorem cond_real_cast_le_binomial_of_partition {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ} {B : Set Ω} {s : ι → Set Ω}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hs : ∀ i, MeasurableSet (s i)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hB : (⋃ i, s i) = B)
    (hlaw : ∀ i, P (s i) ≠ 0 → HasLaw X Bin(f i, q i) P[|s i])
    (hf : ∀ i, P (s i) ≠ 0 → f i ≤ n) (hq : ∀ i, P (s i) ≠ 0 → q i ≤ p) (x : ℝ) :
    (P[|B]).real {ω | x ≤ (X ω : ℝ)} ≤ Bin(n, p).real {k : ℕ | x ≤ (k : ℝ)} := by
  have hpre : {ω : Ω | x ≤ (X ω : ℝ)} = X ⁻¹' {k : ℕ | x ≤ (k : ℝ)} := rfl
  rw [hpre, setOf_le_natCast_eq]
  exact cond_real_ge_binomial_of_partition hs hdisj hB hlaw hf hq ⌈x⌉₊

private lemma fiberPartition_props {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} {Y : Ω → ι} (hY : Measurable Y) (E : Set ι) :
    let s : ι → Set Ω := fun y ↦ {ω | Y ω = y ∧ y ∈ E}
    (∀ y, MeasurableSet (s y)) ∧ Pairwise (Function.onFun Disjoint s) ∧ (⋃ y, s y) = Y ⁻¹' E ∧
      (∀ y, P (s y) ≠ 0 → y ∈ E ∧ s y = Y ⁻¹' {y}) := by
  classical
  intro s
  refine ⟨fun y ↦ ?_, fun y₁ y₂ hne ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · by_cases hyE : y ∈ E
    · have hset : s y = Y ⁻¹' {y} := by ext ω; simp [s, hyE]
      rw [hset]
      exact hY (measurableSet_singleton y)
    · have hset : s y = ∅ := by ext ω; simp [s, hyE]
      rw [hset]
      exact MeasurableSet.empty
  · rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  · ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage, s]
    exact ⟨fun ⟨y, hy1, hy2⟩ ↦ hy1 ▸ hy2, fun hω ↦ ⟨Y ω, rfl, hω⟩⟩
  · have hyE : y ∈ E := by
      by_contra hnot
      apply hy
      have hset : s y = ∅ := by ext ω; simp [s, hnot]
      rw [hset, measure_empty]
    exact ⟨hyE, by ext ω; simp [s, hyE]⟩

private lemma fiberPartition_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ι} {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    {y : ι} (hmem : P {ω | Y ω = y ∧ y ∈ E} ≠ 0 → y ∈ E ∧ {ω | Y ω = y ∧ y ∈ E} = Y ⁻¹' {y})
    (hy : P {ω | Y ω = y ∧ y ∈ E} ≠ 0) :
    HasLaw X Bin(f y, q y) P[|{ω | Y ω = y ∧ y ∈ E}] := by
  obtain ⟨hyE, hsy⟩ := hmem hy
  rw [hsy] at hy ⊢
  exact hlaw y hyE hy

/-- **Fiberwise lower-tail conditional binomial domination**: if `Y : Ω → ι` takes countably
many values, `P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}]` for all `y ∈ E`, and
`n ≤ f y`, `p ≤ q y` on `E`, then `P[{ω | X ω ≤ t₁} | Y ⁻¹' E] ≤ Bin(n, p) (Set.Iic t₁)`. -/
theorem cond_le_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, n ≤ f y) (hq : ∀ y ∈ E, p ≤ q y) (t₁ : ℕ) :
    P[{ω | X ω ≤ t₁} | Y ⁻¹' E] ≤ Bin(n, p) (Set.Iic t₁) := by
  obtain ⟨hs, hdisj, hB, hmem⟩ := fiberPartition_props (P := P) hY E
  exact cond_apply_le_binomial_of_partition hs hdisj hB
    (fun y hy ↦ fiberPartition_hasLaw hlaw (hmem y) hy)
    (fun y hy ↦ hf y (hmem y hy).1) (fun y hy ↦ hq y (hmem y hy).1) t₁

/-- Real-valued version of `ProbabilityTheory.cond_le_le_binomial_of_forall_hasLaw`. -/
theorem cond_real_le_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, n ≤ f y) (hq : ∀ y ∈ E, p ≤ q y) (t₁ : ℕ) :
    (P[|Y ⁻¹' E]).real {ω | X ω ≤ t₁} ≤ Bin(n, p).real (Set.Iic t₁) :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (cond_le_le_binomial_of_forall_hasLaw hY hlaw hf hq t₁)

/-- Real-threshold version of `ProbabilityTheory.cond_real_le_le_binomial_of_forall_hasLaw`. -/
theorem cond_real_le_cast_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, n ≤ f y) (hq : ∀ y ∈ E, p ≤ q y) (x : ℝ) :
    (P[|Y ⁻¹' E]).real {ω | (X ω : ℝ) ≤ x} ≤ Bin(n, p).real {k : ℕ | (k : ℝ) ≤ x} := by
  have hpre : {ω : Ω | (X ω : ℝ) ≤ x} = X ⁻¹' {k : ℕ | (k : ℝ) ≤ x} := rfl
  rw [hpre, setOf_natCast_le_eq]
  split_ifs with hx
  · exact cond_real_le_le_binomial_of_forall_hasLaw hY hlaw hf hq ⌊x⌋₊
  · simp

/-- **Fiberwise upper-tail conditional binomial domination**: if `Y : Ω → ι` takes countably
many values, `P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}]` for all `y ∈ E`, and
`f y ≤ n`, `q y ≤ p` on `E`, then `P[{ω | t₁ ≤ X ω} | Y ⁻¹' E] ≤ Bin(n, p) (Set.Ici t₁)`. -/
theorem cond_ge_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, f y ≤ n) (hq : ∀ y ∈ E, q y ≤ p) (t₁ : ℕ) :
    P[{ω | t₁ ≤ X ω} | Y ⁻¹' E] ≤ Bin(n, p) (Set.Ici t₁) := by
  obtain ⟨hs, hdisj, hB, hmem⟩ := fiberPartition_props (P := P) hY E
  exact cond_apply_ge_binomial_of_partition hs hdisj hB
    (fun y hy ↦ fiberPartition_hasLaw hlaw (hmem y) hy)
    (fun y hy ↦ hf y (hmem y hy).1) (fun y hy ↦ hq y (hmem y hy).1) t₁

/-- Real-valued version of `ProbabilityTheory.cond_ge_le_binomial_of_forall_hasLaw`. -/
theorem cond_real_ge_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsFiniteMeasure P]
    {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, f y ≤ n) (hq : ∀ y ∈ E, q y ≤ p) (t₁ : ℕ) :
    (P[|Y ⁻¹' E]).real {ω | t₁ ≤ X ω} ≤ Bin(n, p).real (Set.Ici t₁) :=
  ENNReal.toReal_mono (measure_ne_top _ _)
    (cond_ge_le_binomial_of_forall_hasLaw hY hlaw hf hq t₁)

/-- Real-threshold version of `ProbabilityTheory.cond_real_ge_le_binomial_of_forall_hasLaw`. -/
theorem cond_real_cast_le_le_binomial_of_forall_hasLaw {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ι} (hY : Measurable Y) {X : Ω → ℕ} {E : Set ι}
    {f : ι → ℕ} {q : ι → unitInterval} {n : ℕ} {p : unitInterval}
    (hlaw : ∀ y ∈ E, P (Y ⁻¹' {y}) ≠ 0 → HasLaw X Bin(f y, q y) P[|Y ⁻¹' {y}])
    (hf : ∀ y ∈ E, f y ≤ n) (hq : ∀ y ∈ E, q y ≤ p) (x : ℝ) :
    (P[|Y ⁻¹' E]).real {ω | x ≤ (X ω : ℝ)} ≤ Bin(n, p).real {k : ℕ | x ≤ (k : ℝ)} := by
  have hpre : {ω : Ω | x ≤ (X ω : ℝ)} = X ⁻¹' {k : ℕ | x ≤ (k : ℝ)} := rfl
  rw [hpre, setOf_le_natCast_eq]
  exact cond_real_ge_le_binomial_of_forall_hasLaw hY hlaw hf hq ⌈x⌉₊

/-- Conditioning on `t₂ ≤ Y ω` when `X | (Y = y) ~ Bin(y, p)` dominates the lower tail of `X`
by `Bin(t₂, p)` (including `P {ω | t₂ ≤ Y ω} = 0`). -/
theorem cond_le_le_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₁ t₂ : ℕ) :
    (P[|{ω | t₂ ≤ Y ω}]).real {ω | X ω ≤ t₁} ≤ Bin(t₂, p).real (Set.Iic t₁) :=
  cond_real_le_le_binomial_of_forall_hasLaw hY (E := Set.Ici t₂)
    (f := id) (q := fun _ ↦ p) (fun y _ ↦ hlaw y) (fun _ hy ↦ hy) (fun _ _ ↦ le_rfl) t₁

/-- Conditioning on `Y ω ≤ t₂` when `X | (Y = y) ~ Bin(y, p)` dominates the upper tail of `X`
by `Bin(t₂, p)` (including `P {ω | Y ω ≤ t₂} = 0`). -/
theorem cond_ge_le_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₁ t₂ : ℕ) :
    (P[|{ω | Y ω ≤ t₂}]).real {ω | t₁ ≤ X ω} ≤ Bin(t₂, p).real (Set.Ici t₁) :=
  cond_real_ge_le_binomial_of_forall_hasLaw hY (E := Set.Iic t₂)
    (f := id) (q := fun _ ↦ p) (fun y _ ↦ hlaw y) (fun _ hy ↦ hy) (fun _ _ ↦ le_rfl) t₁

/-- Real-threshold lower-tail version of `ProbabilityTheory.cond_le_le_binomial_of_hasLaw`. -/
theorem cond_real_le_cast_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) (x : ℝ) :
    (P[|{ω | t₂ ≤ Y ω}]).real {ω | (X ω : ℝ) ≤ x} ≤ Bin(t₂, p).real {k : ℕ | (k : ℝ) ≤ x} :=
  cond_real_le_cast_le_binomial_of_forall_hasLaw hY (E := Set.Ici t₂)
    (f := id) (q := fun _ ↦ p) (fun y _ ↦ hlaw y) (fun _ hy ↦ hy) (fun _ _ ↦ le_rfl) x

/-- Real-threshold upper-tail version of `ProbabilityTheory.cond_ge_le_binomial_of_hasLaw`. -/
theorem cond_real_cast_le_binomial_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) (x : ℝ) :
    (P[|{ω | Y ω ≤ t₂}]).real {ω | x ≤ (X ω : ℝ)} ≤ Bin(t₂, p).real {k : ℕ | x ≤ (k : ℝ)} :=
  cond_real_cast_le_le_binomial_of_forall_hasLaw hY (E := Set.Iic t₂)
    (f := id) (q := fun _ ↦ p) (fun y _ ↦ hlaw y) (fun _ hy ↦ hy) (fun _ _ ↦ le_rfl) x

/-- **Conditional lower-tail Chernoff bridge**: if `X | (Y = y) ~ Bin(y, p)`, then for every
`t₂ : ℕ` and `δ ≥ 0`, `(P[|{ω | t₂ ≤ Y ω}]).real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * t₂)} ≤
Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 2)`. -/
theorem cond_real_le_one_sub_mul_le_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P[|{ω | t₂ ≤ Y ω}]).real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * t₂)} ≤
      Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 2) :=
  (cond_real_le_cast_binomial_of_hasLaw hY p hlaw t₂ _).trans
    (binomial_real_le_one_sub_mul_le_exp t₂ p hδ)

/-- **Conditional upper-tail rational Chernoff bridge**: if `X | (Y = y) ~ Bin(y, p)`, then for
every `t₂ : ℕ` and `δ ≥ 0`,
`(P[|{ω | Y ω ≤ t₂}]).real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / (2 + 2 * δ / 3))`. -/
theorem cond_real_ge_one_add_mul_le_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (P[|{ω | Y ω ≤ t₂}]).real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / (2 + 2 * δ / 3)) :=
  (cond_real_cast_le_binomial_of_hasLaw hY p hlaw t₂ _).trans
    (binomial_real_ge_one_add_mul_le_exp t₂ p hδ)

/-- **Conditional upper-tail `δ ^ 2 / 3` Chernoff bridge**: if `X | (Y = y) ~ Bin(y, p)`, then for
every `t₂ : ℕ` and `δ ∈ [0, 1]`,
`(P[|{ω | Y ω ≤ t₂}]).real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 3)`. -/
theorem cond_real_ge_one_add_mul_le_exp_div_three_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (P[|{ω | Y ω ≤ t₂}]).real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 3) :=
  (cond_real_cast_le_binomial_of_hasLaw hY p hlaw t₂ _).trans
    (binomial_real_ge_one_add_mul_le_exp_div_three t₂ p hδ0 hδ1)

/-- **Unconditional lower-tail Chernoff splitting**: combining conditional binomial domination and
complement splitting, if `X | (Y = y) ~ Bin(y, p)` under a zero-or-probability measure `P`, then
`P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * t₂)} ≤
Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 2) + P.real {ω | Y ω < t₂}` for all `δ ≥ 0`. -/
theorem measureReal_le_one_sub_mul_le_exp_add_compl_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {Y X : Ω → ℕ} (hY : Measurable Y)
    (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * t₂)} ≤
      Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 2) + P.real {ω | Y ω < t₂} := by
  have hcompl : ({ω : Ω | t₂ ≤ Y ω})ᶜ = {ω : Ω | Y ω < t₂} := by ext ω; simp
  have hsplit := measureReal_le_cond_real_add_compl (P := P) {ω | t₂ ≤ Y ω}
    {ω | (X ω : ℝ) ≤ (1 - δ) * ((p : ℝ) * t₂)}
  rw [hcompl] at hsplit
  exact hsplit.trans (add_le_add_left (cond_real_le_one_sub_mul_le_exp_of_hasLaw hY p hlaw t₂ hδ) _)

/-- **Unconditional upper-tail Chernoff splitting**: combining conditional binomial domination and
complement splitting, if `X | (Y = y) ~ Bin(y, p)` under a zero-or-probability measure `P`, then
`P.real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 3) + P.real {ω | t₂ < Y ω}` for all `δ ∈ [0, 1]`. -/
theorem measureReal_ge_one_add_mul_le_exp_div_three_add_compl_of_hasLaw {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {Y X : Ω → ℕ}
    (hY : Measurable Y) (p : unitInterval)
    (hlaw : ∀ y, P {ω | Y ω = y} ≠ 0 → HasLaw X Bin(y, p) P[|{ω | Y ω = y}])
    (t₂ : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    P.real {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)} ≤
      Real.exp (-((p : ℝ) * t₂) * δ ^ 2 / 3) + P.real {ω | t₂ < Y ω} := by
  have hcompl : ({ω : Ω | Y ω ≤ t₂})ᶜ = {ω : Ω | t₂ < Y ω} := by ext ω; simp
  have hsplit := measureReal_le_cond_real_add_compl (P := P) {ω | Y ω ≤ t₂}
    {ω | (1 + δ) * ((p : ℝ) * t₂) ≤ (X ω : ℝ)}
  rw [hcompl] at hsplit
  exact hsplit.trans
    (add_le_add_left (cond_real_ge_one_add_mul_le_exp_div_three_of_hasLaw hY p hlaw t₂ hδ0 hδ1) _)

end ConditionalDomination

/-! ### Nontrivial Mixed-Binomial Witness and Sharpness Counterexamples -/

section Witness

private lemma threeMix_apply_prod (p : unitInterval) (A B : Set ℕ) :
    let μy : ℕ → Measure (ℕ × ℕ) := fun k ↦ (Measure.dirac k).prod Bin(k, p)
    let P : Measure (ℕ × ℕ) := (3 : ℝ≥0∞)⁻¹ • (μy 1 + μy 2 + μy 3)
    P (A ×ˢ B) = (3 : ℝ≥0∞)⁻¹ *
      (Measure.dirac 1 A * Bin(1, p) B + Measure.dirac 2 A * Bin(2, p) B +
        Measure.dirac 3 A * Bin(3, p) B) := by
  intro μy P
  simp only [P, μy, smul_apply, add_apply, smul_eq_mul, Measure.prod_prod]

private lemma threeMix_cond_fst_eq_of_mem {y : ℕ} (hy : y = 1 ∨ y = 2 ∨ y = 3)
    (p : unitInterval) :
    let μy : ℕ → Measure (ℕ × ℕ) := fun k ↦ (Measure.dirac k).prod Bin(k, p)
    let P : Measure (ℕ × ℕ) := (3 : ℝ≥0∞)⁻¹ • (μy 1 + μy 2 + μy 3)
    P {ω : ℕ × ℕ | ω.1 = y} ≠ 0 ∧ HasLaw Prod.snd Bin(y, p) P[|{ω : ℕ × ℕ | ω.1 = y}] := by
  intro μy P
  have hpre : ∀ S : Set ℕ, {ω : ℕ × ℕ | ω.1 = y} ∩ Prod.snd ⁻¹' S = {y} ×ˢ S := fun S ↦ by
    ext ⟨a, b⟩; simp
  have hfst : {ω : ℕ × ℕ | ω.1 = y} = {y} ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  have hmass : P {ω : ℕ × ℕ | ω.1 = y} = (3 : ℝ≥0∞)⁻¹ := by
    rw [hfst, threeMix_apply_prod]
    rcases hy with rfl | rfl | rfl <;> simp
  have hne : P {ω : ℕ × ℕ | ω.1 = y} ≠ 0 := by rw [hmass]; norm_num
  refine ⟨hne, Measurable.of_discrete.aemeasurable, ?_⟩
  ext S _
  rw [Measure.map_apply Measurable.of_discrete .of_discrete,
    cond_apply (MeasurableSet.of_discrete : MeasurableSet {ω : ℕ × ℕ | ω.1 = y}) P _,
    hpre S, hmass, inv_inv, threeMix_apply_prod]
  rcases hy with rfl | rfl | rfl <;>
    simp [← mul_assoc, ENNReal.mul_inv_cancel]

private lemma ennreal_two_third_mul (x : ℝ≥0∞) :
    ((3 : ℝ≥0∞)⁻¹ * (1 + 1))⁻¹.toReal * ((3 : ℝ≥0∞)⁻¹ * x).toReal = (1 / 2 : ℝ) * x.toReal := by
  rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), inv_inv, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]
  norm_num; ring

/-- **Nontrivial mixed-binomial witness and sharpness counterexamples**: on `[Nontrivial (ℕ × ℕ)]`,
for the uniform mixture `Y ~ Unif {1, 2, 3}` with `X | (Y = y) ~ Bin(y, 1/2)`:
1. conditioning on `2 ≤ Y` strictly dominates `X ≤ 0` below `Bin(2, 1/2)` (`3/16 < 1/4`);
2. conditioning on `Y ≤ 2` strictly dominates `2 ≤ X` below `Bin(2, 1/2)` (`1/8 < 1/4`);
3. dropping the upper trial bound `Y ≤ 1` (`Y ≤ 3` vs `n = 1`) reverses the upper-tail
   inequality (`0 < 1/4`);
4. dropping the lower trial bound `2 ≤ Y` (`Y ≤ 2` vs `n = 2`) reverses the lower-tail
   inequality (`1/4 < 3/8`). -/
theorem exists_nontrivial_conditional_binomialDomination_witness :
    ∃ (P : Measure (ℕ × ℕ)) (p : unitInterval),
      Nontrivial (ℕ × ℕ) ∧ IsProbabilityMeasure P ∧
        (∀ y : ℕ, P {ω | ω.1 = y} ≠ 0 → HasLaw Prod.snd Bin(y, p) P[|{ω | ω.1 = y}]) ∧
        ((P[|{ω | 2 ≤ ω.1}]).real {ω | ω.2 ≤ 0} = 3 / 16 ∧
          Bin(2, p).real (Set.Iic 0) = 1 / 4 ∧
          0 < (P[|{ω | 2 ≤ ω.1}]).real {ω | ω.2 ≤ 0} ∧
          (P[|{ω | 2 ≤ ω.1}]).real {ω | ω.2 ≤ 0} < Bin(2, p).real (Set.Iic 0) ∧
          Bin(2, p).real (Set.Iic 0) < 1) ∧
        ((P[|{ω | ω.1 ≤ 2}]).real {ω | 2 ≤ ω.2} = 1 / 8 ∧
          Bin(2, p).real (Set.Ici 2) = 1 / 4 ∧
          0 < (P[|{ω | ω.1 ≤ 2}]).real {ω | 2 ≤ ω.2} ∧
          (P[|{ω | ω.1 ≤ 2}]).real {ω | 2 ≤ ω.2} < Bin(2, p).real (Set.Ici 2) ∧
          Bin(2, p).real (Set.Ici 2) < 1) ∧
        (Bin(1, p).real (Set.Ici 2) = 0 ∧
          (P[|{ω | ω.1 ≤ 3}]).real {ω | 2 ≤ ω.2} = 1 / 4 ∧
          Bin(1, p).real (Set.Ici 2) < (P[|{ω | ω.1 ≤ 3}]).real {ω | 2 ≤ ω.2}) ∧
        (Bin(2, p).real (Set.Iic 0) = 1 / 4 ∧
          (P[|{ω | ω.1 ≤ 2}]).real {ω | ω.2 ≤ 0} = 3 / 8 ∧
          Bin(2, p).real (Set.Iic 0) < (P[|{ω | ω.1 ≤ 2}]).real {ω | ω.2 ≤ 0}) := by
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let μy : ℕ → Measure (ℕ × ℕ) := fun k ↦ (Measure.dirac k).prod Bin(k, p)
  let P : Measure (ℕ × ℕ) := (3 : ℝ≥0∞)⁻¹ • (μy 1 + μy 2 + μy 3)
  have hprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [← Set.univ_prod_univ, threeMix_apply_prod]
    simp only [measure_univ, mul_one]
    rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hlaw : ∀ y : ℕ, P {ω | ω.1 = y} ≠ 0 → HasLaw Prod.snd Bin(y, p) P[|{ω | ω.1 = y}] := by
    intro y hy
    by_cases hy123 : y = 1 ∨ y = 2 ∨ y = 3
    · exact (threeMix_cond_fst_eq_of_mem hy123 p).2
    · exfalso; apply hy
      have hset : {ω : ℕ × ℕ | ω.1 = y} = {y} ×ˢ Set.univ := by ext ⟨a, b⟩; simp
      rw [hset, threeMix_apply_prod]
      push Not at hy123
      simp [hy123.1, hy123.2.1, hy123.2.2]
  have hB1_0 : Bin(1, p) (Set.Iic 0) = ENNReal.ofReal (1 / 2) := by
    rw [show (Set.Iic (0 : ℕ) : Set ℕ) = {0} by ext k; simp, binomial_singleton]; norm_num [p]
  have hB2_0 : Bin(2, p) (Set.Iic 0) = ENNReal.ofReal (1 / 4) := by
    rw [show (Set.Iic (0 : ℕ) : Set ℕ) = {0} by ext k; simp, binomial_singleton]; norm_num [p]
  have hB3_0 : Bin(3, p) (Set.Iic 0) = ENNReal.ofReal (1 / 8) := by
    rw [show (Set.Iic (0 : ℕ) : Set ℕ) = {0} by ext k; simp, binomial_singleton]; norm_num [p]
  have hB1_2 : Bin(1, p) (Set.Ici 2) = 0 := by
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(1, p)))
    exact measure_mono_null (fun k hk ↦ by
      dsimp only [id_eq] at hk ⊢; simp only [Set.mem_Ici, Set.mem_ofPred_eq] at hk ⊢; omega)
      (ae_iff.1 hae)
  have hB2_2 : Bin(2, p) (Set.Ici 2) = ENNReal.ofReal (1 / 4) := by
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(2, p)))
    have hcongr : (Set.Ici (2 : ℕ) : Set ℕ) =ᵐ[Bin(2, p)] {2} := by
      filter_upwards [hae] with k hk
      dsimp only [id_eq] at hk
      simp only [Set.mem_Ici, Set.mem_singleton_iff]; omega
    rw [measure_congr hcongr, binomial_singleton]; norm_num [p]
  have hB3_2 : Bin(3, p) (Set.Ici 2) = ENNReal.ofReal (1 / 2) := by
    have hae := ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(3, p)))
    have hcongr : (Set.Ici (2 : ℕ) : Set ℕ) =ᵐ[Bin(3, p)] ({2} ∪ {3} : Set ℕ) := by
      filter_upwards [hae] with k hk
      dsimp only [id_eq] at hk
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
    rw [measure_congr hcongr, measure_union (Set.disjoint_singleton.2 (by norm_num)) .of_discrete,
      binomial_singleton, binomial_singleton]
    norm_num [p, ← ENNReal.ofReal_add]
  have heval : ∀ (A B : Set ℕ),
      (P[|A ×ˢ Set.univ]).real (Set.univ ×ˢ B) =
        ((3 : ℝ≥0∞)⁻¹ * (Measure.dirac 1 A + Measure.dirac 2 A + Measure.dirac 3 A))⁻¹.toReal *
          ((3 : ℝ≥0∞)⁻¹ * (Measure.dirac 1 A * Bin(1, p) B + Measure.dirac 2 A * Bin(2, p) B +
            Measure.dirac 3 A * Bin(3, p) B)).toReal := fun A B ↦ by
    rw [measureReal_def, cond_apply (MeasurableSet.of_discrete.prod MeasurableSet.univ),
      show A ×ˢ Set.univ ∩ Set.univ ×ˢ B = A ×ˢ B by ext ⟨a, b⟩; simp,
      threeMix_apply_prod, threeMix_apply_prod, ENNReal.toReal_mul]
    simp
  have hlow_cond : (P[|{ω : ℕ × ℕ | 2 ≤ ω.1}]).real {ω | ω.2 ≤ 0} = 3 / 16 := by
    rw [show {ω : ℕ × ℕ | 2 ≤ ω.1} = Set.Ici 2 ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      show {ω : ℕ × ℕ | ω.2 ≤ 0} = Set.univ ×ˢ Set.Iic 0 by ext ⟨a, b⟩; simp, heval]
    simp only [Measure.dirac_apply, Set.mem_Ici, Nat.reduceLeDiff, Set.indicator_of_notMem,
      not_false_eq_true, le_refl, Set.indicator_of_mem, Pi.one_apply, zero_mul, one_mul,
      zero_add]
    rw [hB2_0, hB3_0, ennreal_two_third_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hup_cond : (P[|{ω : ℕ × ℕ | ω.1 ≤ 2}]).real {ω | 2 ≤ ω.2} = 1 / 8 := by
    rw [show {ω : ℕ × ℕ | ω.1 ≤ 2} = Set.Iic 2 ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      show {ω : ℕ × ℕ | 2 ≤ ω.2} = Set.univ ×ˢ Set.Ici 2 by ext ⟨a, b⟩; simp, heval]
    simp only [Measure.dirac_apply, Set.mem_Iic, Nat.reduceLeDiff, Set.indicator_of_mem,
      Pi.one_apply, le_refl, Set.indicator_of_notMem, not_false_eq_true, one_mul, zero_mul,
      add_zero]
    rw [hB1_2, hB2_2, zero_add, ennreal_two_third_mul]
    norm_num
  have hsharp_up : (P[|{ω : ℕ × ℕ | ω.1 ≤ 3}]).real {ω | 2 ≤ ω.2} = 1 / 4 := by
    rw [show {ω : ℕ × ℕ | ω.1 ≤ 3} = Set.Iic 3 ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      show {ω : ℕ × ℕ | 2 ≤ ω.2} = Set.univ ×ˢ Set.Ici 2 by ext ⟨a, b⟩; simp, heval]
    simp only [Measure.dirac_apply, Set.mem_Iic, Nat.reduceLeDiff, Set.indicator_of_mem,
      Pi.one_apply, le_refl, one_mul]
    rw [hB1_2, hB2_2, hB3_2, zero_add, show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), inv_one, ENNReal.toReal_one, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsharp_low : (P[|{ω : ℕ × ℕ | ω.1 ≤ 2}]).real {ω | ω.2 ≤ 0} = 3 / 8 := by
    rw [show {ω : ℕ × ℕ | ω.1 ≤ 2} = Set.Iic 2 ×ˢ Set.univ by ext ⟨a, b⟩; simp,
      show {ω : ℕ × ℕ | ω.2 ≤ 0} = Set.univ ×ˢ Set.Iic 0 by ext ⟨a, b⟩; simp, heval]
    simp only [Measure.dirac_apply, Set.mem_Iic, Nat.reduceLeDiff, Set.indicator_of_mem,
      Pi.one_apply, le_refl, Set.indicator_of_notMem, not_false_eq_true, one_mul, zero_mul,
      add_zero]
    rw [hB1_0, hB2_0, ennreal_two_third_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hB2_0_real : Bin(2, p).real (Set.Iic 0) = 1 / 4 := by rw [measureReal_def, hB2_0]; norm_num
  have hB2_2_real : Bin(2, p).real (Set.Ici 2) = 1 / 4 := by rw [measureReal_def, hB2_2]; norm_num
  have hB1_2_real : Bin(1, p).real (Set.Ici 2) = 0 := by rw [measureReal_def, hB1_2]; norm_num
  refine ⟨P, p, inferInstance, hprob, hlaw,
    ⟨hlow_cond, hB2_0_real, by linarith, by linarith, by linarith⟩,
    ⟨hup_cond, hB2_2_real, by linarith, by linarith, by linarith⟩,
    ⟨hB1_2_real, hsharp_up, by linarith⟩,
    ⟨hB2_0_real, hsharp_low, by linarith⟩⟩

end Witness

end ProbabilityTheory
