module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.KmtStrongCoupling
import PaperLib.Probability.FunctionalLimit.Donsker
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration

/-! # Komlós–Major–Tusnády (KMT) Dyadic Strong Coupling Theorem
This module formalizes the Komlós–Major–Tusnády (KMT) strong approximation theorem for partial
sums of i.i.d. real random variables with exponential moments, together with its standard
corollaries, (under standard Lean axioms) base-case couplings, and sharp heavy-tail counterexamples.
Given a Borel probability measure `ν` on `ℝ` with mean `0`, variance `1`, and a finite
exponential moment `∫ x, exp (t₀ * |x|) ∂ν < ∞` for some `t₀ > 0`, the KMT strong coupling
theorem produces positive constants `C, K, lam` and a probability space carrying an i.i.d.
sequence `X` with law `ν` and a standard real Brownian motion `W` such that for all `n ≥ 1` and
`x ≥ 0`, `P.real {ω | C * log n + x < max_{0 ≤ k ≤ n} |S_k(ω) - W_k(ω)|} ≤ K * exp (-lam * x)`.
The core KMT construction (Komlós–Major–Tusnády 1975/1976) is recorded as a single canonical
`megatheorem`; every consequence depending on it carries `@[megatheorem_corollary]`, while all
foundational definitions, symmetric Pareto moment and tail formulas, Gaussian and one-step
base-case couplings, and polynomial-tail sharpness lower bounds are proved unconditionally under
standard Lean axioms .

## Main declarations
* `ProbabilityTheory.kmtPartialSum`, `ProbabilityTheory.kmtMaxDeviation`: partial sums and maximal
  coupling deviation up to integer time `n`, together with monotonicity, measurability, scaling,
  and the single-increment triangle inequality
  `ProbabilityTheory.abs_le_two_mul_kmtMaxDeviation_add_abs_sub`.
* `ProbabilityTheory.symmetricParetoScale`, `ProbabilityTheory.symmetricParetoMeasure`:
  unit-variance symmetric Pareto probability measures of tail index `p > 2`, with exact tail
  `ProbabilityTheory.symmetricParetoMeasure_real_abs_ge`, exact `q`-th moments for `q < p`
  (`ProbabilityTheory.integral_abs_rpow_symmetricParetoMeasure`), divergence for `q ≥ p`
  (`ProbabilityTheory.not_integrable_abs_rpow_symmetricParetoMeasure`), mean `0`, variance `1`,
  and failure of all exponential moments.
* `ProbabilityTheory.komlos_major_tusnady_strong_coupling`: canonical `megatheorem` for the KMT
  `O(log n)` dyadic strong coupling under exponential moments.
* `ProbabilityTheory.kmt_ae_eventually_le_mul_log_of_tail`,
  `ProbabilityTheory.kmt_ae_tendsto_div_sqrt_of_tail`,
  `ProbabilityTheory.kmt_integral_maxDeviation_le_of_tail`: proved under standard Lean axioms,
  transfer theorems deducing
  almost-sure `(C + 2 / lam) * log n` rates, Donsker-scale `o(√n)` convergence, and `L¹` expected
  deviation bounds from any KMT exponential tail coupling.
* `ProbabilityTheory.komlos_major_tusnady_strong_coupling_of_variance_pos`,
  `ProbabilityTheory.komlos_major_tusnady_ae_eventually_le_mul_log`,
  `ProbabilityTheory.komlos_major_tusnady_ae_tendsto_div_sqrt`,
  `ProbabilityTheory.komlos_major_tusnady_integral_maxDeviation_le`,
  `ProbabilityTheory.komlos_major_tusnady_strong_coupling_rademacher`: `@[megatheorem_corollary]`
  consequences covering general positive-variance laws, Borel–Cantelli `O(log n)` almost-sure
  coupling, Donsker-scale `o(√n)` almost-sure coupling, `L¹` expected deviation bounds, and
  simultaneous bounds for Rademacher random walks.
* `ProbabilityTheory.kmt_gaussian_exact_coupling_of_isBrownianReal`,
  `ProbabilityTheory.kmt_gaussian_exact_coupling`,
  `ProbabilityTheory.kmt_one_step_coupling_of_indep`, `ProbabilityTheory.kmt_one_step_coupling`:
  proved under standard Lean axioms, base-case theorems for exact Gaussian increment coupling and
  one-step exponential-tail
  coupling with explicit constants on arbitrary and canonical probability spaces.
* `ProbabilityTheory.kmt_symmetricPareto_universal_lower_bound`,
  `ProbabilityTheory.not_kmt_strong_coupling_symmetricPareto`,
  `ProbabilityTheory.exists_finite_moment_violates_kmt`: sharpness under standard Lean axioms
  theorems showing that
  symmetric Pareto laws of index `p > 2` force a uniform `Ω(n ^ (1 / p))` coupling error in every
  coupling and refute the KMT conclusion despite arbitrarily high finite polynomial moments. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Partial sums and maximal coupling deviations -/

section SetupAPI

variable {Ω : Type*}

/-- Partial sum `∑ j ∈ Finset.range k, X j ω` of the first `k` variables in a sequence
`X : ℕ → Ω → ℝ`. -/
def kmtPartialSum (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, X j ω

/-- Definitional unfolding of `kmtPartialSum`. -/
lemma kmtPartialSum_def (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kmtPartialSum X k ω = ∑ j ∈ Finset.range k, X j ω := by rfl

/-- The empty partial sum `kmtPartialSum X 0 ω` is `0`. -/
@[simp, grind =]
lemma kmtPartialSum_zero (X : ℕ → Ω → ℝ) (ω : Ω) : kmtPartialSum X 0 ω = 0 := by
  simp [kmtPartialSum_def]

/-- Successor recurrence for `kmtPartialSum`. -/
@[simp, grind =]
lemma kmtPartialSum_succ (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kmtPartialSum X (k + 1) ω = kmtPartialSum X k ω + X k ω := by
  simp [kmtPartialSum_def, Finset.sum_range_succ]

/-- Scalar homogeneity of `kmtPartialSum`. -/
lemma kmtPartialSum_const_mul (c : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kmtPartialSum (fun j ω' ↦ c * X j ω') k ω = c * kmtPartialSum X k ω := by
  simp [kmtPartialSum_def, Finset.mul_sum]

/-- Measurability of `kmtPartialSum X k` when every coordinate `X j` is measurable. -/
lemma measurable_kmtPartialSum [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable (kmtPartialSum X k) := by
  rw [show kmtPartialSum X k = fun ω ↦ ∑ j ∈ Finset.range k, X j ω from
    funext (kmtPartialSum_def X k)]
  exact Finset.measurable_sum (Finset.range k) fun j _ ↦ hX j

/-- Almost-everywhere measurability of `kmtPartialSum X k` when every coordinate `X j` is
a.e.-measurable. -/
lemma aemeasurable_kmtPartialSum [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ j, AEMeasurable (X j) P) (k : ℕ) :
    AEMeasurable (kmtPartialSum X k) P := by
  rw [show kmtPartialSum X k = ∑ j ∈ Finset.range k, X j by ext ω; simp [kmtPartialSum_def]]
  exact Finset.aemeasurable_sum (Finset.range k) fun j _ ↦ hX j

/-- Maximal coupling deviation `max_{0 ≤ k ≤ n} |S_k(ω) - W_k(ω)|` between the partial sums of
`X : ℕ → Ω → ℝ` and a process `W : ℝ≥0 → Ω → ℝ` evaluated at integer times. -/
noncomputable def kmtMaxDeviation (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
    (fun k ↦ |kmtPartialSum X k ω - W (k : ℝ≥0) ω|)

/-- Definitional unfolding of `kmtMaxDeviation`. -/
lemma kmtMaxDeviation_def (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kmtMaxDeviation X W n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |kmtPartialSum X k ω - W (k : ℝ≥0) ω|) := by rfl

/-- At horizon `n = 0`, `kmtMaxDeviation X W 0 ω` equals `|W 0 ω|`. -/
@[simp, grind =]
lemma kmtMaxDeviation_zero (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    kmtMaxDeviation X W 0 ω = |W 0 ω| := by
  simp [kmtMaxDeviation_def]

/-- `kmtMaxDeviation` is nonnegative. -/
lemma kmtMaxDeviation_nonneg (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ kmtMaxDeviation X W n ω := by
  rw [kmtMaxDeviation_def]
  exact le_trans (abs_nonneg _)
    (Finset.le_sup' (f := fun k ↦ |kmtPartialSum X k ω - W (k : ℝ≥0) ω|)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

/-- Every single-step deviation `|S_k(ω) - W_k(ω)|` for `k ≤ n` is bounded by
`kmtMaxDeviation X W n ω`. -/
lemma abs_sub_le_kmtMaxDeviation (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) {k n : ℕ}
    (hk : k ≤ n) (ω : Ω) :
    |kmtPartialSum X k ω - W (k : ℝ≥0) ω| ≤ kmtMaxDeviation X W n ω := by
  rw [kmtMaxDeviation_def]
  exact Finset.le_sup' (f := fun j ↦ |kmtPartialSum X j ω - W (j : ℝ≥0) ω|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Upper-bound characterization of `kmtMaxDeviation X W n ω ≤ r`. -/
lemma kmtMaxDeviation_le_iff (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) {r : ℝ} :
    kmtMaxDeviation X W n ω ≤ r ↔
      ∀ k ≤ n, |kmtPartialSum X k ω - W (k : ℝ≥0) ω| ≤ r := by
  rw [kmtMaxDeviation_def, Finset.sup'_le_iff]; simp

/-- Strict lower-bound characterization of `r < kmtMaxDeviation X W n ω`. -/
lemma lt_kmtMaxDeviation_iff (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) {r : ℝ} :
    r < kmtMaxDeviation X W n ω ↔
      ∃ k ≤ n, r < |kmtPartialSum X k ω - W (k : ℝ≥0) ω| := by
  rw [kmtMaxDeviation_def, Finset.lt_sup'_iff]; simp

/-- Successor recurrence for `kmtMaxDeviation`. -/
lemma kmtMaxDeviation_succ (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    kmtMaxDeviation X W (n + 1) ω =
      max (kmtMaxDeviation X W n ω)
        |kmtPartialSum X (n + 1) ω - W ((n + 1 : ℕ) : ℝ≥0) ω| := by
  apply le_antisymm
  · rw [kmtMaxDeviation_le_iff]
    intro k hk
    rcases hk.eq_or_lt with rfl | hlt
    · exact le_max_right _ _
    · exact (abs_sub_le_kmtMaxDeviation X W (Nat.lt_succ_iff.mp hlt) ω).trans (le_max_left _ _)
  · refine max_le ?_ (abs_sub_le_kmtMaxDeviation X W le_rfl ω)
    exact (kmtMaxDeviation_le_iff X W n ω).mpr fun _ hk ↦
      abs_sub_le_kmtMaxDeviation X W (hk.trans (Nat.le_succ n)) ω

/-- Monotonicity of `kmtMaxDeviation` in the horizon `n`. -/
lemma kmtMaxDeviation_mono (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ) {m n : ℕ}
    (hmn : m ≤ n) (ω : Ω) :
    kmtMaxDeviation X W m ω ≤ kmtMaxDeviation X W n ω :=
  (kmtMaxDeviation_le_iff X W m ω).mpr fun _ hk ↦
    abs_sub_le_kmtMaxDeviation X W (hk.trans hmn) ω

/-- Positive scalar homogeneity of `kmtMaxDeviation` for `0 ≤ c`. -/
lemma kmtMaxDeviation_const_mul {c : ℝ} (hc : 0 ≤ c) (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    kmtMaxDeviation (fun j ω' ↦ c * X j ω') (fun t ω' ↦ c * W t ω') n ω =
      c * kmtMaxDeviation X W n ω := by
  apply le_antisymm
  · rw [kmtMaxDeviation_le_iff]
    intro k hk
    rw [kmtPartialSum_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_kmtMaxDeviation X W hk ω) hc
  · obtain rfl | hpos := hc.eq_or_lt
    · simp [kmtMaxDeviation_nonneg]
    · rw [← le_div_iff₀' hpos, kmtMaxDeviation_le_iff]
      intro k hk
      rw [le_div_iff₀' hpos]
      have hle := abs_sub_le_kmtMaxDeviation
        (fun j ω' ↦ c * X j ω') (fun t ω' ↦ c * W t ω') hk ω
      rwa [kmtPartialSum_const_mul, ← mul_sub, abs_mul, abs_of_nonneg hpos.le] at hle

/-- Measurability of `kmtMaxDeviation X W n` when all `X j` and `W t` are measurable. -/
lemma measurable_kmtMaxDeviation [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : ∀ j, Measurable (X j)) (hW : ∀ t, Measurable (W t)) (n : ℕ) :
    Measurable (kmtMaxDeviation X W n) := by
  induction n with
  | zero =>
    rw [show kmtMaxDeviation X W 0 = fun ω ↦ |W 0 ω| from funext (kmtMaxDeviation_zero X W)]
    exact continuous_abs.measurable.comp (hW 0)
  | succ m ih =>
    rw [show kmtMaxDeviation X W (m + 1) = fun ω ↦ max (kmtMaxDeviation X W m ω)
        |kmtPartialSum X (m + 1) ω - W ((m + 1 : ℕ) : ℝ≥0) ω| from
      funext (kmtMaxDeviation_succ X W m)]
    exact ih.max (continuous_abs.measurable.comp
      ((measurable_kmtPartialSum hX (m + 1)).sub (hW ((m + 1 : ℕ) : ℝ≥0))))

/-- Almost-everywhere measurability of `kmtMaxDeviation X W n` when every `X j` and every
integer-time evaluation `W (k : ℝ≥0)` is a.e.-measurable. -/
lemma aemeasurable_kmtMaxDeviation [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}
    {W : ℝ≥0 → Ω → ℝ} (hX : ∀ j, AEMeasurable (X j) P)
    (hW : ∀ k : ℕ, AEMeasurable (W (k : ℝ≥0)) P) (n : ℕ) :
    AEMeasurable (kmtMaxDeviation X W n) P := by
  induction n with
  | zero =>
    rw [show kmtMaxDeviation X W 0 = fun ω ↦ |W 0 ω| from funext (kmtMaxDeviation_zero X W)]
    exact continuous_abs.measurable.comp_aemeasurable (by simpa only [Nat.cast_zero] using hW 0)
  | succ m ih =>
    rw [show kmtMaxDeviation X W (m + 1) = fun ω ↦ max (kmtMaxDeviation X W m ω)
        |kmtPartialSum X (m + 1) ω - W ((m + 1 : ℕ) : ℝ≥0) ω| from
      funext (kmtMaxDeviation_succ X W m)]
    exact ih.sup (continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_kmtPartialSum hX (m + 1)).sub (hW (m + 1))))

/-- Single-increment triangle inequality for the KMT maximal coupling deviation: every step
`|X j ω|` with `j < n` is bounded by twice `kmtMaxDeviation X W n ω` plus the corresponding
unit-step increment `|W (j + 1) ω - W j ω|`. -/
theorem abs_le_two_mul_kmtMaxDeviation_add_abs_sub (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ)
    {j n : ℕ} (hjn : j < n) (ω : Ω) :
    |X j ω| ≤ 2 * kmtMaxDeviation X W n ω +
      |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω| := by
  have hid : X j ω =
      (kmtPartialSum X (j + 1) ω - W ((j + 1 : ℕ) : ℝ≥0) ω) -
        (kmtPartialSum X j ω - W (j : ℝ≥0) ω) +
        (W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω) := by
    rw [kmtPartialSum_succ]; ring
  have h1 := abs_sub_le_kmtMaxDeviation X W (Nat.succ_le_of_lt hjn) ω
  have h2 := abs_sub_le_kmtMaxDeviation X W hjn.le ω
  calc
    |X j ω| ≤ |(kmtPartialSum X (j + 1) ω - W ((j + 1 : ℕ) : ℝ≥0) ω) -
          (kmtPartialSum X j ω - W (j : ℝ≥0) ω)| +
          |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω| := by rw [hid]; exact abs_add_le _ _
    _ ≤ |kmtPartialSum X (j + 1) ω - W ((j + 1 : ℕ) : ℝ≥0) ω| +
          |kmtPartialSum X j ω - W (j : ℝ≥0) ω| +
          |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω| := by gcongr; exact abs_sub _ _
    _ ≤ 2 * kmtMaxDeviation X W n ω +
          |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω| := by linarith

end SetupAPI

/-! ### Symmetric Pareto probability measures -/

section SymmetricPareto

/-- Scale parameter `√((p - 2) / p)` normalizing a symmetric Pareto distribution of shape `p > 2`
to unit variance. -/
noncomputable def symmetricParetoScale (p : ℝ) : ℝ :=
  Real.sqrt ((p - 2) / p)

/-- Definitional unfolding of `symmetricParetoScale`. -/
lemma symmetricParetoScale_def (p : ℝ) :
    symmetricParetoScale p = Real.sqrt ((p - 2) / p) := by rfl

/-- Positivity of `symmetricParetoScale p` for shape `p > 2`. -/
lemma symmetricParetoScale_pos {p : ℝ} (hp : 2 < p) : 0 < symmetricParetoScale p :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Square of `symmetricParetoScale p` equals `(p - 2) / p` for `p > 2`. -/
lemma sq_symmetricParetoScale {p : ℝ} (hp : 2 < p) :
    symmetricParetoScale p ^ 2 = (p - 2) / p :=
  Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

/-- Symmetric Pareto Borel measure on `ℝ` of tail index `p`, formed as the equal mixture of
`paretoMeasure (symmetricParetoScale p) p` and its reflection under `x ↦ -x`. For `2 < p`, it is
a probability measure with mean `0`, variance `1`, finite `q`-th moments for all `q < p`, and no
finite exponential moments. -/
noncomputable def symmetricParetoMeasure (p : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • paretoMeasure (symmetricParetoScale p) p +
    (1 / 2 : ℝ≥0∞) • (paretoMeasure (symmetricParetoScale p) p).map Neg.neg

/-- Definitional unfolding of `symmetricParetoMeasure`. -/
lemma symmetricParetoMeasure_def (p : ℝ) :
    symmetricParetoMeasure p =
      (1 / 2 : ℝ≥0∞) • paretoMeasure (symmetricParetoScale p) p +
        (1 / 2 : ℝ≥0∞) • (paretoMeasure (symmetricParetoScale p) p).map Neg.neg := by rfl

private lemma paretoMeasure_Ici {t r u : ℝ} (ht : 0 < t) (hr : 0 < r) (htu : t ≤ u) :
    paretoMeasure t r (Ici u) = ENNReal.ofReal ((t / u) ^ r) := by
  have hu : 0 < u := lt_of_lt_of_le ht htu
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ici,
    setLIntegral_congr_fun measurableSet_Ici fun _ hx ↦ paretoPDF_of_le (htu.trans hx)]
  have hnn : 0 ≤ᵐ[volume.restrict (Ici u)] fun x : ℝ ↦ r * t ^ r * x ^ (-(r + 1)) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ici]
    filter_upwards with x hx using by have : 0 < x := lt_of_lt_of_le hu hx; positivity
  have hint : IntegrableOn (fun x : ℝ ↦ r * t ^ r * x ^ (-(r + 1))) (Ici u) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) hu).const_mul (r * t ^ r)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hu]
  congr 1
  rw [show -(r + 1) + 1 = -r by ring, Real.div_rpow ht.le hu.le, Real.rpow_neg hu.le]
  field_simp [hr.ne']

private lemma paretoMeasure_Iic_neg_eq_zero {t r u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    paretoMeasure t r (Iic (-u)) = 0 := by
  refine measure_mono_null (t := Iio t) (fun x (hx : x ≤ -u) ↦ show x < t by linarith) ?_
  rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

private lemma integrable_abs_rpow_paretoMeasure {t r q : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hqr : q < r) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (paretoMeasure t r) := by
  have hpdf : Measurable (paretoPDF t r) := (measurable_paretoPDFReal t r).ennreal_ofReal
  rw [paretoMeasure, integrable_withDensity_iff_integrable_smul' hpdf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hIio : IntegrableOn (fun x : ℝ ↦ (paretoPDF t r x).toReal • |x| ^ q) (Iio t) volume :=
    (integrableOn_zero (μ := volume) (s := Iio t)).congr_fun
      (fun x hx ↦ by simp [paretoPDF_of_lt hx]) measurableSet_Iio
  have hIci : IntegrableOn (fun x : ℝ ↦ (paretoPDF t r x).toReal • |x| ^ q) (Ici t) volume := by
    have hbase : IntegrableOn (fun x : ℝ ↦ r * t ^ r * x ^ (q - r - 1)) (Ici t) volume := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact (integrableOn_Ioi_rpow_of_lt (by linarith) ht).const_mul (r * t ^ r)
    refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    have hxpos : 0 < x := lt_of_lt_of_le ht hx
    rw [paretoPDF_of_le hx, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      abs_of_pos hxpos, mul_assoc, ← Real.rpow_add hxpos, show -(r + 1) + q = q - r - 1 by ring]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := t)]
  exact hIio.union hIci

private lemma integral_abs_rpow_paretoMeasure {t p q : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hqp : q < p) :
    ∫ x, |x| ^ q ∂paretoMeasure t p = (p / (p - q)) * t ^ q := by
  have hpdf : Measurable (paretoPDF t p) := (measurable_paretoPDFReal t p).ennreal_ofReal
  rw [paretoMeasure, integral_withDensity_eq_integral_toReal_smul hpdf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint : Integrable (fun x : ℝ ↦ (paretoPDF t p x).toReal • |x| ^ q) volume := by
    have h := integrable_abs_rpow_paretoMeasure ht hp hqp
    rwa [paretoMeasure, integrable_withDensity_iff_integrable_smul' hpdf
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h
  have hleft : ∫ x in Iio t, (paretoPDF t p x).toReal • |x| ^ q = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [paretoPDF_of_lt hx]
  rw [← integral_add_compl measurableSet_Ici hint, compl_Ici, hleft, add_zero,
    integral_Ici_eq_integral_Ioi]
  have hcongr : ∫ x in Ioi t, (paretoPDF t p x).toReal • |x| ^ q =
      ∫ x in Ioi t, p * t ^ p * x ^ (q - p - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hxpos : 0 < x := lt_trans ht hx
    rw [paretoPDF_of_le hx.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      abs_of_pos hxpos, mul_assoc, ← Real.rpow_add hxpos, show -(p + 1) + q = q - p - 1 by ring]
  rw [hcongr, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) ht,
    show (q - p - 1) + 1 = q - p by ring,
    show p * t ^ p * (-t ^ (q - p) / (q - p)) = (p / (p - q)) * (t ^ p * t ^ (q - p)) by
      have hpq : p - q ≠ 0 := by linarith
      have hqp' : q - p ≠ 0 := by linarith
      field_simp [hpq, hqp']; ring,
    ← Real.rpow_add ht, show p + (q - p) = q by ring]

/-- For `2 < p`, `symmetricParetoMeasure p` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmetricParetoMeasure {p : ℝ} (hp : 2 < p) :
    IsProbabilityMeasure (symmetricParetoMeasure p) := by
  have hprob : IsProbabilityMeasure (paretoMeasure (symmetricParetoScale p) p) :=
    isProbabilityMeasure_paretoMeasure (symmetricParetoScale_pos hp) (by linarith)
  have hneg : IsProbabilityMeasure ((paretoMeasure (symmetricParetoScale p) p).map Neg.neg) :=
    inferInstance
  refine ⟨?_⟩
  rw [symmetricParetoMeasure_def, add_apply, smul_apply, smul_apply,
    hprob.measure_univ, hneg.measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

/-- Exact symmetric tail probability of `symmetricParetoMeasure p` for `2 < p` and threshold
`symmetricParetoScale p ≤ u`. -/
theorem symmetricParetoMeasure_real_abs_ge {p u : ℝ} (hp : 2 < p)
    (hu : symmetricParetoScale p ≤ u) :
    (symmetricParetoMeasure p).real {x : ℝ | u ≤ |x|} =
      (symmetricParetoScale p / u) ^ p := by
  have ht : 0 < symmetricParetoScale p := symmetricParetoScale_pos hp
  have hupos : 0 < u := lt_of_lt_of_le ht hu
  have hdisj : Disjoint (Ici u) (Iic (-u)) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    change u ≤ x at h1; change x ≤ -u at h2; linarith
  have hμ_pos : paretoMeasure (symmetricParetoScale p) p {x : ℝ | u ≤ |x|} =
      ENNReal.ofReal ((symmetricParetoScale p / u) ^ p) := by
    rw [show {x : ℝ | u ≤ |x|} = Ici u ∪ Iic (-u) by ext x; simp [le_abs, le_neg],
      measure_union hdisj measurableSet_Iic, paretoMeasure_Ici ht (by linarith) hu,
      paretoMeasure_Iic_neg_eq_zero ht hupos, add_zero]
  have hmset : MeasurableSet {x : ℝ | u ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hμ_neg : (paretoMeasure (symmetricParetoScale p) p).map Neg.neg {x : ℝ | u ≤ |x|} =
      ENNReal.ofReal ((symmetricParetoScale p / u) ^ p) := by
    rw [Measure.map_apply measurable_neg hmset,
      show Neg.neg ⁻¹' {x : ℝ | u ≤ |x|} = {x : ℝ | u ≤ |x|} by ext x; simp, hμ_pos]
  rw [measureReal_def, symmetricParetoMeasure_def, add_apply, smul_apply, smul_apply,
    hμ_pos, hμ_neg, smul_eq_mul, ← add_mul, ENNReal.add_halves 1, one_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- For `2 < p` and `q < p`, `x ↦ |x| ^ q` is integrable under `symmetricParetoMeasure p`. -/
theorem integrable_abs_rpow_symmetricParetoMeasure {p q : ℝ} (hp : 2 < p) (hqp : q < p) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (symmetricParetoMeasure p) := by
  have hpos := integrable_abs_rpow_paretoMeasure (symmetricParetoScale_pos hp) (by linarith) hqp
  have hneg : Integrable (fun x : ℝ ↦ |x| ^ q)
      ((paretoMeasure (symmetricParetoScale p) p).map Neg.neg) := by
    rw [integrable_map_measure (continuous_abs.measurable.pow_const q).aestronglyMeasurable
      measurable_neg.aemeasurable]
    simpa only [Function.comp_def, abs_neg] using hpos
  rw [symmetricParetoMeasure_def]
  exact (hpos.smul_measure (by simp)).add_measure (hneg.smul_measure (by simp))

/-- For `2 < p` and `q < p`, the `q`-th absolute moment of `symmetricParetoMeasure p` equals
`(p / (p - q)) * symmetricParetoScale p ^ q`. -/
theorem integral_abs_rpow_symmetricParetoMeasure {p q : ℝ} (hp : 2 < p) (hqp : q < p) :
    ∫ x, |x| ^ q ∂symmetricParetoMeasure p =
      (p / (p - q)) * symmetricParetoScale p ^ q := by
  have ht : 0 < symmetricParetoScale p := symmetricParetoScale_pos hp
  have hpos := integrable_abs_rpow_paretoMeasure ht (by linarith) hqp
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ q)
      ((paretoMeasure (symmetricParetoScale p) p).map Neg.neg) :=
    (continuous_abs.measurable.pow_const q).aestronglyMeasurable
  have hneg : Integrable (fun x : ℝ ↦ |x| ^ q)
      ((paretoMeasure (symmetricParetoScale p) p).map Neg.neg) := by
    rw [integrable_map_measure hmeas measurable_neg.aemeasurable]
    simpa only [Function.comp_def, abs_neg] using hpos
  rw [symmetricParetoMeasure_def,
    integral_add_measure (hpos.smul_measure (by simp)) (hneg.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable hmeas]
  simp only [abs_neg, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [← add_mul, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, one_mul,
    integral_abs_rpow_paretoMeasure ht (by linarith) hqp]

/-- For `2 < p` and `p ≤ q`, `x ↦ |x| ^ q` is not integrable under `symmetricParetoMeasure p`. -/
theorem not_integrable_abs_rpow_symmetricParetoMeasure {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ q) (symmetricParetoMeasure p) := by
  intro hint
  have ht : 0 < symmetricParetoScale p := symmetricParetoScale_pos hp
  have hpdf : Measurable (paretoPDF (symmetricParetoScale p) p) :=
    (measurable_paretoPDFReal (symmetricParetoScale p) p).ennreal_ofReal
  have hsmul : Integrable (fun x : ℝ ↦ |x| ^ q)
      ((1 / 2 : ℝ≥0∞) • paretoMeasure (symmetricParetoScale p) p) :=
    hint.mono_measure (Measure.le_add_right le_rfl)
  have hpar : Integrable (fun x : ℝ ↦ |x| ^ q) (paretoMeasure (symmetricParetoScale p) p) :=
    (integrable_smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ 0) (by simp)).mp hsmul
  rw [paretoMeasure, integrable_withDensity_iff_integrable_smul' hpdf
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hpar
  have hIoi : IntegrableOn (fun x : ℝ ↦ (p * symmetricParetoScale p ^ p) * x ^ (q - p - 1))
      (Ioi (symmetricParetoScale p)) volume := by
    refine hpar.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hxpos : 0 < x := lt_trans ht hx
    dsimp only
    rw [paretoPDF_of_le hx.le, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      abs_of_pos hxpos, mul_assoc, ← Real.rpow_add hxpos, show -(p + 1) + q = q - p - 1 by ring]
  have hc : p * symmetricParetoScale p ^ p ≠ 0 := by positivity
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (q - p - 1)) (Ioi (symmetricParetoScale p)) volume :=
    IntegrableOn.congr_fun (hIoi.const_mul (p * symmetricParetoScale p ^ p)⁻¹)
      (fun x _ ↦ by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith) hrpow

/-- For `2 < p`, `symmetricParetoMeasure p` has mean `0`. -/
theorem integral_id_symmetricParetoMeasure {p : ℝ} (hp : 2 < p) :
    ∫ x, x ∂symmetricParetoMeasure p = 0 := by
  have h1 := integrable_abs_rpow_paretoMeasure (q := 1)
    (symmetricParetoScale_pos hp) (by linarith) (by linarith)
  have hid_pos : Integrable (fun x : ℝ ↦ x) (paretoMeasure (symmetricParetoScale p) p) :=
    h1.mono' measurable_id'.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [Real.rpow_one])
  have hid_neg : Integrable (fun x : ℝ ↦ x)
      ((paretoMeasure (symmetricParetoScale p) p).map Neg.neg) := by
    rw [integrable_map_measure measurable_id'.aestronglyMeasurable measurable_neg.aemeasurable]
    exact hid_pos.neg
  rw [symmetricParetoMeasure_def,
    integral_add_measure (hid_pos.smul_measure (by simp)) (hid_neg.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable measurable_id'.aestronglyMeasurable, integral_neg]
  simp [smul_eq_mul]

/-- For `2 < p`, `symmetricParetoMeasure p` has second moment (and variance) equal to `1`. -/
theorem integral_sq_symmetricParetoMeasure {p : ℝ} (hp : 2 < p) :
    ∫ x, x ^ 2 ∂symmetricParetoMeasure p = 1 := by
  have heq : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ |x| ^ (2 : ℝ) := by
    ext x; rw [Real.rpow_two, sq_abs]
  rw [heq, integral_abs_rpow_symmetricParetoMeasure hp hp, Real.rpow_two,
    sq_symmetricParetoScale hp]
  field_simp [show p ≠ 0 by linarith, show p - 2 ≠ 0 by linarith]

/-- For `2 < p` and any `t₀ > 0`, `symmetricParetoMeasure p` fails to have a finite exponential
moment `∫ x, exp (t₀ * |x|) ∂symmetricParetoMeasure p`. -/
theorem not_integrable_exp_abs_symmetricParetoMeasure {p t₀ : ℝ}
    (hp : 2 < p) (ht₀ : 0 < t₀) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) (symmetricParetoMeasure p) := by
  intro hexp
  let k : ℕ := Nat.ceil p + 1
  have hpk : p ≤ (k : ℝ) := by have := Nat.le_ceil p; push_cast [k]; linarith
  refine not_integrable_abs_rpow_symmetricParetoMeasure hp hpk ?_
  refine (hexp.const_mul ((Nat.factorial k : ℝ) / t₀ ^ k)).mono'
    (continuous_abs.measurable.pow_const (k : ℝ)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), Real.rpow_natCast]
  have h1 := Real.pow_div_factorial_le_exp (t₀ * |x|) (by positivity) k
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Nat.factorial k : ℝ) / t₀ ^ k by positivity)
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have htpow : t₀ ^ k ≠ 0 := by positivity
  calc
    |x| ^ k = ((Nat.factorial k : ℝ) / t₀ ^ k) * ((t₀ * |x|) ^ k / (Nat.factorial k : ℝ)) := by
      rw [mul_pow]; field_simp [hfac, htpow]
    _ ≤ ((Nat.factorial k : ℝ) / t₀ ^ k) * Real.exp (t₀ * |x|) := h2

end SymmetricPareto

/-! ### Canonical KMT megatheorem and corollaries -/

section MegatheoremAndCorollaries

/-- **Komlós–Major–Tusnády (KMT) dyadic strong coupling theorem**
(Komlós–Major–Tusnády 1975, *Z. Wahrsch. Verw. Gebiete* 32, 111–131; 1976,
*Z. Wahrsch. Verw. Gebiete* 34, 33–58). For every Borel probability measure `ν` on `ℝ` with mean
`0`, variance `1`, and a finite exponential moment `∫ x, exp (t₀ * |x|) ∂ν < ∞` for some
`t₀ > 0`, there exist constants `C, K, lam > 0` and a probability space carrying an i.i.d.
sequence `X` with law `ν` and a standard real Brownian motion `W` such that for all `n ≥ 1` and
`x ≥ 0`, `P.real {ω | C * Real.log n + x < kmtMaxDeviation X W n ω} ≤ K * Real.exp (-lam * x)`. -/
theorem komlos_major_tusnady_strong_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x) := by
  simpa only [kmtMaxDeviation_def, kmtPartialSum_def] using
    komlos_major_tusnady_strong_coupling_aux hmean hvar ht₀ hexp

private lemma integrable_id_of_integrable_exp_abs {ν : Measure ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    Integrable (fun x : ℝ ↦ x) ν := by
  refine (hexp.const_mul (1 / t₀)).mono' measurable_id'.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : t₀ * |x| ≤ Real.exp (t₀ * |x|) := by linarith [Real.add_one_le_exp (t₀ * |x|)]
  calc
    |x| = (1 / t₀) * (t₀ * |x|) := by field_simp [ht₀.ne']
    _ ≤ (1 / t₀) * Real.exp (t₀ * |x|) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **KMT strong coupling for general positive-variance exponential-moment laws.**
For any Borel probability measure `ν` on `ℝ` with `0 < Var[id; ν]` and a finite exponential moment
`∫ x, exp (t₀ * |x|) ∂ν < ∞` (`t₀ > 0`), letting `m = ∫ x, x ∂ν` and `σ = √Var[id; ν]`, there
exist `C, K, lam > 0` and a coupling `(X, W)` of i.i.d. `ν`-distributed variables with a standard
Brownian motion `W` such that `kmtMaxDeviation (fun j ω ↦ X j ω - m) (fun t ω ↦ σ * W t ω) n`
satisfies the KMT exponential tail bound for all `n ≥ 1` and `x ≥ 0`. -/
theorem komlos_major_tusnady_strong_coupling_of_variance_pos
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hvar : 0 < Var[id; ν])
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    let m : ℝ := ∫ x, x ∂ν
    let σ : ℝ := Real.sqrt Var[id; ν]
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x <
              kmtMaxDeviation (fun j ω' ↦ X j ω' - m) (fun t ω' ↦ σ * W t ω') n ω} ≤
            K * Real.exp (-lam * x) := by
  intro m σ
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hid_int := integrable_id_of_integrable_exp_abs ht₀ hexp
  let f : ℝ → ℝ := fun x ↦ (x - m) / σ
  have hf_meas : Measurable f := by fun_prop
  let ν' : Measure ℝ := ν.map f
  have _ : IsProbabilityMeasure ν' := inferInstance
  have hmean' : ∫ y, y ∂ν' = 0 := by
    rw [integral_map hf_meas.aemeasurable measurable_id'.aestronglyMeasurable]
    simp only [f, integral_div, integral_sub hid_int (integrable_const m), integral_const,
      probReal_univ, one_smul]
    dsimp only [m]; rw [sub_self, zero_div]
  have hvar' : ∫ y, y ^ 2 ∂ν' = 1 := by
    rw [integral_map hf_meas.aemeasurable (by fun_prop)]
    have hv : Var[id; ν] = ∫ x, (x - m) ^ 2 ∂ν :=
      variance_eq_integral (μ := ν) measurable_id.aemeasurable
    change ∫ x, ((x - m) / σ) ^ 2 ∂ν = 1
    simp_rw [div_pow]
    rw [integral_div, ← hv, Real.sq_sqrt hvar.le, div_self hvar.ne']
  have hexp' : Integrable (fun y : ℝ ↦ Real.exp ((t₀ * σ) * |y|)) ν' := by
    rw [integrable_map_measure (by fun_prop) hf_meas.aemeasurable]
    refine (hexp.const_mul (Real.exp (t₀ * |m|))).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Function.comp_def, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [abs_div, abs_of_pos hσ_pos, show (t₀ * σ) * (|x - m| / σ) = t₀ * |x - m| by
      field_simp [hσ_pos.ne']]
    calc
      t₀ * |x - m| ≤ t₀ * (|x| + |m|) := mul_le_mul_of_nonneg_left (abs_sub x m) ht₀.le
      _ = t₀ * |m| + t₀ * |x| := by ring
  obtain ⟨C₀, K, lam₀, hC₀, hK, hlam₀, Ω, mΩ, P, hP, Y, W,
      hY_indep, hY_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean' hvar' (mul_pos ht₀ hσ_pos) hexp'
  refine ⟨σ * C₀, K, lam₀ / σ, mul_pos hσ_pos hC₀, hK, div_pos hlam₀ hσ_pos,
    Ω, mΩ, P, hP, fun j ω ↦ σ * Y j ω + m, W,
    hY_indep.comp (fun _ y ↦ σ * y + m) fun _ ↦ by fun_prop, ?_, hW, ?_⟩
  · intro k
    have hlaw_g : HasLaw (fun y : ℝ ↦ σ * y + m) ν ν' := by
      refine ⟨(by fun_prop : Measurable fun y : ℝ ↦ σ * y + m).aemeasurable, ?_⟩
      rw [Measure.map_map (by fun_prop) hf_meas]
      have hcomp : ((fun y : ℝ ↦ σ * y + m) ∘ f) = id := by
        ext x; simp only [Function.comp_def, f, id_eq]; field_simp [hσ_pos.ne']; ring
      rw [hcomp, Measure.map_id]
    exact hlaw_g.fun_comp (hY_law k)
  · intro n hn x hx
    have hset : {ω | (σ * C₀) * Real.log (n : ℝ) + x <
          kmtMaxDeviation (fun j ω' ↦ (σ * Y j ω' + m) - m)
            (fun t ω' ↦ σ * W t ω') n ω} =
        {ω | C₀ * Real.log (n : ℝ) + x / σ < kmtMaxDeviation Y W n ω} := by
      ext ω
      simp only [mem_ofPred_eq, add_sub_cancel_right,
        kmtMaxDeviation_const_mul hσ_pos.le Y W n ω]
      constructor <;> intro h
      · refine lt_of_mul_lt_mul_left ?_ hσ_pos.le
        rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hσ_pos.ne']
      · have h' := mul_lt_mul_of_pos_left h hσ_pos
        rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hσ_pos.ne'] at h'
    rw [hset, show -(lam₀ / σ) * x = -lam₀ * (x / σ) by ring]
    exact hkmt n hn (x / σ) (div_nonneg hx hσ_pos.le)

/-- **standard Lean axioms Borel–Cantelli transfer**: any coupling `(X, W)` satisfying the KMT
exponential tail bound with constants `C`, `K ≥ 0`, `lam > 0` satisfies
`kmtMaxDeviation X W n ω ≤ (C + 2 / lam) * Real.log n` eventually almost surely. -/
theorem kmt_ae_eventually_le_mul_log_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      kmtMaxDeviation X W n ω ≤ (C + 2 / lam) * Real.log (n : ℝ) := by
  let A : ℕ → Set Ω := fun n ↦ {ω | (C + 2 / lam) * Real.log (n : ℝ) < kmtMaxDeviation X W n ω}
  have hbound_real : ∀ n : ℕ, 1 ≤ n → P.real (A n) ≤ K * (1 / ((n : ℝ) ^ 2)) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx : 0 ≤ (2 / lam) * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn))
    have hset : A n = {ω | C * Real.log (n : ℝ) + (2 / lam) * Real.log (n : ℝ) <
        kmtMaxDeviation X W n ω} := by
      ext ω; simp only [A, mem_ofPred_eq, add_mul]
    rw [hset]
    have h1 := htail n hn ((2 / lam) * Real.log (n : ℝ)) hx
    have hexp_eq : Real.exp (-lam * ((2 / lam) * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 2) := by
      rw [show -lam * ((2 / lam) * Real.log (n : ℝ)) = (-2 : ℝ) * Real.log (n : ℝ) by
        field_simp [hlam.ne'], mul_comm, Real.exp_mul, Real.exp_log hnpos]
      norm_cast; simp [zpow_neg, one_div]
    rwa [hexp_eq] at h1
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else K * (1 / ((n : ℝ) ^ 2))
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 1]
    exact (((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left K).comp_injective
      Nat.succ_injective).congr fun n ↦ by simp [g]
  have hle_enn : ∀ n, P (A n) ≤ ENNReal.ofReal (g n) := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simpa [g] using prob_le_one (μ := P) (s := A 0)
    · rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (by simpa [g, hn0] using hbound_real n (by omega))
  have htsum_ne_top : ∑' n, P (A n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle_enn)
    have hgnn : ∀ n, 0 ≤ g n := fun n ↦ by dsimp only [g]; split_ifs <;> positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg hgnn hg_sum]
    exact ENNReal.ofReal_ne_top
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero htsum_ne_top)
  rw [limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro N
  by_contra hnone
  push Not at hnone
  exact hω ⟨N, fun n hn ↦ not_lt.mp (hnone n hn)⟩

/-- **Almost-sure `O(log n)` strong coupling via the first Borel–Cantelli lemma.**
Under the KMT hypotheses, there exist `C, K, lam > 0` and a coupling `(X, W)` satisfying the KMT
exponential tail bound such that almost surely
`kmtMaxDeviation X W n ω ≤ (C + 2 / lam) * Real.log n` for all sufficiently large `n`. -/
theorem komlos_major_tusnady_ae_eventually_le_mul_log
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
          kmtMaxDeviation X W n ω ≤ (C + 2 / lam) * Real.log (n : ℝ) := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt,
    kmt_ae_eventually_le_mul_log_of_tail hK.le hlam hkmt⟩

/-- **standard Lean axioms Donsker-scale transfer**: any coupling `(X, W)` satisfying the KMT
exponential tail bound with constants `C`, `K ≥ 0`, `lam > 0` satisfies
`kmtMaxDeviation X W n ω / Real.sqrt n → 0` almost surely. -/
theorem kmt_ae_tendsto_div_sqrt_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {C K lam : ℝ} (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kmtMaxDeviation X W n ω / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hae := kmt_ae_eventually_le_mul_log_of_tail hK hlam htail
  have hlim_log :
      Tendsto (fun n : ℕ ↦ (C + 2 / lam) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hnat :
        Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
        h0.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hnat.const_mul (C + 2 / lam)
  filter_upwards [hae] with ω ⟨N, hN⟩
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (kmtMaxDeviation_nonneg X W n ω) (Real.sqrt_nonneg _)) ?_ hlim_log
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hN n hn) (Real.sqrt_nonneg _)

/-- **Donsker-scale `o(√n)` almost-sure strong coupling.**
Under the KMT hypotheses, there exists a coupling `(X, W)` such that almost surely
`kmtMaxDeviation X W n ω / Real.sqrt n → 0` as `n → ∞`. -/
theorem komlos_major_tusnady_ae_tendsto_div_sqrt
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
      iIndepFun X P ∧
      (∀ k, HasLaw (X k) ν P) ∧
      IsBrownianReal W P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kmtMaxDeviation X W n ω / Real.sqrt (n : ℝ))
        atTop (𝓝 0) := by
  obtain ⟨_, K, lam, _, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW,
    kmt_ae_tendsto_div_sqrt_of_tail hK.le hlam hkmt⟩

private lemma integrable_and_integral_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_meas : AEMeasurable f P)
    {a K lam : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | a + x < f ω} ≤ K * Real.exp (-lam * x)) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ a + K / lam := by
  have hlayer :
      ∫⁻ ω, ENNReal.ofReal (f ω) ∂P = ∫⁻ t in Ioi (0 : ℝ), P {ω | t < f ω} :=
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hf_nn) hf_meas
  have hpart1 : ∫⁻ t in Ioc (0 : ℝ) a, P {ω | t < f ω} ≤ ENNReal.ofReal a := by
    calc
      ∫⁻ t in Ioc (0 : ℝ) a, P {ω | t < f ω}
          ≤ ∫⁻ _ in Ioc (0 : ℝ) a, (1 : ℝ≥0∞) :=
        setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one
      _ = ENNReal.ofReal a := by simp [Real.volume_Ioc]
  have hpart2 : ∫⁻ t in Ioi a, P {ω | t < f ω} ≤ ENNReal.ofReal (K / lam) := by
    have hshift : ∫⁻ t in Ioi a, P {ω | t < f ω} =
        ∫⁻ x in Ioi (0 : ℝ), P {ω | a + x < f ω} := by
      have hmap : Measure.map (fun x : ℝ ↦ a + x) (volume.restrict (Ioi (0 : ℝ))) =
          volume.restrict (Ioi a) := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.map_apply (measurable_const_add a) hs,
          Measure.restrict_apply ((measurable_const_add a) hs),
          show (fun x : ℝ ↦ a + x) ⁻¹' s ∩ Ioi 0 =
            (fun x : ℝ ↦ a + x) ⁻¹' (s ∩ Ioi a) by ext x; simp,
          (measurePreserving_add_left volume a).measure_preimage
            (hs.inter measurableSet_Ioi).nullMeasurableSet]
      have hmeas_tail : Measurable (fun t : ℝ ↦ P {ω | t < f ω}) :=
        Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hst h
      rw [← hmap, lintegral_map hmeas_tail (measurable_const_add a)]
    rw [hshift]
    have hle : ∫⁻ x in Ioi (0 : ℝ), P {ω | a + x < f ω} ≤
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-lam * x)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal (htail x (le_of_lt hx))
    have hval : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (K * Real.exp (-lam * x)) =
        ENNReal.ofReal (K / lam) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul K)
        (Eventually.of_forall fun _ ↦ by positivity),
        integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0]
      congr 1; simp [div_eq_mul_inv]
    exact hle.trans_eq hval
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (f ω) ∂P ≤ ENNReal.ofReal (a + K / lam) := by
    rw [hlayer, ← Ioc_union_Ioi_eq_Ioi ha,
      lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      ENNReal.ofReal_add ha (by positivity)]
    exact add_le_add hpart1 hpart2
  have hfin : HasFiniteIntegral f P := by
    rw [HasFiniteIntegral, show (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) from
      funext fun ω ↦ Real.eNorm_eq_ofReal (hf_nn ω)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint : Integrable f P := ⟨hf_meas.aestronglyMeasurable, hfin⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **standard Lean axioms `L¹` layer-cake transfer**: any a.e.-measurable coupling `(X, W)`
satisfying the KMT exponential tail bound with constants `C ≥ 0`, `K ≥ 0`, `lam > 0` satisfies
`Integrable (kmtMaxDeviation X W n) P` and
`∫ ω, kmtMaxDeviation X W n ω ∂P ≤ C * Real.log n + K / lam` for every `n ≥ 1`. -/
theorem kmt_integral_maxDeviation_le_of_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P)
    (hW : ∀ k : ℕ, AEMeasurable (W (k : ℝ≥0)) P)
    {C K lam : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hlam : 0 < lam)
    (htail : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
      P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
        K * Real.exp (-lam * x)) :
    ∀ n : ℕ, 1 ≤ n →
      Integrable (kmtMaxDeviation X W n) P ∧
        ∫ ω, kmtMaxDeviation X W n ω ∂P ≤ C * Real.log (n : ℝ) + K / lam := fun n hn ↦
  integrable_and_integral_le_of_exp_tail (kmtMaxDeviation_nonneg X W n)
    (aemeasurable_kmtMaxDeviation hX hW n)
    (mul_nonneg hC (Real.log_nonneg (by exact_mod_cast hn))) hK hlam (htail n hn)

/-- **Expected maximal deviation bound (`L¹` KMT coupling).**
Under the KMT hypotheses, there exist `C, K, lam > 0` and a coupling `(X, W)` satisfying the KMT
exponential tail bound such that for every `n ≥ 1`, `kmtMaxDeviation X W n` is integrable and
satisfies `∫ ω, kmtMaxDeviation X W n ω ∂P ≤ C * Real.log n + K / lam`. -/
theorem komlos_major_tusnady_integral_maxDeviation_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0)
    (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x)) ∧
        ∀ n : ℕ, 1 ≤ n →
          Integrable (kmtMaxDeviation X W n) P ∧
            ∫ ω, kmtMaxDeviation X W n ω ∂P ≤ C * Real.log (n : ℝ) + K / lam := by
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling hmean hvar ht₀ hexp
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt,
    kmt_integral_maxDeviation_le_of_tail (fun j ↦ (hX_law j).aemeasurable)
      (fun k ↦ hW.aemeasurable (k : ℝ≥0)) hC.le hK.le hlam hkmt⟩

/-- **KMT strong coupling for symmetric Rademacher random walks.**
Specialization of `komlos_major_tusnady_strong_coupling` and the (under standard Lean axioms)
transfer theorems to
`TauCeti.Probability.rademacherMeasure`, yielding a single coupling satisfying the exponential tail
bound, almost-sure `(C + 2 / lam) * log n` bound, Donsker-scale `o(√n)` convergence, and `L¹`
expectation bound simultaneously. -/
theorem komlos_major_tusnady_strong_coupling_rademacher :
    ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) TauCeti.Probability.rademacherMeasure P) ∧
        IsBrownianReal W P ∧
        (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x)) ∧
        (∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
          kmtMaxDeviation X W n ω ≤ (C + 2 / lam) * Real.log (n : ℝ)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ kmtMaxDeviation X W n ω / Real.sqrt (n : ℝ))
          atTop (𝓝 0)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Integrable (kmtMaxDeviation X W n) P ∧
            ∫ ω, kmtMaxDeviation X W n ω ∂P ≤ C * Real.log (n : ℝ) + K / lam) := by
  have hvar : ∫ x, x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
    rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; simp
  obtain ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩ :=
    komlos_major_tusnady_strong_coupling
      TauCeti.Probability.integral_id_rademacherMeasure hvar one_pos
      (TauCeti.Probability.integrable_rademacherMeasure _)
  exact ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt,
    kmt_ae_eventually_le_mul_log_of_tail hK.le hlam hkmt,
    kmt_ae_tendsto_div_sqrt_of_tail hK.le hlam hkmt,
    kmt_integral_maxDeviation_le_of_tail (fun j ↦ (hX_law j).aemeasurable)
      (fun k ↦ hW.aemeasurable (k : ℝ≥0)) hC.le hK.le hlam hkmt⟩

end MegatheoremAndCorollaries

/-! ### Base-case (under standard Lean axioms) witness theorems -/

section BaseCaseWitnesses

/-- **Base Case 1a (under standard Lean axioms): exact zero-error Gaussian coupling on any
Brownian probability space.**
On any probability space `(Ω, mΩ, P)` carrying a standard Brownian motion `W`, the unit increments
`X j ω = W (j + 1) ω - W j ω` form an i.i.d. `gaussianReal 0 1` sequence whose maximal deviation
`kmtMaxDeviation X W n` vanishes almost surely, hence satisfies the KMT tail inequality for every
`C, K, lam > 0`. -/
theorem kmt_gaussian_exact_coupling_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    let X : ℕ → Ω → ℝ := fun j ω ↦ W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω
    iIndepFun X P ∧
    (∀ k, HasLaw (X k) (gaussianReal 0 1) P) ∧
    (∀ n : ℕ, P.real {ω | 0 < kmtMaxDeviation X W n ω} = 0) ∧
    (∀ (C K lam : ℝ), 0 < C → 0 < K → 0 < lam →
      ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
        P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
          K * Real.exp (-lam * x)) := by
  intro X
  have hindep : iIndepFun X P :=
    hW.hasIndepIncrements.nat (t := fun n : ℕ ↦ (n : ℝ≥0)) (fun _ _ hab ↦ Nat.cast_le.mpr hab)
  have hlaw : ∀ k : ℕ, HasLaw (X k) (gaussianReal 0 1) P := fun k ↦ by
    convert hW.hasLaw_sub ((k + 1 : ℕ) : ℝ≥0) (k : ℝ≥0) using 2; ext; simp
  have hsum : ∀ (k : ℕ) {ω : Ω}, W 0 ω = 0 → kmtPartialSum X k ω = W (k : ℝ≥0) ω := by
    intro k ω hW0
    induction k with
    | zero => simpa using hW0.symm
    | succ k ih => rw [kmtPartialSum_succ, ih]; simp [X]
  have hdev_zero : ∀ (n : ℕ) {ω : Ω}, W 0 ω = 0 → kmtMaxDeviation X W n ω = 0 := fun n ω hW0 ↦
    le_antisymm ((kmtMaxDeviation_le_iff X W n ω).mpr fun k _ ↦ by
      rw [hsum k hW0, sub_self, abs_zero]) (kmtMaxDeviation_nonneg X W n ω)
  have hnull : P {ω | W 0 ω ≠ 0} = 0 := ae_iff.mp hW.eval_zero_ae_eq_zero
  have hzero : ∀ n : ℕ, P.real {ω | 0 < kmtMaxDeviation X W n ω} = 0 := fun n ↦ by
    have hsub : {ω | 0 < kmtMaxDeviation X W n ω} ⊆ {ω | W 0 ω ≠ 0} := fun ω hω hW0 ↦ by
      rw [mem_ofPred_eq, hdev_zero n hW0] at hω; exact lt_irrefl 0 hω
    rw [measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]
  refine ⟨hindep, hlaw, hzero, fun C K lam hC hK _ n hn x hx ↦ ?_⟩
  have hnn : 0 ≤ C * Real.log (n : ℝ) + x :=
    add_nonneg (mul_nonneg hC.le (Real.log_nonneg (by exact_mod_cast hn))) hx
  have hsub : {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ⊆
      {ω | 0 < kmtMaxDeviation X W n ω} := fun _ hω ↦ lt_of_le_of_lt hnn hω
  exact (measureReal_mono hsub).trans (by rw [hzero n]; positivity)

/-- **Base Case 1b (under standard Lean axioms): canonical exact zero-error coupling for standard
Gaussian
increments.**
Instantiation of `kmt_gaussian_exact_coupling_of_isBrownianReal` on `stdWienerInfinitePi` and
`gluedWienerProcess`. -/
theorem kmt_gaussian_exact_coupling :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
      iIndepFun X P ∧
      (∀ k, HasLaw (X k) (gaussianReal 0 1) P) ∧
      IsBrownianReal W P ∧
      (∀ n : ℕ, P.real {ω | 0 < kmtMaxDeviation X W n ω} = 0) ∧
      (∀ (C K lam : ℝ), 0 < C → 0 < K → 0 < lam →
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x)) := by
  obtain ⟨hindep, hlaw, hzero, htail⟩ :=
    kmt_gaussian_exact_coupling_of_isBrownianReal isBrownianReal_gluedWienerProcess
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, _,
    gluedWienerProcess, hindep, hlaw, isBrownianReal_gluedWienerProcess, hzero, htail⟩

private lemma measureReal_gt_abs_le_exp_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {t₀ r : ℝ} (ht₀ : 0 < t₀)
    (hint : Integrable (fun ω ↦ Real.exp (t₀ * |Y ω|)) P) :
    P.real {ω | r < |Y ω|} ≤ Real.exp (-t₀ * r) * ∫ ω, Real.exp (t₀ * |Y ω|) ∂P := by
  have hsub : {ω | r < |Y ω|} ⊆ {ω | Real.exp (t₀ * r) ≤ Real.exp (t₀ * |Y ω|)} :=
    fun _ hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le ht₀.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hint (Real.exp (t₀ * r))
  have hle : Real.exp (t₀ * r) * P.real {ω | r < |Y ω|} ≤
      ∫ ω, Real.exp (t₀ * |Y ω|) ∂P :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans hmarkov
  calc
    P.real {ω | r < |Y ω|} =
        Real.exp (-t₀ * r) * (Real.exp (t₀ * r) * P.real {ω | r < |Y ω|}) := by
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t₀ * r) * ∫ ω, Real.exp (t₀ * |Y ω|) ∂P :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma integrable_and_integral_exp_abs_gaussianReal (t₀ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (t₀ * |y|)) (gaussianReal 0 1) ∧
      ∫ y : ℝ, Real.exp (t₀ * |y|) ∂gaussianReal 0 1 ≤ 2 * Real.exp (t₀ ^ 2 / 2) := by
  have hpos := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t₀
  have hneg := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-t₀)
  have hle : ∀ y : ℝ, Real.exp (t₀ * |y|) ≤ Real.exp (t₀ * y) + Real.exp (-t₀ * y) := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-t₀ * y)]
    · rw [abs_of_nonpos hy, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t₀ * y)]
  have hint : Integrable (fun y : ℝ ↦ Real.exp (t₀ * |y|)) (gaussianReal 0 1) :=
    (hpos.add hneg).mono' (by fun_prop) (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]; exact hle y)
  refine ⟨hint, ?_⟩
  calc
    ∫ y : ℝ, Real.exp (t₀ * |y|) ∂gaussianReal 0 1
        ≤ ∫ y : ℝ, (Real.exp (t₀ * y) + Real.exp (-t₀ * y)) ∂gaussianReal 0 1 :=
      integral_mono hint (hpos.add hneg) hle
    _ = (∫ y : ℝ, Real.exp (t₀ * y) ∂gaussianReal 0 1) +
        (∫ y : ℝ, Real.exp (-t₀ * y) ∂gaussianReal 0 1) := integral_add hpos hneg
    _ = 2 * Real.exp (t₀ ^ 2 / 2) := by
      have hm1 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t₀
      have hm2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-t₀)
      simp only [mgf, id_eq, zero_mul, zero_add, NNReal.coe_one, one_mul, neg_sq] at hm1 hm2
      rw [hm1, hm2]; ring

/-- **Base Case 2a (under standard Lean axioms): one-step exponential-tail coupling on any
probability space.**
On any probability space `(Ω, mΩ, P)` carrying `X` with `HasLaw (X 0) ν P` and an independent
standard Brownian motion `W` (`IndepFun (X 0) (W 1) P`), for any `t₀ > 0` with
`Integrable (fun x ↦ Real.exp (t₀ * |x|)) ν`, every `C : ℝ`, and every `x : ℝ`,
`P.real {ω | C * Real.log 1 + x < kmtMaxDeviation X W 1 ω} ≤
(2 * (∫ y, Real.exp (t₀ * |y|) ∂ν) * Real.exp (t₀ ^ 2 / 2)) * Real.exp (-t₀ * x)`. -/
theorem kmt_one_step_coupling_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure ℝ}
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν)
    {X : ℕ → Ω → ℝ} (hX0 : HasLaw (X 0) ν P)
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hindep : IndepFun (X 0) (W 1) P) (C x : ℝ) :
    P.real {ω | C * Real.log (1 : ℝ) + x < kmtMaxDeviation X W 1 ω} ≤
      (2 * (∫ y, Real.exp (t₀ * |y|) ∂ν) * Real.exp (t₀ ^ 2 / 2)) * Real.exp (-t₀ * x) := by
  have hdev1 : ∀ {ω : Ω}, W 0 ω = 0 → kmtMaxDeviation X W 1 ω = |X 0 ω - W 1 ω| := fun {ω} h0 ↦ by
    refine le_antisymm ((kmtMaxDeviation_le_iff X W 1 ω).mpr fun k hk ↦ ?_)
      (by simpa [kmtPartialSum_def] using abs_sub_le_kmtMaxDeviation X W (le_refl 1) ω)
    interval_cases k
    · simp [h0]
    · simp [kmtPartialSum_def]
  have hsub : {ω | C * Real.log (1 : ℝ) + x < kmtMaxDeviation X W 1 ω} ⊆
      {ω | x < |X 0 ω - W 1 ω|} ∪ {ω | W 0 ω ≠ 0} := by
    intro ω hω
    by_cases h0 : W 0 ω = 0
    · left
      simpa only [mem_ofPred_eq, Real.log_one, mul_zero, zero_add, hdev1 h0] using hω
    · exact Or.inr h0
  have hnull : P.real {ω | W 0 ω ≠ 0} = 0 := by
    rw [measureReal_def, ae_iff.mp hW.eval_zero_ae_eq_zero, ENNReal.toReal_zero]
  let f : ℝ → ℝ := fun y ↦ Real.exp (t₀ * |y|)
  have hf_meas : Measurable f := by fun_prop
  have hW1_law : HasLaw (W 1) (gaussianReal 0 1) P := hW.hasLaw_eval 1
  obtain ⟨hg_int, hg_le⟩ := integrable_and_integral_exp_abs_gaussianReal t₀
  have hX0_int : Integrable (fun ω ↦ f (X 0 ω)) P := hX0.integrable_comp hexp
  have hW1_int : Integrable (fun ω ↦ f (W 1 ω)) P := hW1_law.integrable_comp hg_int
  have hf_indep : IndepFun (fun ω ↦ f (X 0 ω)) (fun ω ↦ f (W 1 ω)) P :=
    hindep.comp hf_meas hf_meas
  have hprod_int : Integrable (fun ω ↦ f (X 0 ω) * f (W 1 ω)) P :=
    hf_indep.integrable_mul hX0_int hW1_int
  have hdiff_le : ∀ ω, Real.exp (t₀ * |X 0 ω - W 1 ω|) ≤ f (X 0 ω) * f (W 1 ω) := fun ω ↦ by
    dsimp only [f]
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_sub _ _) ht₀.le)
  have hdiff_int : Integrable (fun ω ↦ Real.exp (t₀ * |X 0 ω - W 1 ω|)) P :=
    hprod_int.mono'
      (hf_meas.comp_aemeasurable (hX0.aemeasurable.sub hW1_law.aemeasurable)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hdiff_le ω)
  have hX0_eq : ∫ ω, f (X 0 ω) ∂P = ∫ y, f y ∂ν :=
    hX0.integral_comp hf_meas.aestronglyMeasurable
  have hW1_eq : ∫ ω, f (W 1 ω) ∂P = ∫ y, f y ∂gaussianReal 0 1 :=
    hW1_law.integral_comp hf_meas.aestronglyMeasurable
  have hA_nn : 0 ≤ ∫ y, f y ∂ν := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hint_le : ∫ ω, Real.exp (t₀ * |X 0 ω - W 1 ω|) ∂P ≤
      (∫ y, f y ∂ν) * (2 * Real.exp (t₀ ^ 2 / 2)) := by
    calc
      ∫ ω, Real.exp (t₀ * |X 0 ω - W 1 ω|) ∂P
          ≤ ∫ ω, f (X 0 ω) * f (W 1 ω) ∂P := integral_mono hdiff_int hprod_int hdiff_le
      _ = (∫ ω, f (X 0 ω) ∂P) * (∫ ω, f (W 1 ω) ∂P) :=
        hf_indep.integral_fun_mul_eq_mul_integral hX0_int.aestronglyMeasurable
          hW1_int.aestronglyMeasurable
      _ = (∫ y, f y ∂ν) * (∫ y, f y ∂gaussianReal 0 1) := by rw [hX0_eq, hW1_eq]
      _ ≤ (∫ y, f y ∂ν) * (2 * Real.exp (t₀ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hg_le hA_nn
  calc
    P.real {ω | C * Real.log (1 : ℝ) + x < kmtMaxDeviation X W 1 ω}
        ≤ P.real {ω | x < |X 0 ω - W 1 ω|} + P.real {ω | W 0 ω ≠ 0} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ = P.real {ω | x < |X 0 ω - W 1 ω|} := by rw [hnull, add_zero]
    _ ≤ Real.exp (-t₀ * x) * ∫ ω, Real.exp (t₀ * |X 0 ω - W 1 ω|) ∂P :=
      measureReal_gt_abs_le_exp_mul_integral (Y := fun ω ↦ X 0 ω - W 1 ω) ht₀ hdiff_int
    _ ≤ Real.exp (-t₀ * x) * ((∫ y, f y ∂ν) * (2 * Real.exp (t₀ ^ 2 / 2))) :=
      mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = (2 * (∫ y, Real.exp (t₀ * |y|) ∂ν) * Real.exp (t₀ ^ 2 / 2)) * Real.exp (-t₀ * x) := by
      dsimp only [f]; ring

/-- **Base Case 2b (under standard Lean axioms): canonical one-step exponential-tail coupling with
explicit
constants.**
For every Borel probability measure `ν` on `ℝ` with `0 < t₀` and
`Integrable (fun x ↦ Real.exp (t₀ * |x|)) ν`, the independent product of `Measure.infinitePi` and
standard Brownian motion satisfies the one-step KMT tail inequality with explicit constants
`K = 2 * (∫ y, Real.exp (t₀ * |y|) ∂ν) * Real.exp (t₀ ^ 2 / 2) > 0` and `lam = t₀`. -/
theorem kmt_one_step_coupling
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    let K : ℝ := 2 * (∫ y, Real.exp (t₀ * |y|) ∂ν) * Real.exp (t₀ ^ 2 / 2)
    0 < K ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) ν P) ∧
        IsBrownianReal W P ∧
        IndepFun (X 0) (W 1) P ∧
        ∀ (C x : ℝ),
          P.real {ω | C * Real.log (1 : ℝ) + x < kmtMaxDeviation X W 1 ω} ≤
            K * Real.exp (-t₀ * x) := by
  intro K
  have hI_pos : 0 < ∫ y, Real.exp (t₀ * |y|) ∂ν := by
    have h1 : (1 : ℝ) ≤ ∫ y, Real.exp (t₀ * |y|) ∂ν := by
      simpa using integral_mono (integrable_const (1 : ℝ)) hexp
        fun y ↦ Real.one_le_exp (by positivity : 0 ≤ t₀ * |y|)
    linarith
  let P₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let P₂ : Measure (ℕ → C(unitInterval, ℝ)) := stdWienerInfinitePi
  let P : Measure ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) := P₁.prod P₂
  let X : ℕ → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ := fun j ω ↦ ω.1 j
  let W : ℝ≥0 → ((ℕ → ℝ) × (ℕ → C(unitInterval, ℝ))) → ℝ :=
    fun t ω ↦ gluedWienerProcess t ω.2
  have hmp1 : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have hmp2 : MeasurePreserving Prod.snd P P₂ := measurePreserving_snd
  have hindep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hbase := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ : ℕ ↦ (id : ℝ → ℝ))
        fun _ ↦ measurable_id)) S (sets := sets) hsets
    simp only [id_eq] at hbase
    have hpre : ∀ i ∈ S,
        X i ⁻¹' sets i = Prod.fst ⁻¹' ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) := fun _ _ ↦ rfl
    have hmeas : ∀ i ∈ S, MeasurableSet ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) :=
      fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [Set.iInter₂_congr hpre, ← Set.preimage_iInter₂,
      hmp1.measure_preimage (Finset.measurableSet_biInter S hmeas).nullMeasurableSet,
      show P₁ (⋂ i ∈ S, (fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) =
        ∏ i ∈ S, P₁ ((fun ω₁ : ℕ → ℝ ↦ ω₁ i) ⁻¹' sets i) from hbase]
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [hpre i hi, hmp1.measure_preimage (hmeas i hi).nullMeasurableSet]
  have hlaw : ∀ k : ℕ, HasLaw (X k) ν P := fun k ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) k).comp hmp1).hasLaw
  have hW : IsBrownianReal W P :=
    ⟨⟨fun I ↦ (isBrownianReal_gluedWienerProcess.hasLaw I).fun_comp hmp2.hasLaw⟩,
      Eventually.of_forall fun ω ↦ continuous_gluedWienerProcess ω.2⟩
  have hindep_XW : IndepFun (X 0) (W 1) P :=
    indepFun_prod₀ (measurable_pi_apply 0).aemeasurable
      (isBrownianReal_gluedWienerProcess.aemeasurable 1)
  exact ⟨by positivity, (ℕ → ℝ) × (ℕ → C(unitInterval, ℝ)), inferInstance, P, inferInstance,
    X, W, hindep, hlaw, hW, hindep_XW,
    kmt_one_step_coupling_of_indep ht₀ hexp (hlaw 0) hW hindep_XW⟩

end BaseCaseWitnesses

/-! ### Sharpness counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

private lemma gaussianReal_abs_gt_le {u : ℝ} (hu : 0 ≤ u) :
    (gaussianReal 0 1).real {x : ℝ | u < |x|} ≤ 2 * Real.exp (-u ^ 2 / 2) := by
  have hsub : {x : ℝ | u < |x|} ⊆ {x : ℝ | u ≤ x} ∪ {x : ℝ | u ≤ -x} := by
    intro x hx
    simp only [mem_ofPred_eq, mem_union] at hx ⊢
    rcases le_total 0 x with hx0 | hx0
    · exact Or.inl (le_of_lt (by simpa [abs_of_nonneg hx0] using hx))
    · exact Or.inr (le_of_lt (by simpa [abs_of_nonpos hx0] using hx))
  have hpos : (gaussianReal 0 1).real {x : ℝ | u ≤ x} ≤ Real.exp (-u ^ 2 / 2) := by
    have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1) u hu
      (integrable_exp_mul_gaussianReal u)
    have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) u
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at hm
    rw [hm, ← Real.exp_add] at h
    simpa only [id_eq, show -u * u + u ^ 2 / 2 = -u ^ 2 / 2 by ring] using h
  have hneg : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} ≤ Real.exp (-u ^ 2 / 2) := by
    have hlaw_neg : HasLaw (-id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := by
      simpa only [neg_zero] using
        gaussianReal_neg (μ := 0) (v := 1) (HasLaw.id (μ := gaussianReal 0 1))
    have hpre : (gaussianReal 0 1).real {x : ℝ | u ≤ -x} =
        (gaussianReal 0 1).real {x : ℝ | u ≤ x} :=
      hlaw_neg.measureReal_eq (p := fun y : ℝ ↦ u ≤ y) measurableSet_Ici
    rwa [hpre]
  calc
    (gaussianReal 0 1).real {x : ℝ | u < |x|}
        ≤ (gaussianReal 0 1).real {x : ℝ | u ≤ x} +
          (gaussianReal 0 1).real {x : ℝ | u ≤ -x} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-u ^ 2 / 2) + Real.exp (-u ^ 2 / 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-u ^ 2 / 2) := by ring

private lemma exists_nat_two_mul_exp_neg_rpow_le {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      2 * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α) ≤ 1 / 4 := by
  let k : ℕ := Nat.ceil (2 / α)
  have hkα : 2 ≤ (k : ℝ) * α := (div_le_iff₀ hα).mp (Nat.le_ceil (2 / α))
  let M : ℝ := 2 * (Nat.factorial k : ℝ) / c ^ k
  have hM_pos : 0 < M := by positivity
  refine ⟨max 1 (Nat.ceil (4 * M)), fun n hn ↦ ?_⟩
  have hn_real_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_real_one
  have hn_big : 4 * M ≤ (n : ℝ) :=
    (Nat.le_ceil (4 * M)).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hexp_ub : Real.exp (-c * (n : ℝ) ^ α) ≤
      (Nat.factorial k : ℝ) / (c * (n : ℝ) ^ α) ^ k := by
    have hlb := Real.pow_div_factorial_le_exp (c * (n : ℝ) ^ α) (by positivity) k
    rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (div_le_iff₀ (by positivity)).mp hlb
  have hpow_ge : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ α) ^ k := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ α) k, ← Real.rpow_mul hn_pos.le, mul_comm,
      show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le hn_real_one hkα
  calc
    2 * (n : ℝ) * Real.exp (-c * (n : ℝ) ^ α)
        ≤ 2 * (n : ℝ) * ((Nat.factorial k : ℝ) / (c * (n : ℝ) ^ α) ^ k) :=
      mul_le_mul_of_nonneg_left hexp_ub (by positivity)
    _ = M * ((n : ℝ) / ((n : ℝ) ^ α) ^ k) := by
      dsimp only [M]; rw [mul_pow]; field_simp [hc.ne', (Real.rpow_pos_of_pos hn_pos α).ne']
    _ ≤ M * ((n : ℝ) / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn_pos.le (by positivity) hpow_ge)
        hM_pos.le
    _ = M / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ 1 / 4 := by rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 4)]; linarith

/-- **Sharpness 1 (under standard Lean axioms): universal `Ω(n ^ (1 / p))` coupling lower bound
for symmetric
Pareto walks.**
For every `p > 2`, there exists a threshold `N : ℕ` depending only on `p` such that on every
probability space `(Ω, mΩ, P)` carrying an i.i.d. sequence `X` with law `symmetricParetoMeasure p`
and a standard Brownian motion `W`, for all `n ≥ N`,
`1 / 4 ≤ P.real {ω | (symmetricParetoScale p / 4) * n ^ (1 / p) ≤ kmtMaxDeviation X W n ω}`. -/
theorem kmt_symmetricPareto_universal_lower_bound.{u} {p : ℝ} (hp : 2 < p) :
    ∃ N : ℕ, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : ℕ → Ω → ℝ} {W : ℝ≥0 → Ω → ℝ},
      iIndepFun X P →
      (∀ k, HasLaw (X k) (symmetricParetoMeasure p) P) →
      IsBrownianReal W P →
      ∀ n : ℕ, N ≤ n →
        (1 / 4 : ℝ) ≤
          P.real {ω | (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) ≤
            kmtMaxDeviation X W n ω} := by
  have ht : 0 < symmetricParetoScale p := symmetricParetoScale_pos hp
  have hp_pos : 0 < p := by linarith
  have _ : IsProbabilityMeasure (symmetricParetoMeasure p) :=
    isProbabilityMeasure_symmetricParetoMeasure hp
  obtain ⟨N₀, hN₀⟩ := exists_nat_two_mul_exp_neg_rpow_le
    (c := symmetricParetoScale p ^ 2 / 8) (α := 2 / p) (by positivity) (by positivity)
  refine ⟨max 1 N₀, fun {Ω} _ {P} _ {X} {W} hX_indep hX_law hW n hn ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn_ge1
  let a : ℝ := symmetricParetoScale p * (n : ℝ) ^ (1 / p)
  have ha_ge : symmetricParetoScale p ≤ a := by
    simpa only [a, mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_rpow hn_ge1 (by positivity)) ht.le
  let E : Set Ω := {ω | ∃ j ∈ Finset.range n, a ≤ |X j ω|}
  let G : Set Ω := {ω | ∃ j ∈ Finset.range n,
    a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|}
  have hm_ge : MeasurableSet {x : ℝ | a ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hm_lt : MeasurableSet {x : ℝ | |x| < a} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  have htail_val : (symmetricParetoMeasure p).real {x : ℝ | a ≤ |x|} = 1 / (n : ℝ) := by
    rw [symmetricParetoMeasure_real_abs_ge hp ha_ge,
      show symmetricParetoScale p / a = ((n : ℝ) ^ (1 / p))⁻¹ by
        dsimp only [a]; rw [div_mul_eq_div_div, div_self ht.ne', one_div],
      Real.inv_rpow (by positivity), ← Real.rpow_mul hn_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, one_div]
  have hE_lb : (1 / 2 : ℝ) ≤ P.real E := by
    have hprod_enn : P (Eᶜ) = ∏ j ∈ Finset.range n, P (X j ⁻¹' {x : ℝ | |x| < a}) := by
      rw [show Eᶜ = ⋂ j ∈ Finset.range n, X j ⁻¹' {x : ℝ | |x| < a} by ext ω; simp [E]]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX_indep)
        (Finset.range n) (sets := fun _ ↦ {x : ℝ | |x| < a}) fun _ _ ↦ hm_lt
    have hfac : ∀ j : ℕ, P.real (X j ⁻¹' {x : ℝ | |x| < a}) = 1 - 1 / (n : ℝ) := fun j ↦ by
      change P.real {ω | |X j ω| < a} = 1 - 1 / (n : ℝ)
      rw [(hX_law j).measureReal_eq hm_lt,
        show {x : ℝ | |x| < a} = {x : ℝ | a ≤ |x|}ᶜ by ext x; simp [not_le],
        probReal_compl_eq_one_sub hm_ge, htail_val]
    have hcompl_ub : P.real (Eᶜ) ≤ 1 / 2 := by
      have hcr : P.real (Eᶜ) = (1 - 1 / (n : ℝ)) ^ n := by
        rw [measureReal_def, hprod_enn, ENNReal.toReal_prod]
        calc
          ∏ j ∈ Finset.range n, (P (X j ⁻¹' {x : ℝ | |x| < a})).toReal
              = ∏ _j ∈ Finset.range n, (1 - 1 / (n : ℝ)) :=
            Finset.prod_congr rfl fun j _ ↦ by simpa only [measureReal_def] using hfac j
          _ = (1 - 1 / (n : ℝ)) ^ n := by simp
      rw [hcr]
      have hbase_nn : 0 ≤ 1 - 1 / (n : ℝ) := by linarith [div_le_one_of_le₀ hn_ge1 hn_pos.le]
      calc
        (1 - 1 / (n : ℝ)) ^ n ≤ (Real.exp (-(1 / (n : ℝ)))) ^ n :=
          pow_le_pow_left₀ hbase_nn (by linarith [Real.add_one_le_exp (-(1 / (n : ℝ)))]) n
        _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hE_eq : 1 ≤ P.real E + P.real (Eᶜ) := by
      rw [← probReal_univ (μ := P), ← union_compl_self E]
      exact measureReal_union_le E Eᶜ
    linarith
  have hG_ub : P.real G ≤ 1 / 4 := by
    rw [show G = ⋃ j ∈ Finset.range n,
      {ω | a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|} by ext ω; simp [G]]
    have hterm : ∀ j : ℕ,
        P.real {ω | a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|} ≤
          2 * Real.exp (-(symmetricParetoScale p ^ 2 / 8) * (n : ℝ) ^ (2 / p)) := fun j ↦ by
      have hlaw_inc :
          HasLaw (W ((j + 1 : ℕ) : ℝ≥0) - W (j : ℝ≥0)) (gaussianReal 0 1) P := by
        convert hW.hasLaw_sub ((j + 1 : ℕ) : ℝ≥0) (j : ℝ≥0) using 2; ext; simp
      have heq : P.real {ω | a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|} =
          (gaussianReal 0 1).real {x : ℝ | a / 2 < |x|} :=
        hlaw_inc.measureReal_eq (p := fun x : ℝ ↦ a / 2 < |x|)
          (measurableSet_lt measurable_const continuous_abs.measurable)
      rw [heq]
      have harg : -((a / 2) ^ 2) / 2 = -(symmetricParetoScale p ^ 2 / 8) * (n : ℝ) ^ (2 / p) := by
        dsimp only [a]
        have hsq : ((n : ℝ) ^ (1 / p)) ^ 2 = (n : ℝ) ^ (2 / p) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / p)) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        rw [div_pow, mul_pow, hsq]; ring
      simpa only [harg] using gaussianReal_abs_gt_le (u := a / 2) (by positivity)
    calc
      P.real (⋃ j ∈ Finset.range n,
            {ω | a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|})
          ≤ ∑ j ∈ Finset.range n,
              P.real {ω | a / 2 < |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω|} :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range n,
            (2 * Real.exp (-(symmetricParetoScale p ^ 2 / 8) * (n : ℝ) ^ (2 / p))) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (n : ℝ) * Real.exp (-(symmetricParetoScale p ^ 2 / 8) * (n : ℝ) ^ (2 / p)) := by
        simp; ring
      _ ≤ 1 / 4 := hN₀ n ((le_max_right _ _).trans hn)
  have hsub : E ⊆ G ∪
      {ω | (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) ≤ kmtMaxDeviation X W n ω} := by
    intro ω ⟨j, hj, hXj⟩
    by_cases hGω : ω ∈ G
    · exact Or.inl hGω
    · right
      have hW_le : |W ((j + 1 : ℕ) : ℝ≥0) ω - W (j : ℝ≥0) ω| ≤ a / 2 := by
        by_contra hlt; push Not at hlt; exact hGω ⟨j, hj, hlt⟩
      have htri := abs_le_two_mul_kmtMaxDeviation_add_abs_sub X W (Finset.mem_range.mp hj) ω
      change (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) ≤ kmtMaxDeviation X W n ω
      rw [show (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) = a / 4 by dsimp only [a]; ring]
      linarith
  have hfinal : P.real E ≤ P.real G + P.real
      {ω | (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) ≤ kmtMaxDeviation X W n ω} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

/-- **Sharpness 2 (under standard Lean axioms): failure of the KMT conclusion for every symmetric
Pareto law.**
For every `p > 2`, no constants `C, K, lam > 0` and no coupling `(X, W)` of i.i.d.
`symmetricParetoMeasure p` variables with a standard Brownian motion can satisfy the KMT
exponential tail inequality, even though `symmetricParetoMeasure p` has mean `0`, variance `1`,
and finite `q`-th moments for all `q < p`. -/
theorem not_kmt_strong_coupling_symmetricPareto {p : ℝ} (hp : 2 < p) :
    ¬ ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P ∧
        (∀ k, HasLaw (X k) (symmetricParetoMeasure p) P) ∧
        IsBrownianReal W P ∧
        ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
          P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
            K * Real.exp (-lam * x) := by
  rintro ⟨C, K, lam, hC, hK, hlam, Ω, mΩ, P, hP, X, W, hX_indep, hX_law, hW, hkmt⟩
  have ht : 0 < symmetricParetoScale p := symmetricParetoScale_pos hp
  have hp_pos : 0 < p := by linarith
  obtain ⟨N₁, hN₁⟩ := kmt_symmetricPareto_universal_lower_bound.{0} hp
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      C * Real.log (n : ℝ) ≤ (symmetricParetoScale p / 16) * (n : ℝ) ^ (1 / p) := by
    have hlog_o :
        Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / p)) atTop (𝓝 0) :=
      ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / p)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    filter_upwards [hlog_o.eventually (gt_mem_nhds (by positivity :
      (0 : ℝ) < (symmetricParetoScale p / 16) / C)), eventually_ge_atTop 1] with n hn hn1
    have hpow_pos : 0 < (n : ℝ) ^ (1 / p) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpow_pos).mp hn) hC
    rw [← mul_assoc, mul_div_cancel₀ _ hC.ne'] at h2
    exact h2.le
  have hexp_ev : ∀ᶠ n : ℕ in atTop,
      K * Real.exp (-lam * ((symmetricParetoScale p / 16) * (n : ℝ) ^ (1 / p))) < 1 / 4 := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / p)).comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun n : ℕ ↦
        Real.exp (-(lam * (symmetricParetoScale p / 16)) * (n : ℝ) ^ (1 / p))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity)) hrpow)
    have hlim : Tendsto (fun n : ℕ ↦
        K * Real.exp (-lam * ((symmetricParetoScale p / 16) * (n : ℝ) ^ (1 / p))))
        atTop (𝓝 0) := by
      simpa only [mul_zero, neg_mul, mul_assoc] using h0.const_mul K
    exact hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  obtain ⟨n, hn1, hnN₁, hlog_n, hexp_n⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop N₁).and (hlog_ev.and hexp_ev))).exists
  have hpow_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  let x : ℝ := (symmetricParetoScale p / 16) * (n : ℝ) ^ (1 / p)
  have hsub : {ω | (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) ≤
        kmtMaxDeviation X W n ω} ⊆
      {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} := by
    intro ω hω
    have hpos_gap : 0 < (symmetricParetoScale p / 8) * (n : ℝ) ^ (1 / p) := by positivity
    have hstrict :
        C * Real.log (n : ℝ) + x < (symmetricParetoScale p / 4) * (n : ℝ) ^ (1 / p) := by
      dsimp only [x]; linarith
    exact lt_of_lt_of_le hstrict hω
  have hmid : (1 / 4 : ℝ) ≤ K * Real.exp (-lam * x) :=
    (hN₁ hX_indep hX_law hW n hnN₁).trans
      ((measureReal_mono hsub).trans (hkmt n hn1 x (by positivity)))
  linarith

/-- **Sharpness 3 (under standard Lean axioms): finite `p`-th moment does not suffice for KMT.**
For every `p ≥ 2` and every `ε > 0`, there exist a Borel probability measure `ν` on `ℝ`, a
constant `c > 0`, and a uniform threshold `N : ℕ` (depending only on `p` and `ε`) such that `ν`
has mean `0`, variance `1`, and finite `p`-th moment `Integrable (fun x : ℝ ↦ |x| ^ p) ν`, yet
every coupling `(X, W)` of i.i.d. `ν`-distributed variables with a standard Brownian motion
suffers the uniform `Ω(n ^ (1 / (p + ε)))` lower bound for all `n ≥ N` and violates the KMT strong
coupling conclusion. -/
theorem exists_finite_moment_violates_kmt {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (c : ℝ), 0 < c ∧
      (∫ x, x ∂ν = 0) ∧
      (∫ x, x ^ 2 ∂ν = 1) ∧
      Integrable (fun x : ℝ ↦ |x| ^ p) ν ∧
      (∃ N : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
        iIndepFun X P → (∀ k, HasLaw (X k) ν P) → IsBrownianReal W P →
        ∀ n : ℕ, N ≤ n →
          (1 / 4 : ℝ) ≤
            P.real {ω | c * (n : ℝ) ^ (1 / (p + ε)) ≤ kmtMaxDeviation X W n ω}) ∧
      ¬ ∃ (C K lam : ℝ), 0 < C ∧ 0 < K ∧ 0 < lam ∧
        ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
          (X : ℕ → Ω → ℝ) (W : ℝ≥0 → Ω → ℝ),
          iIndepFun X P ∧
          (∀ k, HasLaw (X k) ν P) ∧
          IsBrownianReal W P ∧
          ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 ≤ x →
            P.real {ω | C * Real.log (n : ℝ) + x < kmtMaxDeviation X W n ω} ≤
              K * Real.exp (-lam * x) := by
  have hpε : 2 < p + ε := by linarith
  obtain ⟨N, hN⟩ := kmt_symmetricPareto_universal_lower_bound.{0} hpε
  refine ⟨symmetricParetoMeasure (p + ε), isProbabilityMeasure_symmetricParetoMeasure hpε,
    symmetricParetoScale (p + ε) / 4, div_pos (symmetricParetoScale_pos hpε) (by norm_num),
    integral_id_symmetricParetoMeasure hpε,
    integral_sq_symmetricParetoMeasure hpε,
    integrable_abs_rpow_symmetricParetoMeasure hpε (by linarith),
    ⟨N, fun Ω _ P _ X W hX_indep hX_law hW n hn ↦ hN hX_indep hX_law hW n hn⟩,
    not_kmt_strong_coupling_symmetricPareto hpε⟩

end SharpnessCounterexamples

end ProbabilityTheory
