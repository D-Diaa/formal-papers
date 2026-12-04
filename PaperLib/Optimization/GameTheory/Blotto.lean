module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.Positivity

/-!
# Blotto Distributions and All-Pay Score Expectations on the Standard Simplex

This module develops the reusable measure-theoretic theory of **Blotto distributions** on the
standard probability simplex
$\Delta_n = \mathrm{range}\bigl(s \mapsto s.\mathrm{weights}\bigr) \subset \mathbb{R}^n$
(Borel–Ville 1938; Roberson 2006; Weinstein 2012):

- **Blotto distributions (`IsBlottoDistribution`)**: probability measures $\mu$ on `Fin n → ℝ`
  supported almost surely on the standard probability simplex whose every coordinate marginal $x_k$
  is uniformly distributed on $[0, 2 / n]$. Every Blotto distribution satisfies $n \ge 2$, has
  atomless coordinate marginals, satisfies $x_k \le 2 / n$ almost surely for all $k$, and has
  explicit cumulative distribution $\mu\{x \mid x_k < u\} = \min((n / 2) u, 1)$ for $u \ge 0$.
- **All-pay match score (`allPayScore`)**: the tie-splitting battle payoff
  $s(a, b) = 1$ if $b < a$, $1 / 2$ if $a = b$, and $0$ if $a < b$, together with its symmetry,
  complementarity, boundedness, measurability, and expected-score formulas against uniform
  distributions on $[0, c]$ and against Blotto distributions. Against any Blotto distribution
  $\mu$, every pure simplex allocation $x \in \Delta_n$ (and every mixed strategy $\nu$ supported
  on $\Delta_n$) achieves expected total score at most $n / 2$, with equality if and only if
  $x_k \le 2 / n$ for all $k$ (almost surely under $\nu$); in particular, any two Blotto
  distributions achieve exact expected total score $n / 2$ against one another.
- **Explicit constructions (`robersonBlotto`, `weinsteinBlotto`)**: Roberson's two-segment
  uniform mixture on $\Delta_3$ and Weinstein's general construction for every $n \ge 2$, proving
  that a Blotto distribution on $\Delta_n$ exists if and only if $n \ge 2$.
- **Examples and non-examples**: `robersonBlotto` and `weinsteinBlotto n` provide explicit
  Blotto distributions on $\Delta_n$, while the point mass at the barycenter $(1/3, 1/3, 1/3)$ of
  $\Delta_3$ shows that simplex probability measures need not be Blotto distributions.

## Main declarations

- `GameTheory.IsBlottoDistribution`, `GameTheory.isBlottoDistribution_def`,
  `GameTheory.isBlottoDistribution_iff`, `GameTheory.IsBlottoDistribution.isProbabilityMeasure`,
  `GameTheory.IsBlottoDistribution.ae_mem_stdSimplex`, `GameTheory.IsBlottoDistribution.ae_nonneg`,
  `GameTheory.IsBlottoDistribution.ae_sum_eq_one`,
  `GameTheory.IsBlottoDistribution.marginal_isUniform`, `GameTheory.IsBlottoDistribution.two_le`,
  `GameTheory.IsBlottoDistribution.ae_le_two_div`,
  `GameTheory.IsBlottoDistribution.noAtoms_marginal`,
  `GameTheory.IsBlottoDistribution.measure_eval_lt`,
  `GameTheory.IsBlottoDistribution.measure_eval_eq_zero`: definition and foundational properties
  of Blotto distributions.
- `GameTheory.allPayScore`, `GameTheory.allPayScore_def`, `GameTheory.allPayScore_self`,
  `GameTheory.allPayScore_of_lt`, `GameTheory.allPayScore_of_gt`,
  `GameTheory.allPayScore_add_swap`, `GameTheory.allPayScore_nonneg`,
  `GameTheory.allPayScore_le_one`, `GameTheory.abs_allPayScore_le_one`,
  `GameTheory.allPayScore_one_sub`, `GameTheory.allPayScore_one_sub_add`,
  `GameTheory.measurable_allPayScore`, `GameTheory.measurable_allPayScore_left`,
  `GameTheory.measurable_allPayScore_right`: all-pay battle score and its algebraic/measurability
  properties.
- `GameTheory.integral_allPayScore_of_isUniform_Icc`,
  `GameTheory.IsBlottoDistribution.integral_allPayScore`,
  `GameTheory.IsBlottoDistribution.sum_integral_allPayScore_le`,
  `GameTheory.IsBlottoDistribution.sum_integral_allPayScore_eq_iff`,
  `GameTheory.IsBlottoDistribution.integral_sum_allPayScore_le`,
  `GameTheory.IsBlottoDistribution.integral_sum_allPayScore_eq_iff`,
  `GameTheory.IsBlottoDistribution.integral_sum_allPayScore_eq_of_isBlotto`: expected all-pay
  scores and minimax optimality / best-response characterization of Blotto distributions.
- `GameTheory.robersonBlotto`, `GameTheory.robersonBlotto_def`,
  `GameTheory.isBlottoDistribution_robersonBlotto`, `GameTheory.weinsteinBlotto`,
  `GameTheory.weinsteinBlotto_def`, `GameTheory.weinsteinBlotto_three`,
  `GameTheory.isBlottoDistribution_weinsteinBlotto`, `GameTheory.exists_isBlottoDistribution_iff`:
  explicit Roberson and Weinstein constructions and the existence threshold $n \ge 2$.
- `GameTheory.not_isBlottoDistribution_dirac_barycenter`,
  `GameTheory.exists_nontrivial_isBlottoDistribution`,
  `GameTheory.exists_nontrivial_not_isBlottoDistribution`: existence and counterexample results
  on `Fin 3 → ℝ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace GameTheory

section BlottoDefinition

/-- A probability measure $\mu$ on $\mathbb{R}^n$ is a *Blotto distribution* if it is supported
almost surely on the standard probability simplex
$\Delta_n = \mathrm{range}(s \mapsto s.\mathrm{weights})$ and each coordinate marginal $x_k$ is
uniformly distributed on $[0, 2 / n]$. -/
@[expose]
def IsBlottoDistribution {n : ℕ} (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0 ∧
    ∀ k : Fin n,
      MeasureTheory.pdf.IsUniform (fun x : Fin n → ℝ ↦ x k) (Set.Icc (0 : ℝ) (2 / (n : ℝ))) μ

/-- Definitional equality for `IsBlottoDistribution`. -/
theorem isBlottoDistribution_def {n : ℕ} (μ : Measure (Fin n → ℝ)) :
    IsBlottoDistribution μ =
      (IsProbabilityMeasure μ ∧
        μ (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0 ∧
        ∀ k : Fin n,
          MeasureTheory.pdf.IsUniform (fun x : Fin n → ℝ ↦ x k)
            (Set.Icc (0 : ℝ) (2 / (n : ℝ))) μ) :=
  rfl

/-- Logical characterization of `IsBlottoDistribution`. -/
theorem isBlottoDistribution_iff {n : ℕ} {μ : Measure (Fin n → ℝ)} :
    IsBlottoDistribution μ ↔
      IsProbabilityMeasure μ ∧
        μ (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0 ∧
        ∀ k : Fin n,
          MeasureTheory.pdf.IsUniform (fun x : Fin n → ℝ ↦ x k)
            (Set.Icc (0 : ℝ) (2 / (n : ℝ))) μ :=
  Iff.rfl

/-- Every Blotto distribution is a probability measure. -/
theorem IsBlottoDistribution.isProbabilityMeasure {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- Every Blotto distribution is supported almost surely on the standard probability simplex. -/
theorem IsBlottoDistribution.ae_mem_stdSimplex {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) :
    ∀ᵐ x ∂μ, x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights :=
  ae_iff.mpr hμ.2.1

/-- Under a Blotto distribution, all coordinates are almost surely nonnegative. -/
theorem IsBlottoDistribution.ae_nonneg {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) : ∀ᵐ x ∂μ, ∀ k : Fin n, 0 ≤ x k :=
  hμ.ae_mem_stdSimplex.mono fun _ hx ↦
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).1

/-- Under a Blotto distribution, the coordinates almost surely sum to $1$. -/
theorem IsBlottoDistribution.ae_sum_eq_one {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) : ∀ᵐ x ∂μ, ∑ k : Fin n, x k = 1 :=
  hμ.ae_mem_stdSimplex.mono fun _ hx ↦
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2

/-- Every coordinate marginal of a Blotto distribution is uniform on $[0, 2 / n]$. -/
theorem IsBlottoDistribution.marginal_isUniform {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) (k : Fin n) :
    MeasureTheory.pdf.IsUniform (fun x : Fin n → ℝ ↦ x k) (Set.Icc (0 : ℝ) (2 / (n : ℝ))) μ :=
  hμ.2.2 k

/-- Every coordinate marginal of a Blotto distribution is atomless. -/
theorem IsBlottoDistribution.noAtoms_marginal {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) (k : Fin n) :
    NullSingletonClass (μ.map fun x : Fin n → ℝ ↦ x k) := by
  refine ⟨fun u ↦ ?_⟩
  rw [(hμ.marginal_isUniform k).map_eq, ProbabilityTheory.cond_apply' (measurableSet_singleton u)]
  have hzero : volume (Set.Icc (0 : ℝ) (2 / (n : ℝ)) ∩ {u}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  rw [hzero, mul_zero]

/-- Under a Blotto distribution, every coordinate hits any single real value with probability
$0$. -/
theorem IsBlottoDistribution.measure_eval_eq_zero {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) (k : Fin n) (u : ℝ) : μ {x | x k = u} = 0 := by
  have hpre : {x : Fin n → ℝ | x k = u} = (fun x : Fin n → ℝ ↦ x k) ⁻¹' {u} := rfl
  rw [hpre, (hμ.marginal_isUniform k).measure_preimage (measurableSet_singleton u)]
  have hzero : volume (Set.Icc (0 : ℝ) (2 / (n : ℝ)) ∩ {u}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  rw [hzero, ENNReal.zero_div]

/-- A Blotto distribution can exist only on $n \ge 2$ battlefields. -/
theorem IsBlottoDistribution.two_le {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) : 2 ≤ n := by
  have := hμ.isProbabilityMeasure
  match n with
  | 0 =>
    obtain ⟨x, hx⟩ := hμ.ae_sum_eq_one.exists
    simp at hx
  | 1 =>
    have h0 : ∀ᵐ x ∂μ, x 0 ≠ 1 := ae_iff.mpr (by simpa using hμ.measure_eval_eq_zero 0 1)
    have h1 : ∀ᵐ x ∂μ, x 0 = 1 := hμ.ae_sum_eq_one.mono fun x hx ↦ by simpa using hx
    obtain ⟨x, hx0, hx1⟩ := (h0.and h1).exists
    exact absurd hx1 hx0
  | n + 2 => omega

/-- Under a Blotto distribution, every coordinate is almost surely at most $2 / n$. -/
theorem IsBlottoDistribution.ae_le_two_div {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) : ∀ᵐ x ∂μ, ∀ k : Fin n, x k ≤ 2 / (n : ℝ) := by
  rw [ae_all_iff]
  intro k
  have hcompl : μ {x : Fin n → ℝ | ¬ x k ≤ 2 / (n : ℝ)} = 0 := by
    refine measure_mono_null (t := (fun x : Fin n → ℝ ↦ x k) ⁻¹' (Set.Icc (0 : ℝ) (2 / (n : ℝ)))ᶜ)
      (fun x hx hmem ↦ hx hmem.2) ?_
    rw [(hμ.marginal_isUniform k).measure_preimage measurableSet_Icc.compl,
      Set.inter_compl_self, measure_empty, ENNReal.zero_div]
  exact ae_iff.mpr hcompl

/-- Helper: cumulative probability $\mu\{x \mid f(x) < u\}$ for a random variable uniformly
distributed on $[0, c]$ with $c > 0$ and $u \ge 0$. -/
private lemma toReal_measure_lt_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {c u : ℝ}
    (hf : MeasureTheory.pdf.IsUniform f (Set.Icc (0 : ℝ) c) μ) (hc : 0 < c) (hu : 0 ≤ u) :
    (μ {x | f x < u}).toReal = min (u / c) 1 := by
  have hpre : {x | f x < u} = f ⁻¹' Set.Iio u := rfl
  rw [hpre, hf.measure_preimage measurableSet_Iio]
  have hinter : volume (Set.Icc (0 : ℝ) c ∩ Set.Iio u) = ENNReal.ofReal (min u c) := by
    by_cases huc : u ≤ c
    · have hset : Set.Icc (0 : ℝ) c ∩ Set.Iio u = Set.Ico (0 : ℝ) u := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
        exact ⟨fun ⟨⟨h0, _⟩, hlt⟩ ↦ ⟨h0, hlt⟩, fun ⟨h0, hlt⟩ ↦ ⟨⟨h0, hlt.le.trans huc⟩, hlt⟩⟩
      rw [hset, Real.volume_Ico, sub_zero, min_eq_left huc]
    · have hcu : c ≤ u := le_of_not_ge huc
      have hset : Set.Icc (0 : ℝ) c ∩ Set.Iio u = Set.Icc (0 : ℝ) c := by
        ext t
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, and_iff_left_iff_imp]
        intro ⟨_, htc⟩
        exact lt_of_le_of_lt htc (lt_of_not_ge huc)
      rw [hset, Real.volume_Icc, sub_zero, min_eq_right hcu]
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (le_min hu hc.le), ENNReal.toReal_ofReal hc.le,
    ← min_div_div_right hc.le, div_self hc.ne']

/-- Cumulative distribution formula for each coordinate marginal of a Blotto distribution:
for every $k \in \mathrm{Fin}\, n$ and $u \ge 0$,
$\mu\{x \mid x_k < u\} = \min((n / 2) u, 1)$. -/
theorem IsBlottoDistribution.measure_eval_lt {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) (k : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    (μ {x | x k < u}).toReal = min ((n : ℝ) / 2 * u) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := by
    have := hμ.two_le
    positivity
  have h := toReal_measure_lt_of_isUniform_Icc (hμ.marginal_isUniform k) (by positivity) hu
  rwa [show u / (2 / (n : ℝ)) = (n : ℝ) / 2 * u by field_simp] at h

end BlottoDefinition

section AllPayScore

/-- The all-pay battle score between two allocations $a, b \in \mathbb{R}$: $1$ if $a > b$,
$1 / 2$ if $a = b$, and $0$ if $a < b$. -/
@[expose]
noncomputable def allPayScore (a b : ℝ) : ℝ :=
  if b < a then 1 else if a = b then 1 / 2 else 0

/-- Definitional equality for `allPayScore`. -/
theorem allPayScore_def (a b : ℝ) :
    allPayScore a b = if b < a then 1 else if a = b then 1 / 2 else 0 :=
  rfl

/-- Equal allocations split the battle score evenly. -/
@[simp]
theorem allPayScore_self (a : ℝ) : allPayScore a a = 1 / 2 := by
  simp [allPayScore_def]

/-- A strictly smaller allocation scores $0$. -/
theorem allPayScore_of_lt {a b : ℝ} (h : a < b) : allPayScore a b = 0 := by
  simp [allPayScore_def, h.not_gt, h.ne]

/-- A strictly larger allocation scores $1$. -/
theorem allPayScore_of_gt {a b : ℝ} (h : b < a) : allPayScore a b = 1 := by
  simp [allPayScore_def, h]

/-- Constant-sum identity for `allPayScore`: $s(a, b) + s(b, a) = 1$. -/
theorem allPayScore_add_swap (a b : ℝ) : allPayScore a b + allPayScore b a = 1 := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [allPayScore_of_lt h, allPayScore_of_gt h, zero_add]
  · rw [allPayScore_self]
    norm_num
  · rw [allPayScore_of_gt h, allPayScore_of_lt h, add_zero]

/-- The all-pay score is always nonnegative. -/
theorem allPayScore_nonneg (a b : ℝ) : 0 ≤ allPayScore a b := by
  rw [allPayScore_def]
  split_ifs <;> norm_num

/-- The all-pay score is always at most $1$. -/
theorem allPayScore_le_one (a b : ℝ) : allPayScore a b ≤ 1 := by
  rw [allPayScore_def]
  split_ifs <;> norm_num

/-- The absolute value of `allPayScore` is at most $1$. -/
theorem abs_allPayScore_le_one (a b : ℝ) : |allPayScore a b| ≤ 1 := by
  rw [abs_of_nonneg (allPayScore_nonneg a b)]
  exact allPayScore_le_one a b

/-- Complement-reversal identity for `allPayScore`: $s(1 - a, 1 - b) = s(b, a)$. -/
theorem allPayScore_one_sub (a b : ℝ) : allPayScore (1 - a) (1 - b) = allPayScore b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [allPayScore_of_gt (by linarith), allPayScore_of_gt h]
  · simp
  · rw [allPayScore_of_lt (by linarith), allPayScore_of_lt h]

/-- Complement constant-sum identity: $s(1 - a, b) + s(a, 1 - b) = 1$. -/
theorem allPayScore_one_sub_add (a b : ℝ) :
    allPayScore (1 - a) b + allPayScore a (1 - b) = 1 := by
  have h : allPayScore a (1 - b) = allPayScore b (1 - a) := by
    simpa [sub_sub_cancel] using allPayScore_one_sub (1 - a) b
  rw [h, allPayScore_add_swap]

/-- Joint Borel measurability of `allPayScore` on $\mathbb{R} \times \mathbb{R}$. -/
theorem measurable_allPayScore : Measurable (Function.uncurry allPayScore) := by
  have hfun : Function.uncurry allPayScore =
      fun p : ℝ × ℝ ↦ if p.2 < p.1 then (1 : ℝ) else if p.1 = p.2 then 1 / 2 else 0 := rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
      measurable_const measurable_const)

/-- Left-variable Borel measurability of `allPayScore`. -/
theorem measurable_allPayScore_left (b : ℝ) : Measurable (fun a : ℝ ↦ allPayScore a b) :=
  measurable_allPayScore.comp (measurable_id.prodMk measurable_const)

/-- Right-variable Borel measurability of `allPayScore`. -/
theorem measurable_allPayScore_right (a : ℝ) : Measurable (fun b : ℝ ↦ allPayScore a b) :=
  measurable_allPayScore.comp (measurable_const.prodMk measurable_id)

/-- Expected all-pay score of a fixed bid $u \ge 0$ against a random variable uniformly
distributed on $[0, c]$ ($c > 0$): $\mathbb{E}[s(u, f)] = \min(u / c, 1)$. -/
theorem integral_allPayScore_of_isUniform_Icc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} {c u : ℝ}
    (hf : MeasureTheory.pdf.IsUniform f (Set.Icc (0 : ℝ) c) μ) (hc : 0 < c) (hu : 0 ≤ u) :
    ∫ x, allPayScore u (f x) ∂μ = min (u / c) 1 := by
  have hmap : ∫ x, allPayScore u (f x) ∂μ = ∫ y, allPayScore u y ∂(μ.map f) :=
    (integral_map hf.aemeasurable (measurable_allPayScore_right u).aestronglyMeasurable).symm
  rw [hmap]
  have hsing : (μ.map f) {u} = 0 := by
    rw [hf.map_eq, ProbabilityTheory.cond_apply' (measurableSet_singleton u)]
    have hzero : volume (Set.Icc (0 : ℝ) c ∩ {u}) = 0 :=
      measure_mono_null Set.inter_subset_right Real.volume_singleton
    rw [hzero, mul_zero]
  have hae : (fun y : ℝ ↦ allPayScore u y) =ᵐ[μ.map f]
      (Set.Iio u).indicator (fun _ ↦ (1 : ℝ)) := by
    have hne : ∀ᵐ y ∂(μ.map f), y ≠ u := ae_iff.mpr (by simpa using hsing)
    filter_upwards [hne] with y hy
    by_cases hlt : y < u
    · simp [allPayScore_of_gt hlt, hlt]
    · have hgt : u < y := lt_of_le_of_ne (not_lt.mp hlt) hy.symm
      simp [allPayScore_of_lt hgt, hlt]
  rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) measurableSet_Iio,
    Measure.real, smul_eq_mul, mul_one,
    Measure.map_apply_of_aemeasurable hf.aemeasurable measurableSet_Iio]
  exact toReal_measure_lt_of_isUniform_Icc hf hc hu

/-- Expected single-battlefield all-pay score of a fixed bid $u \ge 0$ against coordinate $k$ of a
Blotto distribution $\mu$: $\mathbb{E}_\mu[s(u, y_k)] = \min((n / 2) u, 1)$. -/
theorem IsBlottoDistribution.integral_allPayScore {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) (k : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    ∫ y, allPayScore u (y k) ∂μ = min ((n : ℝ) / 2 * u) 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := by
    have := hμ.two_le
    positivity
  have h := integral_allPayScore_of_isUniform_Icc (hμ.marginal_isUniform k) (by positivity) hu
  rwa [show u / (2 / (n : ℝ)) = (n : ℝ) / 2 * u by field_simp] at h

/-- Pure-strategy upper bound against a Blotto distribution: every allocation $x \in \Delta_n$
achieves expected total all-pay score at most $n / 2$. -/
theorem IsBlottoDistribution.sum_integral_allPayScore_le {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) {x : Fin n → ℝ}
    (hx : x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights) :
    ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ ≤ (n : ℝ) / 2 := by
  obtain ⟨hx0, hx1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  calc
    ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ
        = ∑ k : Fin n, min ((n : ℝ) / 2 * x k) 1 :=
      Finset.sum_congr rfl fun k _ ↦ hμ.integral_allPayScore k (hx0 k)
    _ ≤ ∑ k : Fin n, (n : ℝ) / 2 * x k := Finset.sum_le_sum fun k _ ↦ min_le_left _ _
    _ = (n : ℝ) / 2 * ∑ k : Fin n, x k := (Finset.mul_sum _ _ _).symm
    _ = (n : ℝ) / 2 := by rw [hx1, mul_one]

/-- Pure best-response characterization against a Blotto distribution: an allocation
$x \in \Delta_n$ achieves the minimax score $n / 2$ if and only if $x_k \le 2 / n$ for every
battlefield $k$. -/
theorem IsBlottoDistribution.sum_integral_allPayScore_eq_iff {n : ℕ} {μ : Measure (Fin n → ℝ)}
    (hμ : IsBlottoDistribution μ) {x : Fin n → ℝ}
    (hx : x ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights) :
    (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) = (n : ℝ) / 2 ↔
      ∀ k : Fin n, x k ≤ 2 / (n : ℝ) := by
  obtain ⟨hx0, hx1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  have hn : (0 : ℝ) < (n : ℝ) := by
    have := hμ.two_le
    positivity
  have hsum : ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ =
      ∑ k : Fin n, min ((n : ℝ) / 2 * x k) 1 :=
    Finset.sum_congr rfl fun k _ ↦ hμ.integral_allPayScore k (hx0 k)
  have hlin : ∑ k : Fin n, (n : ℝ) / 2 * x k = (n : ℝ) / 2 := by
    rw [← Finset.mul_sum, hx1, mul_one]
  have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun k : Fin n ↦ min ((n : ℝ) / 2 * x k) 1)
    (g := fun k : Fin n ↦ (n : ℝ) / 2 * x k) (fun k _ ↦ min_le_left _ _)
  rw [hlin] at hiff
  rw [hsum, hiff]
  constructor
  · intro h k
    have hk : (n : ℝ) / 2 * x k ≤ 1 := min_eq_left_iff.mp (h k (Finset.mem_univ k))
    have hmul : (n : ℝ) * x k ≤ 2 := by linarith
    exact (le_div_iff₀ hn).mpr (by linarith)
  · intro h k _
    rw [min_eq_left_iff]
    have hmul : x k * (n : ℝ) ≤ 2 := (le_div_iff₀ hn).mp (h k)
    linarith

/-- Helper: integrability of the pure-strategy expected total score against a Blotto distribution
under any probability measure supported on $\Delta_n$. -/
private lemma integrable_sum_integral_allPayScore {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ν] (hμ : IsBlottoDistribution μ)
    (hν : ν (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0) :
    Integrable (fun x : Fin n → ℝ ↦ ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ν := by
  have hae : (fun x : Fin n → ℝ ↦ ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) =ᵐ[ν]
      fun x : Fin n → ℝ ↦ ∑ k : Fin n, min ((n : ℝ) / 2 * x k) 1 := by
    filter_upwards [ae_iff.mpr hν] with x hx
    obtain ⟨hx0, _⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
    exact Finset.sum_congr rfl fun k _ ↦ hμ.integral_allPayScore k (hx0 k)
  have hcont : Continuous (fun x : Fin n → ℝ ↦ ∑ k : Fin n, min ((n : ℝ) / 2 * x k) 1) := by
    fun_prop
  refine Integrable.of_bound (hcont.aestronglyMeasurable.congr hae.symm) ((n : ℝ) / 2) ?_
  filter_upwards [ae_iff.mpr hν] with x hx
  obtain ⟨hx0, _⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx
  have hnonneg : 0 ≤ ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [hμ.integral_allPayScore k (hx0 k)]
      exact le_min (mul_nonneg (by positivity) (hx0 k)) zero_le_one
  rw [Real.norm_of_nonneg hnonneg]
  exact hμ.sum_integral_allPayScore_le hx

/-- Mixed-strategy upper bound against a Blotto distribution: every probability measure $\nu$
supported on $\Delta_n$ achieves expected total all-pay score at most $n / 2$. -/
theorem IsBlottoDistribution.integral_sum_allPayScore_le {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ν] (hμ : IsBlottoDistribution μ)
    (hν : ν (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0) :
    ∫ x, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν ≤ (n : ℝ) / 2 := by
  have hint := integrable_sum_integral_allPayScore hμ hν
  have hle : ∀ᵐ x ∂ν, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ≤ (n : ℝ) / 2 :=
    (ae_iff.mpr hν).mono fun _ hx ↦ hμ.sum_integral_allPayScore_le hx
  calc
    ∫ x, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν
        ≤ ∫ _x, ((n : ℝ) / 2) ∂ν := integral_mono_ae hint (integrable_const _) hle
    _ = (n : ℝ) / 2 := by simp

/-- Mixed best-response characterization against a Blotto distribution: a probability measure $\nu$
supported on $\Delta_n$ achieves expected total score $n / 2$ if and only if
$\nu$-almost surely $x_k \le 2 / n$ for every $k$. -/
theorem IsBlottoDistribution.integral_sum_allPayScore_eq_iff {n : ℕ} {μ ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ν] (hμ : IsBlottoDistribution μ)
    (hν : ν (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0) :
    (∫ x, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν) = (n : ℝ) / 2 ↔
      ∀ᵐ x ∂ν, ∀ k : Fin n, x k ≤ 2 / (n : ℝ) := by
  have hint := integrable_sum_integral_allPayScore hμ hν
  have hnonneg : ∀ᵐ x ∂ν,
      0 ≤ (n : ℝ) / 2 - ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ :=
    (ae_iff.mpr hν).mono fun _ hx ↦ sub_nonneg.mpr (hμ.sum_integral_allPayScore_le hx)
  have hsub :
      ∫ x, ((n : ℝ) / 2 - ∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν =
        (n : ℝ) / 2 - ∫ x, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν := by
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  rw [eq_comm, ← sub_eq_zero, ← hsub,
    integral_eq_zero_iff_of_nonneg_ae hnonneg ((integrable_const _).sub hint)]
  constructor
  · intro h
    filter_upwards [ae_iff.mpr hν, h] with x hx hzero
    exact (hμ.sum_integral_allPayScore_eq_iff hx).mp (sub_eq_zero.mp hzero).symm
  · intro h
    filter_upwards [ae_iff.mpr hν, h] with x hx hle
    exact sub_eq_zero.mpr ((hμ.sum_integral_allPayScore_eq_iff hx).mpr hle).symm

/-- Equilibrium value between any two Blotto distributions: any Blotto distribution $\nu$ achieves
exact expected total all-pay score $n / 2$ against any Blotto distribution $\mu$. -/
theorem IsBlottoDistribution.integral_sum_allPayScore_eq_of_isBlotto {n : ℕ}
    {μ ν : Measure (Fin n → ℝ)} (hν : IsBlottoDistribution ν) (hμ : IsBlottoDistribution μ) :
    ∫ x, (∑ k : Fin n, ∫ y, allPayScore (x k) (y k) ∂μ) ∂ν = (n : ℝ) / 2 := by
  have := hν.isProbabilityMeasure
  exact (hμ.integral_sum_allPayScore_eq_iff hν.2.1).mpr hν.ae_le_two_div

end AllPayScore

section ExplicitConstructions

/-- The Lebesgue measure restricted to $[0, 1]$ is a probability measure. -/
private lemma isProbabilityMeasure_volume_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Reflection $t \mapsto 1 - t$ preserves `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
private lemma map_one_sub_volume_restrict_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ 1 - t) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hmeas : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      ((-1 : ℝ) * ·) ⁻¹' ((· + 1) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1)) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    have h1 : (-1 : ℝ) * t + 1 = 1 - t := by ring
    rw [h1]
    constructor <;> rintro ⟨ht, h0, h1⟩ <;> exact ⟨ht, by linarith, by linarith⟩
  rw [hpre, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add_right]
  norm_num

/-- Pushing `volume.restrict (Set.Icc (0 : ℝ) 1)` forward by an increasing affine map
$t \mapsto a t + b$ ($a > 0$) produces the uniform probability measure on $[b, b + a]$. -/
private lemma map_affine_volume_restrict_Icc {a b : ℝ} (ha : 0 < a) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ a * t + b) =
      ProbabilityTheory.cond volume (Set.Icc b (b + a)) := by
  have hmeas : Measurable (fun t : ℝ ↦ a * t + b) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs),
    ProbabilityTheory.cond_apply' hs, Real.volume_Icc, add_sub_cancel_left]
  have hpre : (fun t : ℝ ↦ a * t + b) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fun t : ℝ ↦ a * t + b) ⁻¹' (Set.Icc b (b + a) ∩ s) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨ht, h0, h1⟩
      exact ⟨⟨by nlinarith, by nlinarith⟩, ht⟩
    · rintro ⟨⟨hlo, hhi⟩, ht⟩
      exact ⟨ht, by nlinarith, by nlinarith⟩
  rw [hpre]
  have hcomp : (fun t : ℝ ↦ a * t + b) ⁻¹' (Set.Icc b (b + a) ∩ s) =
      (a * ·) ⁻¹' ((· + b) ⁻¹' (Set.Icc b (b + a) ∩ s)) := rfl
  rw [hcomp, Real.volume_preimage_mul_left ha.ne', measure_preimage_add_right,
    abs_of_pos (inv_pos.mpr ha), ENNReal.ofReal_inv_of_pos ha]

/-- Pushing `volume.restrict (Set.Icc (0 : ℝ) 1)` forward by a decreasing affine map
$t \mapsto b - a t$ ($a > 0$) produces the uniform probability measure on $[b - a, b]$. -/
private lemma map_sub_affine_volume_restrict_Icc {a b : ℝ} (ha : 0 < a) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ b - a * t) =
      ProbabilityTheory.cond volume (Set.Icc (b - a) b) := by
  have hcomp : (fun t : ℝ ↦ b - a * t) = (fun s : ℝ ↦ a * s + (b - a)) ∘ (fun t : ℝ ↦ 1 - t) := by
    funext t
    dsimp only [Function.comp_def]
    ring
  have hf : Measurable (fun s : ℝ ↦ a * s + (b - a)) := by fun_prop
  have hg : Measurable (fun t : ℝ ↦ 1 - t) := by fun_prop
  rw [hcomp, ← Measure.map_map hf hg, map_one_sub_volume_restrict_Icc,
    map_affine_volume_restrict_Icc ha, sub_add_cancel]

/-- Equal-weight mixture of the uniform measures on $[0, c]$ and $[c, 2 c]$ ($c > 0$) is the
uniform measure on $[0, 2 c]$. -/
private lemma half_smul_cond_Icc_add {c : ℝ} (hc : 0 < c) :
    (1 / 2 : ℝ≥0∞) • ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) c) +
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.cond volume (Set.Icc c (2 * c)) =
        ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) (2 * c)) := by
  ext s hs
  simp only [add_apply, smul_apply, smul_eq_mul,
    ProbabilityTheory.cond_apply' hs, Real.volume_Icc, sub_zero,
    show 2 * c - c = c by ring]
  have h2c : (ENNReal.ofReal (2 * c))⁻¹ = (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal c)⁻¹ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl ENNReal.ofReal_ne_top), show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, one_div]
  rw [← mul_assoc, ← mul_assoc, ← h2c, ← mul_add]
  congr 1
  have hunion : (Set.Icc (0 : ℝ) c ∩ s) ∪ (Set.Icc c (2 * c) ∩ s) =
      Set.Icc (0 : ℝ) (2 * c) ∩ s := by
    rw [← Set.union_inter_distrib_right, Set.Icc_union_Icc_eq_Icc hc.le (by linarith)]
  have hinter : volume ((Set.Icc (0 : ℝ) c ∩ s) ∩ (Set.Icc c (2 * c) ∩ s)) = 0 := by
    refine measure_mono_null (t := {c}) (fun t ht ↦ ?_) Real.volume_singleton
    exact le_antisymm ht.1.1.2 ht.2.1.1
  have hadd := measure_union_add_inter (μ := volume)
    (s := Set.Icc (0 : ℝ) c ∩ s) (t := Set.Icc c (2 * c) ∩ s) (measurableSet_Icc.inter hs)
  rw [hunion, hinter, add_zero] at hadd
  exact hadd.symm

/-- Equal-weight mixture of two copies of a measure equals that measure. -/
private lemma half_smul_add_self {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    (1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ = μ := by
  ext s _
  simp only [add_apply, smul_apply, smul_eq_mul, ← add_mul]
  rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 by rw [← two_mul, one_div, ENNReal.mul_inv_cancel
    (by norm_num) (by norm_num)], one_mul]

/-- Roberson's (2006) explicit Blotto distribution on $\Delta_3$: the uniform $1/2$ mixture of the
two line segments from $(0, 2/3, 1/3)$ to $(2/3, 1/3, 0)$ and from $(0, 1/3, 2/3)$ to
$(2/3, 0, 1/3)$. -/
@[expose]
noncomputable def robersonBlotto : Measure (Fin 3 → ℝ) :=
  (1 / 2 : ℝ≥0∞) •
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ ↦ ![2 * t / 3, (2 - t) / 3, (1 - t) / 3]) +
    (1 / 2 : ℝ≥0∞) •
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun t : ℝ ↦ ![2 * t / 3, (1 - t) / 3, (2 - t) / 3])

/-- Definitional equality for `robersonBlotto`. -/
theorem robersonBlotto_def :
    robersonBlotto =
      (1 / 2 : ℝ≥0∞) •
          (volume.restrict (Set.Icc (0 : ℝ) 1)).map
            (fun t : ℝ ↦ ![2 * t / 3, (2 - t) / 3, (1 - t) / 3]) +
        (1 / 2 : ℝ≥0∞) •
          (volume.restrict (Set.Icc (0 : ℝ) 1)).map
            (fun t : ℝ ↦ ![2 * t / 3, (1 - t) / 3, (2 - t) / 3]) :=
  rfl

/-- Weinstein's (2012) general Blotto distribution on $\Delta_n$ for all $n \ge 2$:
for even $n$, a single segment pairing coordinates $(2t/n, 2(1-t)/n)$; for odd $n \ge 3$, a
uniform $1/2$ mixture of two segments combining a scaled Roberson triple on coordinates $0, 1, 2$
with $(n - 3)/2$ paired coordinates $(2t/n, 2(1-t)/n)$. -/
@[expose]
noncomputable def weinsteinBlotto (n : ℕ) : Measure (Fin n → ℝ) :=
  if n % 2 = 0 then
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map fun (t : ℝ) (k : Fin n) ↦
      if (k : ℕ) % 2 = 0 then 2 * t / (n : ℝ) else 2 * (1 - t) / (n : ℝ)
  else
    (1 / 2 : ℝ≥0∞) •
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun (t : ℝ) (k : Fin n) ↦
          if (k : ℕ) = 0 then 2 * t / (n : ℝ)
          else if (k : ℕ) = 1 then (2 - t) / (n : ℝ)
          else if (k : ℕ) = 2 then (1 - t) / (n : ℝ)
          else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
          else 2 * (1 - t) / (n : ℝ)) +
      (1 / 2 : ℝ≥0∞) •
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun (t : ℝ) (k : Fin n) ↦
          if (k : ℕ) = 0 then 2 * t / (n : ℝ)
          else if (k : ℕ) = 1 then (1 - t) / (n : ℝ)
          else if (k : ℕ) = 2 then (2 - t) / (n : ℝ)
          else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
          else 2 * (1 - t) / (n : ℝ))

/-- Definitional equality for `weinsteinBlotto`. -/
theorem weinsteinBlotto_def (n : ℕ) :
    weinsteinBlotto n =
      if n % 2 = 0 then
        (volume.restrict (Set.Icc (0 : ℝ) 1)).map fun (t : ℝ) (k : Fin n) ↦
          if (k : ℕ) % 2 = 0 then 2 * t / (n : ℝ) else 2 * (1 - t) / (n : ℝ)
      else
        (1 / 2 : ℝ≥0∞) •
            (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun (t : ℝ) (k : Fin n) ↦
              if (k : ℕ) = 0 then 2 * t / (n : ℝ)
              else if (k : ℕ) = 1 then (2 - t) / (n : ℝ)
              else if (k : ℕ) = 2 then (1 - t) / (n : ℝ)
              else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
              else 2 * (1 - t) / (n : ℝ)) +
          (1 / 2 : ℝ≥0∞) •
            (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun (t : ℝ) (k : Fin n) ↦
              if (k : ℕ) = 0 then 2 * t / (n : ℝ)
              else if (k : ℕ) = 1 then (1 - t) / (n : ℝ)
              else if (k : ℕ) = 2 then (2 - t) / (n : ℝ)
              else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
              else 2 * (1 - t) / (n : ℝ)) :=
  rfl

/-- Weinstein's construction at $n = 3$ coincides identically with Roberson's distribution. -/
theorem weinsteinBlotto_three : weinsteinBlotto 3 = robersonBlotto := by
  rw [weinsteinBlotto_def, robersonBlotto_def]
  simp only [show (3 : ℕ) % 2 ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat]
  congr 2
  · congr 1
    funext t k
    fin_cases k <;> rfl
  · congr 1
    funext t k
    fin_cases k <;> rfl

/-- Helper: sum of the even-case Weinstein segment over `Fin n` equals $1$ when $2 \mid n$ and
$n > 0$. -/
private lemma sum_weinstein_even {n : ℕ} (hn : 0 < n) (heven : n % 2 = 0) (t : ℝ) :
    ∑ k : Fin n, (if (k : ℕ) % 2 = 0 then 2 * t / (n : ℝ) else 2 * (1 - t) / (n : ℝ)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  have hsum : ∀ m : ℕ, ∀ c : ℝ,
      ∑ k : Fin (2 * m), (if (k : ℕ) % 2 = 0 then 2 * t / c else 2 * (1 - t) / c) =
        (m : ℝ) * (2 / c) := by
    intro m c
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show (∑ k : Fin (2 * (m + 1)),
            if (k : ℕ) % 2 = 0 then 2 * t / c else 2 * (1 - t) / c) =
          ∑ k : Fin ((2 * m + 1) + 1),
            if (k : ℕ) % 2 = 0 then 2 * t / c else 2 * (1 - t) / c from rfl,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,
        show (2 * m + 1) % 2 ≠ 0 by omega, show (2 * m) % 2 = 0 by omega, ↓reduceIte]
      rw [ih]
      push_cast
      ring
  rw [hsum m ((2 * m : ℕ) : ℝ)]
  push_cast
  field_simp

/-- Helper: sum of an odd-case Weinstein segment over `Fin n` equals $1$ when $n \ge 3$ is odd
and coordinates $1$ and $2$ satisfy $a + b = (3 - 2 t) / n$. -/
private lemma sum_weinstein_odd {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 ≠ 0) {t a b : ℝ}
    (hab : a + b = (3 - 2 * t) / (n : ℝ)) :
    ∑ k : Fin n,
      (if (k : ℕ) = 0 then 2 * t / (n : ℝ)
       else if (k : ℕ) = 1 then a
       else if (k : ℕ) = 2 then b
       else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
       else 2 * (1 - t) / (n : ℝ)) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by omega⟩
  have hsum : ∀ m : ℕ, ∀ c : ℝ,
      ∑ k : Fin (2 * m + 3),
        (if (k : ℕ) = 0 then 2 * t / c
         else if (k : ℕ) = 1 then a
         else if (k : ℕ) = 2 then b
         else if (k : ℕ) % 2 = 1 then 2 * t / c
         else 2 * (1 - t) / c) = 2 * t / c + a + b + 2 * (m : ℝ) / c := by
    intro m c
    induction m with
    | zero =>
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
        show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      push_cast
      ring
    | succ m ih =>
      rw [show (∑ k : Fin (2 * (m + 1) + 3),
            if (k : ℕ) = 0 then 2 * t / c
            else if (k : ℕ) = 1 then a
            else if (k : ℕ) = 2 then b
            else if (k : ℕ) % 2 = 1 then 2 * t / c
            else 2 * (1 - t) / c) =
          ∑ k : Fin (((2 * m + 3) + 1) + 1),
            if (k : ℕ) = 0 then 2 * t / c
            else if (k : ℕ) = 1 then a
            else if (k : ℕ) = 2 then b
            else if (k : ℕ) % 2 = 1 then 2 * t / c
            else 2 * (1 - t) / c from rfl,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last,
        show 2 * m + 3 ≠ 0 by omega, show 2 * m + 3 ≠ 1 by omega, show 2 * m + 3 ≠ 2 by omega,
        show (2 * m + 3) % 2 = 1 by omega,
        show 2 * m + 3 + 1 ≠ 0 by omega, show 2 * m + 3 + 1 ≠ 1 by omega,
        show 2 * m + 3 + 1 ≠ 2 by omega, show (2 * m + 3 + 1) % 2 ≠ 1 by omega, ↓reduceIte]
      rw [ih]
      push_cast
      ring
  rw [hsum m ((2 * m + 3 : ℕ) : ℝ), add_assoc (2 * t / _), hab]
  have hpos : (0 : ℝ) < (2 * (m : ℝ) + 3) := by positivity
  push_cast
  field_simp
  ring

/-- Helper: measurability and simplex support of a pushforward of `volume.restrict (Set.Icc 0 1)`
along a measurable map mapping $[0, 1]$ into $\Delta_n$. -/
private lemma map_volume_restrict_Icc_compl_simplex_eq_zero {n : ℕ} {φ : ℝ → Fin n → ℝ}
    (hφ : Measurable φ)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      φ t ∈ Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights) :
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).map φ)
      (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ = 0 := by
  have hclosed : IsClosed (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights) :=
    (isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous).isClosed
  rw [Measure.map_apply hφ hclosed.measurableSet.compl,
    Measure.restrict_apply (hφ hclosed.measurableSet.compl)]
  have hempty : φ ⁻¹' (Set.range fun s : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑s.weights)ᶜ ∩
      Set.Icc (0 : ℝ) 1 = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    exact fun hnot ht ↦ hnot (hmem t ht)
  rw [hempty, measure_empty]

/-- Helper: measurability of a piecewise-affine function on `Fin n` constructed from `t : ℝ`. -/
private lemma measurable_weinstein_odd {n : ℕ} (a b : ℝ → ℝ) (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun (t : ℝ) (k : Fin n) ↦
      if (k : ℕ) = 0 then 2 * t / (n : ℝ)
      else if (k : ℕ) = 1 then a t
      else if (k : ℕ) = 2 then b t
      else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
      else 2 * (1 - t) / (n : ℝ) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  split_ifs <;> first | exact ha | exact hb | fun_prop

/-- Weinstein's construction `weinsteinBlotto n` is a Blotto distribution for every $n \ge 2$. -/
theorem isBlottoDistribution_weinsteinBlotto {n : ℕ} (hn : 2 ≤ n) :
    IsBlottoDistribution (weinsteinBlotto n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2n_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have := isProbabilityMeasure_volume_restrict_Icc_zero_one
  have h2t : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ 2 * t / (n : ℝ)) =
      ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) (2 / (n : ℝ))) := by
    rw [show (fun t : ℝ ↦ 2 * t / (n : ℝ)) = fun t ↦ (2 / (n : ℝ)) * t + 0 by funext t; ring,
      map_affine_volume_restrict_Icc h2n_pos, zero_add]
  have h2sub : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ 2 * (1 - t) / (n : ℝ)) =
      ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) (2 / (n : ℝ))) := by
    rw [show (fun t : ℝ ↦ 2 * (1 - t) / (n : ℝ)) = fun t ↦ (2 / (n : ℝ)) - (2 / (n : ℝ)) * t by
        funext t; ring,
      map_sub_affine_volume_restrict_Icc h2n_pos, sub_self]
  rw [isBlottoDistribution_iff, weinsteinBlotto_def]
  split_ifs with heven
  · set φ : ℝ → Fin n → ℝ := fun t k ↦
      if (k : ℕ) % 2 = 0 then 2 * t / (n : ℝ) else 2 * (1 - t) / (n : ℝ)
    have hφ : Measurable φ :=
      measurable_pi_iff.mpr fun k ↦ by dsimp only [φ]; split_ifs <;> fun_prop
    refine ⟨⟨by rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
      ?_, fun k ↦ ?_⟩
    · refine map_volume_restrict_Icc_compl_simplex_eq_zero hφ fun t ⟨ht0, ht1⟩ ↦ ?_
      rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
      refine ⟨fun k ↦ ?_, sum_weinstein_even (by omega) heven t⟩
      dsimp only [φ]
      split_ifs
      · positivity
      · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1)) hn_pos.le
    · refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
      rw [Measure.map_map (measurable_pi_apply k) hφ]
      dsimp only [Function.comp_def, φ]
      split_ifs
      · exact h2t
      · exact h2sub
  · have hn3 : 3 ≤ n := by omega
    set φ₁ : ℝ → Fin n → ℝ := fun t k ↦
      if (k : ℕ) = 0 then 2 * t / (n : ℝ)
      else if (k : ℕ) = 1 then (2 - t) / (n : ℝ)
      else if (k : ℕ) = 2 then (1 - t) / (n : ℝ)
      else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
      else 2 * (1 - t) / (n : ℝ)
    set φ₂ : ℝ → Fin n → ℝ := fun t k ↦
      if (k : ℕ) = 0 then 2 * t / (n : ℝ)
      else if (k : ℕ) = 1 then (1 - t) / (n : ℝ)
      else if (k : ℕ) = 2 then (2 - t) / (n : ℝ)
      else if (k : ℕ) % 2 = 1 then 2 * t / (n : ℝ)
      else 2 * (1 - t) / (n : ℝ)
    have hφ₁ : Measurable φ₁ := measurable_weinstein_odd _ _ (by fun_prop) (by fun_prop)
    have hφ₂ : Measurable φ₂ := measurable_weinstein_odd _ _ (by fun_prop) (by fun_prop)
    have hp₁ : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map φ₁) :=
      ⟨by rw [Measure.map_apply hφ₁ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hp₂ : IsProbabilityMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map φ₂) :=
      ⟨by rw [Measure.map_apply hφ₂ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    refine ⟨⟨?_⟩, ?_, fun k ↦ ?_⟩
    · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    · simp only [add_apply, smul_apply, smul_eq_mul]
      rw [map_volume_restrict_Icc_compl_simplex_eq_zero hφ₁ fun t ⟨ht0, ht1⟩ ↦ ?_,
        map_volume_restrict_Icc_compl_simplex_eq_zero hφ₂ fun t ⟨ht0, ht1⟩ ↦ ?_]
      · simp
      · rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
        refine ⟨fun k ↦ ?_, sum_weinstein_odd hn3 heven (by ring)⟩
        dsimp only [φ₂]
        split_ifs
        · positivity
        · exact div_nonneg (sub_nonneg.mpr ht1) hn_pos.le
        · exact div_nonneg (by linarith) hn_pos.le
        · positivity
        · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1)) hn_pos.le
      · rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
        refine ⟨fun k ↦ ?_, sum_weinstein_odd hn3 heven (by ring)⟩
        dsimp only [φ₁]
        split_ifs
        · positivity
        · exact div_nonneg (by linarith) hn_pos.le
        · exact div_nonneg (sub_nonneg.mpr ht1) hn_pos.le
        · positivity
        · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1)) hn_pos.le
    · refine ⟨(measurable_pi_apply k).aemeasurable, ?_⟩
      rw [Measure.map_add _ _ (measurable_pi_apply k),
        Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
        Measure.map_smul _ (measurable_pi_apply k).aemeasurable,
        Measure.map_map (measurable_pi_apply k) hφ₁,
        Measure.map_map (measurable_pi_apply k) hφ₂]
      dsimp only [Function.comp_def, φ₁, φ₂]
      have hhi : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ (2 - t) / (n : ℝ)) =
          ProbabilityTheory.cond volume (Set.Icc (1 / (n : ℝ)) (2 * (1 / (n : ℝ)))) := by
        rw [show (fun t : ℝ ↦ (2 - t) / (n : ℝ)) =
              fun t ↦ (2 * (1 / (n : ℝ))) - (1 / (n : ℝ)) * t by funext t; ring,
          map_sub_affine_volume_restrict_Icc h1n_pos,
          show 2 * (1 / (n : ℝ)) - 1 / (n : ℝ) = 1 / (n : ℝ) by ring]
      have hlo : (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ (1 - t) / (n : ℝ)) =
          ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) (1 / (n : ℝ))) := by
        rw [show (fun t : ℝ ↦ (1 - t) / (n : ℝ)) =
              fun t ↦ (1 / (n : ℝ)) - (1 / (n : ℝ)) * t by funext t; ring,
          map_sub_affine_volume_restrict_Icc h1n_pos, sub_self]
      split_ifs
      · rw [h2t, half_smul_add_self]
      · rw [hhi, hlo, add_comm, half_smul_cond_Icc_add h1n_pos, mul_one_div]
      · rw [hlo, hhi, half_smul_cond_Icc_add h1n_pos, mul_one_div]
      · rw [h2t, half_smul_add_self]
      · rw [h2sub, half_smul_add_self]

/-- Roberson's distribution `robersonBlotto` is a Blotto distribution on $\Delta_3$. -/
theorem isBlottoDistribution_robersonBlotto : IsBlottoDistribution robersonBlotto := by
  rw [← weinsteinBlotto_three]
  exact isBlottoDistribution_weinsteinBlotto (by decide)

/-- Existence characterization for Blotto distributions: a Blotto distribution on $\Delta_n$ exists
if and only if $n \ge 2$. -/
theorem exists_isBlottoDistribution_iff (n : ℕ) :
    (∃ μ : Measure (Fin n → ℝ), IsBlottoDistribution μ) ↔ 2 ≤ n :=
  ⟨fun ⟨_, hμ⟩ ↦ hμ.two_le, fun hn ↦ ⟨weinsteinBlotto n, isBlottoDistribution_weinsteinBlotto hn⟩⟩

end ExplicitConstructions

section Examples

/-- The point mass at the barycenter $(1/3, 1/3, 1/3)$ of $\Delta_3$ is not a Blotto distribution,
because its coordinate marginals have an atom at $1/3$. -/
theorem not_isBlottoDistribution_dirac_barycenter :
    ¬ IsBlottoDistribution (Measure.dirac (fun _ : Fin 3 ↦ (1 : ℝ) / 3)) := by
  intro h
  have hzero := h.measure_eval_eq_zero 0 ((1 : ℝ) / 3)
  have hmem : (fun _ : Fin 3 ↦ (1 : ℝ) / 3) ∈ {x : Fin 3 → ℝ | x 0 = 1 / 3} := rfl
  have hmeas : MeasurableSet {x : Fin 3 → ℝ | x 0 = (1 : ℝ) / 3} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hmem] at hzero
  exact one_ne_zero hzero

/-- There exists a Blotto distribution on $\Delta_3$. -/
theorem exists_nontrivial_isBlottoDistribution :
    ∃ μ : Measure (Fin 3 → ℝ), IsBlottoDistribution μ :=
  ⟨robersonBlotto, isBlottoDistribution_robersonBlotto⟩

/-- There exists a probability measure supported on $\Delta_3$ that is not a Blotto distribution
(realized by the Dirac mass at the barycenter). -/
theorem exists_nontrivial_not_isBlottoDistribution :
    ∃ μ : Measure (Fin 3 → ℝ),
      IsProbabilityMeasure μ ∧
      μ (Set.range fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑s.weights)ᶜ = 0 ∧
      ¬ IsBlottoDistribution μ := by
  refine ⟨Measure.dirac (fun _ : Fin 3 ↦ (1 : ℝ) / 3), inferInstance, ?_,
    not_isBlottoDistribution_dirac_barycenter⟩
  have hclosed : IsClosed (Set.range fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑s.weights) :=
    (isCompact_range
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 3)).continuous).isClosed
  have hmem : (fun _ : Fin 3 ↦ (1 : ℝ) / 3) ∈
      Set.range fun s : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑s.weights := by
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
    exact ⟨fun _ ↦ by norm_num, by norm_num⟩
  rw [Measure.dirac_apply' _ hclosed.measurableSet.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]

end Examples

end GameTheory
