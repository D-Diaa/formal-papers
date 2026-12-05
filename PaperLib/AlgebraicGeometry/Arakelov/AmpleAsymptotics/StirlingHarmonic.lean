module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# Bost–Gillet–Soulé Harmonic Asymptotics for Fubini–Study Log-Factorial Sums

In the arithmetic intersection theory of projective space $\mathbb{P}^d_{\mathbb{Z}}$ endowed with
the Fubini–Study Hermitian metric on $\overline{\mathcal{O}(1)}$, the logarithmic $L^2$ Gram
determinant of the monomial basis of $H^0(\mathbb{P}^d_{\mathbb{Z}}, \mathcal{O}(k))$ reduces to
the one-variable combinatorial difference `simplexLogFactorialSum d k` between the ambient
simplex-weighted factorial logarithm $\binom{k + d}{d} \log((k + d)! / d!)$ and the coordinate
log-factorial sum $(d + 1) \sum_{j = 0}^k \binom{k - j + d - 1}{d - 1} \log(j!)$.

This module develops a self-contained, integral-free formalization of harmonic number identities,
elementary telescoping Stirling remainder estimates, cumulative polynomial summation asymptotics,
hockey-stick log-factorial exchange, dimension-stepping Pascal recurrences, and the master
Bost–Gillet–Soulé asymptotic limit across all projective dimensions $d \ge 1$, together with
explicit rational evaluations for $d = 1, 2, 3$ and logarithmic divergence without multinomial
normalization cancellation.

## Main declarations

* `AlgebraicGeometry.Arakelov.AmpleAsymptotics.harmonicReal`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.bgsSelfIntersection`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.harmonicReal_sum_range_succ`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.bgsSelfIntersection_eq_closed_form`: real harmonic
  numbers $H_n$, the Bost–Gillet–Soulé self-intersection constant $\beta_{\mathrm{BGS}}(d)$,
  sublinear bounds, and exact rational values for $d \le 4$.
* `AlgebraicGeometry.Arakelov.AmpleAsymptotics.stirlingGap`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.stirlingGap_sub_pred`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.stirlingGap_ge_nat`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.stirlingGap_le_nat_add_harmonicReal`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.stirlingGap_div_tendsto_one`: the elementary
  Stirling remainder $\Delta_{\mathrm{St}}(N)$, its integral-free first-difference squeeze,
  harmonic sandwich, and linear limit $\Delta_{\mathrm{St}}(N) / N \to 1$.
* `AlgebraicGeometry.Arakelov.AmpleAsymptotics.tendsto_sum_div_pow_of_tendsto`: discrete
  cumulative-sum polynomial asymptotic theorem $k^{-(r + 1)} \sum_{n = 1}^k u_n \to L / (r + 1)$
  from $u_n / n^r \to L$, paired with rising-factorial simplex asymptotics.
* `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum_hockey_stick`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum_one_sub_pred`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum_succ_sub_pred`: the reduced
  simplex log-factorial sum $S_d(k)$, hockey-stick exchange, and exact Pascal recurrences.
* `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum_tendsto_harmonicReal`,
  `AlgebraicGeometry.Arakelov.AmpleAsymptotics.simplexLogFactorialSum_tendsto_bgsSelfIntersection`:
  the master Bost–Gillet–Soulé limit for all $d \ge 1$, low-dimensional specializations
  ($d = 1, 2, 3$), and sharpness divergence.

## References

* H. Gillet and C. Soulé, *An arithmetic Riemann–Roch theorem*, Invent. Math. **110** (1992),
  473–543, Section 5.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903–1027, Proposition 3.2.1.
-/

@[expose] public section

namespace AlgebraicGeometry.Arakelov.AmpleAsymptotics
private lemma Icc_eq_Ico_succ (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

section HarmonicAndBGS
/-- The $n$-th real harmonic number $H_n = \sum_{j = 0}^{n - 1} \frac{1}{j + 1}$. -/
noncomputable def harmonicReal (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

/-- Definitional expansion of `harmonicReal n` as a range sum of unit fractions. -/
theorem harmonicReal_def (n : ℕ) :
    harmonicReal n = ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := rfl

/-- At $n = 0$, the empty harmonic sum vanishes: $H_0 = 0$. -/
@[scoped simp]
theorem harmonicReal_zero : harmonicReal 0 = 0 := by simp [harmonicReal]

/-- Step recurrence $H_{n + 1} = H_n + \frac{1}{n + 1}$ for real harmonic numbers. -/
theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  rw [harmonicReal, Finset.sum_range_succ, ← harmonicReal]

/-- Compatibility of `harmonicReal` with the rational harmonic number `harmonic : ℕ → ℚ`. -/
theorem harmonicReal_eq_ratCast_harmonic (n : ℕ) : harmonicReal n = (harmonic n : ℝ) := by
  induction n with
  | zero => rw [harmonicReal_zero, harmonic_zero, Rat.cast_zero]
  | succ m ih =>
    rw [harmonicReal_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      one_div]

/-- Exact evaluation $H_1 = 1$. -/
theorem harmonicReal_one : harmonicReal 1 = 1 := by
  rw [harmonicReal_succ, harmonicReal_zero]
  norm_num

/-- Exact evaluation $H_2 = 3 / 2$. -/
theorem harmonicReal_two : harmonicReal 2 = 3 / 2 := by
  rw [harmonicReal_succ, harmonicReal_one]
  norm_num

/-- Exact evaluation $H_3 = 11 / 6$. -/
theorem harmonicReal_three : harmonicReal 3 = 11 / 6 := by
  rw [harmonicReal_succ, harmonicReal_two]
  norm_num

/-- Exact evaluation $H_4 = 25 / 12$. -/
theorem harmonicReal_four : harmonicReal 4 = 25 / 12 := by
  rw [harmonicReal_succ, harmonicReal_three]
  norm_num

private lemma harmonicReal_five : harmonicReal 5 = 137 / 60 := by
  rw [harmonicReal_succ, harmonicReal_four]
  norm_num

/-- The Bost–Gillet–Soulé Fubini–Study arithmetic self-intersection constant
$\beta_{\mathrm{BGS}}(d) = \frac{1}{2} \sum_{m = 0}^{d - 1} H_{m + 1}$. -/
noncomputable def bgsSelfIntersection (d : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m ∈ Finset.range d, harmonicReal (m + 1)

/-- Definitional formula for `bgsSelfIntersection d`. -/
theorem bgsSelfIntersection_def (d : ℕ) :
    bgsSelfIntersection d = (1 / 2 : ℝ) * ∑ m ∈ Finset.range d, harmonicReal (m + 1) := rfl

/-- At dimension $d = 0$, $\beta_{\mathrm{BGS}}(0) = 0$. -/
@[scoped simp]
theorem bgsSelfIntersection_zero : bgsSelfIntersection 0 = 0 := by simp [bgsSelfIntersection]

/-- Step recurrence for `bgsSelfIntersection` from dimension $d$ to $d + 1$. -/
theorem bgsSelfIntersection_succ (d : ℕ) :
    bgsSelfIntersection (d + 1) = bgsSelfIntersection d + (1 / 2 : ℝ) * harmonicReal (d + 1) := by
  rw [bgsSelfIntersection, Finset.sum_range_succ, mul_add, ← bgsSelfIntersection]

/-- Every real harmonic number is nonnegative: $0 \le H_n$. -/
theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n := by
  rw [harmonicReal]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For $n \ge 1$, the harmonic number $H_n$ is strictly positive. -/
theorem harmonicReal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicReal n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [harmonicReal_succ]
  have hm : 0 ≤ harmonicReal m := harmonicReal_nonneg m
  have hstep : 0 < (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- The sequence `harmonicReal` is strictly increasing on `ℕ`. -/
theorem harmonicReal_strictMono : StrictMono harmonicReal := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [harmonicReal_succ]
  have hstep : 0 < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Monotonicity of `harmonicReal` on `ℕ`. -/
theorem harmonicReal_mono : Monotone harmonicReal := harmonicReal_strictMono.monotone

/-- Subadditivity $H_{n + d} - H_d \le H_n$ of harmonic increments for $n, d \in \mathbb{N}$. -/
theorem harmonicReal_sub_le (n d : ℕ) :
    harmonicReal (n + d) - harmonicReal d ≤ harmonicReal n := by
  induction n with
  | zero => rw [Nat.zero_add, sub_self, harmonicReal_zero]
  | succ m ih =>
    have h1 : m + 1 + d = m + d + 1 := by omega
    rw [h1, harmonicReal_succ (m + d), harmonicReal_succ m]
    have hfrac : (1 : ℝ) / ((m + d + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ m + d + 1))
    linarith

/-- Linear upper bound $H_n \le n$ for all $n \in \mathbb{N}$. -/
theorem harmonicReal_le_nat (n : ℕ) : harmonicReal n ≤ (n : ℝ) := by
  induction n with
  | zero => rw [harmonicReal_zero, Nat.cast_zero]
  | succ m ih =>
    rw [harmonicReal_succ, Nat.cast_add, Nat.cast_one]
    have hfrac : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 1 ≤ m + 1))
    push_cast at hfrac
    linarith

/-- Elementary logarithmic lower bound $\log(n + 1) \le H_n$ via $\log x \le x - 1$. -/
theorem harmonicReal_ge_log_succ (n : ℕ) :
    Real.log ((n + 1 : ℕ) : ℝ) ≤ harmonicReal n := by
  induction n with
  | zero =>
    rw [harmonicReal_zero]
    simp
  | succ m ih =>
    rw [harmonicReal_succ]
    have hp1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp2 hp1)
    rw [Real.log_div hp2.ne' hp1.ne'] at hlog
    have hsub : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      rw [div_sub_one hp1.ne']
      push_cast
      ring
    linarith

/-- Divergence $H_N \to +\infty$ of harmonic numbers as $N \to \infty$. -/
theorem harmonicReal_tendsto_atTop : Filter.Tendsto harmonicReal Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono harmonicReal_ge_log_succ
    (Real.tendsto_log_atTop.comp ((Filter.tendsto_add_atTop_iff_nat 1).2
      tendsto_natCast_atTop_atTop))

/-- Integral-free upper bound $H_n \le 1 + \log n$ for $n \ge 1$ via $\log(j / (j + 1))$. -/
theorem harmonicReal_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicReal n ≤ 1 + Real.log (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => rw [Nat.add_zero, harmonicReal_one, Nat.cast_one, Real.log_one, add_zero]
  | succ m ih =>
    have h1 : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [h1, harmonicReal_succ]
    set j : ℕ := 1 + m
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hjs_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hj_pos hjs_pos)
    rw [Real.log_div hj_pos.ne' hjs_pos.ne'] at hlog
    have hsub : (j : ℝ) / ((j + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      rw [div_sub_one hjs_pos.ne']
      push_cast
      ring
    linarith

/-- Uniform logarithmic upper bound $H_n \le 1 + \log(\max(1, n))$ for all $n \in \mathbb{N}$. -/
theorem harmonicReal_le_one_add_log_max (n : ℕ) :
    harmonicReal n ≤ 1 + Real.log (max 1 (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [harmonicReal_zero, Nat.cast_zero, max_eq_left zero_le_one, Real.log_one, add_zero]
    exact zero_le_one
  · rw [max_eq_right (by exact_mod_cast hn)]
    exact harmonicReal_le_one_add_log hn

/-- Elementary algebraic square-root upper bound $H_n \le 2 \sqrt{n}$ for all $n \in \mathbb{N}$. -/
theorem harmonicReal_le_two_mul_sqrt (n : ℕ) : harmonicReal n ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => rw [harmonicReal_zero, Nat.cast_zero, Real.sqrt_zero, mul_zero]
  | succ m ih =>
    rw [harmonicReal_succ]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hms : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsq1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0
    have hsq2 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hms.le
    have hprod_sq : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
        (2 * (m : ℝ) + 1) ^ 2 := by
      have hexp : (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 =
          4 * Real.sqrt (m : ℝ) ^ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
      rw [hexp, hsq1, hsq2]
      push_cast
      nlinarith
    have hprod : 2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 1 := by
      nlinarith [sq_nonneg (2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) -
        (2 * (m : ℝ) + 1)), Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ)]
    have hmul : 1 ≤ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      have hexp : 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          Real.sqrt ((m + 1 : ℕ) : ℝ) =
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 -
            2 * Real.sqrt (m : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by ring
      have hc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_cast
      rw [hexp, hsq2]
      linarith [hprod, hc]
    have hdiff0 : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := by
      linarith [Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ))]
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      rw [div_le_iff₀ hms]
      nlinarith [hsq2, Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ)]
    linarith

/-- Sublinear decay $\lim_{N \to \infty} H_N / N = 0$ of real harmonic numbers. -/
theorem harmonicReal_div_tendsto_zero :
    Filter.Tendsto (fun N : ℕ ↦ harmonicReal N / (N : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 / ε) ^ 2)
  refine ⟨max 1 M, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left 1 M) hN
  have hNM : M ≤ N := le_trans (le_max_right 1 M) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (harmonicReal_nonneg N) hN_pos.le)]
  have hbound : harmonicReal N / (N : ℝ) ≤ 2 / Real.sqrt (N : ℝ) := by
    have hle := div_le_div_of_nonneg_right (harmonicReal_le_two_mul_sqrt N) hN_pos.le
    have hrew : 2 * Real.sqrt (N : ℝ) / (N : ℝ) = 2 / Real.sqrt (N : ℝ) := by
      rw [div_eq_div_iff hN_pos.ne' hsqrt_pos.ne']
      calc
        2 * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = 2 * Real.sqrt (N : ℝ) ^ 2 := by ring
        _ = 2 * (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]
    linarith
  have hsqrt_gt : 2 / ε < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_lt_of_le hM (by exact_mod_cast hNM))
  have hlt : 2 / Real.sqrt (N : ℝ) < ε := by
    rw [div_lt_iff₀ hsqrt_pos]
    have hmul := mul_lt_mul_of_pos_right hsqrt_gt hε
    have hcancel : 2 / ε * ε = 2 := div_mul_cancel₀ 2 hε.ne'
    linarith
  exact lt_of_le_of_lt hbound hlt

/-- Exact closed-form harmonic summation identity
$\sum_{m = 0}^{d - 1} H_{m + 1} = (d + 1)(H_{d + 1} - 1)$ for all $d \in \mathbb{N}$. -/
theorem harmonicReal_sum_range_succ (d : ℕ) :
    ∑ m ∈ Finset.range d, harmonicReal (m + 1) = (d + 1 : ℝ) * (harmonicReal (d + 1) - 1) := by
  induction d with
  | zero =>
    rw [Finset.sum_range_zero, harmonicReal_one]
    norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, harmonicReal_succ (m + 1)]
    have hpos : (((m + 1 + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hmul : ((m + 1 + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) = 1 :=
      mul_one_div_cancel hpos
    push_cast at hmul ⊢
    linarith

/-- Interval-sum form $\sum_{m = 1}^d H_m = (d + 1)(H_{d + 1} - 1)$ for all $d \in \mathbb{N}$. -/
theorem harmonicReal_sum_Icc (d : ℕ) :
    ∑ m ∈ Finset.Icc 1 d, harmonicReal m = (d + 1 : ℝ) * (harmonicReal (d + 1) - 1) := by
  rw [Icc_eq_Ico_succ, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have hcongr : (∑ k ∈ Finset.range d, harmonicReal (1 + k)) =
      ∑ m ∈ Finset.range d, harmonicReal (m + 1) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
  rw [hcongr, harmonicReal_sum_range_succ]

/-- Closed-form identity $\beta_{\mathrm{BGS}}(d) = \frac{d + 1}{2}(H_{d + 1} - 1)$. -/
theorem bgsSelfIntersection_eq_closed_form (d : ℕ) :
    bgsSelfIntersection d = ((d + 1 : ℝ) / 2) * (harmonicReal (d + 1) - 1) := by
  rw [bgsSelfIntersection, harmonicReal_sum_range_succ]
  ring

/-- First difference of `bgsSelfIntersection` between dimensions $d$ and $d + 1$. -/
theorem bgsSelfIntersection_succ_sub (d : ℕ) :
    bgsSelfIntersection (d + 1) - bgsSelfIntersection d = (1 / 2 : ℝ) * harmonicReal (d + 1) := by
  rw [bgsSelfIntersection_succ]
  ring

/-- Nonnegativity $\beta_{\mathrm{BGS}}(d) \ge 0$ for every dimension $d \in \mathbb{N}$. -/
theorem bgsSelfIntersection_nonneg (d : ℕ) : 0 ≤ bgsSelfIntersection d := by
  rw [bgsSelfIntersection]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun m _ ↦ harmonicReal_nonneg (m + 1))

/-- Strict positivity $\beta_{\mathrm{BGS}}(d) > 0$ for every projective dimension $d \ge 1$. -/
theorem bgsSelfIntersection_pos {d : ℕ} (hd : 1 ≤ d) : 0 < bgsSelfIntersection d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [bgsSelfIntersection_succ]
  linarith [bgsSelfIntersection_nonneg m, harmonicReal_pos (n := m + 1) (by omega)]

/-- Strict monotonicity of `bgsSelfIntersection` on `ℕ`. -/
theorem bgsSelfIntersection_strictMono : StrictMono bgsSelfIntersection := by
  refine strictMono_nat_of_lt_succ fun d ↦ ?_
  rw [bgsSelfIntersection_succ]
  linarith [harmonicReal_pos (n := d + 1) (by omega)]

/-- Exact arithmetic self-intersection $\beta_{\mathrm{BGS}}(1) = 1 / 2$ on $\mathbb{P}^1$. -/
theorem bgsSelfIntersection_one : bgsSelfIntersection 1 = 1 / 2 := by
  rw [bgsSelfIntersection_eq_closed_form, harmonicReal_two]
  norm_num

/-- Exact arithmetic self-intersection $\beta_{\mathrm{BGS}}(2) = 5 / 4$ on $\mathbb{P}^2$. -/
theorem bgsSelfIntersection_two : bgsSelfIntersection 2 = 5 / 4 := by
  rw [bgsSelfIntersection_eq_closed_form, harmonicReal_three]
  norm_num

/-- Exact arithmetic self-intersection $\beta_{\mathrm{BGS}}(3) = 13 / 6$ on $\mathbb{P}^3$. -/
theorem bgsSelfIntersection_three : bgsSelfIntersection 3 = 13 / 6 := by
  rw [bgsSelfIntersection_eq_closed_form, harmonicReal_four]
  norm_num

/-- Exact arithmetic self-intersection $\beta_{\mathrm{BGS}}(4) = 77 / 24$ on $\mathbb{P}^4$. -/
theorem bgsSelfIntersection_four : bgsSelfIntersection 4 = 77 / 24 := by
  rw [bgsSelfIntersection_eq_closed_form, harmonicReal_five]
  norm_num
end HarmonicAndBGS

section StirlingGap
/-- The elementary Stirling remainder $\Delta_{\mathrm{St}}(N) = (N + 1)\log(N + 1) - \log(N!)$. -/
noncomputable def stirlingGap (N : ℕ) : ℝ :=
  (N + 1 : ℝ) * Real.log (N + 1) - Real.log (N.factorial : ℝ)

/-- Definitional expansion of `stirlingGap N`. -/
theorem stirlingGap_def (N : ℕ) :
    stirlingGap N = (N + 1 : ℝ) * Real.log (N + 1) - Real.log (N.factorial : ℝ) := rfl

/-- At $N = 0$, $\Delta_{\mathrm{St}}(0) = 0$. -/
@[scoped simp]
theorem stirlingGap_zero : stirlingGap 0 = 0 := by simp [stirlingGap]

/-- Exact value $\Delta_{\mathrm{St}}(1) = 2 \log 2$. -/
theorem stirlingGap_one : stirlingGap 1 = 2 * Real.log 2 := by
  rw [stirlingGap]
  norm_num

/-- Exact value $\Delta_{\mathrm{St}}(2) = 3 \log 3 - \log 2$. -/
theorem stirlingGap_two : stirlingGap 2 = 3 * Real.log 3 - Real.log 2 := by
  rw [stirlingGap]
  norm_num [Nat.factorial]

/-- Factorial logarithm identity $\log(N!) = (N + 1)\log(N + 1) - \Delta_{\mathrm{St}}(N)$. -/
theorem stirlingGap_log_factorial_eq (N : ℕ) :
    Real.log (N.factorial : ℝ) = (N + 1 : ℝ) * Real.log (N + 1) - stirlingGap N := by
  rw [stirlingGap]
  ring

/-- Forward first-difference identity for `stirlingGap` at $m \in \mathbb{N}$. -/
theorem stirlingGap_succ_sub (m : ℕ) : stirlingGap (m + 1) - stirlingGap m =
      (m + 2 : ℝ) * Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  rw [stirlingGap, stirlingGap, Nat.factorial_succ, Nat.cast_mul]
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [Real.log_mul hm1_pos.ne' hfac_pos.ne', Real.log_div hm2_pos.ne' hm1_pos.ne']
  push_cast
  have hlog2 : Real.log ((m : ℝ) + 1 + 1) = Real.log ((m : ℝ) + 2) := congrArg Real.log (by ring)
  rw [hlog2]
  ring

/-- Backward first-difference identity for $N \ge 1$:
$\Delta_{\mathrm{St}}(N) - \Delta_{\mathrm{St}}(N - 1) = (N + 1)\log\bigl(\frac{N + 1}{N}\bigr)$. -/
theorem stirlingGap_sub_pred {N : ℕ} (hN : 1 ≤ N) : stirlingGap N - stirlingGap (N - 1) =
      (N + 1 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Nat.add_sub_cancel, stirlingGap_succ_sub]
  have hc1 : ((m + 1 : ℕ) + 1 : ℝ) = (m + 2 : ℝ) := by norm_cast
  have hc2 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
  rw [hc1, hc2]

/-- Integral-free lower bound $1 \le (N + 1)\log\bigl(\frac{N + 1}{N}\bigr)$ for $N \ge 1$. -/
theorem stirlingGap_step_ge_one {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ (N + 1 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNs_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hN_pos hNs_pos)
  have hlog_eq : Real.log ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) =
      -Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) := by
    rw [Real.log_div hN_pos.ne' hNs_pos.ne', Real.log_div hNs_pos.ne' hN_pos.ne']
    ring
  rw [hlog_eq] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ))
  have hrhs : (N + 1 : ℝ) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1) = -1 := by
    rw [div_sub_one hNs_pos.ne']
    push_cast at hNs_pos ⊢
    rw [mul_div_cancel₀ _ hNs_pos.ne']
    ring
  linarith

/-- Integral-free upper bound $(N + 1)\log\bigl(\frac{N + 1}{N}\bigr) \le 1 + \frac{1}{N}$
for $N \ge 1$. -/
theorem stirlingGap_step_le_one_add_inv {N : ℕ} (hN : 1 ≤ N) :
    (N + 1 : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 + 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNs_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hNs_pos hN_pos)
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (N + 1 : ℝ))
  have hrhs : (N + 1 : ℝ) * (((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1) = 1 + 1 / (N : ℝ) := by
    rw [div_sub_one hN_pos.ne']
    push_cast
    rw [show (N + 1 - N : ℝ) = 1 by ring, mul_one_div, add_div, div_self hN_pos.ne']
  linarith

/-- Combined two-sided bounds on the Stirling remainder first difference for $N \ge 1$. -/
theorem stirlingGap_sub_pred_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ stirlingGap N - stirlingGap (N - 1) ∧
      stirlingGap N - stirlingGap (N - 1) ≤ 1 + 1 / (N : ℝ) := by
  rw [stirlingGap_sub_pred hN]
  exact ⟨stirlingGap_step_ge_one hN, stirlingGap_step_le_one_add_inv hN⟩

/-- Explicit telescoping range-sum representation of `stirlingGap N`. -/
theorem stirlingGap_eq_sum_range (N : ℕ) : stirlingGap N =
      ∑ j ∈ Finset.range N, (j + 2 : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => rw [stirlingGap_zero, Finset.sum_range_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, ← stirlingGap_succ_sub]
    ring

/-- Universal linear lower bound $N \le \Delta_{\mathrm{St}}(N)$ for all $N \in \mathbb{N}$. -/
theorem stirlingGap_ge_nat (N : ℕ) : (N : ℝ) ≤ stirlingGap N := by
  rw [stirlingGap_eq_sum_range]
  calc
    (N : ℝ) = ∑ _j ∈ Finset.range N, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ Finset.range N,
          (j + 2 : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := stirlingGap_step_ge_one (N := j + 1) (by omega)
      have hc1 : ((j + 1 : ℕ) + 1 : ℝ) = (j + 2 : ℝ) := by norm_cast
      have hc2 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by norm_cast
      rw [hc1, hc2] at h1
      exact h1

/-- Harmonic upper bound $\Delta_{\mathrm{St}}(N) \le N + H_N$ for all $N \in \mathbb{N}$. -/
theorem stirlingGap_le_nat_add_harmonicReal (N : ℕ) :
    stirlingGap N ≤ (N : ℝ) + harmonicReal N := by
  rw [stirlingGap_eq_sum_range, harmonicReal]
  calc
    ∑ j ∈ Finset.range N, (j + 2 : ℝ) * Real.log (((j + 2 : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range N, ((1 : ℝ) + 1 / ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 := stirlingGap_step_le_one_add_inv (N := j + 1) (by omega)
      have hc1 : ((j + 1 : ℕ) + 1 : ℝ) = (j + 2 : ℝ) := by norm_cast
      have hc2 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 2 : ℕ) : ℝ) := by norm_cast
      rw [hc1, hc2] at h1
      exact h1
    _ = (N : ℝ) + ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_add_distrib]
      simp

/-- Multi-step lower bound $n \le \Delta_{\mathrm{St}}(n + d) - \Delta_{\mathrm{St}}(d)$
for all $n, d \in \mathbb{N}$. -/
theorem stirlingGap_add_sub_ge_nat (n d : ℕ) :
    (n : ℝ) ≤ stirlingGap (n + d) - stirlingGap d := by
  induction n with
  | zero => rw [Nat.zero_add, sub_self, Nat.cast_zero]
  | succ m ih =>
    have h1 : m + 1 + d = (m + d) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_one]
    have hstep := (stirlingGap_sub_pred_bounds (N := m + d + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at hstep
    linarith

/-- Multi-step harmonic upper bound on $\Delta_{\mathrm{St}}(n + d) - \Delta_{\mathrm{St}}(d)$
for all $n, d \in \mathbb{N}$. -/
theorem stirlingGap_add_sub_le_nat_add_harmonicReal (n d : ℕ) :
    stirlingGap (n + d) - stirlingGap d ≤ (n : ℝ) + harmonicReal n := by
  have hraw : stirlingGap (n + d) - stirlingGap d ≤
      (n : ℝ) + (harmonicReal (n + d) - harmonicReal d) := by
    induction n with
    | zero => rw [Nat.zero_add, sub_self, sub_self, Nat.cast_zero, add_zero]
    | succ m ih =>
      have h1 : m + 1 + d = (m + d) + 1 := by omega
      rw [h1, Nat.cast_add, Nat.cast_one, harmonicReal_succ (m + d)]
      have hstep := (stirlingGap_sub_pred_bounds (N := m + d + 1) (by omega)).2
      rw [Nat.add_sub_cancel] at hstep
      linarith
  linarith [harmonicReal_sub_le n d]

/-- Strict monotonicity of `stirlingGap` on `ℕ`. -/
theorem stirlingGap_strictMono : StrictMono stirlingGap := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hstep := (stirlingGap_sub_pred_bounds (N := m + 1) (by omega)).1
  rw [Nat.add_sub_cancel] at hstep
  linarith

/-- Nonnegativity $0 \le \Delta_{\mathrm{St}}(N)$ for all $N \in \mathbb{N}$. -/
theorem stirlingGap_nonneg (N : ℕ) : 0 ≤ stirlingGap N :=
  le_trans (Nat.cast_nonneg N) (stirlingGap_ge_nat N)

/-- Strict positivity $0 < \Delta_{\mathrm{St}}(N)$ for all $N \ge 1$. -/
theorem stirlingGap_pos {N : ℕ} (hN : 1 ≤ N) : 0 < stirlingGap N :=
  lt_of_lt_of_le (by exact_mod_cast hN) (stirlingGap_ge_nat N)

/-- Linear Stirling remainder limit $\lim_{N \to \infty} \Delta_{\mathrm{St}}(N) / N = 1$. -/
theorem stirlingGap_div_tendsto_one :
    Filter.Tendsto (fun N : ℕ ↦ stirlingGap N / (N : ℝ)) Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) + harmonicReal N / (N : ℝ))
      Filter.atTop (nhds 1) := by
    simpa [add_zero] using tendsto_const_nhds.add harmonicReal_div_tendsto_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [le_div_iff₀ hN_pos, one_mul]
    exact stirlingGap_ge_nat N
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hle := div_le_div_of_nonneg_right (stirlingGap_le_nat_add_harmonicReal N) hN_pos.le
    rw [add_div, div_self hN_pos.ne'] at hle
    exact hle

private lemma tendsto_inv_natCast_atTop_zero :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Shifted linear Stirling remainder limit for fixed $d \in \mathbb{N}$. -/
theorem stirlingGap_shift_div_tendsto_one (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ stirlingGap (k + d) / (k : ℝ)) Filter.atTop (nhds 1) := by
  have hshift : Filter.Tendsto (fun k : ℕ ↦ stirlingGap (k + d) / ((k + d : ℕ) : ℝ))
      Filter.atTop (nhds 1) := (Filter.tendsto_add_atTop_iff_nat d).2 stirlingGap_div_tendsto_one
  have hratio : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (d : ℝ) / (k : ℝ))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ (d : ℝ) * (k : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero
    simpa [div_eq_mul_inv, add_zero] using tendsto_const_nhds.add hinv
  have hprod := hshift.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkd_pos : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by positivity
  push_cast at hkd_pos ⊢
  field_simp [hk_pos.ne', hkd_pos.ne']

end StirlingGap

section StolzCesaroAndPochhammer
private lemma pow_succ_sub_pow_bounds (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (r + 1 : ℝ) * x ^ r ≤ (x + 1) ^ (r + 1) - x ^ (r + 1) ∧
      (x + 1) ^ (r + 1) - x ^ (r + 1) ≤ (r + 1 : ℝ) * (x + 1) ^ r := by
  induction r with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih
    have hx1 : 0 ≤ x + 1 := by linarith
    have hpow_le : x ^ (m + 1) ≤ (x + 1) ^ (m + 1) := pow_le_pow_left₀ hx (by linarith) (m + 1)
    have hident : (x + 1) ^ (m + 2) - x ^ (m + 2) =
        (x + 1) * ((x + 1) ^ (m + 1) - x ^ (m + 1)) + x ^ (m + 1) := by ring
    constructor
    · have hmul := mul_le_mul_of_nonneg_left ih_lo hx1
      have hxm : 0 ≤ x ^ m := pow_nonneg hx m
      have hstep : ((m + 1 : ℕ) + 1 : ℝ) * x ^ (m + 1) ≤
          (x + 1) * ((m + 1 : ℝ) * x ^ m) + x ^ (m + 1) := by
        push_cast
        have hxr : x ^ (m + 1) = x * x ^ m := by ring
        rw [hxr]
        nlinarith
      linarith
    · have hmul := mul_le_mul_of_nonneg_left ih_hi hx1
      have hstep : (x + 1) * ((m + 1 : ℝ) * (x + 1) ^ m) + x ^ (m + 1) ≤
          ((m + 1 : ℕ) + 1 : ℝ) * (x + 1) ^ (m + 1) := by
        push_cast
        have hxr : (x + 1) ^ (m + 1) = (x + 1) * (x + 1) ^ m := by ring
        nlinarith
      linarith

/-- Discrete power-sum lower bound $k^{r + 1} \le (r + 1) \sum_{n = 1}^k n^r$. -/
theorem stirlingGap_pow_sum_lower (r k : ℕ) :
    (k : ℝ) ^ (r + 1) ≤ (r + 1 : ℝ) * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have hstep := (pow_succ_sub_pow_bounds r (Nat.cast_nonneg m)).2
    have hcast : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by norm_cast
    rw [hcast] at hstep
    linarith

/-- Discrete power-sum upper bound $(r + 1) \sum_{n = 1}^k n^r \le (k + 1)^{r + 1}$. -/
theorem stirlingGap_pow_sum_upper (r k : ℕ) :
    (r + 1 : ℝ) * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r ≤ (k + 1 : ℝ) ^ (r + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have hstep := (pow_succ_sub_pow_bounds r (Nat.cast_nonneg (m + 1))).1
    push_cast at hstep ⊢
    linarith

/-- Power-sum asymptotic $\lim_{k \to \infty} k^{-(r + 1)} \sum_{n = 1}^k n^r = 1 / (r + 1)$. -/
theorem stirlingGap_pow_sum_div_tendsto (r : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r) / (k : ℝ) ^ (r + 1))
      Filter.atTop (nhds (1 / (r + 1 : ℝ))) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
    simpa [one_div, add_zero] using tendsto_const_nhds.add tendsto_inv_natCast_atTop_zero
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ (1 / (r + 1 : ℝ)) * ((1 : ℝ) + (1 : ℝ) / (k : ℝ)) ^ (r + 1))
      Filter.atTop (nhds (1 / (r + 1 : ℝ))) := by
    simpa [one_pow, mul_one] using tendsto_const_nhds.mul (h1.pow (r + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hr_pos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    rw [div_le_div_iff₀ hr_pos (pow_pos hk_pos (r + 1))]
    linarith [stirlingGap_pow_sum_lower r k]
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hr_pos : (0 : ℝ) < (r + 1 : ℝ) := by positivity
    have hkp_pos : (0 : ℝ) < (k : ℝ) ^ (r + 1) := pow_pos hk_pos (r + 1)
    have hrew : (1 / (r + 1 : ℝ)) * ((1 : ℝ) + (1 : ℝ) / (k : ℝ)) ^ (r + 1) =
        (k + 1 : ℝ) ^ (r + 1) / ((r + 1 : ℝ) * (k : ℝ) ^ (r + 1)) := by
      have hbase : (1 : ℝ) + (1 : ℝ) / (k : ℝ) = (k + 1 : ℝ) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      rw [hbase, div_pow]
      field_simp [hr_pos.ne', hkp_pos.ne']
    rw [hrew, div_le_div_iff₀ hkp_pos (mul_pos hr_pos hkp_pos)]
    nlinarith [stirlingGap_pow_sum_upper r k]

/-- Rising-factorial expansion $d!\,\binom{n + d}{d} = \prod_{j = 0}^{d - 1} (n + j + 1)$. -/
theorem simplexLogFactorialSum_factorial_mul_choose_eq_prod (d n : ℕ) :
    (d.factorial : ℝ) * ((n + d).choose d : ℝ) =
      ∏ j ∈ Finset.range d, ((n + j + 1 : ℕ) : ℝ) := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    have hcast : (((n + m + 1 : ℕ) : ℝ)) * ((n + m).choose m : ℝ) =
        (((n + (m + 1)).choose (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have h1 : n + (m + 1) = n + m + 1 := by omega
      rw [h1]
      exact_mod_cast Nat.add_one_mul_choose_eq (n + m) m
    push_cast at hcast ⊢
    linear_combination (m.factorial : ℝ) * hcast.symm

/-- Polynomial simplex-dimension asymptotic $\lim_{n \to \infty} d!\,\binom{n + d}{d} / n^d = 1$. -/
theorem simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (d.factorial : ℝ) * ((n + d).choose d : ℝ) / (n : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hfac : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((m + 1 : ℕ) : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹)
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero
      simpa [div_eq_mul_inv, add_zero] using tendsto_const_nhds.add hinv
    have hprod := ih.mul hfac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
    rw [simplexLogFactorialSum_factorial_mul_choose_eq_prod (m + 1) n, Finset.prod_range_succ,
      ← simplexLogFactorialSum_factorial_mul_choose_eq_prod m n, pow_succ]
    have hterm : ((n + m + 1 : ℕ) : ℝ) / (n : ℝ) = (1 : ℝ) + ((m + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast
      field_simp [hn_pos.ne']
      ring
    rw [← hterm]
    field_simp [hn_pos.ne', hnp_pos.ne']

/-- Zero-limit case of cumulative polynomial summation: if $u_n / n^r \to 0$, then
$k^{-(r + 1)} \sum_{n = 1}^k u_n \to 0$. -/
theorem stirlingGap_tendsto_sum_div_pow_zero {u : ℕ → ℝ} {r : ℕ}
    (hu : Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ) ^ r) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 k, u n) / (k : ℝ) ^ (r + 1))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / 2) (half_pos hε)
  let N₁ : ℕ := max 1 N₀
  let C : ℝ := ∑ n ∈ Finset.Icc 1 N₁, |u n|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max N₁ (max 1 M), fun k hk ↦ ?_⟩
  have hkN₁ : N₁ ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_left 1 M) (le_trans (le_max_right _ _) hk)
  have hkM : M ≤ k := le_trans (le_max_right 1 M) (le_trans (le_max_right _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ (r + 1) := pow_pos hk_pos (r + 1)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hkp_pos]
  have hsum_abs : |∑ n ∈ Finset.Icc 1 k, u n| ≤ C + (ε / 2) * (k : ℝ) ^ (r + 1) := by
    have htri : |∑ n ∈ Finset.Icc 1 k, u n| ≤ ∑ n ∈ Finset.Icc 1 k, |u n| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm : ∀ n ∈ Finset.Icc 1 k,
        |u n| ≤ (if n ≤ N₁ then |u n| else 0) + (ε / 2) * (n : ℝ) ^ r := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnp_nonneg : 0 ≤ (ε / 2) * (n : ℝ) ^ r := by positivity
      by_cases hle : n ≤ N₁
      · rw [ite_eq_left hle]
        linarith
      · rw [ite_eq_right hle]
        have hdist := hN₀ n (le_trans (le_max_right 1 N₀) (le_of_not_ge hle))
        rw [Real.dist_eq, sub_zero, abs_div] at hdist
        have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (by exact_mod_cast hn1) r
        rw [abs_of_pos hnr_pos, div_lt_iff₀ hnr_pos] at hdist
        linarith
    have hsplit : (∑ n ∈ Finset.Icc 1 k, (if n ≤ N₁ then |u n| else 0)) = C := by
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hkN₁)]
      · exact Finset.sum_congr rfl fun n hn ↦ by rw [ite_eq_left (Finset.mem_Icc.1 hn).2]
      · intro n hn_all hn_not
        rw [ite_eq_right (fun hle ↦ hn_not (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn_all).1, hle⟩))]
    have hpow_sum : ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r ≤ (k : ℝ) ^ (r + 1) := by
      calc
        ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r ≤ ∑ _n ∈ Finset.Icc 1 k, (k : ℝ) ^ r :=
          Finset.sum_le_sum fun n hn ↦
            pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast (Finset.mem_Icc.1 hn).2) r
        _ = (k : ℝ) * (k : ℝ) ^ r := by simp [Nat.card_Icc]
        _ = (k : ℝ) ^ (r + 1) := by ring
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, hsplit, ← Finset.mul_sum] at hsum_le
    linarith [mul_le_mul_of_nonneg_left hpow_sum (half_pos hε).le]
  have hk_le_pow : (k : ℝ) ≤ (k : ℝ) ^ (r + 1) := by
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero r) k
  have hC_div_le : C / (k : ℝ) ^ (r + 1) ≤ C / (k : ℝ) :=
    div_le_div_of_nonneg_left hC_nonneg hk_pos hk_le_pow
  have hC_lt : C / (k : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hk_pos]
    have hk_gt : 2 * C / ε < (k : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hkM)
    have hmul := mul_lt_mul_of_pos_right hk_gt hε
    have hcancel : 2 * C / ε * ε = 2 * C := div_mul_cancel₀ (2 * C) hε.ne'
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum_abs hkp_pos.le
  rw [add_div, mul_div_cancel_right₀ (ε / 2) hkp_pos.ne'] at hdiv
  linarith

/-- Cumulative-sum polynomial asymptotic theorem: if $\lim_{n \to \infty} u_n / n^r = L$, then
$\lim_{k \to \infty} k^{-(r + 1)} \sum_{n = 1}^k u_n = L / (r + 1)$. -/
theorem tendsto_sum_div_pow_of_tendsto {u : ℕ → ℝ} {r : ℕ} {L : ℝ}
    (hu : Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ) ^ r) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 k, u n) / (k : ℝ) ^ (r + 1))
      Filter.atTop (nhds (L / (r + 1 : ℝ))) := by
  let e : ℕ → ℝ := fun n ↦ u n - L * (n : ℝ) ^ r
  have he : Filter.Tendsto (fun n : ℕ ↦ e n / (n : ℝ) ^ r) Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ) ^ r - L)
        Filter.atTop (nhds (L - L)) := hu.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos (by exact_mod_cast hn) r
    dsimp [e]
    rw [sub_div, mul_div_cancel_right₀ L hnr_pos.ne']
  have hmain := (tendsto_const_nhds (x := L).mul (stirlingGap_pow_sum_div_tendsto r)).add
    (stirlingGap_tendsto_sum_div_pow_zero he)
  have hlim : L * (1 / (r + 1 : ℝ)) + 0 = L / (r + 1 : ℝ) := by ring
  rw [hlim] at hmain
  refine hmain.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  have hsum : ∑ n ∈ Finset.Icc 1 k, u n =
      L * (∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ r) + ∑ n ∈ Finset.Icc 1 k, e n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [e]
    ring
  rw [hsum, add_div, mul_div_assoc]

end StolzCesaroAndPochhammer
section HockeyStickAndPascal
/-- The one-variable reduced Fubini–Study simplex log-factorial sum
$S_d(k) = \binom{k + d}{d} \log((k + d)! / d!) -
(d + 1) \sum_{j = 0}^k \binom{k - j + d - 1}{d - 1} \log(j!)$. -/
noncomputable def simplexLogFactorialSum (d k : ℕ) : ℝ :=
  ((k + d).choose d : ℝ) * Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
    (d + 1 : ℝ) *
      ∑ j ∈ Finset.range (k + 1),
        ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ)

/-- Definitional expansion of `simplexLogFactorialSum d k`. -/
theorem simplexLogFactorialSum_def (d k : ℕ) : simplexLogFactorialSum d k =
      ((k + d).choose d : ℝ) * Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
        (d + 1 : ℝ) *
          ∑ j ∈ Finset.range (k + 1),
            ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ) := rfl

/-- At degree $k = 0$, the simplex log-factorial sum vanishes: $S_d(0) = 0$. -/
@[scoped simp]
theorem simplexLogFactorialSum_zero_right (d : ℕ) : simplexLogFactorialSum d 0 = 0 := by
  rw [simplexLogFactorialSum, Nat.zero_add, Nat.choose_self]
  have hpos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [div_self hpos.ne', Real.log_one, mul_zero, Finset.sum_range_one, Nat.factorial_zero,
    Nat.cast_one, Real.log_one, mul_zero, mul_zero, sub_zero]

/-- At degree $k = 1$, $S_d(1) = (d + 1)\log(d + 1)$ for all $d \in \mathbb{N}$. -/
theorem simplexLogFactorialSum_one_right (d : ℕ) :
    simplexLogFactorialSum d 1 = (d + 1 : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [simplexLogFactorialSum, Nat.add_comm 1 d, Nat.choose_succ_self_right, Nat.factorial_succ,
    Nat.cast_mul, mul_div_cancel_right₀ _ hd_pos.ne', Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Real.log_one, mul_zero,
    add_zero, sub_zero]
  push_cast
  ring

/-- Expansion of $\log(j!)$ as the interval logarithm sum $\sum_{m = 1}^j \log m$. -/
theorem simplexLogFactorialSum_log_factorial_eq_sum_Icc (j : ℕ) :
    Real.log (j.factorial : ℝ) = ∑ m ∈ Finset.Icc 1 j, Real.log (m : ℝ) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Real.log_mul hn1_pos.ne' hfac_pos.ne', ih, Finset.sum_Icc_succ_top (by omega)]
    ring

private lemma sum_Ico_sub_add_choose (c : ℕ) {m k : ℕ} (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m (k + 1), (k - j + c).choose c = (k - m + c + 1).choose (c + 1) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : k + 1 - m = (k - m) + 1 := by omega
  rw [hlen]
  have hcongr : (∑ i ∈ Finset.range ((k - m) + 1), (k - (m + i) + c).choose c) =
      ∑ i ∈ Finset.range ((k - m) + 1), ((k - m) - i + c).choose c := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ k - m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsub : k - (m + i) = (k - m) - i := by omega
    rw [hsub]
  rw [hcongr]
  have hreflect := Finset.sum_range_reflect (fun x ↦ (x + c).choose c) ((k - m) + 1)
  rw [Nat.add_sub_cancel] at hreflect
  rw [hreflect, Nat.sum_range_add_choose (k - m) c]

/-- Exact hockey-stick log-factorial summation identity ($d \ge 1$):
$\sum_{j = 0}^k \binom{k - j + d - 1}{d - 1} \log(j!) =
\sum_{m = 1}^k \binom{k - m + d}{d} \log m$. -/
theorem simplexLogFactorialSum_hockey_stick {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 k, ((k - m + d).choose d : ℝ) * Real.log (m : ℝ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hlhs : (∑ j ∈ Finset.range (k + 1),
      ((k - j + (c + 1) - 1).choose (c + 1 - 1) : ℝ) * Real.log (j.factorial : ℝ)) =
      ∑ j ∈ Finset.Ico 1 (k + 1),
        ∑ m ∈ Finset.Ico 1 (j + 1), ((k - j + c).choose c : ℝ) * Real.log (m : ℝ) := by
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
    have hzero :
        ((k - 0 + (c + 1) - 1).choose (c + 1 - 1) : ℝ) * Real.log ((0 : ℕ).factorial : ℝ) = 0 := by
      simp
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hj).2
    have hidx : k - j + (c + 1) - 1 = k - j + c := by omega
    rw [hidx, Nat.add_sub_cancel, simplexLogFactorialSum_log_factorial_eq_sum_Icc,
      Icc_eq_Ico_succ, Finset.mul_sum]
  rw [hlhs, ← Finset.sum_Ico_Ico_comm, Icc_eq_Ico_succ]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_Ico.1 hm).2
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_Ico_sub_add_choose c hmk, Nat.add_assoc]

/-- Single-logarithm hockey-stick representation of `simplexLogFactorialSum d k` for $d \ge 1$. -/
theorem simplexLogFactorialSum_eq_sub_sum_Icc {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    simplexLogFactorialSum d k =
      ((k + d).choose d : ℝ) * Real.log (((k + d).factorial : ℝ) / (d.factorial : ℝ)) -
        (d + 1 : ℝ) * ∑ m ∈ Finset.Icc 1 k, ((k - m + d).choose d : ℝ) * Real.log (m : ℝ) := by
  rw [simplexLogFactorialSum, simplexLogFactorialSum_hockey_stick hd k]

/-- Explicit dimension-one formula
$S_1(k) = (k + 1)\log((k + 1)!) - 2 \sum_{j = 0}^k \log(j!)$. -/
theorem simplexLogFactorialSum_one_eq_raw (k : ℕ) : simplexLogFactorialSum 1 k =
      (k + 1 : ℝ) * Real.log ((k + 1).factorial : ℝ) -
        2 * ∑ j ∈ Finset.range (k + 1), Real.log (j.factorial : ℝ) := by
  rw [simplexLogFactorialSum, Nat.choose_one_right, Nat.factorial_one, Nat.cast_one, div_one]
  have hsum : (∑ j ∈ Finset.range (k + 1),
      ((k - j + 1 - 1).choose (1 - 1) : ℝ) * Real.log (j.factorial : ℝ)) =
      ∑ j ∈ Finset.range (k + 1), Real.log (j.factorial : ℝ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hsum]
  push_cast
  ring

/-- Exact dimension-one finite difference $S_1(k) - S_1(k - 1) = \Delta_{\mathrm{St}}(k)$
for all $k \ge 1$. -/
theorem simplexLogFactorialSum_one_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    simplexLogFactorialSum 1 k - simplexLogFactorialSum 1 (k - 1) = stirlingGap k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, simplexLogFactorialSum_one_eq_raw (m + 1),
    simplexLogFactorialSum_one_eq_raw m, Finset.sum_range_succ _ (m + 1), stirlingGap,
    Nat.factorial_succ (m + 1), Nat.cast_mul]
  have hm2_pos : (0 : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
  rw [Real.log_mul hm2_pos.ne' hfac_pos.ne']
  push_cast
  ring

/-- Exact dimension-one cumulative Stirling representation
$S_1(k) = \sum_{n = 1}^k \Delta_{\mathrm{St}}(n)$ for all $k \in \mathbb{N}$. -/
theorem simplexLogFactorialSum_one_eq_sum_stirlingGap (k : ℕ) :
    simplexLogFactorialSum 1 k = ∑ n ∈ Finset.Icc 1 k, stirlingGap n := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih]
    have hdiff := simplexLogFactorialSum_one_sub_pred (k := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hdiff
    linarith

/-- Exact dimension-stepping Pascal recurrence between $S_d$ and $S_{d + 1}$ ($d, k \ge 1$). -/
theorem simplexLogFactorialSum_succ_sub_pred {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (simplexLogFactorialSum (d + 1) k - simplexLogFactorialSum (d + 1) (k - 1)) -
        ((d + 2 : ℝ) / (d + 1 : ℝ)) * simplexLogFactorialSum d k =
      (((k + d).choose d : ℝ) / (d + 1 : ℝ)) * (stirlingGap (k + d) - stirlingGap d) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd1 : 1 ≤ d + 1 := by omega
  rw [Nat.add_sub_cancel, simplexLogFactorialSum_eq_sub_sum_Icc hd1 (k' + 1),
    simplexLogFactorialSum_eq_sub_sum_Icc hd1 k', simplexLogFactorialSum_eq_sub_sum_Icc hd (k' + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ k' + 1),
    Finset.sum_Icc_succ_top (by omega : 1 ≤ k' + 1),
    Nat.sub_self, Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self, Nat.cast_one,
    one_mul]
  have hsum_pascal : (∑ m ∈ Finset.Icc 1 k',
        ((k' + 1 - m + (d + 1)).choose (d + 1) : ℝ) * Real.log (m : ℝ)) =
      (∑ m ∈ Finset.Icc 1 k', ((k' - m + (d + 1)).choose (d + 1) : ℝ) * Real.log (m : ℝ)) +
        ∑ m ∈ Finset.Icc 1 k', ((k' + 1 - m + d).choose d : ℝ) * Real.log (m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m ≤ k' := (Finset.mem_Icc.1 hm).2
    have ha : k' + 1 - m + (d + 1) = (k' - m + (d + 1)) + 1 := by omega
    have hb : k' + 1 - m + d = k' - m + (d + 1) := by omega
    rw [ha, hb, Nat.choose_succ_succ', Nat.cast_add, add_mul, add_comm]
  rw [hsum_pascal]
  set N : ℕ := k' + 1 + d
  have hN1 : k' + 1 + (d + 1) = N + 1 := by omega
  have hN2 : k' + (d + 1) = N := by omega
  rw [hN1, hN2]
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hc1 : ((N + 1).choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
      ((N + 1 : ℕ) : ℝ) * (N.choose d : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq N d).symm
  have hc2 : (N.choose (d + 1) : ℝ) * ((d + 1 : ℕ) : ℝ) =
      ((k' + 1 : ℕ) : ℝ) * (N.choose d : ℝ) := by
    have hstepR : ((N + 1).choose (d + 1) : ℝ) =
        (N.choose d : ℝ) + (N.choose (d + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ' N d
    have hN_eq : ((N + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) = ((k' + 1 : ℕ) : ℝ) := by
      have hNat : N + 1 = (k' + 1) + (d + 1) := by omega
      rw [hNat]
      push_cast
      ring
    linear_combination hc1 - ((d + 1 : ℕ) : ℝ) * hstepR + (N.choose d : ℝ) * hN_eq
  have hfN1_pos : (0 : ℝ) < ((N + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (N + 1)
  have hfN_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hfd1_pos : (0 : ℝ) < ((d + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
  have hfd_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hNs_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div hfN1_pos.ne' hfd1_pos.ne', Real.log_div hfN_pos.ne' hfd1_pos.ne',
    Real.log_div hfN_pos.ne' hfd_pos.ne', Nat.factorial_succ N, Nat.cast_mul,
    Real.log_mul hNs_pos.ne' hfN_pos.ne', Nat.factorial_succ d, Nat.cast_mul,
    Real.log_mul hd1_pos.ne' hfd_pos.ne', stirlingGap, stirlingGap]
  have hc1' : ((N + 1).choose (d + 1) : ℝ) =
      (((N + 1 : ℕ) : ℝ) * (N.choose d : ℝ)) / ((d + 1 : ℕ) : ℝ) :=
    eq_div_of_mul_eq hd1_pos.ne' hc1
  have hc2' : (N.choose (d + 1) : ℝ) =
      (((k' + 1 : ℕ) : ℝ) * (N.choose d : ℝ)) / ((d + 1 : ℕ) : ℝ) :=
    eq_div_of_mul_eq hd1_pos.ne' hc2
  rw [hc1', hc2']
  have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  have hN_real : (N : ℝ) = (k' : ℝ) + 1 + (d : ℝ) := by
    dsimp [N]
    push_cast
    ring
  push_cast
  rw [hN_real]
  field_simp [hd1_ne]
  ring

/-- Denominator-cleared factorial form of the Pascal recurrence ($d, k \ge 1$). -/
theorem simplexLogFactorialSum_factorial_succ_sub_pred {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((d + 1).factorial : ℝ) *
        (simplexLogFactorialSum (d + 1) k - simplexLogFactorialSum (d + 1) (k - 1)) =
      (d + 2 : ℝ) * ((d.factorial : ℝ) * simplexLogFactorialSum d k) +
        (d.factorial : ℝ) * ((k + d).choose d : ℝ) * (stirlingGap (k + d) - stirlingGap d) := by
  have hrec : simplexLogFactorialSum (d + 1) k - simplexLogFactorialSum (d + 1) (k - 1) =
      ((d + 2 : ℝ) / (d + 1 : ℝ)) * simplexLogFactorialSum d k +
        (((k + d).choose d : ℝ) / (d + 1 : ℝ)) * (stirlingGap (k + d) - stirlingGap d) := by
    linarith [simplexLogFactorialSum_succ_sub_pred hd hk]
  have hd1_ne : (d + 1 : ℝ) ≠ 0 := by positivity
  rw [hrec, Nat.factorial_succ]
  push_cast
  field_simp [hd1_ne]

/-- Strict monotonicity of $k \mapsto S_d(k)$ on $\mathbb{N}$ for every dimension $d \ge 1$. -/
theorem simplexLogFactorialSum_strictMono {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (simplexLogFactorialSum d) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction c with
  | zero =>
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hdiff := simplexLogFactorialSum_one_sub_pred (k := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hdiff
    linarith [stirlingGap_pos (N := m + 1) (by omega)]
  | succ b ih =>
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hrec := simplexLogFactorialSum_succ_sub_pred (d := b + 1) (k := m + 1)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hrec
    have hprev_pos : 0 < simplexLogFactorialSum (b + 1) (m + 1) := by
      simpa using ih (by omega : 0 < m + 1)
    have hch_pos : (0 : ℝ) < (((m + 1 + (b + 1)).choose (b + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : b + 1 ≤ m + 1 + (b + 1))
    have hsg_pos : 0 < stirlingGap (m + 1 + (b + 1)) - stirlingGap (b + 1) :=
      sub_pos.2 (stirlingGap_strictMono (by omega : b + 1 < m + 1 + (b + 1)))
    have ht1 : 0 < (((b + 1 : ℕ) + 2 : ℝ) / ((b + 1 : ℕ) + 1 : ℝ)) *
        simplexLogFactorialSum (b + 1) (m + 1) := by positivity
    have ht2 : 0 < (((m + 1 + (b + 1)).choose (b + 1) : ℝ) / ((b + 1 : ℕ) + 1 : ℝ)) *
        (stirlingGap (m + 1 + (b + 1)) - stirlingGap (b + 1)) := by positivity
    linarith

/-- Nonnegativity $0 \le S_d(k)$ for all $d \ge 1$ and $k \in \mathbb{N}$. -/
theorem simplexLogFactorialSum_nonneg {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    0 ≤ simplexLogFactorialSum d k := by
  simpa using (simplexLogFactorialSum_strictMono hd).monotone (Nat.zero_le k)

/-- Strict positivity $0 < S_d(k)$ for all $d \ge 1$ and $k \ge 1$. -/
theorem simplexLogFactorialSum_pos {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    0 < simplexLogFactorialSum d k := by
  simpa using simplexLogFactorialSum_strictMono hd (Nat.pos_of_ne_zero (by omega : k ≠ 0))

end HockeyStickAndPascal

section MasterBGSAndSharpness
private lemma tele_simplexLogFactorialSum (d k : ℕ) : simplexLogFactorialSum d k =
      ∑ n ∈ Finset.Icc 1 k, (simplexLogFactorialSum d n - simplexLogFactorialSum d (n - 1)) := by
  induction k with
  | zero => simp
  | succ q ihq =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ihq, Nat.add_sub_cancel]
    ring

/-- Master Bost–Gillet–Soulé harmonic asymptotic theorem (reduced form): for every $d \ge 1$,
$\lim_{k \to \infty} d!\, S_d(k) / k^{d + 1} = H_{d + 1} - 1$. -/
theorem simplexLogFactorialSum_tendsto_harmonicReal {d : ℕ} (hd : 1 ≤ d) : Filter.Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * simplexLogFactorialSum d k / (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (harmonicReal (d + 1) - 1)) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction c with
  | zero =>
    have h1 := tendsto_sum_div_pow_of_tendsto (r := 1) (L := 1) (u := stirlingGap)
      (by simpa [pow_one] using stirlingGap_div_tendsto_one)
    have hlim : (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) = harmonicReal (0 + 1 + 1) - 1 := by
      rw [harmonicReal_two]
      norm_num
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards with k
    rw [simplexLogFactorialSum_one_eq_sum_stirlingGap]
    simp
  | succ b ih =>
    set m : ℕ := b + 1
    let u : ℕ → ℝ := fun n ↦
      ((m + 1).factorial : ℝ) *
        (simplexLogFactorialSum (m + 1) n - simplexLogFactorialSum (m + 1) (n - 1))
    have hu_lim : Filter.Tendsto (fun n : ℕ ↦ u n / (n : ℝ) ^ (m + 1))
        Filter.atTop (nhds ((m + 2 : ℝ) * (harmonicReal (m + 1) - 1) + 1)) := by
      have ht1 : Filter.Tendsto
          (fun n : ℕ ↦ (m + 2 : ℝ) * ((m.factorial : ℝ) * simplexLogFactorialSum m n /
            (n : ℝ) ^ (m + 1)))
          Filter.atTop (nhds ((m + 2 : ℝ) * (harmonicReal (m + 1) - 1))) :=
        tendsto_const_nhds.mul ih
      have ht2 : Filter.Tendsto
          (fun n : ℕ ↦ ((m.factorial : ℝ) * ((n + m).choose m : ℝ) / (n : ℝ) ^ m) *
            (stirlingGap (n + m) / (n : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa [mul_one] using (simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto m).mul
          (stirlingGap_shift_div_tendsto_one m)
      have ht3 : Filter.Tendsto
          (fun n : ℕ ↦ stirlingGap m *
            ((m.factorial : ℝ) * ((n + m).choose m : ℝ) / (n : ℝ) ^ m) * (n : ℝ)⁻¹)
          Filter.atTop (nhds 0) := by
        have hleft := tendsto_const_nhds (x := stirlingGap m).mul
          (simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto m)
        simpa [mul_zero] using hleft.mul tendsto_inv_natCast_atTop_zero
      have hcomb := (ht1.add ht2).sub ht3
      rw [sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnp_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
      dsimp [u]
      rw [simplexLogFactorialSum_factorial_succ_sub_pred (d := m) (by omega) hn, pow_succ]
      field_simp [hn_pos.ne', hnp_pos.ne']
      ring
    have hstolz := tendsto_sum_div_pow_of_tendsto hu_lim
    have hval : ((m + 2 : ℝ) * (harmonicReal (m + 1) - 1) + 1) / ((m + 1 : ℕ) + 1 : ℝ) =
        harmonicReal (m + 1 + 1) - 1 := by
      have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      rw [harmonicReal_succ (m + 1)]
      push_cast
      field_simp [hm2_pos.ne']
      ring
    rw [hval] at hstolz
    refine hstolz.congr' ?_
    filter_upwards with k
    dsimp [u]
    rw [← Finset.mul_sum, ← tele_simplexLogFactorialSum (m + 1) k]

/-- Master Bost–Gillet–Soulé arithmetic self-intersection asymptotic theorem ($d \ge 1$). -/
theorem simplexLogFactorialSum_tendsto_bgsSelfIntersection {d : ℕ} (hd : 1 ≤ d) : Filter.Tendsto
      (fun k : ℕ ↦ ((d + 1).factorial : ℝ) * ((1 / 2 : ℝ) * simplexLogFactorialSum d k) /
        (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds (bgsSelfIntersection d)) := by
  have hmul := (tendsto_const_nhds (x := (d + 1 : ℝ) / 2)).mul
    (simplexLogFactorialSum_tendsto_harmonicReal hd)
  rw [← bgsSelfIntersection_eq_closed_form] at hmul
  refine hmul.congr' ?_
  filter_upwards with k
  rw [Nat.factorial_succ]
  push_cast
  ring

/-- Normalized Fubini–Study arithmetic slope limit: for every $d \ge 1$,
$\lim_{k \to \infty} S_d(k) / \bigl(\binom{k + d}{d} k\bigr) = H_{d + 1} - 1$. -/
theorem simplexLogFactorialSum_div_choose_mul_nat_tendsto {d : ℕ} (hd : 1 ≤ d) : Filter.Tendsto
      (fun k : ℕ ↦ simplexLogFactorialSum d k / (((k + d).choose d : ℝ) * (k : ℝ)))
      Filter.atTop (nhds (harmonicReal (d + 1) - 1)) := by
  have hdiv := (simplexLogFactorialSum_tendsto_harmonicReal hd).div
    (simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto d) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hch_pos : (0 : ℝ) < ((k + d).choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : d ≤ k + d)
  dsimp
  rw [pow_succ]
  field_simp [hk_pos.ne', hkp_pos.ne', hfac_pos.ne', hch_pos.ne']

/-- Dimension-one reduced asymptotic $\lim_{k \to \infty} S_1(k) / k^2 = 1 / 2$. -/
theorem simplexLogFactorialSum_tendsto_dim_one :
    Filter.Tendsto (fun k : ℕ ↦ simplexLogFactorialSum 1 k / (k : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  have h := simplexLogFactorialSum_tendsto_harmonicReal (le_refl 1)
  rw [harmonicReal_two] at h
  have hval : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
  rw [hval] at h
  simpa using h

/-- Concrete specialization on $\mathbb{P}^1$ ($d = 1$): limit equals $1 / 2$. -/
theorem simplexLogFactorialSum_bgs_tendsto_dim_one :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) * ((1 / 2 : ℝ) * simplexLogFactorialSum 1 k) / (k : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
  have h := simplexLogFactorialSum_tendsto_bgsSelfIntersection (le_refl 1)
  rw [bgsSelfIntersection_one] at h
  simpa [Nat.factorial] using h

/-- Dimension-two reduced asymptotic $\lim_{k \to \infty} 2 S_2(k) / k^3 = 5 / 6$. -/
theorem simplexLogFactorialSum_tendsto_dim_two :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) * simplexLogFactorialSum 2 k / (k : ℝ) ^ 3)
      Filter.atTop (nhds (5 / 6)) := by
  have h := simplexLogFactorialSum_tendsto_harmonicReal (by omega : 1 ≤ 2)
  rw [harmonicReal_three] at h
  have hval : (11 / 6 : ℝ) - 1 = 5 / 6 := by norm_num
  rw [hval] at h
  simpa [Nat.factorial] using h

/-- Concrete specialization on $\mathbb{P}^2$ ($d = 2$): limit equals $5 / 4$. -/
theorem simplexLogFactorialSum_bgs_tendsto_dim_two :
    Filter.Tendsto (fun k : ℕ ↦ (6 : ℝ) * ((1 / 2 : ℝ) * simplexLogFactorialSum 2 k) / (k : ℝ) ^ 3)
      Filter.atTop (nhds (5 / 4)) := by
  have h := simplexLogFactorialSum_tendsto_bgsSelfIntersection (by omega : 1 ≤ 2)
  rw [bgsSelfIntersection_two] at h
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa [hfac] using h

/-- Dimension-three reduced asymptotic $\lim_{k \to \infty} 6 S_3(k) / k^4 = 13 / 12$. -/
theorem simplexLogFactorialSum_tendsto_dim_three :
    Filter.Tendsto (fun k : ℕ ↦ (6 : ℝ) * simplexLogFactorialSum 3 k / (k : ℝ) ^ 4)
      Filter.atTop (nhds (13 / 12)) := by
  have h := simplexLogFactorialSum_tendsto_harmonicReal (by omega : 1 ≤ 3)
  rw [harmonicReal_four] at h
  have hval : (25 / 12 : ℝ) - 1 = 13 / 12 := by norm_num
  rw [hval] at h
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  simpa [hfac] using h

/-- Concrete specialization on $\mathbb{P}^3$ ($d = 3$): limit equals $13 / 6$. -/
theorem simplexLogFactorialSum_bgs_tendsto_dim_three :
    Filter.Tendsto (fun k : ℕ ↦ (24 : ℝ) * ((1 / 2 : ℝ) * simplexLogFactorialSum 3 k) / (k : ℝ) ^ 4)
      Filter.atTop (nhds (13 / 6)) := by
  have h := simplexLogFactorialSum_tendsto_bgsSelfIntersection (by omega : 1 ≤ 3)
  rw [bgsSelfIntersection_three] at h
  have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa [hfac] using h

private lemma log_add_div_log_tendsto_one (m : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ Real.log ((k + m : ℕ) : ℝ) / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Filter.Tendsto (fun k : ℕ ↦ (m : ℝ) / Real.log (k : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_atTop)
  have hupper : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + (m : ℝ) / Real.log (k : ℝ))
      Filter.atTop (nhds 1) := by
    simpa [add_zero] using tendsto_const_nhds.add hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [le_div_iff₀ hlog_pos, one_mul]
    exact Real.log_le_log hk_pos (by exact_mod_cast Nat.le_add_right k m)
  · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hkm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have h1 := Real.log_le_sub_one_of_pos (div_pos hkm_pos hk_pos)
    rw [Real.log_div hkm_pos.ne' hk_pos.ne'] at h1
    have h2 : ((k + m : ℕ) : ℝ) / (k : ℝ) - 1 = (m : ℝ) / (k : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    have h3 : (m : ℝ) / (k : ℝ) ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg m) hk_ge1
    have hdiv := div_le_div_of_nonneg_right
      (by linarith : Real.log ((k + m : ℕ) : ℝ) ≤ Real.log (k : ℝ) + (m : ℝ)) hlog_pos.le
    rw [add_div, div_self hlog_pos.ne'] at hdiv
    exact hdiv

/-- Exact logarithmic asymptotic of the unsubtracted ambient factorial term:
$\lim_{k \to \infty} d!\,\binom{k + d}{d} \log((k + d)!) / (k^{d + 1} \log k) = 1$. -/
theorem simplexLogFactorialSum_unsubtracted_div_pow_log_tendsto (d : ℕ) : Filter.Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * (((k + d).choose d : ℝ) *
        Real.log ((k + d).factorial : ℝ)) / ((k : ℝ) ^ (d + 1) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_fac : Filter.Tendsto
      (fun k : ℕ ↦ Real.log ((k + d).factorial : ℝ) / ((k : ℝ) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((d + 1 : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((d + 1 : ℕ) : ℝ) * (k : ℝ)⁻¹)
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using tendsto_const_nhds.mul tendsto_inv_natCast_atTop_zero
      simpa [div_eq_mul_inv, add_zero] using tendsto_const_nhds.add hinv
    have hlead : Filter.Tendsto
        (fun k : ℕ ↦ ((1 : ℝ) + ((d + 1 : ℕ) : ℝ) / (k : ℝ)) *
          (Real.log ((k + (d + 1) : ℕ) : ℝ) / Real.log (k : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa [mul_one] using h1.mul (log_add_div_log_tendsto_one (d + 1))
    have hrem : Filter.Tendsto
        (fun k : ℕ ↦ (stirlingGap (k + d) / (k : ℝ)) * (Real.log (k : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using
        (stirlingGap_shift_div_tendsto_one d).mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    have hsub := hlead.sub hrem
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    rw [stirlingGap_log_factorial_eq (k + d)]
    have hc1 : ((k + d : ℕ) + 1 : ℝ) = (k : ℝ) + ((d + 1 : ℕ) : ℝ) := by norm_cast
    have hc2 : (((k + (d + 1) : ℕ) : ℝ)) = ((k + d : ℕ) + 1 : ℝ) := by norm_cast
    rw [hc2, hc1]
    field_simp [hk_pos.ne', hlog_pos.ne']
  have hprod := (simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto d).mul hlog_fac
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  rw [pow_succ]
  field_simp [hk_pos.ne', hkp_pos.ne', hlog_pos.ne']

/-- Sharpness (divergence to $+\infty$): omitting the subtracted monomial log-factorial sum causes
$\binom{k + d}{d} \log((k + d)!) / k^{d + 1} \to +\infty$ as $k \to \infty$. -/
theorem simplexLogFactorialSum_unsubtracted_div_pow_tendsto_atTop (d : ℕ) : Filter.Tendsto
      (fun k : ℕ ↦ ((k + d).choose d : ℝ) * Real.log ((k + d).factorial : ℝ) /
        (k : ℝ) ^ (d + 1))
      Filter.atTop Filter.atTop := by
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hc_pos : (0 : ℝ) < 1 / (2 * (d.factorial : ℝ)) := by positivity
  have hscaled : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (k : ℝ) * (1 / (2 * (d.factorial : ℝ))))
      Filter.atTop Filter.atTop := hlog_atTop.atTop_mul_pos hc_pos tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hscaled
  have hlim := simplexLogFactorialSum_unsubtracted_div_pow_log_tendsto d
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨K, hK⟩ := hlim (1 / 2) (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max 2 K)] with k hk
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 K) hk
  have hdist := hK k (le_trans (le_max_right 2 K) hk)
  rw [Real.dist_eq] at hdist
  have hge_half : (1 / 2 : ℝ) ≤
      (d.factorial : ℝ) * (((k + d).choose d : ℝ) * Real.log ((k + d).factorial : ℝ)) /
        ((k : ℝ) ^ (d + 1) * Real.log (k : ℝ)) := by
    linarith [(abs_lt.1 hdist).1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ (d + 1) := pow_pos hk_pos (d + 1)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hmul := mul_le_mul_of_nonneg_right hge_half (div_nonneg hlog_pos.le hfac_pos.le)
  have hlhs : (1 / 2 : ℝ) * (Real.log (k : ℝ) / (d.factorial : ℝ)) =
      Real.log (k : ℝ) * (1 / (2 * (d.factorial : ℝ))) := by ring
  have hrhs : (d.factorial : ℝ) * (((k + d).choose d : ℝ) * Real.log ((k + d).factorial : ℝ)) /
        ((k : ℝ) ^ (d + 1) * Real.log (k : ℝ)) * (Real.log (k : ℝ) / (d.factorial : ℝ)) =
      ((k + d).choose d : ℝ) * Real.log ((k + d).factorial : ℝ) / (k : ℝ) ^ (d + 1) := by
    field_simp [hkp_pos.ne', hlog_pos.ne', hfac_pos.ne']
  linarith

/-- Sharpness (non-convergence): for every $d \in \mathbb{N}$ and $L \in \mathbb{R}$, the
unsubtracted ratio $\binom{k + d}{d} \log((k + d)!) / k^{d + 1}$ does not converge to $L$. -/
theorem simplexLogFactorialSum_unsubtracted_not_tendsto_nhds (d : ℕ) (L : ℝ) : ¬ Filter.Tendsto
      (fun k : ℕ ↦ ((k + d).choose d : ℝ) * Real.log ((k + d).factorial : ℝ) /
        (k : ℝ) ^ (d + 1))
      Filter.atTop (nhds L) := by
  intro hconv
  have hatTop := simplexLogFactorialSum_unsubtracted_div_pow_tendsto_atTop d
  rw [Filter.tendsto_atTop] at hatTop
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.1 (hatTop (L + 1))
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨K₂, hK₂⟩ := hconv (1 / 2) (by norm_num)
  let k := max K₁ K₂
  have hge := hK₁ k (le_max_left K₁ K₂)
  have hlt := hK₂ k (le_max_right K₁ K₂)
  rw [Real.dist_eq] at hlt
  linarith [(abs_lt.1 hlt).2]

/-- Leading logarithmic asymptotic of the subtracted monomial log-factorial sum ($d \ge 1$). -/
theorem simplexLogFactorialSum_monomial_sum_div_pow_log_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun k : ℕ ↦ (d.factorial : ℝ) * ((d + 1 : ℝ) *
        ∑ j ∈ Finset.range (k + 1),
          ((k - j + d - 1).choose (d - 1) : ℝ) * Real.log (j.factorial : ℝ)) /
        ((k : ℝ) ^ (d + 1) * Real.log (k : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlog_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Filter.Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hlead := simplexLogFactorialSum_unsubtracted_div_pow_log_tendsto d
  have hconst : Filter.Tendsto
      (fun k : ℕ ↦ Real.log (d.factorial : ℝ) *
        ((d.factorial : ℝ) * ((k + d).choose d : ℝ) / (k : ℝ) ^ d) *
        (k : ℝ)⁻¹ * (Real.log (k : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_const_nhds (x := Real.log (d.factorial : ℝ)).mul
      (simplexLogFactorialSum_factorial_mul_choose_div_pow_tendsto d)
    have h2 := h1.mul tendsto_inv_natCast_atTop_zero
    simpa [mul_zero] using h2.mul hinv_log
  have hrem : Filter.Tendsto
      (fun k : ℕ ↦ ((d.factorial : ℝ) * simplexLogFactorialSum d k / (k : ℝ) ^ (d + 1)) *
        (Real.log (k : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (simplexLogFactorialSum_tendsto_harmonicReal hd).mul hinv_log
  have hcomb := (hlead.sub hconst).sub hrem
  rw [sub_zero, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp_pos : (0 : ℝ) < (k : ℝ) ^ d := pow_pos hk_pos d
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hf1_pos : (0 : ℝ) < (((k + d).factorial : ℝ)) := by
    exact_mod_cast Nat.factorial_pos (k + d)
  have hf2_pos : (0 : ℝ) < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [simplexLogFactorialSum, Real.log_div hf1_pos.ne' hf2_pos.ne', pow_succ]
  field_simp [hk_pos.ne', hkp_pos.ne', hlog_pos.ne']
  ring

end MasterBGSAndSharpness

end AlgebraicGeometry.Arakelov.AmpleAsymptotics
