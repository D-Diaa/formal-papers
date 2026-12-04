module

public import PaperLib.NumberTheory.LehmerSequence.Archimedean
public import PaperLib.NumberTheory.LehmerSequence.RankFiber

import PaperLib.NumberTheory.LehmerSequence.PrimitiveDivisor

/-!
# Rank-Fiber von Mangoldt Totient Asymptotics for Lehmer Sequences

This module compares the rank-fiber von Mangoldt sum $\Sigma_{\Lambda}(c_1, c_2; r)$ of a Lehmer
pair $(\zeta, \eta, c_1, c_2)$ against $\log \|\phi_r(\zeta, \eta)\|$ and derives its Euler totient
asymptotic and linear totient upper bound:

1. **Comparison with $\log \|\phi_r(\zeta, \eta)\|$**: for every $r \ge 13$, combining the
   prime-power rank-fiber decomposition with the primitive-part factorization
   $|\phi_r| = \lambda_r \Pi_r$ ($1 \le \lambda_r \le r$) yields
   $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr| \le 2 \log r$;
   consequently there exists $C > 0$ such that
   $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr| \le C \log(r + 1)$
   for all $r \ge 1$.
2. **Conditional totient asymptotic and linear totient upper bound**: assuming
   $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le C_0 \log(d + 1)$ for all $d \ge 1$ ($C_0 > 0$),
   there exist constants $C_1 > 0$ and $C_2 > 0$ such that for every $r \ge 1$,
   $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
   C_1\, \tau(r) \log(r + 1)$ and $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$.
3. **Unconditional totient asymptotic under strictly dominant modulus**: whenever
   $\|\eta\| < \|\zeta\|$, the open-disk logarithmic bound applies unconditionally, yielding
   $C_1 > 0$ and $C_2 > 0$ for all $r \ge 1$.

## Main declarations

* `IsLehmerPair.abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le`: explicit
  bound $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr| \le 2 \log r$
  for $r \ge 13$.
* `IsLehmerPair.exists_abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le`:
  existence of $C > 0$ bounding
  $\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr|$ by $C \log(r + 1)$
  for all $r \ge 1$.
* `IsLehmerPair.exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_bound`,
  `IsLehmerPair.exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_exists_bound`:
  totient asymptotic error bound $C_1\, \tau(r) \log(r + 1)$ and linear totient upper bound
  $C_2\, \varphi(r)$ for all $r \ge 1$ under an $O(\log(d + 1))$ bound on
  $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$.
* `IsLehmerPair.exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_norm_lt`:
  unconditional totient asymptotic error bound and linear totient upper bound for all $r \ge 1$
  when $\|\eta\| < \|\zeta\|$.
-/

@[expose] public section

section LehmerRankVonMangoldtAsymptotic

private lemma log_lehmerIntrinsicPart_eq_sum (c₁ c₂ : ℤ) (r : ℕ) :
    Real.log (lehmerIntrinsicPart c₁ c₂ r : ℝ) =
      ∑ p ∈ (lehmerSeqInt c₁ c₂ r).natAbs.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = r),
        (lehmerEntryVal c₁ c₂ p : ℝ) * Real.log (p : ℝ) := by
  rw [lehmerIntrinsicPart_def, Nat.cast_prod, Real.log_prod fun p hp ↦ ?_]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · rw [Nat.cast_pow]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).ne_zero)

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (c₁ c₂) in
/-- Explicit comparison between the rank-fiber von Mangoldt sum $\Sigma_{\Lambda}(c_1, c_2; r)$
and $\log \|\phi_r(\zeta, \eta)\|$ for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every integer
$r \ge 13$:
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr| \le 2 \log r$. -/
theorem abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le
    [IsLehmerPair ζ η c₁ c₂] {r : ℕ} (hr : 13 ≤ r) :
    |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖| ≤
      2 * Real.log (r : ℝ) := by
  have hnorm : ‖lehmerCyclotomicComplex ζ η r‖ = ((lehmerCyclotomicInt c₁ c₂ r).natAbs : ℝ) := by
    rw [← cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega : 3 ≤ r), Complex.norm_intCast,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hlam_pos : 1 ≤ lehmerExtrinsicFactor c₁ c₂ r := lehmerExtrinsicFactor_pos ζ η r
  have hlam_le : lehmerExtrinsicFactor c₁ c₂ r ≤ r := lehmerExtrinsicFactor_le ζ η hr
  have hpi_pos : 1 ≤ lehmerIntrinsicPart c₁ c₂ r := lehmerIntrinsicPart_pos c₁ c₂ r
  have hlog_cyc : Real.log ‖lehmerCyclotomicComplex ζ η r‖ =
      Real.log (lehmerExtrinsicFactor c₁ c₂ r : ℝ) +
        ∑ p ∈ (lehmerSeqInt c₁ c₂ r).natAbs.primeFactors.filter (fun p ↦ lehmerRank c₁ c₂ p = r),
          (lehmerEntryVal c₁ c₂ p : ℝ) * Real.log (p : ℝ) := by
    rw [hnorm, natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart ζ η r, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), log_lehmerIntrinsicPart_eq_sum]
  have hrem := abs_lehmerRankVonMangoldtSum_sub_sum_primeFactors_le (c₁ := c₁) (c₂ := c₂) ζ η hr
  have hlam_nn : 0 ≤ Real.log (lehmerExtrinsicFactor c₁ c₂ r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hlam_pos)
  have hlam_ub : Real.log (lehmerExtrinsicFactor c₁ c₂ r : ℝ) ≤ Real.log (r : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hlam_le)
  rw [hlog_cyc]
  obtain ⟨hrem_lb, hrem_ub⟩ := abs_le.mp hrem
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (c₁ c₂) in
/-- Uniform logarithmic comparison between $\Sigma_{\Lambda}(c_1, c_2; r)$ and
$\log \|\phi_r(\zeta, \eta)\|$ across all positive indices for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$: there exists $C > 0$ such that for every integer $r \ge 1$,
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \log \|\phi_r(\zeta, \eta)\|\bigr| \le C \log(r + 1)$. -/
theorem exists_abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le
    [IsLehmerPair ζ η c₁ c₂] :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖| ≤
        C * Real.log ((r : ℝ) + 1) := by
  let f : ℕ → ℝ :=
    fun r ↦ |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖|
  let M : ℝ := ∑ r ∈ Finset.Icc 1 12, f r
  let C : ℝ := max 2 (M / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun r hr ↦ ?_⟩
  by_cases hr13 : 13 ≤ r
  · have hlog_le : Real.log (r : ℝ) ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
    calc
      f r ≤ 2 * Real.log (r : ℝ) :=
          abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le c₁ c₂ hr13
      _ ≤ 2 * Real.log ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_le zero_le_two
      _ ≤ C * Real.log ((r : ℝ) + 1) := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn
  · have hmem : r ∈ Finset.Icc 1 12 := Finset.mem_Icc.mpr ⟨hr, by omega⟩
    have hfr_le_M : f r ≤ M := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hmem
    have hlog_ge : Real.log 2 ≤ Real.log ((r : ℝ) + 1) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast Nat.succ_le_succ hr)
    calc
      f r ≤ M := hfr_le_M
      _ = (M / Real.log 2) * Real.log 2 := (div_mul_cancel₀ M hlog2.ne').symm
      _ ≤ C * Real.log 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog2.le
      _ ≤ C * Real.log ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_ge hC_pos.le

variable (c₁ c₂) in
/-- Conditional Euler totient asymptotic and linear totient upper bound for the rank-fiber
von Mangoldt sum of a Lehmer pair $(\zeta, \eta, c_1, c_2)$: if $C_0 > 0$ satisfies
$\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le C_0 \log(d + 1)$ for all $d \ge 1$, then there
exist $C_1 > 0$ and $C_2 > 0$ such that for every integer $r \ge 1$,
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
C_1\, \tau(r) \log(r + 1)$ and $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$. -/
theorem exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_bound
    [IsLehmerPair ζ η c₁ c₂] {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hC₀ : ∀ d : ℕ, 1 ≤ d → |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C₀ * Real.log ((d : ℝ) + 1)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ∧
      lehmerRankVonMangoldtSum c₁ c₂ r ≤ C₂ * (r.totient : ℝ) := by
  obtain ⟨B₁, hB₁_pos, hB₁⟩ :=
    exists_abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le
      (ζ := ζ) (η := η) c₁ c₂
  obtain ⟨A, hA_pos, hA⟩ := Nat.exists_card_divisors_mul_log_add_one_le_mul_totient
  have hlogζ_pos : 0 < Real.log ‖ζ‖ := Real.log_pos (one_lt_norm_zeta η c₁ c₂)
  let C₁ : ℝ := B₁ + C₀
  have hC₁_pos : 0 < C₁ := add_pos hB₁_pos hC₀_pos
  let C₂ : ℝ := Real.log ‖ζ‖ + C₁ * A
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁, hC₁_pos, C₂, hC₂_pos, fun r hr ↦ ?_⟩
  have hcard_pos : 1 ≤ r.divisors.card :=
    Finset.card_pos.mpr ⟨r, Nat.mem_divisors_self r (by omega)⟩
  have hcard_ge1 : (1 : ℝ) ≤ (r.divisors.card : ℝ) := by exact_mod_cast hcard_pos
  have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpart1 :
      |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖| ≤
        B₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) := by
    calc
      |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖|
        ≤ B₁ * Real.log ((r : ℝ) + 1) := hB₁ r hr
      _ = B₁ * 1 * Real.log ((r : ℝ) + 1) := by ring
      _ ≤ B₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcard_ge1 hB₁_pos.le) hlog_nn
  have hpart2 :
      |Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₀ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) := by
    calc
      |Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖|
        ≤ ∑ d ∈ r.divisors, |Real.log ‖1 - (η / ζ) ^ d‖| :=
          abs_log_norm_lehmerCyclotomicComplex_sub_le c₁ c₂ hr
      _ ≤ ∑ _ ∈ r.divisors, C₀ * Real.log ((r : ℝ) + 1) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hd_le : d ≤ r := Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors hd)
          have hlog_d_le : Real.log ((d : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hd_le 1)
          exact (hC₀ d hd_pos).trans (mul_le_mul_of_nonneg_left hlog_d_le hC₀_pos.le)
      _ = C₀ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have herr :
      |lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) := by
    have hsplit : lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖ =
        (lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖) +
          (Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖) := by ring
    rw [hsplit]
    calc
      |(lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖) +
          (Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖)|
        ≤ |lehmerRankVonMangoldtSum c₁ c₂ r - Real.log ‖lehmerCyclotomicComplex ζ η r‖| +
            |Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖| :=
          abs_add_le _ _
      _ ≤ B₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) +
            C₀ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) :=
          add_le_add hpart1 hpart2
      _ = C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) := by dsimp [C₁]; ring
  refine ⟨herr, ?_⟩
  have hsub_le : lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖ ≤
      C₁ * ((r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1)) := by
    linarith [le_abs_self (lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖), herr]
  have htot_le : C₁ * ((r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1)) ≤
      C₁ * (A * (r.totient : ℝ)) :=
    mul_le_mul_of_nonneg_left (hA r hr) hC₁_pos.le
  dsimp [C₂]
  linarith

variable (c₁ c₂) in
/-- Existential-premise form of the conditional Euler totient asymptotic and linear totient upper
bound for a Lehmer pair $(\zeta, \eta, c_1, c_2)$: assuming there exists $C_0 > 0$ bounding
$\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$ by $C_0 \log(d + 1)$ for every integer $d \ge 1$, there
exist $C_1 > 0$ and $C_2 > 0$ such that for every integer $r \ge 1$,
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
C_1\, \tau(r) \log(r + 1)$ and $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$. -/
theorem exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_exists_bound
    [IsLehmerPair ζ η c₁ c₂]
    (h : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C₀ * Real.log ((d : ℝ) + 1)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ∧
      lehmerRankVonMangoldtSum c₁ c₂ r ≤ C₂ * (r.totient : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := h
  exact exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_bound c₁ c₂ hC₀_pos hC₀

variable (c₁ c₂) in
/-- Unconditional Euler totient asymptotic and linear totient upper bound for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ with strictly dominant modulus $\|\eta\| < \|\zeta\|$: there exist
constants $C_1 > 0$ and $C_2 > 0$ such that for every integer $r \ge 1$,
$\bigl|\Sigma_{\Lambda}(c_1, c_2; r) - \varphi(r) \log \|\zeta\|\bigr| \le
C_1\, \tau(r) \log(r + 1)$ and $\Sigma_{\Lambda}(c_1, c_2; r) \le C_2\, \varphi(r)$. -/
theorem exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_norm_lt
    [IsLehmerPair ζ η c₁ c₂] (hlt : ‖η‖ < ‖ζ‖) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum c₁ c₂ r - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
        C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ∧
      lehmerRankVonMangoldtSum c₁ c₂ r ≤ C₂ * (r.totient : ℝ) :=
  exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_exists_bound c₁ c₂
    (exists_abs_log_norm_one_sub_div_pow_le_of_norm_lt c₁ c₂ hlt)

-- Non-vacuity witness 1: for the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)`,
-- `abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le` applies at `r = 13` and
-- uniformly for every `r ≥ 13`, and
-- `exists_abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le` yields `C > 0`
-- across all `r ≥ 1`.
example :
    |lehmerRankVonMangoldtSum 1 (-1) 13 -
        Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta 13‖| ≤
      2 * Real.log 13 := by
  simpa only [Nat.cast_ofNat] using
    abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le
      (ζ := fibLehmerZeta) (η := fibLehmerEta) 1 (-1) (r := 13) (by decide)

example {r : ℕ} (hr : 13 ≤ r) :
    |lehmerRankVonMangoldtSum 1 (-1) r -
        Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta r‖| ≤
      2 * Real.log (r : ℝ) :=
  abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le 1 (-1) hr

example :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      |lehmerRankVonMangoldtSum 1 (-1) r -
          Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta r‖| ≤
        C * Real.log ((r : ℝ) + 1) :=
  exists_abs_lehmerRankVonMangoldtSum_sub_log_norm_lehmerCyclotomicComplex_le 1 (-1)

-- Non-vacuity witness 2: the Fibonacci Lehmer pair `(fibLehmerZeta, fibLehmerEta, 1, -1)`
-- actively satisfies `‖fibLehmerEta‖ < ‖fibLehmerZeta‖` and realizes both the totient asymptotic
-- error bound and the linear totient upper bound with constants `C₁ > 0` and `C₂ > 0` for all
-- `r ≥ 1`.
example :
    ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ ∧
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ r : ℕ, 1 ≤ r →
        |lehmerRankVonMangoldtSum 1 (-1) r -
            (r.totient : ℝ) * Real.log ‖fibLehmerZeta‖| ≤
          C₁ * (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ∧
        lehmerRankVonMangoldtSum 1 (-1) r ≤ C₂ * (r.totient : ℝ) := by
  have h1 : 1 < ‖fibLehmerZeta‖ := one_lt_norm_zeta fibLehmerEta 1 (-1)
  have hmul : ‖fibLehmerZeta‖ * ‖fibLehmerEta‖ = 1 := by
    simpa [norm_mul] using
      congrArg norm (IsLehmerPair.mul_eq (ζ := fibLehmerZeta) (η := fibLehmerEta)
        (c₁ := 1) (c₂ := -1))
  have hlt : ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ := by
    nlinarith [norm_nonneg fibLehmerEta]
  exact ⟨hlt, exists_abs_lehmerRankVonMangoldtSum_sub_totient_le_and_le_of_norm_lt 1 (-1) hlt⟩

end IsLehmerPair

end LehmerRankVonMangoldtAsymptotic
