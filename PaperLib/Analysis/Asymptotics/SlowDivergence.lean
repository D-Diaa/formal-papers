module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Slowly Varying Divergence Factors for Nonnegative Power Series

This module establishes the Cauchy–Hadamard convergence abscissa characterization for nonnegative
real power series $\sum_{n=0}^{\infty} a_n t^{-n}$ and proves the Denker–Urbański / Patterson
slowly-diverging modification lemma: given a nonnegative sequence $(a_n)$ whose $n$-th roots are
eventually bounded above with positive upper limit $\rho = \limsup_{n \to \infty} a_n^{1/n} > 0$,
there exists a positive nondecreasing slowly varying sequence $(b_n)$ (and equivalently a positive
antitone reciprocal sequence $c_n = b_n^{-1}$) with $b_{n+1} / b_n \to 1$ such that the modified
power series $\sum_{n=0}^{\infty} a_n b_n t^{-n}$ still converges for every $t > \rho$ while
diverging at the critical threshold $t = \rho$ and tending to $+\infty$ as $t \to \rho^+$.

## Main declarations

* `Asymptotics.isBoundedUnder_rpow_inv_of_le_const`: eventual upper boundedness of
  $n \mapsto a_n^{1/n}$ for a bounded nonnegative sequence.
* `Asymptotics.summable_mul_pow_inv_of_limsup_lt`: convergence of
  $\sum_{n=0}^{\infty} a_n t^{-n}$ above the upper root limit $\rho$.
* `Asymptotics.not_summable_mul_pow_inv_of_lt_limsup`: divergence of
  $\sum_{n=0}^{\infty} a_n t^{-n}$ strictly below the upper root limit.
* `Asymptotics.sInf_summable_mul_pow_inv_eq_limsup`: equality of the convergence abscissa
  $\inf \{t > 0 \mid \sum_{n=0}^{\infty} a_n t^{-n} < \infty\}$ with
  $\limsup_{n \to \infty} a_n^{1/n}$.
* `Asymptotics.tendsto_tsum_mul_pow_inv_atTop_of_not_summable`: right-hand divergence
  $\sum_{n=0}^{\infty} a_n t^{-n} \to +\infty$ as $t \to \rho^+$ when the critical series diverges.
* `Asymptotics.exists_slowly_diverging_seq`: Denker–Urbański / Patterson slowly-varying monotone
  divergence factor $(b_n)$ with $b_n > 0$, `Monotone b`, $b_{n+1}/b_n \to 1$, convergence for all
  $t > \rho$, and divergence at $t = \rho$.
* `Asymptotics.exists_slowly_diverging_antitone_seq`: reciprocal antitone formulation $(c_n)$ with
  all fixed-shift ratios $c_n / c_{n+r} \to 1$ and $c_{n-r} / c_n \to 1$, convergence of
  $\sum a_n c_n^{-1} t^{-n}$ for $t > \rho$, divergence at $t = \rho$, and divergence of the sum to
  $+\infty$ as $t \to \rho^+$.
* `Asymptotics.exists_slowly_diverging_seq_inv_sq`,
  `Asymptotics.not_exists_diverging_seq_zero`: concrete positive witness for $a_n = (n + 1)^{-2}$
  ($\rho = 1$) and sharpness witness showing that $\rho > 0$ cannot be dropped ($a_n = 0$).
-/

@[expose] public section

open Filter Set Topology

namespace Asymptotics

section ConvergenceAbscissa

/-- For a nonnegative real sequence `a` bounded above by a constant `C`, the sequence of `n`-th
roots `n ↦ (a n) ^ ((n : ℝ)⁻¹)` is eventually bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_rpow_inv_of_le_const {a : ℕ → ℝ} {C : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hC : ∀ n, a n ≤ C) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) := by
  refine ⟨max C 1, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hM : 1 ≤ max C 1 := le_max_right C 1
  have h0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have h1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  calc (a n) ^ ((n : ℝ)⁻¹)
      ≤ (max C 1) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (ha n) ((hC n).trans (le_max_left C 1)) h0
    _ ≤ (max C 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM h1
    _ = max C 1 := Real.rpow_one _

private lemma isCoboundedUnder_rpow_inv {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) :=
  isCoboundedUnder_le_of_eventually_le atTop (x := 0) <|
    Eventually.of_forall fun n ↦ Real.rpow_nonneg (ha n) _

private lemma limsup_rpow_inv_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹))) :
    0 ≤ limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop :=
  le_limsup_of_frequently_le
    (Frequently.of_forall fun n ↦ Real.rpow_nonneg (ha n) _) hbd

private lemma rpow_inv_pow_eq {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    ((x ^ ((n : ℝ)⁻¹)) ^ n) = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hn', Real.rpow_one]

/-- If `a` is nonnegative with `n`-th roots eventually bounded above and upper limit at most `ρ`,
then the power series `∑' n, a n * t⁻¹ ^ n` converges for every `t > max ρ 0` (in particular, for
every `t > ρ` when `0 ≤ ρ`). -/
theorem summable_mul_pow_inv_of_limsup_lt {a : ℕ → ℝ} {ρ t : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)))
    (hρ : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop ≤ ρ)
    (ht0 : 0 < t) (ht : ρ < t) :
    Summable (fun n : ℕ ↦ a n * t⁻¹ ^ n) := by
  obtain ⟨r, hρr, hrt⟩ := exists_between (max_lt (lt_of_le_of_lt (limsup_rpow_inv_nonneg ha hbd)
    (lt_of_le_of_lt hρ ht)) ht)
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hρr
  have hlim_lt : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop < r :=
    hρ.trans_lt ((le_max_right _ _).trans_lt hρr)
  have hev : ∀ᶠ n : ℕ in atTop, (a n) ^ ((n : ℝ)⁻¹) < r :=
    eventually_lt_of_limsup_lt hlim_lt hbd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  have hgeom : Summable (fun n : ℕ ↦ (r * t⁻¹) ^ n) :=
    summable_geometric_of_lt_one (by positivity)
      (by rwa [← div_eq_mul_inv, div_lt_one ht0])
  refine (summable_nat_add_iff N).mp <|
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha (n + N)) (by positivity)) (fun n ↦ ?_)
      ((summable_nat_add_iff N).mpr hgeom)
  have ⟨hroot, hpos⟩ := hN (n + N) (Nat.le_add_left N n)
  have hle : a (n + N) ≤ r ^ (n + N) := by
    rw [← rpow_inv_pow_eq (ha (n + N)) hpos]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (ha _) _) hroot.le _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

/-- If `a` is nonnegative and `0 < t < limsup (fun n ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop`, then the power
series `∑' n, a n * t⁻¹ ^ n` diverges. -/
theorem not_summable_mul_pow_inv_of_lt_limsup {a : ℕ → ℝ} {t : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (ht0 : 0 < t)
    (ht : t < limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop) :
    ¬ Summable (fun n : ℕ ↦ a n * t⁻¹ ^ n) := by
  intro hsum
  have hfreq : ∃ᶠ n : ℕ in atTop, t < (a n) ^ ((n : ℝ)⁻¹) :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_rpow_inv ha) ht
  have hzero : ∀ᶠ n : ℕ in atTop, a n * t⁻¹ ^ n < 1 :=
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  have hcontra : ∃ᶠ n : ℕ in atTop, t < (a n) ^ ((n : ℝ)⁻¹) ∧ 0 < n ∧ a n * t⁻¹ ^ n < 1 :=
    hfreq.and_eventually ((eventually_gt_atTop 0).and hzero)
  obtain ⟨n, htn, hn0, hlt1⟩ := hcontra.exists
  have hge : t ^ n ≤ a n := by
    rw [← rpow_inv_pow_eq (ha n) hn0]
    exact pow_le_pow_left₀ ht0.le htn.le n
  have h1 : (1 : ℝ) ≤ a n * t⁻¹ ^ n := by
    calc (1 : ℝ) = t ^ n * t⁻¹ ^ n := by
          rw [← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow]
      _ ≤ a n * t⁻¹ ^ n := mul_le_mul_of_nonneg_right hge (by positivity)
  linarith

/-- The Cauchy–Hadamard convergence abscissa formula for a nonnegative real sequence `a` with
eventually bounded `n`-th roots: the infimum of all `t > 0` for which `∑' n, a n * t⁻¹ ^ n`
converges equals `limsup (fun n ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop`. -/
theorem sInf_summable_mul_pow_inv_eq_limsup {a : ℕ → ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹))) :
    sInf {t : ℝ | 0 < t ∧ Summable (fun n : ℕ ↦ a n * t⁻¹ ^ n)} =
      limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop := by
  set L := limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop
  set S : Set ℝ := {t : ℝ | 0 < t ∧ Summable (fun n : ℕ ↦ a n * t⁻¹ ^ n)}
  have hL0 : 0 ≤ L := limsup_rpow_inv_nonneg ha hbd
  have hS_ne : S.Nonempty := ⟨L + 1, by linarith,
    summable_mul_pow_inv_of_limsup_lt ha hbd le_rfl (by linarith) (by linarith)⟩
  have hS_lb : ∀ t ∈ S, L ≤ t := fun t ⟨ht0, hsum⟩ ↦
    le_of_not_gt fun hlt ↦ not_summable_mul_pow_inv_of_lt_limsup ha ht0 hlt hsum
  refine le_antisymm ?_ (le_csInf hS_ne hS_lb)
  refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨L, hS_lb⟩ ?_
  exact ⟨by linarith, summable_mul_pow_inv_of_limsup_lt ha hbd le_rfl (by linarith) (by linarith)⟩

end ConvergenceAbscissa

section RightHandDivergence

/-- If `a` is nonnegative and `∑' n, a n * ρ⁻¹ ^ n` diverges at `ρ > 0`, while the series converges
for every `t > ρ`, then `t ↦ ∑' n, a n * t⁻¹ ^ n` diverges to `+∞` as `t → ρ⁺`. -/
theorem tendsto_tsum_mul_pow_inv_atTop_of_not_summable {a : ℕ → ℝ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hρ0 : 0 < ρ)
    (hconv : ∀ t : ℝ, ρ < t → Summable (fun n : ℕ ↦ a n * t⁻¹ ^ n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ a n * ρ⁻¹ ^ n)) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℕ, a n * t⁻¹ ^ n) (𝓝[>] ρ) atTop := by
  rw [tendsto_atTop]
  intro M
  have hfin : ∃ s : Finset ℕ, M + 1 < ∑ n ∈ s, a n * ρ⁻¹ ^ n := by
    by_contra h
    push Not at h
    exact hdiv (summable_of_sum_le (fun n ↦ mul_nonneg (ha n) (by positivity)) h)
  obtain ⟨s, hs⟩ := hfin
  have hcont : ContinuousAt (fun t : ℝ ↦ ∑ n ∈ s, a n * t⁻¹ ^ n) ρ := by
    clear hs
    induction s using Finset.cons_induction with
    | empty => simpa using continuousAt_const
    | cons k t hk ih =>
      simp only [Finset.sum_cons]
      exact (continuousAt_const.mul ((continuousAt_inv₀ hρ0.ne').pow k)).add ih
  have hev : ∀ᶠ t : ℝ in 𝓝[>] ρ, M < ∑ n ∈ s, a n * t⁻¹ ^ n :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (lt_trans (by linarith) hs))
  filter_upwards [hev, self_mem_nhdsWithin] with t htM htρ
  have hle : ∑ n ∈ s, a n * t⁻¹ ^ n ≤ ∑' n : ℕ, a n * t⁻¹ ^ n :=
    (hconv t htρ).sum_le_tsum s fun n _ ↦
      mul_nonneg (ha n) (pow_nonneg (inv_nonneg.mpr (hρ0.trans htρ).le) n)
  linarith

end RightHandDivergence

section DenkerUrbanski

/-- Helper: if `b` is strictly positive and `b (n + 1) / b n → 1`, then for every `q > 1` the
sequence `b n` is eventually bounded by `C * q ^ n` for some `C > 0`. -/
private lemma exists_bound_mul_pow_of_tendsto_ratio_one {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n)
    (hratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1))
    {q : ℝ} (hq : 1 < q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b n ≤ b N * q ^ (n - N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hratio.eventually (gt_mem_nhds hq))
  refine ⟨N, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hstep : b (k + 1) ≤ b k * q := by
      have hdiv : b (k + 1) / b k ≤ q := (hN k hk).le
      simpa [mul_comm] using (div_le_iff₀ (hb_pos k)).mp hdiv
    have hsub : k + 1 - N = (k - N) + 1 := Nat.succ_sub hk
    rw [hsub, pow_succ, ← mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (by linarith))

/-- Helper: if `b` is positive with `b (n + 1) / b n → 1` and `a` has nonnegative terms with
`limsup (a n)^(1/n) ≤ ρ`, then `∑' n, a n * b n * t⁻¹ ^ n` converges for every `t > max ρ 0`. -/
private lemma summable_mul_seq_mul_pow_inv {a b : ℕ → ℝ} {ρ t : ℝ}
    (ha : ∀ n, 0 ≤ a n)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)))
    (hρ : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop ≤ ρ)
    (hb_pos : ∀ n, 0 < b n)
    (hratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1))
    (hρ0 : 0 < ρ) (ht : ρ < t) :
    Summable (fun n : ℕ ↦ a n * b n * t⁻¹ ^ n) := by
  obtain ⟨s, hρs, hst⟩ := exists_between ht
  have hs0 : 0 < s := hρ0.trans hρs
  have ht0 : 0 < t := hs0.trans hst
  have hq : 1 < t / s := (one_lt_div hs0).mpr hst
  obtain ⟨N, hN⟩ := exists_bound_mul_pow_of_tendsto_ratio_one hb_pos hratio hq
  have hsum_s : Summable (fun n : ℕ ↦ a n * s⁻¹ ^ n) :=
    summable_mul_pow_inv_of_limsup_lt ha hbd hρ hs0 hρs
  have hconst : Summable (fun n : ℕ ↦ (b N * (t / s)⁻¹ ^ N) * (a n * s⁻¹ ^ n)) :=
    hsum_s.mul_left _
  refine (summable_nat_add_iff N).mp <|
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (mul_nonneg (ha (n + N)) (hb_pos (n + N)).le) (by positivity))
      (fun n ↦ ?_) ((summable_nat_add_iff N).mpr hconst)
  have hbn : b (n + N) ≤ b N * (t / s) ^ n := by
    simpa [Nat.add_sub_cancel] using hN (n + N) (Nat.le_add_left N n)
  have hpow : (t / s) ^ n * t⁻¹ ^ (n + N) = (t / s)⁻¹ ^ N * s⁻¹ ^ (n + N) := by
    have hts : t / s ≠ 0 := (div_pos ht0 hs0).ne'
    have h1 : (t / s) ^ (n + N) * t⁻¹ ^ (n + N) = s⁻¹ ^ (n + N) := by
      rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ ht0.ne', one_div]
    calc (t / s) ^ n * t⁻¹ ^ (n + N)
        = (t / s)⁻¹ ^ N * (((t / s) ^ N * (t / s) ^ n) * t⁻¹ ^ (n + N)) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hts, one_pow, one_mul]
      _ = (t / s)⁻¹ ^ N * ((t / s) ^ (n + N) * t⁻¹ ^ (n + N)) := by
          rw [← pow_add, Nat.add_comm N n]
      _ = (t / s)⁻¹ ^ N * s⁻¹ ^ (n + N) := by rw [h1]
  calc a (n + N) * b (n + N) * t⁻¹ ^ (n + N)
      ≤ a (n + N) * (b N * (t / s) ^ n) * t⁻¹ ^ (n + N) := by
        gcongr
        exact ha (n + N)
    _ = b N * a (n + N) * ((t / s) ^ n * t⁻¹ ^ (n + N)) := by ring
    _ = b N * a (n + N) * ((t / s)⁻¹ ^ N * s⁻¹ ^ (n + N)) := by rw [hpow]
    _ = b N * (t / s)⁻¹ ^ N * (a (n + N) * s⁻¹ ^ (n + N)) := by ring

/-- Helper for the Denker–Urbański inductive step: given `M : ℕ`, `v > 0`, and `r > 1`, when
`ρ = limsup (a n)^(1/n) > 0`, there exists `m > M` such that
`a m * (v * r ^ (m - M)) * ρ⁻¹ ^ m ≥ 1`. -/
private lemma exists_step_ge_one {a : ℕ → ℝ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hρ0 : 0 < ρ)
    (hρ : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop = ρ)
    (M : ℕ) {v r : ℝ} (hv : 0 < v) (hr : 1 < r) :
    ∃ m : ℕ, M < m ∧ 1 ≤ a m * (v * r ^ (m - M)) * ρ⁻¹ ^ m := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  set q : ℝ := (1 + r) / 2
  have h1q : 1 < q := by dsimp [q]; linarith
  have hqr : q < r := by dsimp [q]; linarith
  have hq0 : 0 < q := zero_lt_one.trans h1q
  have hρq_lt : ρ / q < limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop := by
    rw [hρ]
    exact div_lt_self hρ0 h1q
  have hfreq : ∃ᶠ m : ℕ in atTop, ρ / q < (a m) ^ ((m : ℝ)⁻¹) :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_rpow_inv ha) hρq_lt
  have htend : Tendsto (fun m : ℕ ↦ (r / q) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hq0).mpr hqr)
  have hge_ev : ∀ᶠ m : ℕ in atTop, (v * r⁻¹ ^ M)⁻¹ ≤ (r / q) ^ m :=
    htend.eventually (eventually_ge_atTop _)
  have hev : ∃ᶠ m : ℕ in atTop,
      ρ / q < (a m) ^ ((m : ℝ)⁻¹) ∧ M < m ∧ (v * r⁻¹ ^ M)⁻¹ ≤ (r / q) ^ m :=
    hfreq.and_eventually ((eventually_gt_atTop M).and hge_ev)
  obtain ⟨m, hlt, hMm, hbound⟩ := hev.exists
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le M) hMm
  refine ⟨m, hMm, ?_⟩
  have ham : (ρ / q) ^ m ≤ a m := by
    rw [← rpow_inv_pow_eq (ha m) hm0]
    exact pow_le_pow_left₀ (div_nonneg hρ0.le hq0.le) hlt.le m
  have hvr_pos : 0 < v * r⁻¹ ^ M := by positivity
  have hpow_sub : r ^ (m - M) = r⁻¹ ^ M * r ^ m := by
    have hsplit : r ^ m = r ^ M * r ^ (m - M) := by
      rw [← pow_add, Nat.add_sub_cancel' hMm.le]
    rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr0.ne', one_pow, one_mul]
  have hcalc : (ρ / q) ^ m * (v * r ^ (m - M)) * ρ⁻¹ ^ m = (v * r⁻¹ ^ M) * (r / q) ^ m := by
    have h1 : (ρ / q) ^ m * r ^ m * ρ⁻¹ ^ m = (r / q) ^ m := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      have hρne : ρ ≠ 0 := hρ0.ne'
      have hqne : q ≠ 0 := hq0.ne'
      field_simp
    calc (ρ / q) ^ m * (v * r ^ (m - M)) * ρ⁻¹ ^ m
        = (v * r⁻¹ ^ M) * ((ρ / q) ^ m * r ^ m * ρ⁻¹ ^ m) := by rw [hpow_sub]; ring
      _ = (v * r⁻¹ ^ M) * (r / q) ^ m := by rw [h1]
  calc (1 : ℝ)
      = (v * r⁻¹ ^ M) * (v * r⁻¹ ^ M)⁻¹ := (mul_inv_cancel₀ hvr_pos.ne').symm
    _ ≤ (v * r⁻¹ ^ M) * (r / q) ^ m := mul_le_mul_of_nonneg_left hbound hvr_pos.le
    _ = (ρ / q) ^ m * (v * r ^ (m - M)) * ρ⁻¹ ^ m := hcalc.symm
    _ ≤ a m * (v * r ^ (m - M)) * ρ⁻¹ ^ m := by
        gcongr

/-- **Denker–Urbański / Patterson Slowly-Diverging Modification Lemma**:
given a nonnegative real sequence `a` whose `n`-th roots are eventually bounded above with positive
upper limit `ρ = limsup (fun n ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop > 0`, there exists a strictly positive,
nondecreasing, slowly varying sequence `b : ℕ → ℝ` (`b (n + 1) / b n → 1`) such that
`∑' n, a n * b n * t⁻¹ ^ n` converges for every `t > ρ` and diverges at `t = ρ`. -/
theorem exists_slowly_diverging_seq {a : ℕ → ℝ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hρ0 : 0 < ρ)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)))
    (hρ : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop = ρ) :
    ∃ b : ℕ → ℝ,
      (∀ n, 0 < b n) ∧
      Monotone b ∧
      Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) ∧
      (∀ t : ℝ, ρ < t → Summable (fun n : ℕ ↦ a n * b n * t⁻¹ ^ n)) ∧
      ¬ Summable (fun n : ℕ ↦ a n * b n * ρ⁻¹ ^ n) := by
  classical
  by_cases hdiv : ¬ Summable (fun n : ℕ ↦ a n * ρ⁻¹ ^ n)
  · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, monotone_const, ?_, ?_, ?_⟩
    · simp
    · intro t ht
      simpa using summable_mul_pow_inv_of_limsup_lt ha hbd hρ.le (hρ0.trans ht) ht
    · simpa using hdiv
  let r : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  have hr_gt : ∀ k, 1 < r k := fun k ↦ by
    dsimp [r]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)).congr
        fun k ↦ by simp
    simpa [r] using tendsto_const_nhds.add h0
  let state : ℕ → Σ' (_ : ℕ), {v : ℝ // 0 < v} :=
    Nat.rec ⟨0, ⟨1, zero_lt_one⟩⟩ fun k s ↦
      let hstep := exists_step_ge_one ha hρ0 hρ s.1 s.2.2 (hr_gt k)
      let m := Classical.choose hstep
      ⟨m, ⟨s.2.1 * r k ^ (m - s.1), mul_pos s.2.2 (pow_pos (zero_lt_one.trans (hr_gt k)) _)⟩⟩
  let N : ℕ → ℕ := fun k ↦ (state k).1
  let V : ℕ → ℝ := fun k ↦ (state k).2.1
  have hN0 : N 0 = 0 := rfl
  have hV_pos : ∀ k, 0 < V k := fun k ↦ (state k).2.2
  have hN_lt : ∀ k, N k < N (k + 1) := fun k ↦
    (Classical.choose_spec (exists_step_ge_one ha hρ0 hρ (state k).1 (state k).2.2 (hr_gt k))).1
  have hV_succ : ∀ k, V (k + 1) = V k * r k ^ (N (k + 1) - N k) := fun _ ↦ rfl
  have hterm_ge : ∀ k, 1 ≤ a (N (k + 1)) * V (k + 1) * ρ⁻¹ ^ N (k + 1) := fun k ↦
    (Classical.choose_spec (exists_step_ge_one ha hρ0 hρ (state k).1 (state k).2.2 (hr_gt k))).2
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hN_ge : ∀ k, k ≤ N k := fun k ↦ hN_strict.id_le k
  have hidx_ex : ∀ n : ℕ, ∃ k : ℕ, n < N (k + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (hN_ge n) (hN_lt n)⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hidx_ex n)
  have hidx_lt : ∀ n, n < N (idx n + 1) := fun n ↦ Nat.find_spec (hidx_ex n)
  have hidx_ge : ∀ n, N (idx n) ≤ n := fun n ↦ by
    rcases h : idx n with _ | k
    · simp [hN0]
    · exact Nat.le_of_not_lt <|
        Nat.find_min (hidx_ex n) (show k < Nat.find (hidx_ex n) by
          change k < idx n; rw [h]; exact Nat.lt_succ_self k)
  have hidx_eq : ∀ {k n : ℕ}, N k ≤ n → n < N (k + 1) → idx n = k := fun {k n} hkn hnk1 ↦
    le_antisymm (Nat.find_min' (hidx_ex n) hnk1)
      (le_of_not_gt fun hlt ↦ by
        have h1 : N (idx n + 1) ≤ N k := hN_strict.monotone (Nat.succ_le_of_lt hlt)
        have h2 : n < N (idx n + 1) := hidx_lt n
        omega)
  let b : ℕ → ℝ := fun n ↦ V (idx n) * r (idx n) ^ (n - N (idx n))
  have hb_at_N : ∀ k, b (N k) = V k := fun k ↦ by
    have hk : idx (N k) = k := hidx_eq le_rfl (hN_lt k)
    simp [b, hk]
  have hb_pos : ∀ n, 0 < b n := fun n ↦
    mul_pos (hV_pos (idx n)) (pow_pos (zero_lt_one.trans (hr_gt (idx n))) _)
  have hb_step : ∀ n, b (n + 1) = b n * r (idx n) := fun n ↦ by
    set k := idx n with hk_def
    have hkn : N k ≤ n := hidx_ge n
    have hnk1 : n < N (k + 1) := hidx_lt n
    by_cases hlt : n + 1 < N (k + 1)
    · have hk' : idx (n + 1) = k := hidx_eq (hkn.trans (Nat.le_succ n)) hlt
      have hsub : n + 1 - N k = (n - N k) + 1 := Nat.succ_sub hkn
      change V (idx (n + 1)) * r (idx (n + 1)) ^ (n + 1 - N (idx (n + 1))) =
        V (idx n) * r (idx n) ^ (n - N (idx n)) * r k
      rw [hk', ← hk_def, hsub, pow_succ, mul_assoc]
    · have heq : n + 1 = N (k + 1) := by omega
      have hsub : N (k + 1) - N k = (n - N k) + 1 := by omega
      rw [heq, hb_at_N (k + 1), hV_succ k, hsub, pow_succ, ← mul_assoc]
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    rw [hb_step n]
    exact le_mul_of_one_le_right (hb_pos n).le (hr_gt (idx n)).le
  have hratio_eq : ∀ n, b (n + 1) / b n = r (idx n) := fun n ↦ by
    rw [hb_step n, mul_div_cancel_left₀ _ (hb_pos n).ne']
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨N K, fun n hn ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle : N (idx n + 1) ≤ N K := hN_strict.monotone (Nat.succ_le_of_lt hlt)
    have := hidx_lt n
    omega
  have hratio : Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) :=
    (hr_tendsto.comp hidx_tendsto).congr fun n ↦ (hratio_eq n).symm
  have hconv : ∀ t : ℝ, ρ < t → Summable (fun n : ℕ ↦ a n * b n * t⁻¹ ^ n) := fun t ht ↦
    summable_mul_seq_mul_pow_inv ha hbd hρ.le hb_pos hratio hρ0 ht
  have hb_div : ¬ Summable (fun n : ℕ ↦ a n * b n * ρ⁻¹ ^ n) := by
    intro hsum
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
    have hlt := hK (N (K + 1)) (le_trans (Nat.le_succ K) (hN_ge (K + 1)))
    rw [hb_at_N (K + 1)] at hlt
    linarith [hterm_ge K]
  exact ⟨b, hb_pos, hb_mono, hratio, hconv, hb_div⟩

/-- Helper: if `c` is positive and `c n / c (n + 1) → 1`, then `c n / c (n + r) → 1` for every
fixed shift `r : ℕ`. -/
private lemma tendsto_div_shift_add {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    (h1 : Tendsto (fun n : ℕ ↦ c n / c (n + 1)) atTop (𝓝 1)) (r : ℕ) :
    Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1) := by
  induction r with
  | zero =>
    simp [div_self (hc_pos _).ne']
  | succ r ih =>
    have hshift : Tendsto (fun n : ℕ ↦ c (n + r) / c (n + r + 1)) atTop (𝓝 1) :=
      h1.comp (tendsto_add_atTop_nat r)
    simpa [one_mul] using (ih.mul hshift).congr fun n ↦ by
      have hne : c (n + r) ≠ 0 := (hc_pos (n + r)).ne'
      rw [Nat.add_assoc]
      field_simp

/-- **Antitone (Reciprocal) Denker–Urbański / Patterson Modification Lemma**:
under the same hypotheses as `Asymptotics.exists_slowly_diverging_seq`, there exists a strictly
positive antitone sequence `c : ℕ → ℝ` whose fixed-shift ratios `c n / c (n + r)` and
`c (n - r) / c n` all tend to `1`, such that `∑' n, a n / c n * t⁻¹ ^ n` converges for every
`t > ρ`, diverges at `t = ρ`, and tends to `+∞` as `t → ρ⁺`. -/
theorem exists_slowly_diverging_antitone_seq {a : ℕ → ℝ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hρ0 : 0 < ρ)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)))
    (hρ : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop = ρ) :
    ∃ c : ℕ → ℝ,
      (∀ n, 0 < c n) ∧
      Antitone c ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1)) ∧
      (∀ r : ℕ, Tendsto (fun n : ℕ ↦ c (n - r) / c n) atTop (𝓝 1)) ∧
      (∀ t : ℝ, ρ < t → Summable (fun n : ℕ ↦ a n / c n * t⁻¹ ^ n)) ∧
      ¬ Summable (fun n : ℕ ↦ a n / c n * ρ⁻¹ ^ n) ∧
      Tendsto (fun t : ℝ ↦ ∑' n : ℕ, a n / c n * t⁻¹ ^ n) (𝓝[>] ρ) atTop := by
  obtain ⟨b, hb_pos, hb_mono, hratio, hconv, hdiv⟩ :=
    exists_slowly_diverging_seq ha hρ0 hbd hρ
  let c : ℕ → ℝ := fun n ↦ (b n)⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ inv_pos.mpr (hb_pos n)
  have hc_anti : Antitone c := fun i j hij ↦
    inv_anti₀ (hb_pos i) (hb_mono hij)
  have h1 : Tendsto (fun n : ℕ ↦ c n / c (n + 1)) atTop (𝓝 1) :=
    hratio.congr fun n ↦ by
      dsimp [c]
      rw [div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]
  have hadd : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ c n / c (n + r)) atTop (𝓝 1) :=
    tendsto_div_shift_add hc_pos h1
  have hsub : ∀ r : ℕ, Tendsto (fun n : ℕ ↦ c (n - r) / c n) atTop (𝓝 1) := fun r ↦ by
    have hcomp : Tendsto (fun n : ℕ ↦ c (n - r) / c (n - r + r)) atTop (𝓝 1) :=
      (hadd r).comp (tendsto_sub_atTop_nat r)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    rw [Nat.sub_add_cancel hn]
  have hrew : ∀ t n, a n / c n * t⁻¹ ^ n = a n * b n * t⁻¹ ^ n := fun t n ↦ by
    simp [c, div_eq_mul_inv]
  have hconv' : ∀ t : ℝ, ρ < t → Summable (fun n : ℕ ↦ a n / c n * t⁻¹ ^ n) := fun t ht ↦
    (hconv t ht).congr fun n ↦ (hrew t n).symm
  have hdiv' : ¬ Summable (fun n : ℕ ↦ a n / c n * ρ⁻¹ ^ n) := fun hs ↦
    hdiv (hs.congr fun n ↦ hrew ρ n)
  have htend : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, a n / c n * t⁻¹ ^ n) (𝓝[>] ρ) atTop :=
    tendsto_tsum_mul_pow_inv_atTop_of_not_summable
      (a := fun n ↦ a n / c n) (fun n ↦ div_nonneg (ha n) (hc_pos n).le) hρ0 hconv' hdiv'
  exact ⟨c, hc_pos, hc_anti, hadd, hsub, hconv', hdiv', htend⟩

end DenkerUrbanski

section Witnesses

/-- Concrete positive witness for `Asymptotics.exists_slowly_diverging_seq`: the sequence
`a n = 1 / (n + 1 : ℝ) ^ 2` converges at its critical point `ρ = 1` (`∑' n, (n + 1)⁻² < ∞`) and
admits a strictly positive, nondecreasing, slowly varying sequence `b` making `∑' n, a n * b n`
diverge while preserving convergence for every `t > 1`. -/
theorem exists_slowly_diverging_seq_inv_sq :
    Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * (1 : ℝ)⁻¹ ^ n) ∧
    ∃ b : ℕ → ℝ,
      (∀ n, 0 < b n) ∧
      Monotone b ∧
      Tendsto (fun n : ℕ ↦ b (n + 1) / b n) atTop (𝓝 1) ∧
      (∀ t : ℝ, 1 < t → Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * b n * t⁻¹ ^ n)) ∧
      ¬ Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) ^ 2) * b n * (1 : ℝ)⁻¹ ^ n) := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
  have ha : ∀ n, 0 ≤ a n := fun n ↦ by positivity
  have hconv1 : Summable (fun n : ℕ ↦ a n * (1 : ℝ)⁻¹ ^ n) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ (2 : ℕ))) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr hp).congr fun n ↦ by
      simp [a]
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) :=
    isBoundedUnder_rpow_inv_of_le_const ha (C := 1) fun n ↦ by
      dsimp [a]
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith
  have hroot_tendsto : Tendsto (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        have hcomp := h.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        refine hcomp.congr fun n ↦ ?_
        simp
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 1
        have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hinv
        refine hadd.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      simpa using (h1.mul h2).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp)
    have harg : Tendsto (fun n : ℕ ↦ -2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using hlog.const_mul (-2 : ℝ)
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (Real.log ((n : ℝ) + 1) / (n : ℝ))))
        atTop (𝓝 1) := by
      have h0 : Tendsto (Real.exp ∘ fun n : ℕ ↦ -2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
          atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp harg
      simpa only [Function.comp_def, Real.exp_zero] using h0
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    dsimp [a]
    rw [one_div, Real.inv_rpow (sq_nonneg _), ← Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul hpos.le,
      Real.rpow_def_of_pos hpos]
    congr 1
    ring
  have hlim : limsup (fun n : ℕ ↦ (a n) ^ ((n : ℝ)⁻¹)) atTop = 1 :=
    hroot_tendsto.limsup_eq
  exact ⟨hconv1, exists_slowly_diverging_seq ha zero_lt_one hbd hlim⟩

/-- Sharpness witness showing that positivity `0 < ρ` is necessary in
`Asymptotics.exists_slowly_diverging_seq`: for the identically zero sequence `a = 0` (whose upper
root limit is `0`), no real sequence `b` can make `∑' n, a n * b n * 0⁻¹ ^ n` diverge. -/
theorem not_exists_diverging_seq_zero :
    limsup (fun n : ℕ ↦ ((0 : ℝ)) ^ ((n : ℝ)⁻¹)) atTop = 0 ∧
    ¬ ∃ b : ℕ → ℝ, ¬ Summable (fun n : ℕ ↦ (0 : ℝ) * b n * (0 : ℝ)⁻¹ ^ n) := by
  refine ⟨?_, ?_⟩
  · have htend : Tendsto (fun n : ℕ ↦ ((0 : ℝ)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hne : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      exact (Real.zero_rpow hne).symm
    exact htend.limsup_eq
  · rintro ⟨b, hb⟩
    exact hb (by simp)

end Witnesses

end Asymptotics
