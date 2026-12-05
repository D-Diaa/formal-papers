module

public import PaperLib.NumberTheory.Farey.Sequence
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi

import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Mertens, Odd Mertens, and Farey Exponential Sum Equivalences for RH and QRH

This module formalizes the classical Littlewood (1912) equivalence between the Quasi-Riemann
Hypothesis $\mathrm{QRH}(\beta)$ (`QuasiRiemannHypothesis β`), the classical Riemann Hypothesis
(`RiemannHypothesis` at $\beta = 1/2$), power-saving bounds on the Mertens summatory Möbius
function $M(n) = \sum_{k=1}^n \mu(k)$ (`moebiusSum`) and odd Mertens function
$M_{\mathrm{odd}}(n) = \sum_{1 \le k \le n,\, k \text{ odd}} \mu(k)$ (`oddMoebiusSum`), and the
Farey exponential sum $\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r}$ over
`Rat.fareyFinset Q \ {0}`:

- **Mertens and odd Mertens functions (`moebiusSum`, `oddMoebiusSum`)**: definitions, small-value
  evaluations at $0, 1, 2$, step recurrence `moebiusSum_succ`, and unconditional linear bounds
  `abs_moebiusSum_le` and `abs_oddMoebiusSum_le`;
- **Parity decomposition and asymptotic equivalence**: exact parity identity
  `moebiusSum_eq_oddMoebiusSum_sub`
  ($M(n) = M_{\mathrm{odd}}(n) - M_{\mathrm{odd}}(\lfloor n/2 \rfloor)$), dyadic telescoping
  `oddMoebiusSum_eq_sum_moebiusSum_div_pow`, and Big-$O$ equivalence
  `moebiusSum_isBigO_iff_oddMoebiusSum_isBigO` for every real exponent $\alpha > 0$;
- **Ramanujan coprime exponential sum and Farey exponential sum**: `sum_coprime_exp_two_pi_I_div`
  ($\sum_{1 \le k \le q,\, \gcd(k, q) = 1} e^{2\pi i k / q} = \mu(q)$ for $q \ge 1$) and
  `sum_fareyFinset_sdiff_zero_exp`
  ($\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} = M(Q)$ for all $Q \in \mathbb{N}$),
  plus `sum_fareyFinset_exp` for $Q \ge 1$;
- **Forward analytic direction (`quasiRiemannHypothesis_of_moebiusSum_isBigO`)**: partial summation
  via `TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO` and analytic continuation of
  $(s - 1)\zeta(s) G(s) = s - 1$ (`riemannZeta₁`) across $s = 1$ show that
  $M(n) = O_\varepsilon(n^{\beta + \varepsilon})$ for all $\varepsilon > 0$ implies
  `QuasiRiemannHypothesis β` for every $\beta \in \mathbb{R}$;
- **Reverse analytic direction (`QuasiRiemannHypothesis.moebiusSum_isBigO`)**: under
  `QuasiRiemannHypothesis β`, constructing a holomorphic branch of $\log \zeta(s)$ on the simply
  connected zero-free quadrant $\{\mathrm{Re}(s) > \beta,\, \mathrm{Im}(s) > 1\}$ via
  `TauCeti.exists_differentiableOn_eqOn_exp_comp`, applying `Complex.borelCaratheodory` and
  Hadamard's three-circles interpolation to establish `exists_norm_inv_riemannZeta_le_on_strip`
  ($|\zeta(s)|^{-1} = O(|t|^\eta)$), and shifting `TauCeti.norm_truncatedPerron_LSeries_sub_sum_le`
  at $x = N + \frac{1}{2}$, $c = 2$, $T = x^3$ to $\mathrm{Re}(s) = \beta + \varepsilon / 2$ via
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn` on
  $(s - 1)\,\zeta_1(s)^{-1}\,x^s / s$ yields $M(n) = O_\varepsilon(n^{\beta + \varepsilon})$;
- **Full equivalences, unconditional base cases, and sharpness witnesses**:
  `quasiRiemannHypothesis_iff_moebiusSum_isBigO`, `quasiRiemannHypothesis_iff_oddMoebiusSum_isBigO`,
  `quasiRiemannHypothesis_iff_fareyExpSum_isBigO`, `riemannHypothesis_iff_moebiusSum_isBigO`,
  `riemannHypothesis_iff_oddMoebiusSum_isBigO`, `riemannHypothesis_iff_fareyExpSum_isBigO`,
  unconditional $O(n)$ bounds, and unconditional refutations for every $\alpha < 1/2$.

## Main declarations

- `moebiusSum`, `moebiusSum_def`, `oddMoebiusSum`, `oddMoebiusSum_def`
- `moebiusSum_zero`, `moebiusSum_one`, `moebiusSum_two`, `moebiusSum_succ`,
  `oddMoebiusSum_zero`, `oddMoebiusSum_one`, `oddMoebiusSum_two`,
  `abs_moebiusSum_le`, `abs_oddMoebiusSum_le`
- `moebiusSum_eq_oddMoebiusSum_sub`, `oddMoebiusSum_eq_sum_moebiusSum_div_pow`,
  `moebiusSum_isBigO_iff_oddMoebiusSum_isBigO`
- `sum_coprime_exp_two_pi_I_div`, `sum_fareyFinset_sdiff_zero_exp`, `sum_fareyFinset_exp`
- `exists_norm_inv_riemannZeta_le_on_strip`, `quasiRiemannHypothesis_of_moebiusSum_isBigO`,
  `QuasiRiemannHypothesis.moebiusSum_isBigO`, `QuasiRiemannHypothesis.oddMoebiusSum_isBigO`,
  `QuasiRiemannHypothesis.fareyExpSum_isBigO`
- `quasiRiemannHypothesis_iff_moebiusSum_isBigO`, `quasiRiemannHypothesis_iff_oddMoebiusSum_isBigO`,
  `quasiRiemannHypothesis_iff_fareyExpSum_isBigO`, `RiemannHypothesis.moebiusSum_isBigO`,
  `RiemannHypothesis.oddMoebiusSum_isBigO`, `RiemannHypothesis.fareyExpSum_isBigO`,
  `riemannHypothesis_iff_moebiusSum_isBigO`, `riemannHypothesis_iff_oddMoebiusSum_isBigO`,
  `riemannHypothesis_iff_fareyExpSum_isBigO`
- `moebiusSum_isBigO_one`, `oddMoebiusSum_isBigO_one`, `fareyExpSum_isBigO_one`,
  `not_moebiusSum_isBigO_of_lt_half`, `not_oddMoebiusSum_isBigO_of_lt_half`,
  `not_fareyExpSum_isBigO_of_lt_half`
-/

public section

open Complex Real Filter Finset Set Asymptotics MeasureTheory
open scoped Topology ArithmeticFunction.Moebius LSeries.notation

/-! ### 1. Mertens and Odd Mertens Functions -/

/-- The **Mertens function** $M(n) = \sum_{k=1}^n \mu(k)$ summing the Möbius function over
$\{1, \dots, n\}$ (with $M(0) = 0$). -/
@[expose] def moebiusSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

/-- Definitional unfolding of `moebiusSum`. -/
lemma moebiusSum_def (n : ℕ) :
    moebiusSum n = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k :=
  rfl

/-- The **odd Mertens function**
$M_{\mathrm{odd}}(n) = \sum_{1 \le k \le n,\, k \text{ odd}} \mu(k)$ summing the Möbius function
over odd integers in $\{1, \dots, n\}$ (with $M_{\mathrm{odd}}(0) = 0$). -/
@[expose] def oddMoebiusSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 n).filter Odd, ArithmeticFunction.moebius k

/-- Definitional unfolding of `oddMoebiusSum`. -/
lemma oddMoebiusSum_def (n : ℕ) :
    oddMoebiusSum n = ∑ k ∈ (Finset.Icc 1 n).filter Odd, ArithmeticFunction.moebius k :=
  rfl

/-- At $n = 0$, $M(0) = 0$. -/
@[simp, grind =]
theorem moebiusSum_zero : moebiusSum 0 = 0 := by simp [moebiusSum_def]

/-- Step recurrence $M(n + 1) = M(n) + \mu(n + 1)$ for every $n \in \mathbb{N}$. -/
theorem moebiusSum_succ (n : ℕ) :
    moebiusSum (n + 1) = moebiusSum n + ArithmeticFunction.moebius (n + 1) := by
  rw [moebiusSum_def, moebiusSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- At $n = 1$, $M(1) = 1$. -/
@[simp, grind =]
theorem moebiusSum_one : moebiusSum 1 = 1 := by
  rw [moebiusSum_succ 0, moebiusSum_zero, zero_add, ArithmeticFunction.moebius_apply_one]

/-- At $n = 2$, $M(2) = 0$. -/
@[simp, grind =]
theorem moebiusSum_two : moebiusSum 2 = 0 := by
  rw [moebiusSum_succ 1, moebiusSum_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two]; ring

/-- At $n = 0$, $M_{\mathrm{odd}}(0) = 0$. -/
@[simp, grind =]
theorem oddMoebiusSum_zero : oddMoebiusSum 0 = 0 := by simp [oddMoebiusSum_def]

/-- At $n = 1$, $M_{\mathrm{odd}}(1) = 1$. -/
@[simp, grind =]
theorem oddMoebiusSum_one : oddMoebiusSum 1 = 1 := by
  have h1 : (Finset.Icc 1 1).filter Odd = {1} := by decide
  rw [oddMoebiusSum_def, h1, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

/-- At $n = 2$, $M_{\mathrm{odd}}(2) = 1$. -/
@[simp, grind =]
theorem oddMoebiusSum_two : oddMoebiusSum 2 = 1 := by
  have h2 : (Finset.Icc 1 2).filter Odd = {1} := by decide
  rw [oddMoebiusSum_def, h2, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

/-- Trivial linear bound $|M(n)| \le n$ for every $n \in \mathbb{N}$. -/
theorem abs_moebiusSum_le (n : ℕ) : |moebiusSum n| ≤ (n : ℤ) := by
  rw [moebiusSum_def]
  calc |∑ k ∈ Finset.Icc 1 n, μ k|
      ≤ ∑ k ∈ Finset.Icc 1 n, |μ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℤ) :=
        Finset.sum_le_sum fun _ _ ↦ ArithmeticFunction.abs_moebius_le_one
    _ = ((Finset.Icc 1 n).card : ℤ) := by simp
    _ ≤ (n : ℤ) := by rw [Nat.card_Icc]; omega

/-- Trivial linear bound $|M_{\mathrm{odd}}(n)| \le n$ for every $n \in \mathbb{N}$. -/
theorem abs_oddMoebiusSum_le (n : ℕ) : |oddMoebiusSum n| ≤ (n : ℤ) := by
  rw [oddMoebiusSum_def]
  calc |∑ k ∈ (Finset.Icc 1 n).filter Odd, μ k|
      ≤ ∑ k ∈ (Finset.Icc 1 n).filter Odd, |μ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ (Finset.Icc 1 n).filter Odd, (1 : ℤ) :=
        Finset.sum_le_sum fun _ _ ↦ ArithmeticFunction.abs_moebius_le_one
    _ = (((Finset.Icc 1 n).filter Odd).card : ℤ) := by simp
    _ ≤ ((Finset.Icc 1 n).card : ℤ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    _ ≤ (n : ℤ) := by rw [Nat.card_Icc]; omega

/-! ### 2. Parity Decomposition and Asymptotic Equivalence -/

private lemma moebius_two_mul (m : ℕ) : μ (2 * m) = if Odd m then -μ m else 0 := by
  split_ifs with hm
  · have hcop : Nat.Coprime 2 m :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]; ring
  · obtain ⟨j, rfl⟩ := (even_iff_exists_two_nsmul m).mp (Nat.not_odd_iff_even.mp hm)
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hsq ↦ ?_
    have hu : IsUnit 2 := hsq 2 ⟨j, by rw [two_nsmul]; ring⟩
    simp at hu

/-- **Parity decomposition of the Mertens function**: for every $n \in \mathbb{N}$,
$M(n) = M_{\mathrm{odd}}(n) - M_{\mathrm{odd}}(\lfloor n / 2 \rfloor)$. -/
theorem moebiusSum_eq_oddMoebiusSum_sub (n : ℕ) :
    moebiusSum n = oddMoebiusSum n - oddMoebiusSum (n / 2) := by
  rw [moebiusSum_def, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Odd,
    ← oddMoebiusSum_def]
  have heven : (Finset.Icc 1 n).filter (fun k ↦ ¬ Odd k) =
      (Finset.Icc 1 (n / 2)).image (2 * ·) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.not_odd_iff_even]
    refine ⟨fun ⟨⟨hk1, hkn⟩, hev⟩ ↦ ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := hev.exists_two_nsmul
      simp only [two_nsmul] at hk1 hkn ⊢
      exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, even_two_mul m⟩
  rw [heven, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  simp_rw [moebius_two_mul]
  rw [← Finset.sum_filter, Finset.sum_neg_distrib, ← oddMoebiusSum_def, sub_eq_add_neg]

/-- **Dyadic telescoping expansion of the odd Mertens function**: for every $n \in \mathbb{N}$,
$M_{\mathrm{odd}}(n) = \sum_{k=0}^{\lfloor \log_2 n \rfloor} M(\lfloor n / 2^k \rfloor)$. -/
theorem oddMoebiusSum_eq_sum_moebiusSum_div_pow (n : ℕ) :
    oddMoebiusSum n = ∑ k ∈ Finset.range (Nat.log 2 n + 1), moebiusSum (n / 2 ^ k) := by
  have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K, moebiusSum (n / 2 ^ k) =
      oddMoebiusSum n - oddMoebiusSum (n / 2 ^ K) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, moebiusSum_eq_oddMoebiusSum_sub (n / 2 ^ K),
        Nat.div_div_eq_div_mul, ← pow_succ]; ring
  rw [htel (Nat.log 2 n + 1),
    Nat.div_eq_zero_iff.mpr (Or.inr (Nat.lt_pow_succ_log_self one_lt_two n)),
    oddMoebiusSum_zero, sub_zero]

private lemma exists_global_bound_of_isBigO {f : ℕ → ℤ} {α : ℝ} (hα : 0 < α)
    (hf0 : f 0 = 0) (hf_le : ∀ m : ℕ, |f m| ≤ (m : ℤ))
    (hO : (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, |(f m : ℝ)| ≤ C * (m : ℝ) ^ α := by
  obtain ⟨c, hc_pos, hc⟩ := hO.exists_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hc.bound
  refine ⟨max c (N₀ : ℝ) + 1, by positivity, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [hf0, Real.zero_rpow hα.ne']
  · by_cases hm : N₀ ≤ m
    · have hb := hN₀ m hm
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        ((le_max_left c (N₀ : ℝ)).trans (by linarith)) (by positivity))
    · push Not at hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast hm_pos) hα.le
      have habs : |(f m : ℝ)| ≤ max c (N₀ : ℝ) + 1 := by
        have h1 : |(f m : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hf_le m
        have h2 : (m : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hm.le
        linarith [le_max_right c (N₀ : ℝ)]
      exact habs.trans (le_mul_of_one_le_right (by positivity) hm1)

/-- **Asymptotic equivalence of $M$ and $M_{\mathrm{odd}}$**: for every real exponent $\alpha > 0$,
$M(n) = O(n^\alpha)$ as $n \to \infty$ if and only if $M_{\mathrm{odd}}(n) = O(n^\alpha)$ as
$n \to \infty$. -/
theorem moebiusSum_isBigO_iff_oddMoebiusSum_isBigO {α : ℝ} (hα : 0 < α) :
    ((fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) ↔
      ((fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) := by
  constructor
  · intro hM
    obtain ⟨C, hC_pos, hC⟩ :=
      exists_global_bound_of_isBigO hα moebiusSum_zero abs_moebiusSum_le hM
    set r : ℝ := (2 : ℝ) ^ (-α)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two (-α)
    have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
    refine Asymptotics.IsBigO.of_bound (C / (1 - r)) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      oddMoebiusSum_eq_sum_moebiusSum_div_pow, Int.cast_sum]
    have hterm : ∀ k : ℕ, |(moebiusSum (n / 2 ^ k) : ℝ)| ≤ C * (n : ℝ) ^ α * r ^ k := fun k ↦ by
      have hdiv : ((n / 2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) * (2 : ℝ)⁻¹ ^ k := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self n (2 ^ k)
      have hrk : ((2 : ℝ)⁻¹ ^ k) ^ α = r ^ k := by
        rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k, ← Real.rpow_mul (by positivity),
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
          show -((k : ℝ) * α) = -α * (k : ℝ) by ring, Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc |(moebiusSum (n / 2 ^ k) : ℝ)|
          ≤ C * ((n / 2 ^ k : ℕ) : ℝ) ^ α := hC (n / 2 ^ k)
        _ ≤ C * ((n : ℝ) * (2 : ℝ)⁻¹ ^ k) ^ α := by gcongr
        _ = C * (n : ℝ) ^ α * r ^ k := by
            rw [Real.mul_rpow (Nat.cast_nonneg n) (by positivity), hrk]; ring
    have hgeom : ∑ k ∈ Finset.range (Nat.log 2 n + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne,
        show (r ^ (Nat.log 2 n + 1) - 1) / (r - 1) = (1 - r ^ (Nat.log 2 n + 1)) / (1 - r) by
          have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
          have : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
          field_simp; ring]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le _)) (by linarith)
    calc |∑ k ∈ Finset.range (Nat.log 2 n + 1), (moebiusSum (n / 2 ^ k) : ℝ)|
        ≤ ∑ k ∈ Finset.range (Nat.log 2 n + 1), C * (n : ℝ) ^ α * r ^ k :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
      _ = C * (n : ℝ) ^ α * ∑ k ∈ Finset.range (Nat.log 2 n + 1), r ^ k := by rw [← Finset.mul_sum]
      _ ≤ C / (1 - r) * (n : ℝ) ^ α := by
          have := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ C * (n : ℝ) ^ α)
          linarith [show C * (n : ℝ) ^ α * (1 / (1 - r)) = C / (1 - r) * (n : ℝ) ^ α by ring]
  · intro hOdd
    obtain ⟨C, hC_pos, hC⟩ :=
      exists_global_bound_of_isBigO hα oddMoebiusSum_zero abs_oddMoebiusSum_le hOdd
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
      moebiusSum_eq_oddMoebiusSum_sub, Int.cast_sub]
    have hdiv_le : ((n / 2 : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self n 2) hα.le
    calc |(oddMoebiusSum n : ℝ) - (oddMoebiusSum (n / 2) : ℝ)|
        ≤ C * (n : ℝ) ^ α + C * ((n / 2 : ℕ) : ℝ) ^ α :=
          (abs_sub _ _).trans (add_le_add (hC n) (hC (n / 2)))
      _ ≤ 2 * C * (n : ℝ) ^ α := by linarith [mul_le_mul_of_nonneg_left hdiv_le hC_pos.le]

/-! ### 3. Ramanujan Coprime Sum and Farey Exponential Sum -/

/-- **Ramanujan coprime exponential sum identity**: for every integer $q \ge 1$,
$\sum_{1 \le k \le q,\, \gcd(k, q) = 1} e^{2\pi i k / q} = \mu(q)$. -/
theorem sum_coprime_exp_two_pi_I_div {q : ℕ} (hq : 1 ≤ q) :
    ∑ k ∈ (Finset.Icc 1 q).filter (fun k ↦ Nat.Coprime k q),
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (q : ℂ))) =
      (ArithmeticFunction.moebius q : ℂ) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have h1 : (Finset.Icc 1 1).filter (fun k ↦ Nat.Coprime k 1) = {1} := by decide
    rw [h1, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
    simp [Complex.exp_two_pi_mul_I]
  · have : NeZero q := ⟨(zero_lt_one.trans hq2).ne'⟩
    have hset : (Finset.Icc 1 q).filter (fun k ↦ Nat.Coprime k q) =
        (Finset.range q).filter (fun k ↦ Nat.Coprime k q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      refine ⟨fun ⟨⟨_, hkq⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hkq, hcop⟩ ↦ ⟨⟨?_, hkq.le⟩, hcop⟩⟩
      · rcases eq_or_lt_of_le hkq with rfl | hlt
        · rw [Nat.coprime_self] at hcop; omega
        · exact hlt
      · rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hcop; omega
        · exact hpos
    rw [hset, ← ZMod.ramanujanSum_one q, ZMod.ramanujanSum_eq_sum_coprime]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hchar : ZMod.stdAddChar ((1 : ZMod q) * (k : ZMod q)) =
        ZMod.stdAddChar ((k : ℤ) : ZMod q) := by simp
    rw [hchar, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring

/-- **Farey exponential sum identity**: for every order $Q \in \mathbb{N}$, summing
$e^{2\pi i r}$ over the nonzero Farey fractions `Rat.fareyFinset Q \ {0}` evaluates to the
Mertens function $M(Q)$. -/
theorem sum_fareyFinset_sdiff_zero_exp (Q : ℕ) :
    ∑ r ∈ Rat.fareyFinset Q \ {0}, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
      (moebiusSum Q : ℂ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Rat.fareyFinset Q \ {0}) (t := Finset.Icc 1 Q)
    (g := Rat.den) (fun r hr ↦ by
      rw [Finset.mem_sdiff, Rat.mem_fareyFinset] at hr
      exact Finset.mem_Icc.mpr ⟨r.den_pos, hr.1.2⟩), moebiusSum_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
  rw [← sum_coprime_exp_two_pi_I_div hq1]
  symm
  refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℚ) / (q : ℚ))
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ heq ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ by push_cast; rfl)
  · rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hq_posQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
    have hpos : (0 : ℚ) < (k : ℚ) / (q : ℚ) := div_pos (by exact_mod_cast hk.1.1) hq_posQ
    have hle1 : (k : ℚ) / (q : ℚ) ≤ 1 := (div_le_one hq_posQ).mpr (by exact_mod_cast hk.1.2)
    have hden : ((k : ℚ) / (q : ℚ)).den = q := Int.ofNat_inj.mp <| by
      simpa using Rat.den_div_eq_of_coprime (a := (k : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq1)
        (by simpa [Int.natAbs_natCast] using hk.2)
    rw [Finset.mem_filter, Finset.mem_sdiff, Rat.mem_fareyFinset, Finset.mem_singleton]
    exact ⟨⟨⟨⟨hpos.le, hle1⟩, hden.trans_le hqQ⟩, hpos.ne'⟩, hden⟩
  · exact Nat.cast_injective
      ((div_left_inj₀ (by exact_mod_cast (zero_lt_one.trans_le hq1).ne')).mp heq)
  · rw [Finset.mem_filter, Finset.mem_sdiff, Rat.mem_fareyFinset, Finset.mem_singleton] at hr
    rcases hr with ⟨⟨⟨⟨hr0, hr1⟩, -⟩, hr_ne0⟩, hrden⟩
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_ne0)
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
    have hnum_le : r.num ≤ (q : ℤ) := by
      have hQ : (r.num : ℚ) ≤ (r.den : ℚ) := by
        rwa [← r.num_div_den, div_le_one (Nat.cast_pos.mpr r.den_pos)] at hr1
      rw [← hrden]; exact_mod_cast hQ
    refine ⟨r.num.natAbs, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · rw [← hrden]; exact r.reduced
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le, ← hrden, r.num_div_den]

/-- For every order $Q \ge 1$, summing $e^{2\pi i r}$ over the full closed Farey set
`Rat.fareyFinset Q` equals $1 + M(Q)$. -/
theorem sum_fareyFinset_exp {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ r ∈ Rat.fareyFinset Q, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) =
      1 + (moebiusSum Q : ℂ) := by
  have h0 : (0 : ℚ) ∈ Rat.fareyFinset Q := Rat.zero_mem_fareyFinset hQ
  rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase _ _),
    ← Finset.sdiff_singleton_eq_erase, sum_fareyFinset_sdiff_zero_exp]
  simp

/-! ### 4. Forward Analytic Direction: Power-Saving Bounds on $M$ Imply $\mathrm{QRH}(\beta)$ -/

/-- **Forward Littlewood–Mertens theorem**: if $M(n) = O_\varepsilon(n^{\beta + \varepsilon})$ as
$n \to \infty$ for every $\varepsilon > 0$, then `QuasiRiemannHypothesis β` holds. -/
theorem quasiRiemannHypothesis_of_moebiusSum_isBigO {β : ℝ}
    (hM : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β + ε))) :
    QuasiRiemannHypothesis β := by
  rw [quasiRiemannHypothesis_iff]
  intro s hs0 hs1 hζ
  by_contra! hgt
  set ε : ℝ := (s.re - β) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set r : ℝ := β + ε
  have hrs : r < s.re := by dsimp only [r, ε]; linarith
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs1; linarith
  have hO_complex : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ r) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hM ε hε)
    refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun n hn ↦ ?_⟩
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k = (moebiusSum n : ℂ) := by
      rw [moebiusSum_def, Int.cast_sum]
    rwa [hsum_eq, ← Complex.ofReal_intCast, Complex.norm_real]
  have hO₀ : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ max r 0) := by
    refine hO_complex.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left r 0)
  set G : ℂ → ℂ := fun z ↦ z * ∫ t in Set.Ioi (1 : ℝ),
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (↗μ : ℕ → ℂ) k) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | r < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_an : AnalyticOnNhd ℂ (fun z ↦ riemannZeta₁ z * G z) {z : ℂ | r < z.re} :=
    (differentiable_riemannZeta₁.differentiableOn.mul
      (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO _ hO_complex)).analyticOnNhd hopen
  have hId_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z - 1) {z : ℂ | r < z.re} :=
    (differentiableOn_id.sub_const 1).analyticOnNhd hopen
  set z₀ : ℂ := ((max 2 (r + 1) : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ {z : ℂ | r < z.re} := by
    simp only [z₀, Set.mem_ofPred_eq, ofReal_re]; linarith [le_max_right (2 : ℝ) (r + 1)]
  have heq : (fun z ↦ riemannZeta₁ z * G z) =ᶠ[𝓝 z₀] (fun z : ℂ ↦ z - 1) := by
    have hnhds : {z : ℂ | max 1 (max r 0) < z.re} ∈ 𝓝 z₀ := by
      refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
      simp only [z₀, Set.mem_ofPred_eq, ofReal_re]
      exact max_lt (lt_of_lt_of_le one_lt_two (le_max_left _ _))
        (max_lt (lt_of_lt_of_le (by linarith) (le_max_right _ _))
          (lt_of_lt_of_le zero_lt_two (le_max_left _ _)))
    filter_upwards [hnhds] with z hz
    have hz1 : 1 < z.re := (le_max_left 1 (max r 0)).trans_lt hz
    have hzr0 : max r 0 < z.re := (le_max_right 1 (max r 0)).trans_lt hz
    have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz1; linarith
    have hG_eq : G z = LSeries ↗μ z :=
      (LSeries_eq_mul_integral _ (le_max_right r 0) hzr0
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz1) hO₀).symm
    have hmul : riemannZeta z * LSeries ↗μ z = 1 := by
      rw [← LSeries_one_eq_riemannZeta hz1]
      exact LSeries_one_mul_Lseries_moebius hz1
    have hz₁_eq : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1]; field_simp [sub_ne_zero.mpr hz_ne1]
    rw [hG_eq, hz₁_eq, mul_assoc, hmul, mul_one]
  have hid_s : riemannZeta₁ s * G s = s - 1 :=
    hG_an.eqOn_of_preconnected_of_eventuallyEq hId_an (convex_halfSpace_re_gt r).isPreconnected
      hz₀_mem heq hrs
  have hs₁_zero : riemannZeta₁ s = 0 := by
    have h := riemannZeta_eq_inv_sub_mul hs_ne1
    rw [hζ] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (sub_ne_zero.mpr hs_ne1))
  rw [hs₁_zero, zero_mul] at hid_s
  exact sub_ne_zero.mpr hs_ne1 hid_s.symm

/-! ### 5. Reverse Analytic Direction: Littlewood Strip Bound and Perron Contour Shift -/

private lemma re_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp

private lemma im_ofReal_add_mul_I (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp

private lemma norm_moebius_coe_le_one (n : ℕ) : ‖(↗μ : ℕ → ℂ) n‖ ≤ 1 := by
  change ‖(μ n : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

private lemma norm_riemannZeta_sub_one_le {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - 1‖ ≤ 1 / (s.re - 1) := by
  have hsum_re := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le]
  have hsum_c : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (by simpa only [hterm] using hsum_re.summable)
  have hzeta : riemannZeta s - 1 = ∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, hsum_c.tsum_eq_zero_add]; simp
  have hshift : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) := by
    simpa only [hterm] using (summable_nat_add_iff 1).mpr hsum_re.summable
  rw [hzeta]
  refine (norm_tsum_le_tsum_norm hshift).trans ?_
  rw [tsum_congr fun n ↦ hterm (n + 1)]
  have h1 : 1 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) = (riemannZeta (s.re : ℂ)).re := by
    have ht := hsum_re.tsum_eq
    rw [hsum_re.summable.tsum_eq_zero_add] at ht
    simpa using ht
  have h2 : (riemannZeta (s.re : ℂ)).re ≤ 1 + 1 / (s.re - 1) :=
    (Complex.re_le_norm _).trans (RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs))
  linarith

private lemma riemannZeta_mem_slitPlane_and_norm_log_le_six {s : ℂ} (hs : 5 / 2 ≤ s.re) :
    riemannZeta s ∈ Complex.slitPlane ∧ ‖Complex.log (riemannZeta s)‖ ≤ 6 := by
  have hsub : ‖riemannZeta s - 1‖ ≤ 2 / 3 :=
    (norm_riemannZeta_sub_one_le (by linarith)).trans
      ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have hre_ge : 1 / 3 ≤ (riemannZeta s).re := by
    have hlo := (abs_le.mp (Complex.abs_re_le_norm (riemannZeta s - 1))).1
    simp only [sub_re, one_re] at hlo; linarith
  have hnorm_lo : 1 / 3 ≤ ‖riemannZeta s‖ :=
    hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hnorm_hi : ‖riemannZeta s‖ ≤ 3 := by
    have htri := norm_le_norm_sub_add (riemannZeta s) 1
    rw [norm_one] at htri; linarith
  have hlog_abs : |Real.log ‖riemannZeta s‖| ≤ 2 := by
    have hlog3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    rw [abs_le]
    refine ⟨?_, (Real.log_le_log (by positivity) hnorm_hi).trans hlog3⟩
    have hinv : -Real.log 3 = Real.log (1 / 3) := by rw [one_div, Real.log_inv]
    linarith [Real.log_le_log (by norm_num) hnorm_lo]
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)), ?_⟩
  rw [Complex.log]
  calc ‖(Real.log ‖riemannZeta s‖ : ℂ) + (riemannZeta s).arg * I‖
      ≤ ‖(Real.log ‖riemannZeta s‖ : ℂ)‖ + ‖((riemannZeta s).arg : ℂ) * I‖ := norm_add_le _ _
    _ = |Real.log ‖riemannZeta s‖| + |(riemannZeta s).arg| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_I, mul_one]
    _ ≤ 2 + Real.pi := add_le_add hlog_abs (Complex.abs_arg_le_pi _)
    _ ≤ 6 := by linarith [Real.pi_le_four]

private lemma hadamard_three_circles_annulus {g : ℂ → ℂ} {s₀ : ℂ} {R R₁ M : ℝ}
    (hR₁_gt1 : 1 < R₁) (hR₁_lt_R : R₁ < R)
    (hg : DifferentiableOn ℂ g (Metric.ball s₀ R))
    (h1 : ∀ z ∈ Metric.closedBall s₀ 1, ‖g z‖ ≤ 6)
    (hR₁ : ∀ z ∈ Metric.closedBall s₀ R₁, ‖g z‖ ≤ M)
    {r : ℝ} (hr : r ∈ Set.Icc 1 R₁) :
    ‖g (s₀ - (r : ℂ))‖ ≤
      6 ^ (1 - Real.log r / Real.log R₁) * M ^ (Real.log r / Real.log R₁) := by
  set u : ℝ := Real.log R₁
  have hu_pos : 0 < u := Real.log_pos hR₁_gt1
  set F : ℂ → ℂ := fun ζ ↦ g (s₀ - Complex.exp ζ)
  have hmaps_R : Set.MapsTo (fun ζ : ℂ ↦ s₀ - Complex.exp ζ)
      {ζ : ℂ | ζ.re < Real.log R} (Metric.ball s₀ R) := fun ζ hζ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    exact (Real.exp_lt_exp.mpr hζ).trans_eq (Real.exp_log (by linarith))
  have hF_diff_open : DifferentiableOn ℂ F {ζ : ℂ | ζ.re < Real.log R} :=
    hg.comp ((differentiableOn_const s₀).sub Complex.differentiable_exp.differentiableOn) hmaps_R
  have hsub_cl : Complex.HadamardThreeLines.verticalClosedStrip 0 u ⊆
      {ζ : ℂ | ζ.re < Real.log R} := fun _ hζ ↦
    hζ.2.trans_lt (Real.log_lt_log (by linarith) hR₁_lt_R)
  have hd : DiffContOnCl ℂ F (Complex.HadamardThreeLines.verticalStrip 0 u) :=
    ⟨hF_diff_open.mono ((Set.preimage_mono Set.Ioo_subset_Icc_self).trans hsub_cl),
      (hF_diff_open.mono hsub_cl).continuousOn.mono
        (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re))⟩
  have hmaps_R₁ : ∀ ζ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 u,
      s₀ - Complex.exp ζ ∈ Metric.closedBall s₀ R₁ := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    exact (Real.exp_le_exp.mpr hζ.2).trans_eq (Real.exp_log (by linarith))
  have hB : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 u) :=
    ⟨M, by rintro _ ⟨ζ, hζ, rfl⟩; exact hR₁ _ (hmaps_R₁ ζ hζ)⟩
  have ha : ∀ ζ ∈ Complex.re ⁻¹' {0}, ‖F ζ‖ ≤ 6 := fun ζ hζ ↦ h1 _ <| by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp,
      Set.mem_preimage.mp hζ, Real.exp_zero]
  have hb : ∀ ζ ∈ Complex.re ⁻¹' {u}, ‖F ζ‖ ≤ M := fun ζ hζ ↦ hR₁ _ <| by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_exp,
      Set.mem_preimage.mp hζ, Real.exp_log (by linarith)]
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have hz_mem : (Real.log r : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 u := by
    change 0 ≤ (Real.log r : ℂ).re ∧ (Real.log r : ℂ).re ≤ u
    simp only [ofReal_re, u]
    exact ⟨Real.log_nonneg hr.1, Real.log_le_log hr_pos hr.2⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hu_pos
    hz_mem hd hB ha hb
  have hF_eval : F (Real.log r : ℂ) = g (s₀ - (r : ℂ)) := by
    dsimp only [F]; rw [← Complex.ofReal_exp, Real.exp_log hr_pos]
  simpa only [hF_eval, ofReal_re, sub_zero, u] using h3

/-- **Littlewood's vertical half-plane bound for $1/\zeta(s)$ under $\mathrm{QRH}(\beta)$**:
assuming `QuasiRiemannHypothesis β`, for every $\sigma_1 > \beta$ and $\eta > 0$, there exist
$T_0 \ge 2$ and $C > 0$ such that $\|\zeta(s)^{-1}\| \le C\,|\mathrm{Im}(s)|^\eta$ for all
$s \in \mathbb{C}$ with $\sigma_1 \le \mathrm{Re}(s)$ and $|\mathrm{Im}(s)| \ge T_0$. -/
theorem exists_norm_inv_riemannZeta_le_on_strip {β σ₁ η : ℝ}
    (hQRH : QuasiRiemannHypothesis β) (hσ₁ : β < σ₁) (hη : 0 < η) :
    ∃ T₀ C : ℝ, 2 ≤ T₀ ∧ 0 < C ∧ ∀ s : ℂ, σ₁ ≤ s.re → T₀ ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ C * |s.im| ^ η := by
  by_cases hσ₁_gt1 : 1 < σ₁
  · set C₀ : ℝ := 1 + 1 / (σ₁ - 1)
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    refine ⟨2, C₀, le_rfl, hC₀_pos, fun s hs_lo hs_im ↦ ?_⟩
    have hs1 : 1 < s.re := hσ₁_gt1.trans_le hs_lo
    have hmul : riemannZeta s * LSeries ↗μ s = 1 := by
      rw [← LSeries_one_eq_riemannZeta hs1]
      exact LSeries_one_mul_Lseries_moebius hs1
    have hsum_σ₁ : LSeriesSummable (1 : ℕ → ℂ) (σ₁ : ℂ) :=
      LSeriesSummable_one_iff.mpr (by simpa using hσ₁_gt1)
    have hsum_μ : LSeriesSummable ↗μ s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1
    have hnorm_L : ‖LSeries ↗μ s‖ ≤ C₀ := by
      calc ‖LSeries ↗μ s‖
          ≤ ∑' n : ℕ, ‖LSeries.term ↗μ s n‖ := norm_tsum_le_tsum_norm hsum_μ.norm
        _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (σ₁ : ℂ) n‖ := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_μ.norm hsum_σ₁.norm
            rcases eq_or_ne n 0 with rfl | hn0
            · simp
            · rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn0, ite_eq_right hn0]
              simp only [Pi.one_apply, norm_one]
              exact div_le_div₀ zero_le_one (norm_moebius_coe_le_one n) (by positivity)
                (Real.rpow_le_rpow_of_exponent_le
                  (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0) (by simpa using hs_lo))
        _ = (riemannZeta (σ₁ : ℂ)).re := by
            have h1 : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (σ₁ : ℂ) n‖ = (n : ℝ) ^ (-σ₁) := fun n ↦ by
              rcases eq_or_ne n 0 with rfl | hn0
              · simp [Real.zero_rpow (by linarith : -σ₁ ≠ 0)]
              · rw [LSeries.norm_term_eq, ite_eq_right hn0, Pi.one_apply, norm_one, one_div,
                  ofReal_re, Real.rpow_neg (Nat.cast_nonneg n)]
            simp_rw [h1]
            exact (TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hσ₁_gt1).tsum_eq
        _ ≤ C₀ := (Complex.re_le_norm _).trans
            (RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hσ₁_gt1))
    rw [inv_eq_of_mul_eq_one_right hmul]
    exact hnorm_L.trans (le_mul_of_one_le_right hC₀_pos.le (Real.one_le_rpow (by linarith) hη.le))
  · push Not at hσ₁_gt1
    have hβ_half : 1 / 2 ≤ β :=
      not_lt.mp fun hlt ↦ not_quasiRiemannHypothesis_of_lt_half hlt hQRH
    set d : ℝ := (σ₁ - β) / 2
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    set U : Set ℂ := {z : ℂ | β < z.re ∧ 1 < z.im}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hU_conv : Convex ℝ U := (convex_halfSpace_re_gt β).inter (convex_halfSpace_im_gt 1)
    set p₀ : ℂ := ((3 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * I
    have hp₀_U : p₀ ∈ U := ⟨by simp [p₀]; linarith, by simp [p₀]⟩
    have hU_sc : IsSimplyConnected U := by
      have : ContractibleSpace U := hU_conv.contractibleSpace ⟨p₀, hp₀_U⟩
      exact SimplyConnectedSpace.ofContractible U
    have hζ_diff_U : DifferentiableOn ℂ riemannZeta U := fun z hz ↦
      (differentiableAt_riemannZeta
        (fun h ↦ by have := hz.2; rw [h, one_im] at this; linarith)).differentiableWithinAt
    have hζ_ne0_U : (0 : ℂ) ∉ riemannZeta '' U := by
      rintro ⟨z, hz, hz0⟩
      exact hQRH.riemannZeta_ne_zero_of_lt_re (by linarith [hz.1]) hz.1
        (fun h ↦ by have := hz.2; rw [h, one_im] at this; linarith) hz0
    obtain ⟨L₀, hL₀_diff, hL₀_exp⟩ :=
      TauCeti.exists_differentiableOn_eqOn_exp_comp hU_sc hU_open hζ_diff_U hζ_ne0_U
    set gL : ℂ → ℂ := fun z ↦ L₀ z + (Complex.log (riemannZeta p₀) - L₀ p₀)
    have hL_diff : DifferentiableOn ℂ gL U := hL₀_diff.add_const _
    have hL_exp : Set.EqOn (Complex.exp ∘ gL) riemannZeta U := fun z hz ↦ by
      have hp₀_ne0 : riemannZeta p₀ ≠ 0 := fun h ↦ hζ_ne0_U ⟨p₀, hp₀_U, h⟩
      have hexp_p₀ : Complex.exp (Complex.log (riemannZeta p₀)) = Complex.exp (L₀ p₀) :=
        (Complex.exp_log hp₀_ne0).trans (hL₀_exp hp₀_U).symm
      simp only [gL, Function.comp_apply, Complex.exp_add, Complex.exp_sub, hexp_p₀,
        div_self (Complex.exp_ne_zero _), mul_one]
      exact hL₀_exp hz
    set V : Set ℂ := {z : ℂ | 5 / 2 < z.re ∧ 1 < z.im}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hV_sub_U : V ⊆ U := fun _ hz ↦ ⟨by linarith [hz.1], hz.2⟩
    have hp₀_V : p₀ ∈ V := ⟨by simp [p₀]; norm_num, by simp [p₀]⟩
    have hclog_diff : DifferentiableOn ℂ (fun z ↦ Complex.log (riemannZeta z)) V := fun z hz ↦
      ((differentiableAt_riemannZeta
        (fun h ↦ by have := hz.2; rw [h, one_im] at this; linarith)).clog
        (riemannZeta_mem_slitPlane_and_norm_log_le_six hz.1.le).1).differentiableWithinAt
    have hclog_exp : Set.EqOn (Complex.exp ∘ fun z ↦ Complex.log (riemannZeta z)) riemannZeta V :=
      fun z hz ↦ Complex.exp_log (fun h ↦ hζ_ne0_U ⟨z, hV_sub_U hz, h⟩)
    have hL_eq_V : Set.EqOn gL (fun z ↦ Complex.log (riemannZeta z)) V :=
      TauCeti.eqOn_of_eqOn_exp_comp hV_open
        ((convex_halfSpace_re_gt (5 / 2)).inter (convex_halfSpace_im_gt 1)).isPreconnected
        (hL_diff.mono hV_sub_U) hclog_diff (hL_exp.mono hV_sub_U) hclog_exp hp₀_V (by simp [gL])
    have hL_le_six : ∀ z ∈ V, ‖gL z‖ ≤ 6 := fun z hz ↦ by
      rw [hL_eq_V hz]; exact (riemannZeta_mem_slitPlane_and_norm_log_le_six hz.1.le).2
    set R : ℝ := 4 - (β + d)
    set R₁ : ℝ := 4 - (β + 3 * d / 2)
    set r_max : ℝ := 4 - σ₁
    have hR₁_gt1 : 1 < R₁ := by dsimp only [R₁, d]; linarith
    have hR₁_lt_R : R₁ < R := by dsimp only [R₁, R]; linarith
    have hrmax_lt_R₁ : r_max < R₁ := by dsimp only [r_max, R₁, d]; linarith
    have hrmax_ge1 : 1 ≤ r_max := by dsimp only [r_max]; linarith
    obtain ⟨C_ζ, A_ζ, hC_ζ, hA_ζ, hstrip_ζ⟩ :=
      RiemannZeta.exists_norm_riemannZeta_le_on_strip β 8
    set M_log : ℝ := max 1 (Real.log (max 1 C_ζ) + A_ζ * 2)
    set K₂ : ℝ := max 6 ((4 * M_log * R₁ + 24 * R) / d + 1)
    set θ_max : ℝ := Real.log r_max / Real.log R₁
    have hθ_nonneg : 0 ≤ θ_max := div_nonneg (Real.log_nonneg hrmax_ge1) (Real.log_pos hR₁_gt1).le
    have hθ_lt1 : θ_max < 1 :=
      (div_lt_one (Real.log_pos hR₁_gt1)).mpr (Real.log_lt_log (by linarith) hrmax_lt_R₁)
    set K₃ : ℝ := 6 * (K₂ / 6) ^ θ_max
    have htend : Tendsto (fun t : ℝ ↦ (Real.log t) ^ (1 - θ_max)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - θ_max)).comp Real.tendsto_log_atTop
    obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop (K₃ / η))
    set T₀ : ℝ := max 10 T₁
    refine ⟨T₀, 1, by linarith [le_max_left (10 : ℝ) T₁], zero_lt_one, fun s hs_lo hs_im ↦ ?_⟩
    rw [one_mul]
    have hupper : ∀ σ t : ℝ, σ₁ ≤ σ → T₀ ≤ t →
        ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ t ^ η := by
      intro σ t hσ_lo ht
      have ht10 : 10 ≤ t := (le_max_left 10 T₁).trans ht
      have hlogt_gt1 : 1 < Real.log t := by
        simpa [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) ht10)
      have hL_bound : ‖gL ((σ : ℂ) + (t : ℂ) * I)‖ ≤ K₃ * (Real.log t) ^ θ_max := by
        by_cases hσ3 : σ ≤ 3
        · set s₀ : ℂ := ((4 : ℝ) : ℂ) + (t : ℂ) * I
          have hball_U : Metric.ball s₀ R ⊆ U := fun z hz ↦ by
            rw [Metric.mem_ball, Complex.dist_eq] at hz
            have hre := (abs_lt.mp ((Complex.abs_re_le_norm (z - s₀)).trans_lt hz)).1
            have him := (abs_lt.mp ((Complex.abs_im_le_norm (z - s₀)).trans_lt hz)).1
            simp only [s₀, sub_re, re_ofReal_add_mul_I, sub_im, im_ofReal_add_mul_I] at hre him
            exact ⟨by dsimp only [R] at hre; linarith, by dsimp only [R, d] at him; linarith⟩
          have hball1_V : Metric.closedBall s₀ 1 ⊆ V := fun z hz ↦ by
            rw [Metric.mem_closedBall, Complex.dist_eq] at hz
            have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz)).1
            have him := (abs_le.mp ((Complex.abs_im_le_norm (z - s₀)).trans hz)).1
            simp only [s₀, sub_re, re_ofReal_add_mul_I, sub_im, im_ofReal_add_mul_I] at hre him
            exact ⟨by linarith, by linarith⟩
          have hbc_R₁ : ∀ z ∈ Metric.closedBall s₀ R₁, ‖gL z‖ ≤ K₂ * Real.log t := fun z hz ↦ by
            set f : ℂ → ℂ := fun w ↦ gL (s₀ + w)
            have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 R) :=
              (hL_diff.mono hball_U).comp (differentiableOn_id.const_add s₀) fun w hw ↦ by
                simpa [Metric.mem_ball, dist_eq_norm] using hw
            have hf_maps : Set.MapsTo f (Metric.ball 0 R) {w : ℂ | w.re ≤ M_log * Real.log t} := by
              intro w hw
              have hsw_U : s₀ + w ∈ U := hball_U (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
              have hre_log : (gL (s₀ + w)).re = Real.log ‖riemannZeta (s₀ + w)‖ := by
                rw [← hL_exp hsw_U, Function.comp_apply, Complex.norm_exp, Real.log_exp]
              rw [Set.mem_ofPred_eq]; dsimp only [f]; rw [hre_log]
              have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
              have hR_lt4 : R < 4 := by dsimp only [R]; linarith
              have hsw_re_hi : (s₀ + w).re ≤ 8 := by
                have := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm.le)).2
                rw [add_re, show s₀.re = 4 by simp [s₀]]; linarith
              have hsw_im_hi : 1 + |(s₀ + w).im| ≤ t ^ (2 : ℝ) := by
                have him_le : (s₀ + w).im ≤ t + 4 := by
                  have := (abs_le.mp ((Complex.abs_im_le_norm w).trans hw_norm.le)).2
                  rw [add_im, show s₀.im = t by simp [s₀]]; linarith
                rw [abs_of_pos (zero_lt_one.trans hsw_U.2), Real.rpow_two]; nlinarith
              have hζ_bd := hstrip_ζ (s₀ + w) hsw_U.1.le hsw_re_hi
                ((by norm_num : (1 : ℝ) ≤ 1).trans (hsw_U.2.le.trans (le_abs_self _)))
              have hζ_ne0 : 0 < ‖riemannZeta (s₀ + w)‖ :=
                norm_pos_iff.mpr fun h0 ↦ hζ_ne0_U ⟨s₀ + w, hsw_U, h0⟩
              calc Real.log ‖riemannZeta (s₀ + w)‖
                  ≤ Real.log (max 1 C_ζ * (t ^ (2 : ℝ)) ^ A_ζ) :=
                    Real.log_le_log hζ_ne0 (hζ_bd.trans (mul_le_mul (le_max_right 1 C_ζ)
                      (Real.rpow_le_rpow (by positivity) hsw_im_hi hA_ζ) (by positivity)
                      (by positivity)))
                _ = Real.log (max 1 C_ζ) + A_ζ * 2 * Real.log t := by
                    rw [Real.log_mul (by positivity) (by positivity), ← Real.rpow_mul (by linarith),
                      mul_comm (2 : ℝ) A_ζ, Real.log_rpow (by linarith)]
                _ ≤ (Real.log (max 1 C_ζ) + A_ζ * 2) * Real.log t := by
                    have := Real.log_nonneg (le_max_left 1 C_ζ); nlinarith
                _ ≤ M_log * Real.log t :=
                    mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
            have hw_ball : z - s₀ ∈ Metric.ball 0 R := by
              rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
              exact (Metric.mem_closedBall.mp hz).trans_lt hR₁_lt_R
            have hbc := Complex.borelCaratheodory
              (by positivity : 0 < M_log * Real.log t) hf_diff hf_maps (by linarith) hw_ball
            have hf0 : ‖f 0‖ ≤ 6 := by
              dsimp only [f]; rw [add_zero]
              exact hL_le_six s₀ (hball1_V (Metric.mem_closedBall_self zero_le_one))
            have hzw_le : ‖z - s₀‖ ≤ R₁ := by
              rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz
            have hden_ge : d / 2 ≤ R - ‖z - s₀‖ := by
              have : R - R₁ = d / 2 := by dsimp only [R, R₁]; ring
              linarith
            have hR_pos : 0 < R := by linarith
            have hd2_pos : 0 < d / 2 := by positivity
            have hf_eval : f (z - s₀) = gL z := by dsimp only [f]; rw [add_sub_cancel]
            rw [hf_eval] at hbc
            calc ‖gL z‖
                ≤ 2 * (M_log * Real.log t) * R₁ / (d / 2) + 6 * (R + R₁) / (d / 2) :=
                  hbc.trans (add_le_add
                    (div_le_div₀ (by positivity)
                      (mul_le_mul_of_nonneg_left hzw_le (by positivity)) hd2_pos hden_ge)
                    (div_le_div₀ (by positivity)
                      (mul_le_mul hf0 (by linarith) (by positivity) (by norm_num))
                      hd2_pos hden_ge))
              _ ≤ ((4 * M_log * R₁ + 24 * R) / d) * Real.log t := by
                  have hd_ne : d ≠ 0 := hd_pos.ne'
                  rw [show 2 * (M_log * Real.log t) * R₁ / (d / 2) + 6 * (R + R₁) / (d / 2) =
                      (4 * M_log * R₁ * Real.log t + 12 * (R + R₁)) / d by field_simp; ring,
                    show ((4 * M_log * R₁ + 24 * R) / d) * Real.log t =
                      (4 * M_log * R₁ * Real.log t + 24 * R * Real.log t) / d by ring]
                  exact div_le_div_of_nonneg_right (by nlinarith) hd_pos.le
              _ ≤ K₂ * Real.log t :=
                  mul_le_mul_of_nonneg_right
                    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (by linarith)
          set r : ℝ := 4 - σ
          have hr_mem : r ∈ Set.Icc 1 R₁ := ⟨by dsimp only [r]; linarith,
            (by dsimp only [r, r_max]; linarith : r ≤ r_max).trans hrmax_lt_R₁.le⟩
          have h3c := hadamard_three_circles_annulus hR₁_gt1 hR₁_lt_R
            (hL_diff.mono hball_U) (fun z hz ↦ hL_le_six z (hball1_V hz)) hbc_R₁ hr_mem
          rw [show s₀ - (r : ℂ) = (σ : ℂ) + (t : ℂ) * I by
            dsimp only [s₀, r]; push_cast; ring] at h3c
          set θ : ℝ := Real.log r / Real.log R₁
          have hθ_le : θ ≤ θ_max :=
            div_le_div_of_nonneg_right
              (Real.log_le_log (by linarith [hr_mem.1]) (by dsimp only [r, r_max]; linarith))
              (Real.log_pos hR₁_gt1).le
          have hbase_ge1 : 1 ≤ K₂ * Real.log t / 6 := by
            rw [le_div_iff₀ (by norm_num)]; have : 6 ≤ K₂ := le_max_left _ _; nlinarith
          calc ‖gL ((σ : ℂ) + (t : ℂ) * I)‖
              ≤ 6 ^ (1 - θ) * (K₂ * Real.log t) ^ θ := h3c
            _ = 6 * (K₂ * Real.log t / 6) ^ θ := by
                rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 6), Real.rpow_one,
                  Real.div_rpow (by positivity) (by norm_num)]; field_simp
            _ ≤ 6 * (K₂ * Real.log t / 6) ^ θ_max :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase_ge1 hθ_le)
                  (by norm_num)
            _ = K₃ * (Real.log t) ^ θ_max := by
                dsimp only [K₃]
                rw [mul_div_right_comm, Real.mul_rpow (by positivity) (by positivity)]
                ring
        · push Not at hσ3
          have h6 := hL_le_six ((σ : ℂ) + (t : ℂ) * I)
            ⟨by rw [re_ofReal_add_mul_I]; linarith, by rw [im_ofReal_add_mul_I]; linarith⟩
          have h1 : 1 ≤ K₂ / 6 := (le_div_iff₀ (by norm_num)).mpr
            (by linarith [le_max_left 6 ((4 * M_log * R₁ + 24 * R) / d + 1)])
          have h2 : 1 ≤ (K₂ / 6) ^ θ_max := Real.one_le_rpow h1 hθ_nonneg
          have h3 : 1 ≤ (Real.log t) ^ θ_max := Real.one_le_rpow hlogt_gt1.le hθ_nonneg
          exact h6.trans (by dsimp only [K₃]; nlinarith)
      have hT₁_le : K₃ / η ≤ (Real.log t) ^ (1 - θ_max) := hT₁ t ((le_max_right 10 T₁).trans ht)
      have hK₃_log : K₃ * (Real.log t) ^ θ_max ≤ η * Real.log t := by
        calc K₃ * (Real.log t) ^ θ_max
            ≤ (η * (Real.log t) ^ (1 - θ_max)) * (Real.log t) ^ θ_max :=
              mul_le_mul_of_nonneg_right (by rwa [div_le_iff₀' hη] at hT₁_le)
                (Real.rpow_nonneg (by linarith) _)
          _ = η * ((Real.log t) ^ (1 - θ_max) * (Real.log t) ^ θ_max) := by ring
          _ = η * Real.log t := by
              rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
      have hz_U : ((σ : ℂ) + (t : ℂ) * I) ∈ U :=
        ⟨by rw [re_ofReal_add_mul_I]; linarith, by rw [im_ofReal_add_mul_I]; linarith⟩
      rw [← hL_exp hz_U, Function.comp_apply, ← Complex.exp_neg, Complex.norm_exp,
        Real.rpow_def_of_pos (by linarith : 0 < t)]
      refine Real.exp_le_exp.mpr ?_
      have hre_le : (-gL ((σ : ℂ) + (t : ℂ) * I)).re ≤ ‖gL ((σ : ℂ) + (t : ℂ) * I)‖ :=
        (le_abs_self _).trans (by simpa using Complex.abs_re_le_norm (gL ((σ : ℂ) + (t : ℂ) * I)))
      linarith
    rcases le_or_gt 0 s.im with him_nn | him_neg
    · rw [abs_of_nonneg him_nn] at hs_im ⊢
      have hs_eq : (s.re : ℂ) + (s.im : ℂ) * I = s := Complex.re_add_im s
      simpa only [hs_eq] using hupper s.re s.im hs_lo hs_im
    · rw [abs_of_neg him_neg] at hs_im ⊢
      have hconj : starRingEnd ℂ s = (s.re : ℂ) + ((-s.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [show ‖(riemannZeta s)⁻¹‖ = ‖(riemannZeta (starRingEnd ℂ s))⁻¹‖ by
        rw [riemannZeta_conj, norm_inv, norm_inv, RCLike.norm_conj], hconj]
      exact hupper s.re (-s.im) hs_lo hs_im

private lemma quarter_inv_le_abs_log_half_int_div {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) :
    1 / (4 * ((N : ℝ) + 1 / 2)) ≤ |Real.log (((N : ℝ) + 1 / 2) / (n : ℝ))| := by
  set x : ℝ := (N : ℝ) + 1 / 2
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hnN : n ≤ N
  · have hn_le : (n : ℝ) ≤ x - 1 / 2 := by
      dsimp only [x]; linarith [show (n : ℝ) ≤ (N : ℝ) by exact_mod_cast hnN]
    have hdiv_le : (n : ℝ) / x ≤ Real.exp (-(1 / (2 * x))) := by
      have h1 : (n : ℝ) / x ≤ 1 - 1 / (2 * x) := by
        rw [div_le_iff₀ hx_pos]
        have : (1 - 1 / (2 * x)) * x = x - 1 / 2 := by field_simp
        linarith
      linarith [Real.add_one_le_exp (-(1 / (2 * x)))]
    have hlog_le : Real.log ((n : ℝ) / x) ≤ -(1 / (2 * x)) :=
      (Real.log_le_log (div_pos hn_pos hx_pos) hdiv_le).trans_eq (Real.log_exp _)
    have hlog_inv : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
      rw [← inv_div, Real.log_inv]
    have h42 : 1 / (4 * x) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (by linarith : 1 / (4 * x) ≤ Real.log (x / (n : ℝ))).trans (le_abs_self _)
  · push Not at hnN
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have hN1_le_2x : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by
      dsimp only [x]; push_cast; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
    have hdiv_le : x / (n : ℝ) ≤ Real.exp (-(1 / (4 * x))) := by
      have h1 : x / (n : ℝ) ≤ x / ((N + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hx_pos.le (by positivity) hN1_le
      have h2 : x / ((N + 1 : ℕ) : ℝ) = 1 - 1 / (2 * ((N + 1 : ℕ) : ℝ)) := by
        dsimp only [x]; push_cast
        have : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      have h3 : 1 / (4 * x) ≤ 1 / (2 * ((N + 1 : ℕ) : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith [Real.add_one_le_exp (-(1 / (4 * x)))]
    have hlog_le : Real.log (x / (n : ℝ)) ≤ -(1 / (4 * x)) :=
      (Real.log_le_log (div_pos hx_pos hn_pos) hdiv_le).trans_eq (Real.log_exp _)
    have h4_pos : 0 < 1 / (4 * x) := by positivity
    rw [abs_of_nonpos (hlog_le.trans (neg_nonpos.mpr h4_pos.le))]
    simpa only [neg_neg] using neg_le_neg_iff.mpr hlog_le

/-- **Reverse Littlewood–Mertens theorem**: under `QuasiRiemannHypothesis β`, for every
$\varepsilon > 0$ one has $M(n) = O_\varepsilon(n^{\beta + \varepsilon})$ as $n \to \infty$. -/
theorem QuasiRiemannHypothesis.moebiusSum_isBigO {β : ℝ} (hQRH : QuasiRiemannHypothesis β)
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β + ε)) := by
  by_cases htriv : 1 ≤ β + ε
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have habs : |(moebiusSum n : ℝ)| ≤ (n : ℝ) := by exact_mod_cast abs_moebiusSum_le n
    exact habs.trans ((Real.rpow_one (n : ℝ)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) htriv))
  · push Not at htriv
    have hβ_half : 1 / 2 ≤ β :=
      not_lt.mp fun hlt ↦ not_quasiRiemannHypothesis_of_lt_half hlt hQRH
    set σ₁ : ℝ := β + ε / 2
    have hσ₁_gt : β < σ₁ := by dsimp only [σ₁]; linarith
    have hσ₁_lt1 : σ₁ < 1 := by dsimp only [σ₁]; linarith
    have hσ₁_pos : 0 < σ₁ := by linarith
    obtain ⟨T₀, C_A, hT₀_ge2, hCA_pos, hCA⟩ :=
      exists_norm_inv_riemannZeta_le_on_strip hQRH hσ₁_gt (by positivity : 0 < ε / 8)
    set invZeta : ℂ → ℂ := fun s ↦ (s - 1) * (riemannZeta₁ s)⁻¹
    have hζ₁_ne0 : ∀ s : ℂ, β < s.re → riemannZeta₁ s ≠ 0 := fun s hs ↦ by
      by_cases hs1 : s = 1
      · rw [hs1, riemannZeta₁_one]; exact one_ne_zero
      · intro h0
        refine hQRH.riemannZeta_ne_zero_of_lt_re (by linarith) hs hs1 ?_
        rw [riemannZeta_eq_inv_sub_mul hs1, h0, mul_zero]
    have hinv_diff : DifferentiableOn ℂ invZeta {s : ℂ | β < s.re} := fun s hs ↦
      ((differentiableAt_id.sub_const 1).mul
        ((differentiable_riemannZeta₁ s).inv (hζ₁_ne0 s hs))).differentiableWithinAt
    have hinv_eq : ∀ s : ℂ, s ≠ 1 → invZeta s = (riemannZeta s)⁻¹ := fun s hs ↦
      (inv_riemannZeta_eq_sub_mul_of_ne_one hs).symm
    have hcont_low : ContinuousOn (fun y : ℝ ↦ invZeta ((σ₁ : ℂ) + (y : ℂ) * I) /
        ((σ₁ : ℂ) + (y : ℂ) * I)) (Set.Icc (-T₀) T₀) := fun y _ ↦ by
      have hs_mem : ((σ₁ : ℂ) + (y : ℂ) * I) ∈ {s : ℂ | β < s.re} := by simp [hσ₁_gt]
      have hs_ne0 : (σ₁ : ℂ) + (y : ℂ) * I ≠ 0 :=
        fun h ↦ hσ₁_pos.ne' (by simpa using congrArg Complex.re h)
      have hline_cont : ContinuousAt (fun u : ℝ ↦ (σ₁ : ℂ) + (u : ℂ) * I) y :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hnum : ContinuousAt (fun u : ℝ ↦ invZeta ((σ₁ : ℂ) + (u : ℂ) * I)) y :=
        ContinuousAt.comp (g := invZeta)
          ((hinv_diff _ hs_mem).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_mem)).continuousAt
          hline_cont
      exact (hnum.div hline_cont hs_ne0).continuousWithinAt
    obtain ⟨M_low, hM_low⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_low
    have hM_low_nn : 0 ≤ M_low := (norm_nonneg _).trans (hM_low 0 ⟨by linarith, by linarith⟩)
    have hsum_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    set S₂ : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
    have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun _ ↦ by positivity
    set K_x : ℝ := 4 * S₂ + 4 * C_A + 2 * T₀ * M_low + 16 * C_A / ε
    refine Asymptotics.IsBigO.of_bound (K_x * (2 : ℝ) ^ (β + ε)) ?_
    filter_upwards [eventually_ge_atTop (max 2 (⌈T₀⌉₊ + 1))] with N hN
    have hN1 : 1 ≤ N := (by omega : 1 ≤ max 2 (⌈T₀⌉₊ + 1)).trans hN
    set x : ℝ := (N : ℝ) + 1 / 2
    have hx_gt1 : 1 < x := by
      dsimp only [x]; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    set T : ℝ := x ^ 3
    have hT_ge_T₀ : T₀ ≤ T := by
      have hN_ge : T₀ ≤ (N : ℝ) := (Nat.le_ceil T₀).trans
        (by exact_mod_cast (Nat.le_succ ⌈T₀⌉₊).trans ((le_max_right 2 (⌈T₀⌉₊ + 1)).trans hN))
      exact (by dsimp only [x]; linarith : T₀ ≤ x).trans (le_self_pow₀ hx_gt1.le (by omega))
    have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) hT_ge_T₀
    have hoff : ∀ n : ℕ, (↗μ : ℕ → ℂ) n ≠ 0 → x ≠ (n : ℝ) := fun n _ h_eq ↦ by
      have hR : ((2 * N + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
        push_cast; dsimp only [x] at h_eq; linarith
      have : (2 * N + 1 : ℤ) = (2 * n : ℤ) := by exact_mod_cast hR
      omega
    have hceil_x : ⌈x⌉₊ = N + 1 :=
      (Nat.ceil_eq_iff (Nat.succ_ne_zero N)).mpr
        ⟨by dsimp only [x]; push_cast; linarith, by dsimp only [x]; push_cast; linarith⟩
    have hIco_eq : Finset.Ico 1 ⌈x⌉₊ = Finset.Icc 1 N := by
      rw [hceil_x]; ext k; simp
    have hsum_Ico : ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, (↗μ : ℕ → ℂ) n = (moebiusSum N : ℂ) := by
      rw [hIco_eq, moebiusSum_def, Int.cast_sum]
    have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le hx_pos zero_lt_two hT_pos hoff
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num))
    rw [hsum_Ico] at hperron
    have hperron_err : ∑' n : ℕ, ‖(↗μ : ℕ → ℂ) n‖ *
        ((x / (n : ℝ)) ^ (2 : ℝ) / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤ 4 * S₂ := by
      have hterm_le : ∀ n : ℕ, ‖(↗μ : ℕ → ℂ) n‖ *
          ((x / (n : ℝ)) ^ (2 : ℝ) / (Real.pi * T * |Real.log (x / (n : ℝ))|)) ≤
          4 * ((1 : ℝ) / (n : ℝ) ^ 2) := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · have hlog_ge := quarter_inv_le_abs_log_half_int_div hN1 hn_pos
          have hden : x ^ 2 ≤ Real.pi * T * |Real.log (x / (n : ℝ))| * 4 := by
            have h1 : x ^ 2 = T * (1 / (4 * x)) * 4 := by dsimp only [T]; field_simp
            have h2 : 1 * T * (1 / (4 * x)) ≤ Real.pi * T * |Real.log (x / (n : ℝ))| :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi]) hT_pos.le)
                hlog_ge (by positivity) (by positivity)
            linarith
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          have hx_ne : x ≠ 0 := hx_pos.ne'
          rw [Real.rpow_two, div_pow]
          calc ‖(↗μ : ℕ → ℂ) n‖ * ((x ^ 2 / (n : ℝ) ^ 2) / (Real.pi * T * |Real.log (x / (n : ℝ))|))
              ≤ 1 * ((x ^ 2 / (n : ℝ) ^ 2) / (x ^ 2 / 4)) :=
                mul_le_mul (norm_moebius_coe_le_one n)
                  (div_le_div_of_nonneg_left (by positivity) (by positivity)
                    ((div_le_iff₀ (by norm_num)).mpr hden)) (by positivity) zero_le_one
            _ = 4 * (1 / (n : ℝ) ^ 2) := by field_simp
      exact (Summable.tsum_le_tsum hterm_le
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_sq.mul_left 4))
        (hsum_sq.mul_left 4)).trans_eq tsum_mul_left
    set F : ℂ → ℂ := fun s ↦ invZeta s * ((x : ℂ) ^ s / s)
    have hF_diff : DifferentiableOn ℂ F {s : ℂ | β < s.re} := fun s hs ↦
      (hinv_diff s hs).mul (((differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))).div differentiableAt_id
          (fun h0 ↦ by
            simp only [id_eq] at h0
            have hre : β < s.re := hs
            rw [h0, zero_re] at hre; linarith)).differentiableWithinAt)
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨σ₁, -T⟩ ⟨2, T⟩
      (hF_diff.mono fun s hs ↦ by
        have hre : s.re ∈ Set.Icc σ₁ 2 := by
          have h1 := hs.1
          rwa [show ((⟨σ₁, -T⟩ : ℂ)).re = σ₁ from rfl, show ((⟨2, T⟩ : ℂ)).re = 2 from rfl,
            Set.uIcc_of_le (by linarith)] at h1
        exact hσ₁_gt.trans_le hre.1)
    simp only [smul_eq_mul] at hcauchy
    set IB : ℂ := ∫ σ : ℝ in σ₁..2, F ((σ : ℂ) + (-T : ℝ) * I)
    set IU : ℂ := ∫ σ : ℝ in σ₁..2, F ((σ : ℂ) + (T : ℝ) * I)
    set IR : ℂ := ∫ y : ℝ in -T..T, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)
    set IL : ℂ := ∫ y : ℝ in -T..T, F ((σ₁ : ℂ) + (y : ℂ) * I)
    have hIR_eq : IR = IL - I * (IU - IB) := by
      have hkey : IB - IU + I * IR - I * IL = 0 := hcauchy
      have hmulI : (-I) * (IB - IU + I * IR - I * IL) = 0 := by rw [hkey, mul_zero]
      linear_combination hmulI + (IR - IL) * Complex.I_sq
    have hIR_perron : IR = ∫ y : ℝ in -T..T,
        LSeries ↗μ (((2 : ℝ) : ℂ) + y * I) * TauCeti.perronIntegrand x 2 y := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hs1 : ((2 : ℝ) : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      have hre2 : 1 < (((2 : ℝ) : ℂ) + (y : ℂ) * I).re := by simp
      have hmul : riemannZeta (((2 : ℝ) : ℂ) + (y : ℂ) * I) *
          LSeries ↗μ (((2 : ℝ) : ℂ) + (y : ℂ) * I) = 1 := by
        rw [← LSeries_one_eq_riemannZeta hre2]
        exact LSeries_one_mul_Lseries_moebius hre2
      dsimp only [F]
      rw [hinv_eq _ hs1, inv_eq_of_mul_eq_one_right hmul, TauCeti.perronIntegrand_def]
    have hhoriz_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ σ : ℝ in σ₁..2, F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I)‖ ≤ 2 * C_A := fun sgn hsgn ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C_A)
        fun σ hσ ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith : σ₁ ≤ 2)] at hσ
        set z : ℂ := (σ : ℂ) + ((sgn * T : ℝ) : ℂ) * I
        have hz_re : z.re = σ := re_ofReal_add_mul_I σ (sgn * T)
        have hz_im : |z.im| = T := by simp [z, abs_mul, hsgn, abs_of_pos hT_pos]
        have hz_ne1 : z ≠ 1 := fun h ↦ by
          have him : |z.im| = |(1 : ℂ).im| := congrArg (|Complex.im ·|) h
          rw [hz_im, one_im, abs_zero] at him; linarith
        have hinv_z : ‖invZeta z‖ ≤ C_A * T ^ (ε / 8) := by
          rw [hinv_eq z hz_ne1, ← hz_im]
          exact hCA z (hz_re ▸ hσ.1.le) (hz_im.symm ▸ hT_ge_T₀)
        have hx_z : ‖(x : ℂ) ^ z‖ ≤ x ^ (2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          exact Real.rpow_le_rpow_of_exponent_le hx_gt1.le (hz_re ▸ hσ.2)
        have hT_pow : T ^ (ε / 8) * (x ^ (2 : ℝ) / T) ≤ 1 := by
          have heq_pow : T ^ (ε / 8) * (x ^ (2 : ℝ) / T) = x ^ (3 * ε / 8 - 1) := by
            dsimp only [T]
            rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le,
              show (3 : ℕ) * (ε / 8) = 3 * ε / 8 by push_cast; ring,
              mul_div_assoc', ← Real.rpow_add hx_pos, ← Real.rpow_sub hx_pos]
            congr 1; push_cast; ring
          rw [heq_pow]; exact Real.rpow_le_one_of_one_le_of_nonpos hx_gt1.le (by linarith)
        dsimp only [F]; rw [norm_mul, norm_div]
        calc ‖invZeta z‖ * (‖(x : ℂ) ^ z‖ / ‖z‖)
            ≤ (C_A * T ^ (ε / 8)) * (x ^ (2 : ℝ) / T) :=
              mul_le_mul hinv_z (div_le_div₀ (by positivity) hx_z hT_pos
                (hz_im ▸ Complex.abs_im_le_norm z)) (by positivity) (by positivity)
          _ ≤ C_A * 1 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT_pow hCA_pos.le
          _ = C_A := mul_one C_A
      · rw [abs_of_nonneg (by linarith : 0 ≤ 2 - σ₁)]; nlinarith
    have hIU_bd : ‖IU‖ ≤ 2 * C_A := by simpa [IU] using hhoriz_bd 1 (by norm_num)
    have hIB_bd : ‖IB‖ ≤ 2 * C_A := by simpa [IB] using hhoriz_bd (-1) (by norm_num)
    have hF_line_cont : Continuous (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]; intro y
      have hs_mem : ((σ₁ : ℂ) + (y : ℂ) * I) ∈ {s : ℂ | β < s.re} := by simp [hσ₁_gt]
      exact ContinuousAt.comp (g := F)
        ((hF_diff _ hs_mem).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs_mem)).continuousAt
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hIL_split : IL = (∫ y : ℝ in -T..(-T₀), F ((σ₁ : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ in -T₀..T₀, F ((σ₁ : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ in T₀..T, F ((σ₁ : ℂ) + (y : ℂ) * I)) := by
      dsimp only [IL]
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hF_line_cont.intervalIntegrable (-T) T₀) (hF_line_cont.intervalIntegrable T₀ T),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hF_line_cont.intervalIntegrable (-T) (-T₀)) (hF_line_cont.intervalIntegrable (-T₀) T₀)]
    have hIL_mid : ‖∫ y : ℝ in -T₀..T₀, F ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        2 * T₀ * M_low * x ^ σ₁ := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_low * x ^ σ₁)
        fun y hy ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le (by linarith : -T₀ ≤ T₀)] at hy
        rw [show F ((σ₁ : ℂ) + (y : ℂ) * I) =
            (invZeta ((σ₁ : ℂ) + (y : ℂ) * I) / ((σ₁ : ℂ) + (y : ℂ) * I)) *
              (x : ℂ) ^ ((σ₁ : ℂ) + (y : ℂ) * I) by dsimp only [F]; ring,
          norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, re_ofReal_add_mul_I]
        exact mul_le_mul_of_nonneg_right (hM_low y ⟨hy.1.le, hy.2⟩) (by positivity)
      · rw [abs_of_nonneg (by linarith : 0 ≤ T₀ - -T₀)]; ring_nf; rfl
    have htail_vert : ∀ sgn : ℝ, |sgn| = 1 →
        ‖∫ y : ℝ in T₀..T, F ((σ₁ : ℂ) + ((sgn * y : ℝ) : ℂ) * I)‖ ≤
          (8 * C_A / ε) * x ^ (β + ε) := fun sgn hsgn ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le hT_ge_T₀
        (Eventually.of_forall fun y hy ↦ ?_)
        ((intervalIntegral.intervalIntegrable_rpow' (r := ε / 8 - 1) (by linarith)).const_mul
          (C_A * x ^ σ₁))).trans ?_
      · have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy.1.le
        set z : ℂ := (σ₁ : ℂ) + ((sgn * y : ℝ) : ℂ) * I
        have hz_re : z.re = σ₁ := re_ofReal_add_mul_I σ₁ (sgn * y)
        have hz_im : |z.im| = y := by simp [z, abs_mul, hsgn, abs_of_pos hy_pos]
        have hz_ne1 : z ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; rw [hz_re, one_re] at this; linarith
        have hinv_z : ‖invZeta z‖ ≤ C_A * y ^ (ε / 8) := by
          rw [hinv_eq z hz_ne1, ← hz_im]
          exact hCA z hz_re.ge (hz_im.symm ▸ hy.1.le)
        dsimp only [F]
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hz_re]
        calc ‖invZeta z‖ * (x ^ σ₁ / ‖z‖)
            ≤ (C_A * y ^ (ε / 8)) * (x ^ σ₁ / y) :=
              mul_le_mul hinv_z (div_le_div_of_nonneg_left (by positivity) hy_pos
                (hz_im ▸ Complex.abs_im_le_norm z)) (by positivity) (by positivity)
          _ = C_A * x ^ σ₁ * y ^ (ε / 8 - 1) := by
              rw [show (C_A * y ^ (ε / 8)) * (x ^ σ₁ / y) =
                  C_A * x ^ σ₁ * (y ^ (ε / 8) / y ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_sub hy_pos]
      · rw [intervalIntegral.integral_const_mul, integral_rpow (r := ε / 8 - 1)
          (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt (by linarith) hT_pos⟩),
          show ε / 8 - 1 + 1 = ε / 8 by ring]
        have hsub_le : (T ^ (ε / 8) - T₀ ^ (ε / 8)) / (ε / 8) ≤ (8 / ε) * T ^ (ε / 8) := by
          calc (T ^ (ε / 8) - T₀ ^ (ε / 8)) / (ε / 8)
              ≤ T ^ (ε / 8) / (ε / 8) :=
                div_le_div_of_nonneg_right
                  (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by positivity)
            _ = (8 / ε) * T ^ (ε / 8) := by have : ε ≠ 0 := hε.ne'; field_simp
        have hpow_comb : x ^ σ₁ * T ^ (ε / 8) ≤ x ^ (β + ε) := by
          dsimp only [T]
          rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          exact Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by dsimp only [σ₁]; push_cast; linarith)
        calc C_A * x ^ σ₁ * ((T ^ (ε / 8) - T₀ ^ (ε / 8)) / (ε / 8))
            ≤ C_A * x ^ σ₁ * ((8 / ε) * T ^ (ε / 8)) :=
              mul_le_mul_of_nonneg_left hsub_le (by positivity)
          _ = (8 * C_A / ε) * (x ^ σ₁ * T ^ (ε / 8)) := by ring
          _ ≤ (8 * C_A / ε) * x ^ (β + ε) := mul_le_mul_of_nonneg_left hpow_comb (by positivity)
    have hIL_pos_tail : ‖∫ y : ℝ in T₀..T, F ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (8 * C_A / ε) * x ^ (β + ε) := by simpa using htail_vert 1 (by norm_num)
    have hIL_neg_tail : ‖∫ y : ℝ in -T..(-T₀), F ((σ₁ : ℂ) + (y : ℂ) * I)‖ ≤
        (8 * C_A / ε) * x ^ (β + ε) := by
      rw [show (∫ y : ℝ in -T..(-T₀), F ((σ₁ : ℂ) + (y : ℂ) * I)) =
          ∫ y : ℝ in T₀..T, F ((σ₁ : ℂ) + ((-1 * y : ℝ) : ℂ) * I) by
        simpa [neg_one_mul] using
          (intervalIntegral.integral_comp_neg (fun y : ℝ ↦ F ((σ₁ : ℂ) + (y : ℂ) * I))
            (a := T₀) (b := T)).symm]
      exact htail_vert (-1) (by norm_num)
    have hIL_bd : ‖IL‖ ≤ (2 * T₀ * M_low + 16 * C_A / ε) * x ^ (β + ε) := by
      have hx_σ₁ : x ^ σ₁ ≤ x ^ (β + ε) :=
        Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by dsimp only [σ₁]; linarith)
      have hmid_le : 2 * T₀ * M_low * x ^ σ₁ ≤ 2 * T₀ * M_low * x ^ (β + ε) :=
        mul_le_mul_of_nonneg_left hx_σ₁ (by positivity)
      have hcomb_eq : 8 * C_A / ε * x ^ (β + ε) + 2 * T₀ * M_low * x ^ (β + ε) +
          8 * C_A / ε * x ^ (β + ε) = (2 * T₀ * M_low + 16 * C_A / ε) * x ^ (β + ε) := by ring
      rw [hIL_split]
      exact norm_add₃_le.trans ((add_le_add (add_le_add hIL_neg_tail hIL_mid) hIL_pos_tail).trans
        (by linarith))
    have hIR_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * IR‖ ≤
        (4 * C_A + 2 * T₀ * M_low + 16 * C_A / ε) * x ^ (β + ε) := by
      have h2pi_inv : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
      have hx_pow_ge1 : 1 ≤ x ^ (β + ε) := Real.one_le_rpow hx_gt1.le (by linarith)
      have hIR_norm : ‖IR‖ ≤ ‖IL‖ + ‖IU‖ + ‖IB‖ := by
        rw [hIR_eq]
        exact (norm_sub_le _ _).trans
          (by rw [norm_mul, norm_I, one_mul]; linarith [norm_sub_le IU IB])
      rw [norm_mul]
      exact (mul_le_mul h2pi_inv hIR_norm (norm_nonneg _) zero_le_one).trans (by nlinarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hnorm_M : |(moebiusSum N : ℝ)| ≤ K_x * x ^ (β + ε) := by
      rw [show |(moebiusSum N : ℝ)| = ‖(moebiusSum N : ℂ)‖ by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]]
      have htri := norm_le_norm_sub_add (moebiusSum N : ℂ) (((2 * Real.pi : ℝ) : ℂ)⁻¹ * IR)
      rw [hIR_perron] at hIR_bd htri
      have hx_pow_ge1 : 1 ≤ x ^ (β + ε) := Real.one_le_rpow hx_gt1.le (by linarith)
      have h1 : ‖(moebiusSum N : ℂ) - ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in -T..T, LSeries ↗μ (((2 : ℝ) : ℂ) + t * I) * TauCeti.perronIntegrand x 2 t‖ ≤
          4 * S₂ := by
        rw [norm_sub_rev]; exact hperron.trans hperron_err
      exact htri.trans ((add_le_add h1 hIR_bd).trans (by dsimp only [K_x]; nlinarith))
    have hx_le_2N : x ≤ 2 * (N : ℝ) := by
      dsimp only [x]; linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1]
    calc |(moebiusSum N : ℝ)|
        ≤ K_x * (2 * (N : ℝ)) ^ (β + ε) :=
          hnorm_M.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hx_pos.le hx_le_2N (by linarith)) (by dsimp only [K_x]; positivity))
      _ = K_x * (2 : ℝ) ^ (β + ε) * (N : ℝ) ^ (β + ε) := by
          rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg N)]; ring

/-! ### 6. Full Equivalences, Unconditional Base Cases, and Sharpness Witnesses -/

/-- **Unconditional linear bound on $M(n)$**: $M(n) = O(n)$ as $n \to \infty$. -/
theorem moebiusSum_isBigO_one :
    (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast abs_moebiusSum_le n

/-- **Unconditional linear bound on $M_{\mathrm{odd}}(n)$**:
$M_{\mathrm{odd}}(n) = O(n)$ as $n \to \infty$. -/
theorem oddMoebiusSum_isBigO_one :
    (fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact_mod_cast abs_oddMoebiusSum_le n

/-- **Unconditional linear bound on the Farey exponential sum**:
$\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} = O(Q)$ as $Q \to \infty$. -/
theorem fareyExpSum_isBigO_one :
    (fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
      (fun Q : ℕ ↦ (Q : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun Q ↦ ?_)
  rw [sum_fareyFinset_sdiff_zero_exp, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg Q)]
  exact_mod_cast abs_moebiusSum_le Q

/-- **Unconditional sharpness below $1/2$ for $M(n)$**: for every real exponent $\alpha < 1/2$,
$M(n)$ is **not** $O(n^\alpha)$ as $n \to \infty$ (witnessed by Hardy's critical-line zero). -/
theorem not_moebiusSum_isBigO_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ ((fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) := by
  intro hO
  refine not_quasiRiemannHypothesis_of_lt_half hα (quasiRiemannHypothesis_of_moebiusSum_isBigO ?_)
  intro ε hε
  refine hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- **Unconditional sharpness below $1/2$ for $M_{\mathrm{odd}}(n)$**: for every real exponent
$\alpha < 1/2$, $M_{\mathrm{odd}}(n)$ is **not** $O(n^\alpha)$ as $n \to \infty$. -/
theorem not_oddMoebiusSum_isBigO_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ ((fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ α)) := by
  intro hO
  set α' : ℝ := max α (1 / 4)
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by norm_num) (le_max_right α (1 / 4))
  have hα'_lt : α' < 1 / 2 := max_lt hα (by norm_num)
  refine not_moebiusSum_isBigO_of_lt_half hα'_lt
    ((moebiusSum_isBigO_iff_oddMoebiusSum_isBigO hα'_pos).mpr ?_)
  refine hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left α (1 / 4))

/-- **Unconditional sharpness below $1/2$ for the Farey exponential sum**: for every real exponent
$\alpha < 1/2$, $\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r}$ is **not**
$O(Q^\alpha)$ as $Q \to \infty$. -/
theorem not_fareyExpSum_isBigO_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ ((fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
      (fun Q : ℕ ↦ (Q : ℝ) ^ α)) := by
  intro hO
  refine not_moebiusSum_isBigO_of_lt_half hα ?_
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hO
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun Q hQ ↦ ?_⟩
  rwa [sum_fareyFinset_sdiff_zero_exp, ← Complex.ofReal_intCast, Complex.norm_real] at hQ

/-- Under `QuasiRiemannHypothesis β`, for every $\varepsilon > 0$ the odd Mertens function
satisfies $M_{\mathrm{odd}}(n) = O_\varepsilon(n^{\beta + \varepsilon})$. -/
theorem QuasiRiemannHypothesis.oddMoebiusSum_isBigO {β : ℝ} (hQRH : QuasiRiemannHypothesis β)
    {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β + ε)) := by
  have hβ_half : 1 / 2 ≤ β :=
    not_lt.mp fun hlt ↦ not_quasiRiemannHypothesis_of_lt_half hlt hQRH
  exact (moebiusSum_isBigO_iff_oddMoebiusSum_isBigO (by linarith)).mp (hQRH.moebiusSum_isBigO hε)

/-- Under `QuasiRiemannHypothesis β`, for every $\varepsilon > 0$ the Farey exponential sum
satisfies $\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} =
O_\varepsilon(Q^{\beta + \varepsilon})$. -/
theorem QuasiRiemannHypothesis.fareyExpSum_isBigO {β : ℝ} (hQRH : QuasiRiemannHypothesis β)
    {ε : ℝ} (hε : 0 < ε) :
    (fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
      (fun Q : ℕ ↦ (Q : ℝ) ^ (β + ε)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hQRH.moebiusSum_isBigO hε)
  refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono fun Q hQ ↦ ?_⟩
  rwa [sum_fareyFinset_sdiff_zero_exp, ← Complex.ofReal_intCast, Complex.norm_real]

/-- **Littlewood–Mertens characterization of $\mathrm{QRH}(\beta)$**: for every
$\beta \in \mathbb{R}$, `QuasiRiemannHypothesis β` holds if and only if
$M(n) = O_\varepsilon(n^{\beta + \varepsilon})$ as $n \to \infty$ for every $\varepsilon > 0$. -/
theorem quasiRiemannHypothesis_iff_moebiusSum_isBigO {β : ℝ} :
    QuasiRiemannHypothesis β ↔
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β + ε)) :=
  ⟨fun h _ hε ↦ h.moebiusSum_isBigO hε, quasiRiemannHypothesis_of_moebiusSum_isBigO⟩

/-- **Odd Mertens characterization of $\mathrm{QRH}(\beta)$**: for every $\beta \in \mathbb{R}$,
`QuasiRiemannHypothesis β` holds if and only if
$M_{\mathrm{odd}}(n) = O_\varepsilon(n^{\beta + \varepsilon})$ as $n \to \infty$ for every
$\varepsilon > 0$. -/
theorem quasiRiemannHypothesis_iff_oddMoebiusSum_isBigO {β : ℝ} :
    QuasiRiemannHypothesis β ↔
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β + ε)) := by
  refine ⟨fun h _ hε ↦ h.oddMoebiusSum_isBigO hε, fun hOdd ↦ ?_⟩
  rcases lt_or_ge β (1 / 2) with hlt | hge
  · exfalso
    set ε₀ : ℝ := max (1 / 4 - β) ((1 / 2 - β) / 2)
    have hε₀_pos : 0 < ε₀ :=
      lt_of_lt_of_le (by linarith : 0 < (1 / 2 - β) / 2) (le_max_right _ _)
    have hlt_half : β + ε₀ < 1 / 2 :=
      add_lt_of_lt_sub_left (max_lt (by linarith) (by linarith))
    exact not_oddMoebiusSum_isBigO_of_lt_half hlt_half (hOdd ε₀ hε₀_pos)
  · exact quasiRiemannHypothesis_of_moebiusSum_isBigO fun ε hε ↦
      (moebiusSum_isBigO_iff_oddMoebiusSum_isBigO (by linarith)).mpr (hOdd ε hε)

/-- **Franel–Landau Farey exponential sum characterization of $\mathrm{QRH}(\beta)$**: for every
$\beta \in \mathbb{R}$, `QuasiRiemannHypothesis β` holds if and only if
$\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} = O_\varepsilon(Q^{\beta + \varepsilon})$
as $Q \to \infty$ for every $\varepsilon > 0$. -/
theorem quasiRiemannHypothesis_iff_fareyExpSum_isBigO {β : ℝ} :
    QuasiRiemannHypothesis β ↔
      ∀ ε : ℝ, 0 < ε →
        (fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
          (fun Q : ℕ ↦ (Q : ℝ) ^ (β + ε)) := by
  rw [quasiRiemannHypothesis_iff_moebiusSum_isBigO]
  refine forall₂_congr fun ε _ ↦ ?_
  simp only [Asymptotics.isBigO_iff, sum_fareyFinset_sdiff_zero_exp,
    ← Complex.ofReal_intCast, Complex.norm_real]

/-- Under `RiemannHypothesis`, $M(n) = O_\varepsilon(n^{1/2 + \varepsilon})$ for every
$\varepsilon > 0$. -/
theorem RiemannHypothesis.moebiusSum_isBigO (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) :=
  (quasiRiemannHypothesis_half_iff.mpr hRH).moebiusSum_isBigO hε

/-- Under `RiemannHypothesis`, $M_{\mathrm{odd}}(n) = O_\varepsilon(n^{1/2 + \varepsilon})$ for
every $\varepsilon > 0$. -/
theorem RiemannHypothesis.oddMoebiusSum_isBigO (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) :=
  (quasiRiemannHypothesis_half_iff.mpr hRH).oddMoebiusSum_isBigO hε

/-- Under `RiemannHypothesis`,
$\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} = O_\varepsilon(Q^{1/2 + \varepsilon})$
for every $\varepsilon > 0$. -/
theorem RiemannHypothesis.fareyExpSum_isBigO (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    (fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
      (fun Q : ℕ ↦ (Q : ℝ) ^ ((1 / 2 : ℝ) + ε)) :=
  (quasiRiemannHypothesis_half_iff.mpr hRH).fareyExpSum_isBigO hε

/-- **Littlewood's 1912 Mertens equivalence for the Riemann Hypothesis**:
`RiemannHypothesis` holds if and only if
$M(n) = O_\varepsilon(n^{1/2 + \varepsilon})$ as $n \to \infty$ for every $\varepsilon > 0$. -/
theorem riemannHypothesis_iff_moebiusSum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ ↦ (moebiusSum n : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) := by
  rw [← quasiRiemannHypothesis_half_iff, quasiRiemannHypothesis_iff_moebiusSum_isBigO]

/-- **Odd Mertens equivalence for the Riemann Hypothesis**:
`RiemannHypothesis` holds if and only if
$M_{\mathrm{odd}}(n) = O_\varepsilon(n^{1/2 + \varepsilon})$ as $n \to \infty$ for every
$\varepsilon > 0$. -/
theorem riemannHypothesis_iff_oddMoebiusSum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun n : ℕ ↦ (oddMoebiusSum n : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ) + ε)) := by
  rw [← quasiRiemannHypothesis_half_iff, quasiRiemannHypothesis_iff_oddMoebiusSum_isBigO]

/-- **Farey exponential sum equivalence for the Riemann Hypothesis**:
`RiemannHypothesis` holds if and only if
$\sum_{r \in \mathcal{F}(Q) \setminus \{0\}} e^{2\pi i r} = O_\varepsilon(Q^{1/2 + \varepsilon})$
as $Q \to \infty$ for every $\varepsilon > 0$. -/
theorem riemannHypothesis_iff_fareyExpSum_isBigO :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε →
        (fun Q : ℕ ↦ ∑ r ∈ Rat.fareyFinset Q \ {0},
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) =O[Filter.atTop]
          (fun Q : ℕ ↦ (Q : ℝ) ^ ((1 / 2 : ℝ) + ε)) := by
  rw [← quasiRiemannHypothesis_half_iff, quasiRiemannHypothesis_iff_fareyExpSum_isBigO]

end

