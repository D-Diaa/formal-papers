module

public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Divisor Moment Bounds, von Mangoldt $L^2$ Energy, and Dyadic Hyperbolic Partitions

Foundational arithmetic moment estimates, coefficient $L^1$/$L^2$ energy bounds, and dyadic
hyperbolic domain decompositions for Vaughan's four-part partition of $\Lambda$ and bilinear
progression dispersion (following R. C. Vaughan 1977 and H. Davenport 2000, Chapters 24 and 28):

1. **Harmonic sums and cumulative divisor moments**:
   Real-valued harmonic partial sums `harmonicSum`, the divisor counting function `divisorCount`
   ($\tau(n)$), global submultiplicativity `divisorCount_mul_le`, the general Dirichlet
   divisor-switching identity `sum_Icc_sum_divisors_eq`, and the explicit first and second
   cumulative moment bounds `sum_Icc_divisorCount_le` and `sum_Icc_divisorCount_sq_le`.
2. **Von Mangoldt and Vaughan-weight $L^1$ and $L^2$ energy bounds**:
   Cumulative $L^1$ and $L^2$ energies `mangoldtEnergyL1` and `mangoldtEnergyL2` of the von
   Mangoldt function, elementary Dirichlet-floor and Chebyshev bounds
   (`sum_Icc_vonMangoldt_mul_div_eq_sum_log`, `sum_Icc_log_le_pred_mul_log`, `sum_Icc_log_le`,
   `sum_Icc_vonMangoldt_mul_div_le`, `mangoldtEnergyL1_le_linear`, `mangoldtEnergyL2_le`),
   general $L^2$ energy domination lemmas (`sum_Icc_sq_le_of_abs_le_log`,
   `sum_Icc_sq_le_of_abs_le_divisorCount`, `sum_Icc_sq_le_of_abs_le_divisorCount_mul_log`), and
   dyadic shell $L^2$ estimates (`sum_Ioc_divisorCount_sq_le`, `sum_Ioc_vonMangoldt_sq_le`,
   `sum_Ioc_sq_le_of_abs_le_log`, `sum_Ioc_sq_le_of_abs_le_divisorCount`).
3. **Dyadic hyperbolic scale partition**:
   Pairwise disjoint dyadic shells `dyadicShell U j` covering $(U, M]$ in at most
   $\lfloor \log_2(M / U) \rfloor + 1$ scales, together with the exact decomposition
   `sum_hyperbolicRegion_eq_sum_dyadicShell` and `sum_hyperbolicRegion_eq_sum_dyadicScale` of any
   bilinear sum over $\{(m, k) : U < m \land V < k \land m k \le N\}$ into at most
   $\lfloor \log_2 N \rfloor + 1$ disjoint dyadic $m$-shells, plus the single-scale Cauchy–Schwarz
   energy bound `sq_sum_dyadicShell_mul_le`.
4. **Small-parameter evaluations and sharpness counterexamples**:
   Exact evaluations at $N \in \{1, 2, 3, 4, 6\}$ (`divisorCount_two`, `divisorCount_three`,
   `divisorCount_four`, `divisorCount_six`, `sum_Icc_divisorCount_eval_small`,
   `sum_Icc_divisorCount_sq_eval_small`, `harmonicSum_two`, `harmonicSum_three`,
   `harmonicSum_four`, `harmonicSum_six`, `hyperbolicRegion_witness_six`), superlinear lower bounds
   `mul_log_sub_le_sum_Icc_divisorCount` and `mul_sq_log_add_one_sub_one_le_sum_Icc_divisorCount_sq`
   refuting any global linear $C N$ majorant (`not_exists_linear_bound_sum_Icc_divisorCount`,
   `not_exists_linear_bound_sum_Icc_divisorCount_sq`), and failure of strict multiplicativity
   $\tau(a b) = \tau(a)\,\tau(b)$ without coprimality (`divisorCount_two_mul_two_ne`,
   `divisorCount_mul_self_prime_lt`, `not_forall_divisorCount_mul_eq`).
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.DivisorMomentBounds

open Finset Real
open scoped ArithmeticFunction

/-! ### 1. Harmonic Numbers, Divisor Counting Function, and Cumulative Moments -/

/-- Real-valued $N$-th harmonic partial sum $H_N = \sum_{n=1}^{N} n^{-1}$. -/
noncomputable def harmonicSum (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹

/-- Definitional unfolding of `harmonicSum`. -/
theorem harmonicSum_def (N : ℕ) : harmonicSum N = ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ := rfl

/-- At $N = 0$, the harmonic partial sum over the empty interval $[1, 0]$ vanishes. -/
@[simp] theorem harmonicSum_zero : harmonicSum 0 = 0 := by simp [harmonicSum]

/-- At $N = 1$, the harmonic partial sum equals $1$. -/
@[simp] theorem harmonicSum_one : harmonicSum 1 = 1 := by simp [harmonicSum]

/-- Stepwise recurrence $H_{N+1} = H_N + (N + 1)^{-1}$ for all $N \in \mathbb{N}$. -/
theorem harmonicSum_succ (N : ℕ) :
    harmonicSum (N + 1) = harmonicSum N + ((N + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicSum_def, harmonicSum_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]

/-- Every harmonic partial sum is nonnegative. -/
theorem harmonicSum_nonneg (N : ℕ) : 0 ≤ harmonicSum N := by
  rw [harmonicSum_def]
  exact Finset.sum_nonneg fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)

/-- For $N \ge 1$, the harmonic partial sum $H_N$ is strictly positive (`H_N ≥ 1 > 0`). -/
theorem harmonicSum_pos {N : ℕ} (hN : 1 ≤ N) : 0 < harmonicSum N := by
  have hmem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hone : (1 : ℝ) ≤ harmonicSum N := by
    rw [harmonicSum_def]
    calc (1 : ℝ) = ((1 : ℕ) : ℝ)⁻¹ := by norm_num
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ :=
        Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ)⁻¹)
          (fun n _ ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hmem
  linarith

/-- Monotonicity of `harmonicSum` with respect to the upper summation limit. -/
theorem harmonicSum_mono : Monotone harmonicSum := by
  intro M N hMN
  rw [harmonicSum_def, harmonicSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
  intro n _ _
  exact inv_nonneg.mpr (Nat.cast_nonneg n)

/-- Bridge identifying `harmonicSum N` with the real cast of Mathlib's rational `harmonic N`. -/
theorem harmonicSum_eq_harmonic (N : ℕ) : harmonicSum N = (harmonic N : ℝ) := by
  rw [harmonicSum_def, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Rat.cast_inv, Rat.cast_natCast]

/-- Upper harmonic estimate $H_N \le 1 + \log N$ for every integer $N \ge 1$. -/
theorem harmonicSum_le {N : ℕ} (hN : 1 ≤ N) : harmonicSum N ≤ 1 + Real.log N := by
  have hfl := harmonic_floor_le_one_add_log (N : ℝ) (Nat.one_le_cast.mpr hN)
  rw [Nat.floor_natCast] at hfl
  rwa [harmonicSum_eq_harmonic]

/-- Lower harmonic estimate $\log(N + 1) \le H_N$ for every $N \in \mathbb{N}$. -/
theorem log_add_one_le_harmonicSum (N : ℕ) : Real.log ((N : ℝ) + 1) ≤ harmonicSum N := by
  rw [harmonicSum_eq_harmonic]
  have h := log_add_one_le_harmonic N
  rwa [Nat.cast_add, Nat.cast_one] at h

/-- Number of positive divisors $\tau(n) = \#\{d \in \mathbb{N} : d \mid n\}$ (with $\tau(0) = 0$
following `Nat.divisors 0 = ∅`). -/
def divisorCount (n : ℕ) : ℕ := n.divisors.card

/-- Definitional unfolding of `divisorCount`. -/
theorem divisorCount_def (n : ℕ) : divisorCount n = n.divisors.card := rfl

/-- By convention on `Nat.divisors 0`, $\tau(0) = 0$. -/
@[simp] theorem divisorCount_zero : divisorCount 0 = 0 := by simp [divisorCount]

/-- The unit integer $1$ has unique positive divisor $1$, so $\tau(1) = 1$. -/
@[simp] theorem divisorCount_one : divisorCount 1 = 1 := by simp [divisorCount]

/-- Every prime $p$ has exactly the two positive divisors $1$ and $p$, so $\tau(p) = 2$. -/
@[simp] theorem divisorCount_prime {p : ℕ} (hp : p.Prime) : divisorCount p = 2 := by
  rw [divisorCount_def, hp.divisors, Finset.card_pair hp.one_lt.ne]

/-- Prime-power evaluation $\tau(p^k) = k + 1$ for every prime $p$ and $k \in \mathbb{N}$. -/
theorem divisorCount_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorCount (p ^ k) = k + 1 := by
  rw [divisorCount_def, Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]

/-- Every positive integer $n \ge 1$ has at least one positive divisor, so $\tau(n) \ge 1$. -/
theorem divisorCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < divisorCount n := by
  rw [divisorCount_def, Finset.card_pos, Nat.nonempty_divisors]
  exact Nat.one_le_iff_ne_zero.mp hn

/-- Characterization of vanishing divisor count: $\tau(n) = 0 \iff n = 0$. -/
theorem divisorCount_eq_zero_iff (n : ℕ) : divisorCount n = 0 ↔ n = 0 := by
  rw [divisorCount_def, Finset.card_eq_zero, Nat.divisors_eq_empty]

/-- Trivial individual bound $\tau(n) \le n$ for every $n \in \mathbb{N}$. -/
theorem divisorCount_le_self (n : ℕ) : divisorCount n ≤ n := Nat.card_divisors_le_self n

/-- Representation of $\tau(n)$ as the indicator sum $\sum_{d \mid n} 1$ in $\mathbb{N}$. -/
theorem divisorCount_eq_sum_divisors_one (n : ℕ) : divisorCount n = ∑ _ ∈ n.divisors, 1 := by
  rw [divisorCount_def, Finset.sum_const, smul_eq_mul, mul_one]

/-- Real-cast representation $(\tau(n) : \mathbb{R}) = \sum_{d \mid n} 1$. -/
theorem cast_divisorCount_eq_sum_divisors (n : ℕ) :
    (divisorCount n : ℝ) = ∑ _ ∈ n.divisors, (1 : ℝ) := by
  rw [divisorCount_eq_sum_divisors_one, Nat.cast_sum, Nat.cast_one]

/-- Multiplicativity $\tau(a b) = \tau(a)\,\tau(b)$ on coprime integers $\gcd(a, b) = 1$. -/
theorem divisorCount_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    divisorCount (a * b) = divisorCount a * divisorCount b :=
  hab.card_divisors_mul

/-- Global submultiplicativity $\tau(a b) \le \tau(a)\,\tau(b)$ for all $a, b \in \mathbb{N}$,
proved by injecting $(a b).\mathrm{divisors}$ into
$a.\mathrm{divisors} \times b.\mathrm{divisors}$ via $d \mapsto (\gcd(d, a),\, d / \gcd(d, a))$. -/
theorem divisorCount_mul_le (a b : ℕ) :
    divisorCount (a * b) ≤ divisorCount a * divisorCount b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [divisorCount_def, divisorCount_def, divisorCount_def, ← Finset.card_product]
  let φ : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d a, d / Nat.gcd d a)
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    set g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hgd : g ∣ d := Nat.gcd_dvd_left d a
    have hga : g ∣ a := Nat.gcd_dvd_right d a
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd_scaled : g * (d / g) ∣ g * ((a / g) * b) := by
      have hleft : g * (d / g) = d := Nat.mul_div_cancel' hgd
      have hright : g * ((a / g) * b) = a * b := by
        rw [← mul_assoc, Nat.mul_div_cancel' hga]
      rw [hleft, hright]
      exact hd.1
    have hdvd_b : d / g ∣ b :=
      hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_scaled)
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hga, ha⟩, Nat.mem_divisors.mpr ⟨hdvd_b, hb⟩⟩)
  · intro d₁ _ d₂ _ heq
    have h₁ : (φ d₁).1 * (φ d₁).2 = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ a)
    have h₂ : (φ d₂).1 * (φ d₂).2 = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ a)
    rw [← h₁, ← h₂, heq]

/-- General Dirichlet divisor-switching identity on $[1, N]$:
$\sum_{n=1}^{N} \sum_{d \mid n} f(n, d)
= \sum_{d=1}^{N} \sum_{m=1}^{\lfloor N / d \rfloor} f(d m, d)$
for any commutative additive monoid $\beta$. -/
theorem sum_Icc_sum_divisors_eq {β : Type*} [AddCommMonoid β] (N : ℕ) (f : ℕ → ℕ → β) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, f n d =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), f (d * m) d := by
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun n ↦ n.divisors)
    (f := fun p ↦ f p.1 p.2)]
  rw [← Finset.sum_sigma (s := Finset.Icc 1 N) (t := fun d ↦ Finset.Icc 1 (N / d))
    (f := fun q ↦ f (q.1 * q.2) q.1)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    dsimp only at hn hd ⊢
    rw [Finset.mem_Icc] at hn
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, hn0⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 hdvd)
    have hd_le : d ≤ N := (Nat.le_of_dvd hn.1 hdvd).trans hn.2
    have hm_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) hd_pos
    have hm_le : n / d ≤ N / d := Nat.div_le_div_right hn.2
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩,
      Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨_, hd₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨_, hd₂⟩
    dsimp only at hd₁ hd₂ heq
    injection heq with hd_eq hm_eq
    subst hd_eq
    have hn₁ : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
    have hn₂ : d₁ * (n₂ / d₁) = n₂ := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
    have hn_eq : n₁ = n₂ := by rw [← hn₁, ← hn₂, hm_eq]
    subst hn_eq
    rfl
  · rintro ⟨d, m⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hm⟩
    dsimp only at hd hm
    rw [Finset.mem_Icc] at hd hm
    have hdm_pos : 1 ≤ d * m := Nat.mul_pos hd.1 hm.1
    have hdm_le : d * m ≤ N := (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)
    have hdiv : d * m / d = m := Nat.mul_div_cancel_left m hd.1
    refine ⟨⟨d * m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdm_pos, hdm_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d m, Nat.one_le_iff_ne_zero.mp hdm_pos⟩⟩, ?_⟩
    simp [hdiv]
  · rintro ⟨n, d⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    dsimp only at hd ⊢
    have hn_eq : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    rw [hn_eq]

/-- Exact Dirichlet divisor-switching identity
$\sum_{n=1}^{N} \tau(n) = \sum_{d=1}^{N} \lfloor N / d \rfloor$ for all $N \in \mathbb{N}$. -/
theorem sum_Icc_divisorCount_eq_sum_div (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, divisorCount n = ∑ d ∈ Finset.Icc 1 N, (N / d) := by
  calc ∑ n ∈ Finset.Icc 1 N, divisorCount n
      = ∑ n ∈ Finset.Icc 1 N, ∑ _ ∈ n.divisors, 1 :=
        Finset.sum_congr rfl fun n _ ↦ divisorCount_eq_sum_divisors_one n
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ _ ∈ Finset.Icc 1 (N / d), 1 :=
        sum_Icc_sum_divisors_eq N (fun _ _ ↦ 1)
    _ = ∑ d ∈ Finset.Icc 1 N, (N / d) := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp

/-- Exact harmonic upper bound $\sum_{n=1}^{N} \tau(n) \le N\,H_N$ for all $N \in \mathbb{N}$. -/
theorem sum_Icc_divisorCount_le_mul_harmonicSum (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ≤ N * harmonicSum N := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_divisorCount_eq_sum_div N
  rw [heq, harmonicSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le

/-- First cumulative divisor moment bound (Davenport, Chapter 28): for every integer $N \ge 1$,
$\sum_{n=1}^{N} \tau(n) \le N\,(1 + \log N)$. -/
theorem sum_Icc_divisorCount_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ≤ N * (1 + Real.log N) :=
  (sum_Icc_divisorCount_le_mul_harmonicSum N).trans
    (mul_le_mul_of_nonneg_left (harmonicSum_le hN) (Nat.cast_nonneg N))

/-- Harmonic divisor moment bound $\sum_{d=1}^{N} \tau(d) / d \le H_N^2$ for all $N \in \mathbb{N}$,
obtained by double summation over pairs $(a, b) \in [1, N]^2$ with $a b = d$. -/
theorem sum_Icc_divisorCount_div_le_harmonicSum_sq (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, (divisorCount d : ℝ) / d ≤ (harmonicSum N) ^ 2 := by
  calc ∑ d ∈ Finset.Icc 1 N, (divisorCount d : ℝ) / d
      = ∑ d ∈ Finset.Icc 1 N, ∑ _ ∈ d.divisors, (d : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [cast_divisorCount_eq_sum_divisors, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ one_div (d : ℝ)
    _ = ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), ((a * b : ℕ) : ℝ)⁻¹ :=
        sum_Icc_sum_divisors_eq N (fun d _ ↦ (d : ℝ)⁻¹)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hsub : Finset.Icc 1 (N / a) ⊆ Finset.Icc 1 N :=
          Finset.Icc_subset_Icc_right (Nat.div_le_self N a)
        calc ∑ b ∈ Finset.Icc 1 (N / a), ((a * b : ℕ) : ℝ)⁻¹
            = ∑ b ∈ Finset.Icc 1 (N / a), (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Nat.cast_mul, mul_inv]
          _ ≤ ∑ b ∈ Finset.Icc 1 N, (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ ↦ ?_
              exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg a))
                (inv_nonneg.mpr (Nat.cast_nonneg b))
    _ = (harmonicSum N) ^ 2 := by rw [← Finset.sum_mul_sum, sq, harmonicSum_def]

/-- Logarithmic harmonic divisor moment bound $\sum_{d=1}^{N} \tau(d) / d \le (1 + \log N)^2$
for every integer $N \ge 1$. -/
theorem sum_Icc_divisorCount_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, (divisorCount d : ℝ) / d ≤ (1 + Real.log N) ^ 2 :=
  (sum_Icc_divisorCount_div_le_harmonicSum_sq N).trans
    (pow_le_pow_left₀ (harmonicSum_nonneg N) (harmonicSum_le hN) 2)

/-- Exact divisor-switching identity for the cumulative second moment:
$\sum_{n=1}^{N} \tau(n)^2 = \sum_{d=1}^{N} \sum_{m=1}^{\lfloor N / d \rfloor} \tau(d m)$. -/
theorem sum_Icc_divisorCount_sq_eq (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), divisorCount (d * m) := by
  calc ∑ n ∈ Finset.Icc 1 N, (divisorCount n) ^ 2
      = ∑ n ∈ Finset.Icc 1 N, ∑ _ ∈ n.divisors, divisorCount n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, ← divisorCount_def, sq]
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), divisorCount (d * m) :=
        sum_Icc_sum_divisors_eq N (fun n _ ↦ divisorCount n)

/-- Harmonic-cube bound $\sum_{n=1}^{N} \tau(n)^2 \le N\,H_N^3$ for all $N \in \mathbb{N}$. -/
theorem sum_Icc_divisorCount_sq_le_mul_harmonicSum_cube (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 ≤ N * (harmonicSum N) ^ 3 := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (divisorCount (d * m) : ℝ) := by
    exact_mod_cast sum_Icc_divisorCount_sq_eq N
  rw [heq]
  calc ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), (divisorCount (d * m) : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 N,
          (divisorCount d : ℝ) * ∑ m ∈ Finset.Icc 1 (N / d), (divisorCount m : ℝ) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m _ ↦ by exact_mod_cast divisorCount_mul_le d m
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (divisorCount d : ℝ) * (((N : ℝ) / d) * harmonicSum N) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (divisorCount d))
        calc ∑ m ∈ Finset.Icc 1 (N / d), (divisorCount m : ℝ)
            ≤ (N / d : ℕ) * harmonicSum (N / d) := sum_Icc_divisorCount_le_mul_harmonicSum (N / d)
          _ ≤ ((N : ℝ) / d) * harmonicSum N :=
              mul_le_mul Nat.cast_div_le (harmonicSum_mono (Nat.div_le_self N d))
                (harmonicSum_nonneg (N / d)) (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg d))
    _ = N * harmonicSum N * ∑ d ∈ Finset.Icc 1 N, (divisorCount d : ℝ) / d := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ N * harmonicSum N * (harmonicSum N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_Icc_divisorCount_div_le_harmonicSum_sq N)
          (mul_nonneg (Nat.cast_nonneg N) (harmonicSum_nonneg N))
    _ = N * (harmonicSum N) ^ 3 := by ring

/-- Second cumulative divisor moment bound (Ramanujan / Davenport): for every integer $N \ge 1$,
$\sum_{n=1}^{N} \tau(n)^2 \le N\,(1 + \log N)^3$. -/
theorem sum_Icc_divisorCount_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 ≤ N * (1 + Real.log N) ^ 3 :=
  (sum_Icc_divisorCount_sq_le_mul_harmonicSum_cube N).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (harmonicSum_nonneg N) (harmonicSum_le hN) 3)
      (Nat.cast_nonneg N))

/-! ### 2. Von Mangoldt and Vaughan-Type Weight $L^1$ and $L^2$ Energy Bounds -/

/-- Cumulative $L^1$ energy $\sum_{n=1}^{N} \Lambda(n)$ of the von Mangoldt function. -/
noncomputable def mangoldtEnergyL1 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n

/-- Definitional unfolding of `mangoldtEnergyL1`. -/
theorem mangoldtEnergyL1_def (N : ℕ) :
    mangoldtEnergyL1 N = ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := rfl

/-- At $N = 0$, the von Mangoldt $L^1$ energy vanishes. -/
@[simp] theorem mangoldtEnergyL1_zero : mangoldtEnergyL1 0 = 0 := by simp [mangoldtEnergyL1]

/-- Since $\Lambda(1) = 0$, the von Mangoldt $L^1$ energy at $N = 1$ vanishes. -/
@[simp] theorem mangoldtEnergyL1_one : mangoldtEnergyL1 1 = 0 := by simp [mangoldtEnergyL1]

/-- Stepwise recurrence for `mangoldtEnergyL1`. -/
theorem mangoldtEnergyL1_succ (N : ℕ) :
    mangoldtEnergyL1 (N + 1) = mangoldtEnergyL1 N + ArithmeticFunction.vonMangoldt (N + 1) := by
  rw [mangoldtEnergyL1_def, mangoldtEnergyL1_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]

/-- Nonnegativity of `mangoldtEnergyL1`. -/
theorem mangoldtEnergyL1_nonneg (N : ℕ) : 0 ≤ mangoldtEnergyL1 N :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Monotonicity of `mangoldtEnergyL1`. -/
theorem mangoldtEnergyL1_mono : Monotone mangoldtEnergyL1 := by
  intro M N hMN
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
  intro _ _ _
  exact ArithmeticFunction.vonMangoldt_nonneg

/-- Identification of `mangoldtEnergyL1 N` with Chebyshev's $\psi(N)$. -/
theorem mangoldtEnergyL1_eq_chebyshev_psi (N : ℕ) : mangoldtEnergyL1 N = Chebyshev.psi N := by
  rw [mangoldtEnergyL1_def, Chebyshev.psi, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- Cumulative $L^2$ energy $\sum_{n=1}^{N} \Lambda(n)^2$ of the von Mangoldt function. -/
noncomputable def mangoldtEnergyL2 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2

/-- Definitional unfolding of `mangoldtEnergyL2`. -/
theorem mangoldtEnergyL2_def (N : ℕ) :
    mangoldtEnergyL2 N = ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n) ^ 2 := rfl

/-- At $N = 0$, the von Mangoldt $L^2$ energy vanishes. -/
@[simp] theorem mangoldtEnergyL2_zero : mangoldtEnergyL2 0 = 0 := by simp [mangoldtEnergyL2]

/-- Since $\Lambda(1) = 0$, the von Mangoldt $L^2$ energy at $N = 1$ vanishes. -/
@[simp] theorem mangoldtEnergyL2_one : mangoldtEnergyL2 1 = 0 := by simp [mangoldtEnergyL2]

/-- Stepwise recurrence for `mangoldtEnergyL2`. -/
theorem mangoldtEnergyL2_succ (N : ℕ) :
    mangoldtEnergyL2 (N + 1) =
      mangoldtEnergyL2 N + (ArithmeticFunction.vonMangoldt (N + 1)) ^ 2 := by
  rw [mangoldtEnergyL2_def, mangoldtEnergyL2_def, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]

/-- Nonnegativity of `mangoldtEnergyL2`. -/
theorem mangoldtEnergyL2_nonneg (N : ℕ) : 0 ≤ mangoldtEnergyL2 N :=
  Finset.sum_nonneg fun n _ ↦ sq_nonneg (ArithmeticFunction.vonMangoldt n)

/-- Monotonicity of `mangoldtEnergyL2`. -/
theorem mangoldtEnergyL2_mono : Monotone mangoldtEnergyL2 := by
  intro M N hMN
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN) ?_
  intro n _ _
  exact sq_nonneg (ArithmeticFunction.vonMangoldt n)

/-- Exact Chebyshev-Dirichlet floor identity
$\sum_{m=1}^{N} \Lambda(m)\,\lfloor N / m \rfloor = \sum_{n=1}^{N} \log n$, proved from
$\sum_{d \mid n} \Lambda(d) = \log n$. -/
theorem sum_Icc_vonMangoldt_mul_div_eq_sum_log (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N / m : ℕ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, Real.log n := by
  symm
  calc ∑ n ∈ Finset.Icc 1 N, Real.log n
      = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ n.divisors, ArithmeticFunction.vonMangoldt m :=
        Finset.sum_congr rfl fun _ _ ↦ ArithmeticFunction.vonMangoldt_sum.symm
    _ = ∑ m ∈ Finset.Icc 1 N, ∑ _ ∈ Finset.Icc 1 (N / m), ArithmeticFunction.vonMangoldt m :=
        sum_Icc_sum_divisors_eq N (fun _ m ↦ ArithmeticFunction.vonMangoldt m)
    _ = ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N / m : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Elementary Stirling-type upper bound $\sum_{n=1}^{N} \log n \le (N - 1) \log N$
valid for all $N \in \mathbb{N}$ (since $\log 1 = 0$). -/
theorem sum_Icc_log_le_pred_mul_log (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ ((N - 1 : ℕ) : ℝ) * Real.log N := by
  rcases N with _ | m
  · simp
  rw [Nat.add_sub_cancel]
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 m⟩
  rw [← Finset.sum_erase_add (Finset.Icc 1 (m + 1)) _ h1, Nat.cast_one, Real.log_one, add_zero]
  calc ∑ n ∈ (Finset.Icc 1 (m + 1)).erase 1, Real.log n
      ≤ ∑ _ ∈ (Finset.Icc 1 (m + 1)).erase 1, Real.log (m + 1 : ℕ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_mem := (Finset.mem_erase.mp hn).2
        rw [Finset.mem_Icc] at hn_mem
        exact Real.log_le_log (Nat.cast_pos.mpr hn_mem.1) (Nat.cast_le.mpr hn_mem.2)
    _ = (m : ℝ) * Real.log (m + 1 : ℕ) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem h1, Nat.card_Icc,
          Nat.add_sub_cancel, Nat.add_sub_cancel, nsmul_eq_mul]

/-- Upper bound $\sum_{n=1}^{N} \log n \le N \log N$ for every integer $N \ge 1$. -/
theorem sum_Icc_log_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log n ≤ N * Real.log N :=
  (sum_Icc_log_le_pred_mul_log N).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1))
      (Real.log_nonneg (Nat.one_le_cast.mpr hN)))

/-- Elementary bound $\sum_{m=1}^{N} \Lambda(m)\,\lfloor N / m \rfloor \le N \log N$ ($N \ge 1$). -/
theorem sum_Icc_vonMangoldt_mul_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt m * ((N / m : ℕ) : ℝ) ≤
      N * Real.log N := by
  rw [sum_Icc_vonMangoldt_mul_div_eq_sum_log]
  exact sum_Icc_log_le hN

/-- Elementary Chebyshev-free $L^1$ bound $\sum_{n=1}^{N} \Lambda(n) \le N \log N$ for $N \ge 1$,
using $1 \le \lfloor N / m \rfloor$ for every $1 \le m \le N$. -/
theorem mangoldtEnergyL1_le_mul_log {N : ℕ} (hN : 1 ≤ N) :
    mangoldtEnergyL1 N ≤ N * Real.log N := by
  rw [mangoldtEnergyL1_def]
  refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (sum_Icc_vonMangoldt_mul_div_le hN)
  rw [Finset.mem_Icc] at hm
  have hdiv : (1 : ℝ) ≤ ((N / m : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.div_pos hm.2 hm.1)
  calc ArithmeticFunction.vonMangoldt m
      = ArithmeticFunction.vonMangoldt m * 1 := (mul_one _).symm
    _ ≤ ArithmeticFunction.vonMangoldt m * ((N / m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg

/-- Elementary Chebyshev-free bound $\sum_{n=1}^{N} \Lambda(n) \le 2 N \log(N + 1)$
valid unconditionally for all $N \in \mathbb{N}$. -/
theorem mangoldtEnergyL1_le_two_mul_log_add_one (N : ℕ) :
    mangoldtEnergyL1 N ≤ 2 * N * Real.log ((N : ℝ) + 1) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hlog_le : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc mangoldtEnergyL1 N ≤ N * Real.log N := mangoldtEnergyL1_le_mul_log hN
    _ ≤ N * Real.log ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg N)
    _ ≤ 2 * N * Real.log ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_nn

/-- Chebyshev linear $L^1$ bound $\sum_{n=1}^{N} \Lambda(n) \le (\log 4 + 4)\,N$
for all $N \in \mathbb{N}$. -/
theorem mangoldtEnergyL1_le_linear (N : ℕ) :
    mangoldtEnergyL1 N ≤ (Real.log 4 + 4) * N := by
  rw [mangoldtEnergyL1_eq_chebyshev_psi]
  exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)

/-- Pointwise $\Lambda(n) \le \log N$ domination gives
$\sum_{n=1}^{N} \Lambda(n)^2 \le (\log N) \sum_{n=1}^{N} \Lambda(n)$ for $N \in \mathbb{N}$. -/
theorem mangoldtEnergyL2_le_log_mul_energyL1 (N : ℕ) :
    mangoldtEnergyL2 N ≤ Real.log N * mangoldtEnergyL1 N := by
  rw [mangoldtEnergyL2_def, mangoldtEnergyL1_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hlog_le : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
    ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (Nat.cast_pos.mpr hn.1) (Nat.cast_le.mpr hn.2))
  rw [sq]
  exact mul_le_mul_of_nonneg_right hlog_le ArithmeticFunction.vonMangoldt_nonneg

/-- Chebyshev-backed $L^2$ energy bound
$\sum_{n=1}^{N} \Lambda(n)^2 \le (\log 4 + 4)\,N \log N$ for every integer $N \ge 1$. -/
theorem mangoldtEnergyL2_le {N : ℕ} (hN : 1 ≤ N) :
    mangoldtEnergyL2 N ≤ (Real.log 4 + 4) * N * Real.log N := by
  calc mangoldtEnergyL2 N
      ≤ Real.log N * mangoldtEnergyL1 N := mangoldtEnergyL2_le_log_mul_energyL1 N
    _ ≤ Real.log N * ((Real.log 4 + 4) * N) :=
        mul_le_mul_of_nonneg_left (mangoldtEnergyL1_le_linear N)
          (Real.log_nonneg (Nat.one_le_cast.mpr hN))
    _ = (Real.log 4 + 4) * N * Real.log N := by ring

/-- Unconditional $L^2$ energy bound
$\sum_{n=1}^{N} \Lambda(n)^2 \le (\log 4 + 4)\,N \log(N + 1)$ for all $N \in \mathbb{N}$. -/
theorem mangoldtEnergyL2_le_mul_log_add_one (N : ℕ) :
    mangoldtEnergyL2 N ≤ (Real.log 4 + 4) * N * Real.log ((N : ℝ) + 1) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hlog_le : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
  have hcoef_nn : 0 ≤ (Real.log 4 + 4) * (N : ℝ) := by
    refine mul_nonneg ?_ (Nat.cast_nonneg N)
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  exact (mangoldtEnergyL2_le hN).trans (mul_le_mul_of_nonneg_left hlog_le hcoef_nn)

/-- General $L^2$ domination lemma for sequences bounded pointwise by $\log n$:
if $|a_n| \le \log n$ on $[1, N]$ with $N \ge 1$, then
$\sum_{n=1}^{N} a_n^2 \le N\,(\log N)^2$. -/
theorem sum_Icc_sq_le_of_abs_le_log {a : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (ha : ∀ n ∈ Finset.Icc 1 N, |a n| ≤ Real.log n) :
    ∑ n ∈ Finset.Icc 1 N, (a n) ^ 2 ≤ N * (Real.log N) ^ 2 := by
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have ha1_sq : (a 1) ^ 2 = 0 := by
    have ha1 := ha 1 h1
    rw [Nat.cast_one, Real.log_one] at ha1
    rw [abs_nonpos_iff.mp ha1, sq, mul_zero]
  rw [← Finset.sum_erase_add (Finset.Icc 1 N) _ h1, ha1_sq, add_zero]
  calc ∑ n ∈ (Finset.Icc 1 N).erase 1, (a n) ^ 2
      ≤ ∑ _ ∈ (Finset.Icc 1 N).erase 1, (Real.log N) ^ 2 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_mem := (Finset.mem_erase.mp hn).2
        have hn_bounds := Finset.mem_Icc.mp hn_mem
        have hbound : |a n| ≤ Real.log N :=
          (ha n hn_mem).trans
            (Real.log_le_log (Nat.cast_pos.mpr hn_bounds.1) (Nat.cast_le.mpr hn_bounds.2))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg (a n)) hbound 2
    _ = ((N - 1 : ℕ) : ℝ) * (Real.log N) ^ 2 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem h1, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ N * (Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) (sq_nonneg (Real.log N))

/-- General $L^2$ domination lemma for Vaughan divisor-type weights bounded pointwise by
$\tau(n)$: if $|b_n| \le \tau(n)$ on $[1, N]$ with $N \ge 1$, then
$\sum_{n=1}^{N} b_n^2 \le N\,(1 + \log N)^3$. -/
theorem sum_Icc_sq_le_of_abs_le_divisorCount {b : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hb : ∀ n ∈ Finset.Icc 1 N, |b n| ≤ divisorCount n) :
    ∑ n ∈ Finset.Icc 1 N, (b n) ^ 2 ≤ N * (1 + Real.log N) ^ 3 := by
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Icc_divisorCount_sq_le hN)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg (b n)) (hb n hn) 2

/-- General $L^2$ domination lemma for truncated Möbius-logarithm convolutions bounded pointwise
by $\tau(n) \log n$: if $|c_n| \le \tau(n) \log n$ on $[1, N]$ with $N \ge 1$, then
$\sum_{n=1}^{N} c_n^2 \le N\,(\log N)^2\,(1 + \log N)^3$. -/
theorem sum_Icc_sq_le_of_abs_le_divisorCount_mul_log {c : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hc : ∀ n ∈ Finset.Icc 1 N, |c n| ≤ divisorCount n * Real.log n) :
    ∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 ≤ N * (Real.log N) ^ 2 * (1 + Real.log N) ^ 3 := by
  calc ∑ n ∈ Finset.Icc 1 N, (c n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 * (Real.log N) ^ 2 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_bounds := Finset.mem_Icc.mp hn
        have hlog_le : Real.log n ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hn_bounds.1) (Nat.cast_le.mpr hn_bounds.2)
        have hbound : |c n| ≤ divisorCount n * Real.log N :=
          (hc n hn).trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg (divisorCount n)))
        calc (c n) ^ 2 = |c n| ^ 2 := (sq_abs (c n)).symm
          _ ≤ (divisorCount n * Real.log N) ^ 2 := pow_le_pow_left₀ (abs_nonneg (c n)) hbound 2
          _ = (divisorCount n : ℝ) ^ 2 * (Real.log N) ^ 2 := mul_pow _ _ 2
    _ = (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2) * (Real.log N) ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (N * (1 + Real.log N) ^ 3) * (Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_right (sum_Icc_divisorCount_sq_le hN) (sq_nonneg (Real.log N))
    _ = N * (Real.log N) ^ 2 * (1 + Real.log N) ^ 3 := by ring

/-- Dyadic shell $L^2$ divisor moment bound on $(M, 2 M]$ for $M \ge 1$. -/
theorem sum_Ioc_divisorCount_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ioc M (2 * M), (divisorCount n : ℝ) ^ 2 ≤
      2 * M * (1 + Real.log (2 * M : ℕ)) ^ 3 := by
  have h2M : 1 ≤ 2 * M := le_trans hM (Nat.le_mul_of_pos_left M (by decide))
  calc ∑ n ∈ Finset.Ioc M (2 * M), (divisorCount n : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 (2 * M), (divisorCount n : ℝ) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
          fun n _ _ ↦ sq_nonneg (divisorCount n : ℝ)
        rw [Finset.mem_Ioc] at hn
        exact Finset.mem_Icc.mpr ⟨le_trans hM (Nat.le_of_lt hn.1), hn.2⟩
    _ ≤ (2 * M : ℕ) * (1 + Real.log (2 * M : ℕ)) ^ 3 := sum_Icc_divisorCount_sq_le h2M
    _ = 2 * M * (1 + Real.log (2 * M : ℕ)) ^ 3 := by
        push_cast
        ring

/-- Dyadic shell $L^2$ von Mangoldt bound on $(M, 2 M]$ for $M \ge 1$. -/
theorem sum_Ioc_vonMangoldt_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      (Real.log 4 + 4) * (2 * M) * Real.log (2 * M : ℕ) := by
  have h2M : 1 ≤ 2 * M := le_trans hM (Nat.le_mul_of_pos_left M (by decide))
  calc ∑ n ∈ Finset.Ioc M (2 * M), (ArithmeticFunction.vonMangoldt n) ^ 2
      ≤ mangoldtEnergyL2 (2 * M) := by
        rw [mangoldtEnergyL2_def]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ ?_)
          fun n _ _ ↦ sq_nonneg (ArithmeticFunction.vonMangoldt n)
        rw [Finset.mem_Ioc] at hn
        exact Finset.mem_Icc.mpr ⟨le_trans hM (Nat.le_of_lt hn.1), hn.2⟩
    _ ≤ (Real.log 4 + 4) * (2 * M : ℕ) * Real.log (2 * M : ℕ) := mangoldtEnergyL2_le h2M
    _ = (Real.log 4 + 4) * (2 * M) * Real.log (2 * M : ℕ) := by
        push_cast
        ring

/-- Dyadic shell $L^2$ bound on $(M, 2 M]$ for sequences dominated by $\log n$:
if $M \ge 1$ and $|a_n| \le \log n$ on $(M, 2 M]$, then
$\sum_{M < n \le 2 M} a_n^2 \le M\,(\log(2 M))^2$. -/
theorem sum_Ioc_sq_le_of_abs_le_log {a : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (ha : ∀ n ∈ Finset.Ioc M (2 * M), |a n| ≤ Real.log n) :
    ∑ n ∈ Finset.Ioc M (2 * M), (a n) ^ 2 ≤ M * (Real.log (2 * M : ℕ)) ^ 2 := by
  calc ∑ n ∈ Finset.Ioc M (2 * M), (a n) ^ 2
      ≤ ∑ _ ∈ Finset.Ioc M (2 * M), (Real.log (2 * M : ℕ)) ^ 2 := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_bounds := Finset.mem_Ioc.mp hn
        have hn_pos : 0 < n := lt_of_lt_of_le
          (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hM)) (Nat.le_of_lt hn_bounds.1)
        have hbound : |a n| ≤ Real.log (2 * M : ℕ) :=
          (ha n hn).trans (Real.log_le_log (Nat.cast_pos.mpr hn_pos) (Nat.cast_le.mpr hn_bounds.2))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg (a n)) hbound 2
    _ = M * (Real.log (2 * M : ℕ)) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Ioc, two_mul, Nat.add_sub_cancel_left, nsmul_eq_mul]

/-- Dyadic shell $L^2$ bound on $(M, 2 M]$ for sequences dominated by $\tau(n)$:
if $M \ge 1$ and $|b_n| \le \tau(n)$ on $(M, 2 M]$, then
$\sum_{M < n \le 2 M} b_n^2 \le 2 M\,(1 + \log(2 M))^3$. -/
theorem sum_Ioc_sq_le_of_abs_le_divisorCount {b : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hb : ∀ n ∈ Finset.Ioc M (2 * M), |b n| ≤ divisorCount n) :
    ∑ n ∈ Finset.Ioc M (2 * M), (b n) ^ 2 ≤ 2 * M * (1 + Real.log (2 * M : ℕ)) ^ 3 := by
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (sum_Ioc_divisorCount_sq_le hM)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg (b n)) (hb n hn) 2

/-! ### 3. Dyadic Hyperbolic Scale Partition of $\{(m, k) : U < m \land V < k \land m k \le N\}$ -/

/-- The $j$-th dyadic base endpoint $M_j = U \cdot 2^j$ above threshold $U$. -/
def dyadicScale (U j : ℕ) : ℕ := U * 2 ^ j

/-- Definitional unfolding of `dyadicScale`. -/
theorem dyadicScale_def (U j : ℕ) : dyadicScale U j = U * 2 ^ j := rfl

/-- At $U = 0$, every dyadic scale endpoint is $0$. -/
@[simp] theorem dyadicScale_zero_left (j : ℕ) : dyadicScale 0 j = 0 := by simp [dyadicScale]

/-- At level $j = 0$, the dyadic scale endpoint equals $U$. -/
@[simp] theorem dyadicScale_zero_right (U : ℕ) : dyadicScale U 0 = U := by simp [dyadicScale]

/-- Doubling recurrence $M_{j+1} = 2 M_j$ for `dyadicScale`. -/
theorem dyadicScale_succ (U j : ℕ) : dyadicScale U (j + 1) = 2 * dyadicScale U j := by
  rw [dyadicScale_def, dyadicScale_def, pow_succ]
  ring

/-- For $U \ge 1$, every dyadic scale endpoint $M_j = U \cdot 2^j$ is strictly positive. -/
theorem dyadicScale_pos {U : ℕ} (hU : 1 ≤ U) (j : ℕ) : 0 < dyadicScale U j :=
  Nat.mul_pos hU (Nat.pow_pos (by decide))

/-- Reciprocal hyperbolic volume conservation $M_j \cdot \lfloor N / M_j \rfloor \le N$. -/
theorem dyadicScale_mul_div_le (U j N : ℕ) : dyadicScale U j * (N / dyadicScale U j) ≤ N :=
  Nat.mul_div_le N (dyadicScale U j)

/-- Half-open dyadic shell $(U \cdot 2^j, U \cdot 2^{j+1}] \cap \mathbb{N}$. -/
def dyadicShell (U j : ℕ) : Finset ℕ := Finset.Ioc (U * 2 ^ j) (U * 2 ^ (j + 1))

/-- Definitional unfolding of `dyadicShell`. -/
theorem dyadicShell_def (U j : ℕ) : dyadicShell U j = Finset.Ioc (U * 2 ^ j) (U * 2 ^ (j + 1)) :=
  rfl

/-- Representation of `dyadicShell U j` as `Finset.Ioc M_j (2 * M_j)` with $M_j = U \cdot 2^j$. -/
theorem dyadicShell_eq_Ioc_dyadicScale (U j : ℕ) :
    dyadicShell U j = Finset.Ioc (dyadicScale U j) (2 * dyadicScale U j) := by
  rw [dyadicShell_def, ← dyadicScale_succ, dyadicScale_def, dyadicScale_def]

/-- Membership characterization for `dyadicShell U j`. -/
theorem mem_dyadicShell {U j m : ℕ} :
    m ∈ dyadicShell U j ↔ U * 2 ^ j < m ∧ m ≤ U * 2 ^ (j + 1) :=
  Finset.mem_Ioc

/-- At $U = 0$, every dyadic shell is empty. -/
@[simp] theorem dyadicShell_zero_left (j : ℕ) : dyadicShell 0 j = ∅ := by simp [dyadicShell]

/-- At scale $j = 0$, `dyadicShell U 0 = Finset.Ioc U (2 * U)`. -/
theorem dyadicShell_zero_right (U : ℕ) : dyadicShell U 0 = Finset.Ioc U (2 * U) := by
  rw [dyadicShell_eq_Ioc_dyadicScale, dyadicScale_zero_right]

/-- Exact cardinality `#(dyadicShell U j) = U * 2 ^ j`. -/
theorem card_dyadicShell (U j : ℕ) : (dyadicShell U j).card = U * 2 ^ j := by
  rw [dyadicShell_eq_Ioc_dyadicScale, Nat.card_Ioc, two_mul,
    Nat.add_sub_cancel_left, dyadicScale_def]

/-- Strictly ordered dyadic shells are disjoint. -/
theorem disjoint_dyadicShell_of_lt {U j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    Disjoint (dyadicShell U j₁) (dyadicShell U j₂) := by
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_dyadicShell] at hm₁ hm₂
  have hpow : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hj)
  exact lt_irrefl m (lt_of_le_of_lt (hm₁.2.trans (Nat.mul_le_mul_left U hpow)) hm₂.1)

/-- Distinct dyadic shells `dyadicShell U j₁` and `dyadicShell U j₂` (`j₁ ≠ j₂`) are disjoint. -/
theorem disjoint_dyadicShell {U j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (dyadicShell U j₁) (dyadicShell U j₂) := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact disjoint_dyadicShell_of_lt hlt
  · exact False.elim (hne rfl)
  · exact (disjoint_dyadicShell_of_lt hgt).symm

/-- Pairwise disjointness of the family `j ↦ dyadicShell U j` on any index set `S : Set ℕ`. -/
theorem pairwiseDisjoint_dyadicShell (U : ℕ) (S : Set ℕ) : S.PairwiseDisjoint (dyadicShell U) :=
  fun _ _ _ _ hne ↦ disjoint_dyadicShell hne

/-- Every integer $m \in (U, M]$ (with $U \ge 1$) lies in `dyadicShell U j` at the explicit scale
$j = \lfloor \log_2((m - 1) / U) \rfloor \le \lfloor \log_2(M / U) \rfloor$. -/
theorem mem_biUnion_dyadicShell_of_mem_Ioc {U M m : ℕ} (hU : 1 ≤ U) (hm : m ∈ Finset.Ioc U M) :
    m ∈ (Finset.range (Nat.log 2 (M / U) + 1)).biUnion (dyadicShell U) := by
  rcases Finset.mem_Ioc.mp hm with ⟨hUm, hmM⟩
  set q := (m - 1) / U
  set j := Nat.log 2 q
  have hm_pos : 1 ≤ m := le_trans hU (Nat.le_of_lt hUm)
  have hq_ne : q ≠ 0 := Nat.one_le_iff_ne_zero.mp (Nat.div_pos (Nat.le_sub_one_of_lt hUm) hU)
  have hj_le : j ≤ Nat.log 2 (M / U) :=
    Nat.log_mono_right (Nat.div_le_div_right ((Nat.sub_le m 1).trans hmM))
  have hlow : U * 2 ^ j < m := by
    have hmul : U * 2 ^ j ≤ m - 1 :=
      (Nat.mul_le_mul_left U (Nat.pow_log_le_self 2 hq_ne)).trans (Nat.mul_div_le (m - 1) U)
    exact lt_of_le_of_lt hmul (Nat.sub_lt hm_pos (by decide))
  have hhigh : m ≤ U * 2 ^ (j + 1) := by
    have hpow_gt : q + 1 ≤ 2 ^ (j + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) q)
    have hdiv_mod : m - 1 < U * (q + 1) := by
      calc m - 1 = U * q + (m - 1) % U := (Nat.div_add_mod (m - 1) U).symm
        _ < U * q + U := Nat.add_lt_add_left (Nat.mod_lt (m - 1) hU) (U * q)
        _ = U * (q + 1) := by ring
    have hm_le_uq : m ≤ U * (q + 1) := by
      rw [← Nat.sub_add_cancel hm_pos]
      exact Nat.succ_le_of_lt hdiv_mod
    exact hm_le_uq.trans (Nat.mul_le_mul_left U hpow_gt)
  exact Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), mem_dyadicShell.mpr ⟨hlow, hhigh⟩⟩

/-- Covering of `Finset.Ioc U M` by at most `Nat.log 2 (M / U) + 1` dyadic shells (`U ≥ 1`). -/
theorem Ioc_subset_biUnion_dyadicShell {U M : ℕ} (hU : 1 ≤ U) :
    Finset.Ioc U M ⊆ (Finset.range (Nat.log 2 (M / U) + 1)).biUnion (dyadicShell U) :=
  fun _ hm ↦ mem_biUnion_dyadicShell_of_mem_Ioc hU hm

/-- Exact partition of `Finset.Ioc U M` into truncated dyadic shells (`U ≥ 1`). -/
theorem Ioc_eq_biUnion_dyadicShell_filter {U M : ℕ} (hU : 1 ≤ U) :
    Finset.Ioc U M =
      (Finset.range (Nat.log 2 (M / U) + 1)).biUnion
        (fun j ↦ (dyadicShell U j).filter (· ≤ M)) := by
  ext m
  constructor
  · intro hm
    rcases Finset.mem_biUnion.mp (mem_biUnion_dyadicShell_of_mem_Ioc hU hm) with ⟨j, hj, hmj⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hmj, (Finset.mem_Ioc.mp hm).2⟩⟩
  · intro hm
    rcases Finset.mem_biUnion.mp hm with ⟨j, _, hmj⟩
    rcases Finset.mem_filter.mp hmj with ⟨hm_shell, hmM⟩
    have hU_le : U ≤ U * 2 ^ j := by
      calc U = U * 1 := (mul_one U).symm
        _ ≤ U * 2 ^ j := Nat.mul_le_mul_left U (Nat.one_le_pow j 2 (by decide))
    exact Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hU_le (mem_dyadicShell.mp hm_shell).1, hmM⟩

/-- Vaughan Type II hyperbolic summation region
$\mathcal{H}(U, V, N) = \{(m, k) \in \mathbb{N}^2 : U < m \land V < k \land m k \le N\}$. -/
def hyperbolicRegion (U V N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc U N ×ˢ Finset.Ioc V N).filter (fun p ↦ p.1 * p.2 ≤ N)

/-- Definitional unfolding of `hyperbolicRegion`. -/
theorem hyperbolicRegion_def (U V N : ℕ) :
    hyperbolicRegion U V N =
      (Finset.Ioc U N ×ˢ Finset.Ioc V N).filter (fun p ↦ p.1 * p.2 ≤ N) := rfl

/-- Unconditional membership characterization for `hyperbolicRegion U V N`. -/
theorem mem_hyperbolicRegion {U V N : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolicRegion U V N ↔ U < p.1 ∧ V < p.2 ∧ p.1 * p.2 ≤ N := by
  rw [hyperbolicRegion_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨⟨hU, _⟩, ⟨hV, _⟩⟩, hprod⟩
    exact ⟨hU, hV, hprod⟩
  · rintro ⟨hU, hV, hprod⟩
    have hm_pos : 1 ≤ p.1 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le U) hU)
    have hk_pos : 1 ≤ p.2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le V) hV)
    exact ⟨⟨⟨hU, (Nat.le_mul_of_pos_right p.1 hk_pos).trans hprod⟩,
      ⟨hV, (Nat.le_mul_of_pos_left p.2 hm_pos).trans hprod⟩⟩, hprod⟩

/-- At $N = 0$, the hyperbolic region is empty. -/
@[simp] theorem hyperbolicRegion_zero_right (U V : ℕ) : hyperbolicRegion U V 0 = ∅ := by
  ext ⟨m, k⟩
  rw [mem_hyperbolicRegion]
  simp only [Finset.notMem_empty, iff_false, not_and]
  intro hU hV hprod
  have hm : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le U) hU)
  have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le V) hV)
  exact absurd (lt_of_lt_of_le (Nat.mul_pos hm hk) hprod) (lt_irrefl 0)

/-- The $j$-th dyadic slice of `hyperbolicRegion U V N` where `p.1 ∈ dyadicShell U j`. -/
def hyperbolicDyadicSlice (U V N j : ℕ) : Finset (ℕ × ℕ) :=
  (hyperbolicRegion U V N).filter (fun p ↦ p.1 ∈ dyadicShell U j)

/-- Definitional unfolding of `hyperbolicDyadicSlice`. -/
theorem hyperbolicDyadicSlice_def (U V N j : ℕ) :
    hyperbolicDyadicSlice U V N j =
      (hyperbolicRegion U V N).filter (fun p ↦ p.1 ∈ dyadicShell U j) := rfl

/-- Membership characterization for `hyperbolicDyadicSlice U V N j`. -/
theorem mem_hyperbolicDyadicSlice {U V N j : ℕ} {p : ℕ × ℕ} :
    p ∈ hyperbolicDyadicSlice U V N j ↔
      p.1 ∈ dyadicShell U j ∧ p.2 ∈ Finset.Ioc V (N / p.1) := by
  rw [hyperbolicDyadicSlice_def, Finset.mem_filter, mem_hyperbolicRegion, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨_, hV, hprod⟩, hshell⟩
    have hm_pos : 0 < p.1 :=
      lt_of_le_of_lt (Nat.zero_le (U * 2 ^ j)) (mem_dyadicShell.mp hshell).1
    have hprod_comm : p.2 * p.1 ≤ N := by
      rw [mul_comm]
      exact hprod
    exact ⟨hshell, hV, (Nat.le_div_iff_mul_le hm_pos).mpr hprod_comm⟩
  · rintro ⟨hshell, hV, hk_div⟩
    rcases mem_dyadicShell.mp hshell with ⟨hlow, _⟩
    have hm_pos : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le (U * 2 ^ j)) hlow
    have hU_lt : U < p.1 := by
      have hU_le : U ≤ U * 2 ^ j := by
        calc U = U * 1 := (mul_one U).symm
          _ ≤ U * 2 ^ j := Nat.mul_le_mul_left U (Nat.one_le_pow j 2 (by decide))
      exact lt_of_le_of_lt hU_le hlow
    have hprod : p.1 * p.2 ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm_pos).mp hk_div
    exact ⟨⟨hU_lt, hV, hprod⟩, hshell⟩

/-- Distinct dyadic slices of `hyperbolicRegion U V N` are disjoint. -/
theorem disjoint_hyperbolicDyadicSlice {U V N j₁ j₂ : ℕ} (hne : j₁ ≠ j₂) :
    Disjoint (hyperbolicDyadicSlice U V N j₁) (hyperbolicDyadicSlice U V N j₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact Finset.disjoint_left.mp (disjoint_dyadicShell hne)
    (mem_hyperbolicDyadicSlice.mp hp₁).1 (mem_hyperbolicDyadicSlice.mp hp₂).1

/-- Exact evaluation of a bilinear sum on a single slice `hyperbolicDyadicSlice U V N j`. -/
theorem sum_hyperbolicDyadicSlice {β : Type*} [AddCommMonoid β]
    (U V N j : ℕ) (F : ℕ → ℕ → β) :
    ∑ p ∈ hyperbolicDyadicSlice U V N j, F p.1 p.2 =
      ∑ m ∈ dyadicShell U j, ∑ k ∈ Finset.Ioc V (N / m), F m k := by
  rw [← Finset.sum_sigma (s := dyadicShell U j) (t := fun m ↦ Finset.Ioc V (N / m))
    (f := fun q ↦ F q.1 q.2)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, k⟩ hp
    rcases mem_hyperbolicDyadicSlice.mp hp with ⟨hm, hk⟩
    exact Finset.mem_sigma.mpr ⟨hm, hk⟩
  · rintro ⟨m₁, k₁⟩ _ ⟨m₂, k₂⟩ _ heq
    dsimp only at heq
    injection heq with hm_eq hk_eq
    subst hm_eq
    subst hk_eq
    rfl
  · rintro ⟨m, k⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨hm, hk⟩
    exact ⟨(m, k), mem_hyperbolicDyadicSlice.mpr ⟨hm, hk⟩, rfl⟩
  · rintro ⟨m, k⟩ _
    rfl

/-- Exact partition of `hyperbolicRegion U V N` into at most `Nat.log 2 (N / U) + 1` disjoint
dyadic slices (`1 ≤ U`). -/
theorem hyperbolicRegion_eq_biUnion_div {U : ℕ} (hU : 1 ≤ U) (V N : ℕ) :
    hyperbolicRegion U V N =
      (Finset.range (Nat.log 2 (N / U) + 1)).biUnion (hyperbolicDyadicSlice U V N) := by
  ext p
  constructor
  · intro hp
    rcases mem_hyperbolicRegion.mp hp with ⟨hUm, hVk, hprod⟩
    have hk_pos : 1 ≤ p.2 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le V) hVk)
    have hmN : p.1 ≤ N := (Nat.le_mul_of_pos_right p.1 hk_pos).trans hprod
    rcases Finset.mem_biUnion.mp
        (mem_biUnion_dyadicShell_of_mem_Ioc hU (Finset.mem_Ioc.mpr ⟨hUm, hmN⟩)) with ⟨j, hj, hmj⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hp, hmj⟩⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact (Finset.mem_filter.mp hpj).1

/-- Exact partition of `hyperbolicRegion U V N` indexed uniformly by
`j ∈ Finset.range (Nat.log 2 N + 1)` (`1 ≤ U`). -/
theorem hyperbolicRegion_eq_biUnion {U : ℕ} (hU : 1 ≤ U) (V N : ℕ) :
    hyperbolicRegion U V N =
      (Finset.range (Nat.log 2 N + 1)).biUnion (hyperbolicDyadicSlice U V N) := by
  ext p
  constructor
  · intro hp
    rw [hyperbolicRegion_eq_biUnion_div hU] at hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    have hlog_le : Nat.log 2 (N / U) ≤ Nat.log 2 N := Nat.log_mono_right (Nat.div_le_self N U)
    have hj_lt : j < Nat.log 2 N + 1 :=
      lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.add_le_add_right hlog_le 1)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, hpj⟩
  · intro hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact (Finset.mem_filter.mp hpj).1

/-- Exact dyadic decomposition of any bilinear sum over
$\{(m, k) : U < m \land V < k \land m k \le N\}$ into at most $\lfloor \log_2 N \rfloor + 1$
disjoint dyadic $m$-shells (`1 ≤ U`). -/
theorem sum_hyperbolicRegion_eq_sum_dyadicShell {β : Type*} [AddCommMonoid β]
    {U : ℕ} (hU : 1 ≤ U) (V N : ℕ) (F : ℕ → ℕ → β) :
    ∑ p ∈ hyperbolicRegion U V N, F p.1 p.2 =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ m ∈ dyadicShell U j, ∑ k ∈ Finset.Ioc V (N / m), F m k := by
  rw [hyperbolicRegion_eq_biUnion hU V N, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun j _ ↦ sum_hyperbolicDyadicSlice U V N j F
  · exact fun _ _ _ _ hne ↦ disjoint_hyperbolicDyadicSlice hne

/-- Ambient reciprocal-box dyadic decomposition: for each scale $j$ with $M_j = U \cdot 2^j$,
$m \in (M_j, 2 M_j]$ and $k$ ranges in the ambient interval $(V, \lfloor N / M_j \rfloor]$
cut out by $m k \le N$. -/
theorem sum_hyperbolicRegion_eq_sum_dyadicScale {β : Type*} [AddCommMonoid β]
    {U : ℕ} (hU : 1 ≤ U) (V N : ℕ) (F : ℕ → ℕ → β) :
    ∑ p ∈ hyperbolicRegion U V N, F p.1 p.2 =
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        ∑ m ∈ dyadicShell U j,
          ∑ k ∈ (Finset.Ioc V (N / dyadicScale U j)).filter (fun k ↦ m * k ≤ N), F m k := by
  rw [sum_hyperbolicRegion_eq_sum_dyadicShell hU V N F]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  rw [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ioc]
  rcases mem_dyadicShell.mp hm with ⟨hlow, _⟩
  have hM_pos : 0 < dyadicScale U j := dyadicScale_pos hU j
  have hm_pos : 0 < m := lt_of_lt_of_le hM_pos (Nat.le_of_lt (by rwa [dyadicScale_def]))
  constructor
  · rintro ⟨hVk, hk_div⟩
    have hprod : m * k ≤ N := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hm_pos).mp hk_div
    have hdiv_mono : N / m ≤ N / dyadicScale U j :=
      Nat.div_le_div_left (Nat.le_of_lt (by rwa [dyadicScale_def])) hM_pos
    exact ⟨⟨hVk, hk_div.trans hdiv_mono⟩, hprod⟩
  · rintro ⟨⟨hVk, _⟩, hprod⟩
    have hprod_comm : k * m ≤ N := by
      rw [mul_comm]
      exact hprod
    exact ⟨hVk, (Nat.le_div_iff_mul_le hm_pos).mpr hprod_comm⟩

/-- Triangle and box-relaxation bound decoupling $(m, k)$ on each dyadic scale
$(M_j, 2 M_j] \times (V, \lfloor N / M_j \rfloor]$. -/
theorem abs_sum_hyperbolicRegion_le_sum_dyadicScale {U : ℕ} (hU : 1 ≤ U)
    (V N : ℕ) (a b : ℕ → ℝ) :
    |∑ p ∈ hyperbolicRegion U V N, a p.1 * b p.2| ≤
      ∑ j ∈ Finset.range (Nat.log 2 N + 1),
        (∑ m ∈ dyadicShell U j, |a m|) *
          (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|) := by
  calc |∑ p ∈ hyperbolicRegion U V N, a p.1 * b p.2|
      ≤ ∑ p ∈ hyperbolicRegion U V N, |a p.1 * b p.2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ∑ m ∈ dyadicShell U j,
            ∑ k ∈ (Finset.Ioc V (N / dyadicScale U j)).filter (fun k ↦ m * k ≤ N),
              |a m| * |b k| := by
        rw [sum_hyperbolicRegion_eq_sum_dyadicScale hU V N (fun m k ↦ |a m * b k|)]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        exact Finset.sum_congr rfl fun k _ ↦ abs_mul (a m) (b k)
    _ ≤ ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          ∑ m ∈ dyadicShell U j, ∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |a m| * |b k| := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ ?_
        exact mul_nonneg (abs_nonneg (a m)) (abs_nonneg (b k))
    _ = ∑ j ∈ Finset.range (Nat.log 2 N + 1),
          (∑ m ∈ dyadicShell U j, |a m|) *
            (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|) :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul_sum _ _ _ _).symm

/-- Single-scale Cauchy–Schwarz $L^2$ energy bound on a decoupled dyadic hyperbolic box, using
$M_j \cdot \lfloor N / M_j \rfloor \le N$ so that the product of interval lengths never exceeds
$N$. -/
theorem sq_sum_dyadicShell_mul_le (U V N j : ℕ) (a b : ℕ → ℝ) :
    ((∑ m ∈ dyadicShell U j, |a m|) *
        (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|)) ^ 2 ≤
      N * (∑ m ∈ dyadicShell U j, (a m) ^ 2) *
        (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2) := by
  have hcs_m : (∑ m ∈ dyadicShell U j, |a m|) ^ 2 ≤
      (dyadicScale U j : ℝ) * ∑ m ∈ dyadicShell U j, (a m) ^ 2 := by
    have h1 :=
      Finset.sum_mul_sq_le_sq_mul_sq (dyadicShell U j) (fun _ ↦ (1 : ℝ)) (fun m ↦ |a m|)
    have hcard : ∑ _ ∈ dyadicShell U j, (1 : ℝ) ^ 2 = (dyadicScale U j : ℝ) := by
      rw [one_pow, Finset.sum_const, card_dyadicShell, ← dyadicScale_def, nsmul_eq_mul, mul_one]
    have hsq : ∑ m ∈ dyadicShell U j, |a m| ^ 2 = ∑ m ∈ dyadicShell U j, (a m) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ sq_abs (a m)
    have hlhs : ∑ m ∈ dyadicShell U j, (1 : ℝ) * |a m| = ∑ m ∈ dyadicShell U j, |a m| :=
      Finset.sum_congr rfl fun m _ ↦ one_mul |a m|
    rw [hlhs, hcard, hsq] at h1
    exact h1
  have hcs_k : (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|) ^ 2 ≤
      ((N / dyadicScale U j : ℕ) : ℝ) *
        ∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2 := by
    let K := Finset.Ioc V (N / dyadicScale U j)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ ↦ (1 : ℝ)) (fun k ↦ |b k|)
    have hcard_le : ∑ _ ∈ K, (1 : ℝ) ^ 2 ≤ ((N / dyadicScale U j : ℕ) : ℝ) := by
      rw [one_pow, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le (N / dyadicScale U j) V
    have hsq : ∑ k ∈ K, |b k| ^ 2 = ∑ k ∈ K, (b k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ sq_abs (b k)
    have hlhs : ∑ k ∈ K, (1 : ℝ) * |b k| = ∑ k ∈ K, |b k| :=
      Finset.sum_congr rfl fun k _ ↦ one_mul |b k|
    rw [hlhs, hsq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hcard_le
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k)))
  have hvol : (dyadicScale U j : ℝ) * ((N / dyadicScale U j : ℕ) : ℝ) ≤ N := by
    exact_mod_cast dyadicScale_mul_div_le U j N
  have henergy_nn : 0 ≤ (∑ m ∈ dyadicShell U j, (a m) ^ 2) *
      (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2) :=
    mul_nonneg (Finset.sum_nonneg fun m _ ↦ sq_nonneg (a m))
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg (b k))
  calc ((∑ m ∈ dyadicShell U j, |a m|) *
          (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|)) ^ 2
      = (∑ m ∈ dyadicShell U j, |a m|) ^ 2 *
          (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), |b k|) ^ 2 := mul_pow _ _ 2
    _ ≤ ((dyadicScale U j : ℝ) * ∑ m ∈ dyadicShell U j, (a m) ^ 2) *
          (((N / dyadicScale U j : ℕ) : ℝ) *
            ∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2) :=
        mul_le_mul hcs_m hcs_k (sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun m _ ↦ sq_nonneg (a m)))
    _ = ((dyadicScale U j : ℝ) * ((N / dyadicScale U j : ℕ) : ℝ)) *
          ((∑ m ∈ dyadicShell U j, (a m) ^ 2) *
            (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2)) := by ring
    _ ≤ N * ((∑ m ∈ dyadicShell U j, (a m) ^ 2) *
          (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2)) :=
        mul_le_mul_of_nonneg_right hvol henergy_nn
    _ = N * (∑ m ∈ dyadicShell U j, (a m) ^ 2) *
          (∑ k ∈ Finset.Ioc V (N / dyadicScale U j), (b k) ^ 2) := by ring

/-! ### 4. Small-Parameter Sanity Checks, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

/-- Exact evaluation $\tau(2) = 2$. -/
theorem divisorCount_two : divisorCount 2 = 2 := by decide

/-- Exact evaluation $\tau(3) = 2$. -/
theorem divisorCount_three : divisorCount 3 = 2 := by decide

/-- Exact evaluation $\tau(4) = 3$. -/
theorem divisorCount_four : divisorCount 4 = 3 := by decide

/-- Exact evaluation $\tau(6) = 4$. -/
theorem divisorCount_six : divisorCount 6 = 4 := by decide

/-- Cumulative first divisor moments $\sum_{n=1}^{N} \tau(n)$ at $N \in \{1, 2, 3, 4, 6\}$. -/
theorem sum_Icc_divisorCount_eval_small :
    (∑ n ∈ Finset.Icc 1 1, divisorCount n = 1) ∧
    (∑ n ∈ Finset.Icc 1 2, divisorCount n = 3) ∧
    (∑ n ∈ Finset.Icc 1 3, divisorCount n = 5) ∧
    (∑ n ∈ Finset.Icc 1 4, divisorCount n = 8) ∧
    (∑ n ∈ Finset.Icc 1 6, divisorCount n = 14) := by decide

/-- Cumulative second divisor moments $\sum_{n=1}^{N} \tau(n)^2$ at $N \in \{1, 2, 3, 4, 6\}$. -/
theorem sum_Icc_divisorCount_sq_eval_small :
    (∑ n ∈ Finset.Icc 1 1, (divisorCount n) ^ 2 = 1) ∧
    (∑ n ∈ Finset.Icc 1 2, (divisorCount n) ^ 2 = 5) ∧
    (∑ n ∈ Finset.Icc 1 3, (divisorCount n) ^ 2 = 9) ∧
    (∑ n ∈ Finset.Icc 1 4, (divisorCount n) ^ 2 = 18) ∧
    (∑ n ∈ Finset.Icc 1 6, (divisorCount n) ^ 2 = 38) := by decide

/-- Exact rational evaluation $H_2 = 3 / 2$. -/
theorem harmonicSum_two : harmonicSum 2 = 3 / 2 := by
  rw [harmonicSum_succ 1, harmonicSum_one]
  norm_num

/-- Exact rational evaluation $H_3 = 11 / 6$. -/
theorem harmonicSum_three : harmonicSum 3 = 11 / 6 := by
  rw [harmonicSum_succ 2, harmonicSum_two]
  norm_num

/-- Exact rational evaluation $H_4 = 25 / 12$. -/
theorem harmonicSum_four : harmonicSum 4 = 25 / 12 := by
  rw [harmonicSum_succ 3, harmonicSum_three]
  norm_num

/-- Exact rational evaluation $H_6 = 49 / 20$. -/
theorem harmonicSum_six : harmonicSum 6 = 49 / 20 := by
  rw [harmonicSum_succ 5, harmonicSum_succ 4, harmonicSum_four]
  norm_num

/-- Tightness at $N = 1$: `sum_Icc_divisorCount_sq_le` holds with equality $1 = 1 \cdot 1^3$. -/
theorem sum_Icc_divisorCount_sq_eq_bound_at_one :
    ∑ n ∈ Finset.Icc 1 1, (divisorCount n : ℝ) ^ 2 =
      (1 : ℕ) * (1 + Real.log (1 : ℕ)) ^ 3 := by simp

/-- Small-parameter verification of `sum_Icc_divisorCount_sq_le` at $N \in \{2, 3, 4, 6\}$. -/
theorem sum_Icc_divisorCount_sq_le_eval_small :
    (5 : ℝ) ≤ 2 * (1 + Real.log 2) ^ 3 ∧
    (9 : ℝ) ≤ 3 * (1 + Real.log 3) ^ 3 ∧
    (18 : ℝ) ≤ 4 * (1 + Real.log 4) ^ 3 ∧
    (38 : ℝ) ≤ 6 * (1 + Real.log 6) ^ 3 := by
  rcases sum_Icc_divisorCount_sq_eval_small with ⟨_, h2, h3, h4, h6⟩
  have hle2 := sum_Icc_divisorCount_sq_le (N := 2) (by decide)
  have hle3 := sum_Icc_divisorCount_sq_le (N := 3) (by decide)
  have hle4 := sum_Icc_divisorCount_sq_le (N := 4) (by decide)
  have hle6 := sum_Icc_divisorCount_sq_le (N := 6) (by decide)
  have hc2 : ∑ n ∈ Finset.Icc 1 2, (divisorCount n : ℝ) ^ 2 = 5 := by exact_mod_cast h2
  have hc3 : ∑ n ∈ Finset.Icc 1 3, (divisorCount n : ℝ) ^ 2 = 9 := by exact_mod_cast h3
  have hc4 : ∑ n ∈ Finset.Icc 1 4, (divisorCount n : ℝ) ^ 2 = 18 := by exact_mod_cast h4
  have hc6 : ∑ n ∈ Finset.Icc 1 6, (divisorCount n : ℝ) ^ 2 = 38 := by exact_mod_cast h6
  rw [hc2] at hle2
  rw [hc3] at hle3
  rw [hc4] at hle4
  rw [hc6] at hle6
  norm_num at hle2 hle3 hle4 hle6
  exact ⟨hle2, hle3, hle4, hle6⟩

/-- Non-vacuity witness: `mangoldtEnergyL1 2 = log 2 > 0` and
`mangoldtEnergyL2 2 = (log 2)^2 > 0`. -/
theorem mangoldtEnergy_two_pos : 0 < mangoldtEnergyL1 2 ∧ 0 < mangoldtEnergyL2 2 := by
  have hL1 : mangoldtEnergyL1 2 = Real.log 2 := by
    rw [mangoldtEnergyL1_succ 1, mangoldtEnergyL1_one, zero_add,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_two]
  have hL2 : mangoldtEnergyL2 2 = (Real.log 2) ^ 2 := by
    rw [mangoldtEnergyL2_succ 1, mangoldtEnergyL2_one, zero_add,
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, Nat.cast_two]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hL1, hL2]
  exact ⟨hpos, sq_pos_of_pos hpos⟩

/-- Explicit enumeration of the Type II hyperbolic lattice region $\mathcal{H}(1, 1, 6)$. -/
theorem hyperbolicRegion_witness_six :
    hyperbolicRegion 1 1 6 = {(2, 2), (2, 3), (3, 2)} := by decide

/-- Harmonic lower bound $N\,H_N - N \le \sum_{n=1}^{N} \tau(n)$ for all $N \in \mathbb{N}$,
using $\lfloor N / d \rfloor \ge N / d - 1$ for every $1 \le d \le N$. -/
theorem mul_harmonicSum_sub_le_sum_Icc_divisorCount (N : ℕ) :
    (N : ℝ) * harmonicSum N - N ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ((N / d : ℕ) : ℝ) := by
    exact_mod_cast sum_Icc_divisorCount_eq_sum_div N
  have hlhs : (N : ℝ) * harmonicSum N - N =
      ∑ d ∈ Finset.Icc 1 N, ((N : ℝ) * (d : ℝ)⁻¹ - 1) := by
    rw [harmonicSum_def, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [heq, hlhs]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [Finset.mem_Icc] at hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.1
  have hlt_nat : N < d * (N / d + 1) := by
    calc N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
      _ < d * (N / d) + d := Nat.add_lt_add_left (Nat.mod_lt N hd.1) (d * (N / d))
      _ = d * (N / d + 1) := by ring
  have hle_real : (N : ℝ) ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast le_of_lt hlt_nat
  refine le_of_mul_le_mul_right ?_ hd_pos
  have hcancel : ((N : ℝ) * (d : ℝ)⁻¹ - 1) * (d : ℝ) = (N : ℝ) - (d : ℝ) := by
    rw [sub_mul, mul_assoc, inv_mul_cancel₀ hd_pos.ne', mul_one, one_mul]
  rw [hcancel]
  linarith

/-- Superlinear logarithmic lower bound $N \log(N + 1) - N \le \sum_{n=1}^{N} \tau(n)$
for all $N \in \mathbb{N}$. -/
theorem mul_log_add_one_sub_le_sum_Icc_divisorCount (N : ℕ) :
    (N : ℝ) * Real.log ((N : ℝ) + 1) - N ≤
      ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) := by
  have hlog : (N : ℝ) * Real.log ((N : ℝ) + 1) ≤ (N : ℝ) * harmonicSum N :=
    mul_le_mul_of_nonneg_left (log_add_one_le_harmonicSum N) (Nat.cast_nonneg N)
  linarith [mul_harmonicSum_sub_le_sum_Icc_divisorCount N]

/-- Superlinear lower bound $N \log N - N \le \sum_{n=1}^{N} \tau(n)$ for every $N \ge 1$. -/
theorem mul_log_sub_le_sum_Icc_divisorCount {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) := by
  have hlog : Real.log N ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
  have hmul : (N : ℝ) * Real.log N ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg N)
  linarith [mul_log_add_one_sub_le_sum_Icc_divisorCount N]

/-- Finite Cauchy–Schwarz inequality $(\sum_{n=1}^{N} \tau(n))^2 \le N \sum_{n=1}^{N} \tau(n)^2$. -/
theorem sq_sum_Icc_divisorCount_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ)) ^ 2 ≤
      N * ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun _ ↦ (1 : ℝ)) (fun n ↦ (divisorCount n : ℝ))
  have hlhs : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) * (divisorCount n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) := Finset.sum_congr rfl fun _ _ ↦ one_mul _
  have hcard : ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) ^ 2 = (N : ℝ) := by
    rw [one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hlhs, hcard] at hcs
  exact hcs

/-- Superlinear second-moment lower bound
$N\,(\log(N + 1) - 1)^2 \le \sum_{n=1}^{N} \tau(n)^2$ valid for all $N \in \mathbb{N}$. -/
theorem mul_sq_log_add_one_sub_one_le_sum_Icc_divisorCount_sq (N : ℕ) :
    (N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mpr hN0)
  rcases le_or_gt 1 (Real.log ((N : ℝ) + 1)) with hge | hlt
  · have hsub_nn : 0 ≤ (N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) :=
      mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hge)
    have hfirst : (N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) ≤
        ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) := by
      linarith [mul_log_add_one_sub_le_sum_Icc_divisorCount N]
    have hsq_le : ((N : ℝ) * (Real.log ((N : ℝ) + 1) - 1)) ^ 2 ≤
        (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hsub_nn hfirst 2).trans (sq_sum_Icc_divisorCount_le N)
    refine le_of_mul_le_mul_left ?_ hN_pos
    calc (N : ℝ) * ((N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) ^ 2)
        = ((N : ℝ) * (Real.log ((N : ℝ) + 1) - 1)) ^ 2 := by ring
      _ ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := hsq_le
  · have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hsq_le_one : (Real.log ((N : ℝ) + 1) - 1) ^ 2 ≤ 1 := by nlinarith
    have hsum_ge_N : (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := by
      calc (N : ℝ) = ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have h1 : (1 : ℝ) ≤ (divisorCount n : ℝ) :=
              Nat.one_le_cast.mpr (divisorCount_pos (Finset.mem_Icc.mp hn).1)
            nlinarith
    calc (N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) ^ 2
        ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hsq_le_one (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one (N : ℝ)
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 := hsum_ge_N

/-- Sharpness counterexample (no linear bound for the first moment): no constant $C \in \mathbb{R}$
satisfies $\sum_{n=1}^{N} \tau(n) \le C\,N$ for all $N \ge 1$. -/
theorem not_exists_linear_bound_sum_Icc_divisorCount :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ≤ C * N := by
  rintro ⟨C, hC⟩
  let B : ℝ := max C 0 + 2
  let N : ℕ := max 1 ⌈Real.exp B⌉₊
  have hN : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hexp_le : Real.exp B ≤ (N : ℝ) + 1 := by
    have hceil : Real.exp B ≤ (⌈Real.exp B⌉₊ : ℝ) := Nat.le_ceil (Real.exp B)
    have hmax : (⌈Real.exp B⌉₊ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hB_le_log : B ≤ Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_exp B]
    exact Real.log_le_log (Real.exp_pos B) hexp_le
  have hstep : C + 1 ≤ Real.log ((N : ℝ) + 1) - 1 := by
    linarith [le_max_left C 0]
  have hmul : (C + 1) * (N : ℝ) ≤ (N : ℝ) * Real.log ((N : ℝ) + 1) - N := by
    calc (C + 1) * (N : ℝ) = (N : ℝ) * (C + 1) := mul_comm _ _
      _ ≤ (N : ℝ) * (Real.log ((N : ℝ) + 1) - 1) :=
          mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg N)
      _ = (N : ℝ) * Real.log ((N : ℝ) + 1) - N := by ring
  linarith [mul_log_add_one_sub_le_sum_Icc_divisorCount N, hC N hN]

/-- Sharpness counterexample (no linear bound for the second moment): no constant $C \in \mathbb{R}$
satisfies $\sum_{n=1}^{N} \tau(n)^2 \le C\,N$ for all $N \ge 1$. -/
theorem not_exists_linear_bound_sum_Icc_divisorCount_sq :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, (divisorCount n : ℝ) ^ 2 ≤ C * N := by
  rintro ⟨C, hC⟩
  refine not_exists_linear_bound_sum_Icc_divisorCount ⟨C, fun N hN ↦ ?_⟩
  refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (hC N hN)
  have h1 : (1 : ℝ) ≤ (divisorCount n : ℝ) :=
    Nat.one_le_cast.mpr (divisorCount_pos (Finset.mem_Icc.mp hn).1)
  nlinarith

/-- Concrete counterexample to strict multiplicativity without coprimality at $a = 2, b = 2$:
$\tau(2 \cdot 2) = 3 \ne 4 = \tau(2)\,\tau(2)$. -/
theorem divisorCount_two_mul_two_ne :
    divisorCount (2 * 2) ≠ divisorCount 2 * divisorCount 2 := by decide

/-- Strict inequality $\tau(2 \cdot 2) < \tau(2)\,\tau(2)$ witnessing sharpness of
`divisorCount_mul_le` when $\gcd(a, b) > 1$. -/
theorem divisorCount_two_mul_two_lt :
    divisorCount (2 * 2) < divisorCount 2 * divisorCount 2 := by decide

/-- For every prime $p$, $\tau(p^2) = 3 < 4 = \tau(p)^2$, so strict multiplicativity fails at every
non-coprime prime pair $(p, p)$. -/
theorem divisorCount_mul_self_prime_lt {p : ℕ} (hp : p.Prime) :
    divisorCount (p * p) < divisorCount p * divisorCount p := by
  rw [← sq p, divisorCount_prime_pow hp 2, divisorCount_prime hp]
  decide

/-- Refutation of global multiplicativity without the coprimality hypothesis `Nat.Coprime a b`. -/
theorem not_forall_divisorCount_mul_eq :
    ¬ ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → divisorCount (a * b) = divisorCount a * divisorCount b :=
  fun hall ↦ divisorCount_two_mul_two_ne (hall 2 2 (by decide) (by decide))

end NumberTheory.SieveMethods.VaughanDispersion.DivisorMomentBounds
