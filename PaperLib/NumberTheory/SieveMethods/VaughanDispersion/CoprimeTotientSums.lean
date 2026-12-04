module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Euler Totient Supermultiplicativity, Conductor Rearrangement, and Coprime Defect Bounds

In the Bombieri–Vinogradov dispersion argument (H. Davenport, *Multiplicative Number Theory*,
3rd ed., GTM 74, Springer, 2000, Ch. 24 & Ch. 28; R. C. Vaughan, *C. R. Acad. Sci. Paris* 285
(1977), A981–A983), twisted prime sums modulo composite $q \le Q$ are reduced to primitive
characters $\chi^* \bmod d$ across conductors $d \mid q$ ($d > 1$) via four arithmetic pillars:

1. **Euler-totient supermultiplicativity and conductor quotients**: the exact identity
   $\varphi(a b)\,\varphi(\gcd(a, b)) = \varphi(a)\,\varphi(b)\,\gcd(a, b)$, supermultiplicativity
   $\varphi(a)\,\varphi(b) \le \varphi(a b)$ (strict for $a, b \ge 1$ iff $\gcd(a, b) > 1$), and
   $\varphi(q)^{-1} \le \varphi(d)^{-1}\,\varphi(q / d)^{-1}$ for $d \mid q$ ($q \ge 1$).
2. **Square-root bound and squarefree divisor expansion**: $n \le 2\,\varphi(n)^2$ for $n \ge 1$
   (unique equality at $n = 2$), $\varphi(n)^{-1} \le 2 / \sqrt{n}$, the convergent tail
   $\sum_{d=1}^K (d\,\varphi(d))^{-1} \le 6$, and
   $k / \varphi(k) = \sum_{d \mid k,\, \mu^2(d) = 1} \varphi(d)^{-1}$ for $k \ge 1$.
3. **Cumulative reciprocal-totient sums and Davenport rearrangement**: two-sided bounds
   $\log(R + 1) \le \mathrm{recipTotientSum}(R) \le 12 (\log R + 1)$, the double-modulus
   conductor rearrangement inequality, and two-sided dyadic conductor-shell bridges between
   $\varphi(d)^{-1}$ and $(1 / D)\,(d / \varphi(d))$ on $D < d \le \min(2 D, Q)$.
4. **Non-coprime prime-power defect bounds**: exact prime-factor evaluation and logarithmic upper
   bounds $\sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n)
   \le \log q \, (\lfloor \log_2 N \rfloor + 1) \le 2 \log(q + 1) \log(N + 2)$ ($q \ge 1$), plus
   character level-change error bounds, small-modulus checks at $q \in \{2, 4, 6, 12\}$, and
   sharpness counterexamples.

## Main declarations

- **Supermultiplicativity & conductor-quotient bounds**: `totient_eq_self_iff`,
  `totient_lt_self_iff`, `totient_mul_totient_gcd`, `totient_mul_eq_div_gcd_mul`,
  `totient_mul_ge`, `totient_mul_eq_iff`, `totient_mul_lt_iff`, `prod_totient_le_totient_prod`,
  `totient_mul_gcd_quotient_eq`, `totient_mul_div_le`, `totient_mul_div_eq_iff`,
  `totient_mul_div_lt_iff`, `inv_totient_le_mul_inv_totient_div`.
- **Square-root bound & squarefree expansion**: `le_totient_sq_of_odd`,
  `lt_totient_sq_of_odd_of_one_lt`, `two_pow_le_two_mul_totient_sq`, `le_two_mul_totient_sq`,
  `eq_two_mul_totient_sq_iff`, `inv_totient_le_sqrt_two_div_sqrt`, `inv_totient_le_two_div_sqrt`,
  `sum_Icc_two_inv_mul_sqrt_le`, `sum_Icc_one_inv_mul_sqrt_le`,
  `sum_Icc_inv_mul_totient_le_six`, `totient_prod_primes`, `div_totient_eq_prod_primeFactors`,
  `div_totient_eq_sum_filter_squarefree`, `div_totient_le_sum_divisors`.
- **Cumulative reciprocal-totient sums & conductor rearrangement**: `recipTotientSum`,
  `recipTotientSum_def`, `recipTotientSum_zero`, `recipTotientSum_one`, `recipTotientSum_succ`,
  `recipTotientSum_nonneg`, `recipTotientSum_pos`, `recipTotientSum_mono`,
  `sum_Icc_inv_le_log_add_one`, `recipTotientSum_le_six_mul`, `recipTotientSum_le`,
  `log_add_one_le_recipTotientSum`, `sum_Icc_divisors_gt_one_eq`,
  `sum_inv_totient_mul_divisors_le_tight`, `sum_inv_totient_mul_divisors_le`,
  `inv_totient_le_one_div_mul_div_totient`, `one_div_two_mul_div_totient_le_inv_totient`,
  `sum_Ioc_dyadic_inv_totient_mul_le`, `sum_Ioc_dyadic_inv_totient_mul_ge`.
- **Coprime prime-power defect & character level change**: `coprimeMangoldtDefect`,
  `coprimeMangoldtDefect_def`, `coprimeMangoldtDefect_zero_right`,
  `coprimeMangoldtDefect_one_right`, `coprimeMangoldtDefect_one_left`,
  `coprimeMangoldtDefect_nonneg`, `coprimeMangoldtDefect_eq_sum_primeFactors`,
  `sum_vonMangoldt_filter_one_lt_gcd_le_mul_natLog`, `sum_vonMangoldt_filter_one_lt_gcd_le`,
  `sum_vonMangoldt_filter_one_lt_gcd_le_two_mul_log`, `changeLevel_sub_eq_zero_of_gcd_eq_one`,
  `norm_changeLevel_sub_le_one_of_one_lt_gcd`, `norm_sum_vonMangoldt_changeLevel_sub_le_defect`,
  `norm_sum_vonMangoldt_changeLevel_sub_le`.
- **Small-parameter checks, witnesses & sharpness**: `totient_four`, `totient_six`,
  `totient_twelve`, `totient_mul_two_three_eq`, `totient_mul_two_two_lt`,
  `totient_mul_six_four_lt`, `totient_conductor_twelve_four_eq`,
  `totient_conductor_twelve_six_lt`, `two_eq_two_mul_totient_two_sq`, `recipTotientSum_two`,
  `recipTotientSum_four`, `recipTotientSum_six`, `recipTotientSum_twelve`,
  `coprimeMangoldtDefect_six_six`, `totient_mul_ne_of_one_lt_gcd`, `totient_two_mul_two_ne`,
  `exists_totient_mul_ne`, `not_forall_le_mul_totient_sq_of_lt_two`,
  `exists_gt_mul_totient_sq_of_lt_two`, `not_forall_inv_totient_le_div_sqrt_of_lt_sqrt_two`,
  `exists_recipTotientSum_gt`, `exists_pos_coprimeMangoldtDefect_and_rearrangement`.
-/

@[expose] public section

namespace NumberTheory.SieveMethods.VaughanDispersion.CoprimeTotientSums

/-! ### 1. Supermultiplicativity of Euler's Totient and Conductor-Quotient Factorization -/

section Supermultiplicativity

/-- For $g \ge 1$, Euler's totient satisfies $\varphi(g) = g$ if and only if $g = 1$. -/
theorem totient_eq_self_iff {g : ℕ} (hg : 1 ≤ g) : g.totient = g ↔ g = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ h1 ▸ Nat.totient_one⟩
  by_contra hne
  exact (Nat.totient_lt g (lt_of_le_of_ne hg (Ne.symm hne))).ne heq

/-- For $g \ge 1$, Euler's totient satisfies $\varphi(g) < g$ if and only if $1 < g$. -/
theorem totient_lt_self_iff {g : ℕ} (hg : 1 ≤ g) : g.totient < g ↔ 1 < g := by
  refine ⟨fun hlt ↦ ?_, Nat.totient_lt g⟩
  by_contra hle
  have heq : g = 1 := by omega
  rw [heq, Nat.totient_one] at hlt
  exact lt_irrefl 1 hlt

/-- Exact greatest-common-divisor product identity for Euler's totient function: for all
$a, b \in \mathbb{N}$, $\varphi(a b)\,\varphi(\gcd(a, b)) = \varphi(a)\,\varphi(b)\,\gcd(a, b)$. -/
theorem totient_mul_totient_gcd (a b : ℕ) :
    (a * b).totient * (Nat.gcd a b).totient = a.totient * b.totient * Nat.gcd a b := by
  rw [mul_comm (a * b).totient, Nat.totient_gcd_mul_totient_mul]

/-- Real-valued factorization of $\varphi(a b)$ in terms of $\varphi(a)\,\varphi(b)$ and the
defect ratio $\gcd(a, b) / \varphi(\gcd(a, b))$ for all $a, b \in \mathbb{N}$. -/
theorem totient_mul_eq_div_gcd_mul (a b : ℕ) :
    ((a * b).totient : ℝ) =
      (a.totient : ℝ) * (b.totient : ℝ) * ((Nat.gcd a b : ℝ) / ((Nat.gcd a b).totient : ℝ)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    have hgtot_ne : ((Nat.gcd a b).totient : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hg_pos).ne'
    have hid := congr_arg (Nat.cast : ℕ → ℝ) (totient_mul_totient_gcd a b)
    simp only [Nat.cast_mul] at hid
    rw [mul_div_assoc', eq_div_iff hgtot_ne]
    exact hid

/-- Supermultiplicativity of Euler's totient function: for all $a, b \in \mathbb{N}$ (with both
sides equal to $0$ when $a = 0$ or $b = 0$), $\varphi(a)\,\varphi(b) \le \varphi(a b)$. -/
theorem totient_mul_ge (a b : ℕ) : a.totient * b.totient ≤ (a * b).totient := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.totient_pos.mpr hg_pos)
    exact (Nat.mul_le_mul_left _ (Nat.totient_le _)).trans_eq (totient_mul_totient_gcd a b).symm

/-- For $a, b \ge 1$, $\varphi(a)\,\varphi(b) = \varphi(a b)$ holds iff $\gcd(a, b) = 1$. -/
theorem totient_mul_eq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.totient * b.totient = (a * b).totient ↔ Nat.Coprime a b := by
  have hg_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hab_pos : 0 < a.totient * b.totient :=
    Nat.mul_pos (Nat.totient_pos.mpr ha) (Nat.totient_pos.mpr hb)
  refine ⟨fun heq ↦ ?_, fun hcop ↦ (Nat.totient_mul hcop).symm⟩
  have hmul : a.totient * b.totient * (Nat.gcd a b).totient =
      a.totient * b.totient * Nat.gcd a b :=
    (congr_arg (· * (Nat.gcd a b).totient) heq).trans (totient_mul_totient_gcd a b)
  have hg_eq : (Nat.gcd a b).totient = Nat.gcd a b := Nat.eq_of_mul_eq_mul_left hab_pos hmul
  exact Nat.coprime_iff_gcd_eq_one.mpr ((totient_eq_self_iff hg_pos).mp hg_eq)

/-- Strict supermultiplicativity characterization: for $a, b \ge 1$,
$\varphi(a)\,\varphi(b) < \varphi(a b)$ holds if and only if $1 < \gcd(a, b)$. -/
theorem totient_mul_lt_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a.totient * b.totient < (a * b).totient ↔ 1 < Nat.gcd a b := by
  have hg_pos : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [Nat.lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩
    have hnot_cop : ¬ Nat.Coprime a b := fun hcop ↦ hne ((totient_mul_eq_iff ha hb).mpr hcop)
    rw [Nat.coprime_iff_gcd_eq_one] at hnot_cop
    omega
  · intro hg_gt
    refine ⟨totient_mul_ge a b, fun heq ↦ ?_⟩
    have hcop : Nat.Coprime a b := (totient_mul_eq_iff ha hb).mp heq
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    omega

/-- Finite-product supermultiplicativity of Euler's totient over an arbitrary `Finset`:
$\prod_{i \in s} \varphi(f(i)) \le \varphi\bigl(\prod_{i \in s} f(i)\bigr)$. -/
theorem prod_totient_le_totient_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (f i).totient) ≤ (∏ i ∈ s, f i).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans (totient_mul_ge (f a) (∏ i ∈ s, f i))

/-- Exact conductor-quotient totient identity for $d \mid q$:
$\varphi(q)\,\varphi(\gcd(d, q / d)) = \varphi(d)\,\varphi(q / d)\,\gcd(d, q / d)$. -/
theorem totient_mul_gcd_quotient_eq {d q : ℕ} (hdq : d ∣ q) :
    q.totient * (Nat.gcd d (q / d)).totient =
      d.totient * (q / d).totient * Nat.gcd d (q / d) := by
  rcases eq_or_ne q 0 with rfl | _hq0
  · simp
  · simpa [Nat.mul_div_cancel' hdq] using totient_mul_totient_gcd d (q / d)

/-- Conductor-quotient totient lower bound: whenever $d \mid q$,
$\varphi(d)\,\varphi(q / d) \le \varphi(q)$. -/
theorem totient_mul_div_le {d q : ℕ} (hdq : d ∣ q) :
    d.totient * (q / d).totient ≤ q.totient := by
  have hle := totient_mul_ge d (q / d)
  rwa [Nat.mul_div_cancel' hdq] at hle

/-- Unitary-divisor equality criterion for conductor-quotient factorization: for $1 \le q$ and
$d \mid q$, $\varphi(d)\,\varphi(q / d) = \varphi(q)$ holds iff $\gcd(d, q / d) = 1$. -/
theorem totient_mul_div_eq_iff {d q : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) :
    d.totient * (q / d).totient = q.totient ↔ Nat.Coprime d (q / d) := by
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq hq
  have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  have hiff := totient_mul_eq_iff hd_pos hqd_pos
  rwa [Nat.mul_div_cancel' hdq] at hiff

/-- Non-unitary strictness criterion for conductor-quotient factorization: for $1 \le q$ and
$d \mid q$, $\varphi(d)\,\varphi(q / d) < \varphi(q)$ holds iff $1 < \gcd(d, q / d)$. -/
theorem totient_mul_div_lt_iff {d q : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) :
    d.totient * (q / d).totient < q.totient ↔ 1 < Nat.gcd d (q / d) := by
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdq hq
  have hqd_pos : 1 ≤ q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  have hiff := totient_mul_lt_iff hd_pos hqd_pos
  rwa [Nat.mul_div_cancel' hdq] at hiff

/-- Reciprocal conductor-quotient inequality over $\mathbb{R}$: for $1 \le q$ and $d \mid q$,
$\varphi(q)^{-1} \le \varphi(d)^{-1}\,\varphi(q / d)^{-1}$. -/
theorem inv_totient_le_mul_inv_totient_div {d q : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) :
    (q.totient : ℝ)⁻¹ ≤ (d.totient : ℝ)⁻¹ * ((q / d).totient : ℝ)⁻¹ := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq hdq) hd_pos
  have hdtot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos)
  have hqdtot_pos : (0 : ℝ) < (q / d).totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqd_pos)
  have hcast : (d.totient : ℝ) * ((q / d).totient : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast totient_mul_div_le hdq
  rw [← mul_inv]
  exact inv_anti₀ (mul_pos hdtot_pos hqdtot_pos) hcast

end Supermultiplicativity

/-! ### 2. Square-Root Lower Bound and Squarefree Expansion of $k / \varphi(k)$ -/

section SqrtAndSquarefree

/-- Helper: for every odd prime power $p^k$ ($p \ge 3$ prime, $k \ge 1$), $p^k < \varphi(p^k)^2$. -/
private lemma odd_prime_pow_lt_totient_sq {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) :
    p ^ k < (p ^ k).totient ^ 2 := by
  rw [Nat.totient_prime_pow hp hk]
  have hp_lt : p < (p - 1) ^ 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 := ⟨p - 3, by omega⟩
    have hsub : m + 3 - 1 = m + 2 := by omega
    rw [hsub]
    nlinarith
  have hpk_pos : 0 < p ^ (k - 1) := Nat.pow_pos hp.pos
  have hpk_le : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ hpk_pos
  have hpk_eq : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  rw [hpk_eq, mul_pow]
  exact (Nat.mul_lt_mul_of_pos_left hp_lt hpk_pos).trans_le (Nat.mul_le_mul_right _ hpk_le)

/-- For every odd natural number $m$, $m \le \varphi(m)^2$. -/
theorem le_totient_sq_of_odd {m : ℕ} (hm : Odd m) : m ≤ m.totient ^ 2 := by
  revert hm
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ m
  · rintro ⟨k, hk⟩
    omega
  · intro p k hp ih_odd
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hp_ne_two : p ≠ 2 := fun h2 ↦ ih_odd.not_two_dvd_nat (h2 ▸ dvd_pow_self p hk0)
      have hp2 := hp.two_le
      exact (odd_prime_pow_lt_totient_sq hp (by omega) (Nat.pos_of_ne_zero hk0)).le
  · intro a b _ha _hb hcop iha ihb hodd
    rcases Nat.odd_mul.mp hodd with ⟨hodda, hoddb⟩
    rw [Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (iha hodda) (ihb hoddb)

/-- For every odd integer $m > 1$, strict inequality $m < \varphi(m)^2$ holds. -/
theorem lt_totient_sq_of_odd_of_one_lt {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    m < m.totient ^ 2 := by
  revert hm hm1
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ m
  · intro _ hlt
    omega
  · intro p k hp hodd hgt
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | _hk0
      · simp at hgt
      · omega
    have hp_ne_two : p ≠ 2 := fun h2 ↦ hodd.not_two_dvd_nat (h2 ▸ dvd_pow_self p (by omega))
    have hp2 := hp.two_le
    exact odd_prime_pow_lt_totient_sq hp (by omega) hk1
  · intro a b ha hb hcop iha _ihb hodd _hgt
    rcases Nat.odd_mul.mp hodd with ⟨hodda, hoddb⟩
    rw [Nat.totient_mul hcop, mul_pow]
    have hbtot_pos : 0 < b.totient ^ 2 := sq_pos_of_pos (Nat.totient_pos.mpr (by omega))
    exact (Nat.mul_le_mul_left a (le_totient_sq_of_odd hoddb)).trans_lt
      (Nat.mul_lt_mul_of_pos_right (iha hodda ha) hbtot_pos)

/-- For every exponent $k \in \mathbb{N}$, $2^k \le 2\,\varphi(2^k)^2$, with equality at $k = 1$. -/
theorem two_pow_le_two_mul_totient_sq (k : ℕ) : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rw [Nat.totient_prime_pow Nat.prime_two (Nat.pos_of_ne_zero hk0)]
    simp only [Nat.add_one_sub_one, mul_one]
    have hexp : 2 * (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * k - 1) := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    rw [hexp]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Sharp quadratic totient bound: for every integer $n \ge 1$, $n \le 2\,\varphi(n)^2$. -/
theorem le_two_mul_totient_sq {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let k : ℕ := n.factorization 2
  let m : ℕ := ordCompl[2] n
  have hdecomp : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left k
  have hnot_dvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have htot : n.totient = (2 ^ k).totient * m.totient := by
    rw [← hdecomp, Nat.totient_mul hcop]
  calc
    n = 2 ^ k * m := hdecomp.symm
    _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 :=
        Nat.mul_le_mul (two_pow_le_two_mul_totient_sq k) (le_totient_sq_of_odd hodd)
    _ = 2 * n.totient ^ 2 := by
        rw [htot]
        ring

/-- Exact equality characterization for $n \le 2\,\varphi(n)^2$: among positive integers $n \ge 1$,
$n = 2\,\varphi(n)^2$ holds if and only if $n = 2$. -/
theorem eq_two_mul_totient_sq_iff {n : ℕ} (hn : 1 ≤ n) :
    n = 2 * n.totient ^ 2 ↔ n = 2 := by
  constructor
  · intro heq
    have hn0 : n ≠ 0 := by omega
    let k : ℕ := n.factorization 2
    let m : ℕ := ordCompl[2] n
    have hdecomp : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_ordCompl Nat.prime_two hn0).pow_left k
    have hnot_dvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn0
    have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hm_pos : 1 ≤ m := Nat.ordCompl_pos 2 hn0
    have htot : n.totient = (2 ^ k).totient * m.totient := by
      rw [← hdecomp, Nat.totient_mul hcop]
    have hprod_eq : 2 ^ k * m = (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := by
      rw [hdecomp, heq, htot]
      ring
    have hm_eq_one : m = 1 := by
      by_contra hm_ne
      have hm_lt : m < m.totient ^ 2 :=
        lt_totient_sq_of_odd_of_one_lt hodd (lt_of_le_of_ne hm_pos (Ne.symm hm_ne))
      have h2k_pos : 0 < 2 * (2 ^ k).totient ^ 2 :=
        Nat.mul_pos two_pos (sq_pos_of_pos (Nat.totient_pos.mpr (Nat.pow_pos two_pos)))
      have hlt_prod := (Nat.mul_le_mul_right m (two_pow_le_two_mul_totient_sq k)).trans_lt
        (Nat.mul_lt_mul_of_pos_left hm_lt h2k_pos)
      exact hlt_prod.ne hprod_eq
    rw [hm_eq_one, mul_one, Nat.totient_one, one_pow, mul_one] at hprod_eq
    have hk_eq_one : k = 1 := by
      rcases eq_or_ne k 0 with h0 | hk0
      · rw [h0] at hprod_eq
        norm_num at hprod_eq
      · by_contra hk_ne
        rw [Nat.totient_prime_pow Nat.prime_two (by omega)] at hprod_eq
        simp only [Nat.add_one_sub_one, mul_one] at hprod_eq
        have hexp : 2 * (2 ^ (k - 1)) ^ 2 = 2 ^ (2 * k - 1) := by
          rw [← pow_mul, ← pow_succ']
          congr 1
          omega
        rw [hexp] at hprod_eq
        exact (Nat.pow_lt_pow_right one_lt_two (by omega : k < 2 * k - 1)).ne hprod_eq
    rw [← hdecomp, hm_eq_one, hk_eq_one]
    norm_num
  · rintro rfl
    decide

/-- Sharp square-root reciprocal bound: for $n \ge 1$, $\varphi(n)^{-1} \le \sqrt{2} / \sqrt{n}$. -/
theorem inv_totient_le_sqrt_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.totient : ℝ)⁻¹ ≤ Real.sqrt 2 / Real.sqrt n := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have htot_pos : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hcast : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq hn
  have hsqrt_le : Real.sqrt n ≤ Real.sqrt 2 * (n.totient : ℝ) := by
    calc
      Real.sqrt n ≤ Real.sqrt (2 * (n.totient : ℝ) ^ 2) := Real.sqrt_le_sqrt hcast
      _ = Real.sqrt 2 * Real.sqrt ((n.totient : ℝ) ^ 2) := Real.sqrt_mul zero_le_two _
      _ = Real.sqrt 2 * (n.totient : ℝ) := by rw [Real.sqrt_sq htot_pos.le]
  rw [inv_eq_one_div, div_le_div_iff₀ htot_pos hsqrt_pos, one_mul]
  exact hsqrt_le

/-- Rational-constant square-root reciprocal bound: for $n \ge 1$,
$\varphi(n)^{-1} \le 2 / \sqrt{n}$. -/
theorem inv_totient_le_two_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (n.totient : ℝ)⁻¹ ≤ 2 / Real.sqrt n := by
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left zero_le_two]
    norm_num
  exact (inv_totient_le_sqrt_two_div_sqrt hn).trans
    (div_le_div_of_nonneg_right hsqrt2_le (Real.sqrt_nonneg n))

/-- Telescoping bound on the $3/2$-power reciprocal sum from $2$ to $K$:
$\sum_{d=2}^K \frac{1}{d\sqrt{d}} \le 2$ for every $K \in \mathbb{N}$. -/
theorem sum_Icc_two_inv_mul_sqrt_le (K : ℕ) :
    ∑ d ∈ Finset.Icc 2 K, 1 / ((d : ℝ) * Real.sqrt d) ≤ 2 := by
  have hsub : Finset.Icc 2 K ⊆ (Finset.range K).map ⟨(· + 2), add_left_injective 2⟩ := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd2, hdK⟩
    refine Finset.mem_map.mpr ⟨d - 2, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp
    omega
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
    (Finset.sum_map _ _ (fun d : ℕ ↦ 1 / ((d : ℝ) * Real.sqrt d)))
  have h2 : ∑ j ∈ Finset.range K, 1 / (((j + 2 : ℕ) : ℝ) * Real.sqrt ((j + 2 : ℕ) : ℝ)) ≤
      2 / Real.sqrt ((0 + 1 : ℕ) : ℝ) - 2 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_range_sub' (fun j ↦ 2 / Real.sqrt ((j + 1 : ℕ) : ℝ)) K]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let a : ℝ := Real.sqrt ((j + 1 : ℕ) : ℝ)
    let b : ℝ := Real.sqrt ((j + 2 : ℕ) : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (j + 1))
    have hb2 : b * b = ((j + 2 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
    have hsq : b ^ 2 - a ^ 2 = 1 := by
      dsimp [a, b]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      ring
    have hdiff : 2 / a - 2 / b = 2 / (a * b * (b + a)) := by
      field_simp [ha.ne', hb.ne', (by positivity : 0 < b + a).ne']
      nlinarith
    have hj : j + 1 + 1 = j + 2 := by omega
    rw [hj]
    change 1 / (((j + 2 : ℕ) : ℝ) * b) ≤ 2 / a - 2 / b
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hab hb.le]
  simp only [zero_add, Nat.cast_one, Real.sqrt_one, div_one] at h2
  have htail_nn : (0 : ℝ) ≤ 2 / Real.sqrt ((K + 1 : ℕ) : ℝ) := by positivity
  linarith [h1.trans h2, htail_nn]

/-- Telescoping bound on the $3/2$-power reciprocal sum from $1$ to $K$:
$\sum_{d=1}^K \frac{1}{d\sqrt{d}} \le 3$ for every $K \in \mathbb{N}$. -/
theorem sum_Icc_one_inv_mul_sqrt_le (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, 1 / ((d : ℝ) * Real.sqrt d) ≤ 3 := by
  rcases eq_or_ne K 0 with rfl | _hK0
  · simp
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    linarith [sum_Icc_two_inv_mul_sqrt_le K]

/-- Uniform convergent upper bound on the divisor-totient tail series: for every $K \in \mathbb{N}$,
$\sum_{d=1}^K (d\,\varphi(d))^{-1} \le 6$. -/
theorem sum_Icc_inv_mul_totient_le_six (K : ℕ) :
    ∑ d ∈ Finset.Icc 1 K, ((d : ℝ) * (d.totient : ℝ))⁻¹ ≤ 6 := by
  calc
    ∑ d ∈ Finset.Icc 1 K, ((d : ℝ) * (d.totient : ℝ))⁻¹
      ≤ ∑ d ∈ Finset.Icc 1 K, 2 * (1 / ((d : ℝ) * Real.sqrt d)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
        rw [mul_inv]
        calc
          (d : ℝ)⁻¹ * (d.totient : ℝ)⁻¹
            ≤ (d : ℝ)⁻¹ * (2 / Real.sqrt d) :=
              mul_le_mul_of_nonneg_left (inv_totient_le_two_div_sqrt hd1) (inv_nonneg.mpr hd_pos.le)
          _ = 2 * (1 / ((d : ℝ) * Real.sqrt d)) := by ring
    _ = 2 * ∑ d ∈ Finset.Icc 1 K, 1 / ((d : ℝ) * Real.sqrt d) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 3 := mul_le_mul_of_nonneg_left (sum_Icc_one_inv_mul_sqrt_le K) zero_le_two
    _ = 6 := by norm_num

/-- Multiplicativity of Euler's totient across a finite set of distinct primes: if every $p \in s$
is prime, then $\varphi\bigl(\prod_{p \in s} p\bigr) = \prod_{p \in s} (p - 1)$. -/
theorem totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ t, q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq ↦ (Nat.coprime_primes hp (ht q hq)).mpr ?_
      rintro rfl
      exact hpt hq
    rw [Finset.prod_insert hpt, Nat.totient_mul hcop, Nat.totient_prime hp,
      Finset.prod_insert hpt, ih ht]

/-- Euler's prime-factor product formula for $k / \varphi(k)$ when $k \ge 1$:
$\frac{k}{\varphi(k)} = \prod_{p \mid k} \frac{p}{p - 1}$. -/
theorem div_totient_eq_prod_primeFactors {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / (k.totient : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have htot_ne : (k.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hk).ne'
  have hprod_ne : (∏ p ∈ k.primeFactors, ((p : ℝ) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have heq_nat := congr_arg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors k)
  simp only [Nat.cast_mul, Nat.cast_prod] at heq_nat
  have hp_sub : ∏ p ∈ k.primeFactors, ((p - 1 : ℕ) : ℝ) =
      ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simpa using Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_le
  rw [hp_sub] at heq_nat
  rw [Finset.prod_div_distrib, div_eq_div_iff htot_ne hprod_ne]
  linarith

/-- Exact squarefree divisor expansion of $k / \varphi(k)$ for $1 \le k$:
$\frac{k}{\varphi(k)} = \sum_{\substack{d \mid k \\ d \text{ squarefree}}} \frac{1}{\varphi(d)}$. -/
theorem div_totient_eq_sum_filter_squarefree {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / (k.totient : ℝ) = ∑ d ∈ k.divisors.filter Squarefree, (d.totient : ℝ)⁻¹ := by
  have hk0 : k ≠ 0 := by omega
  have hnorm : (UniqueFactorizationMonoid.normalizedFactors k).toFinset = k.primeFactors := by
    rw [Nat.factors_eq, List.toFinset_coe, Nat.toFinset_factors]
  have hterm : ∀ p ∈ k.primeFactors,
      (p : ℝ) / ((p : ℝ) - 1) = 1 + ((p - 1 : ℕ) : ℝ)⁻¹ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hp_prime.one_le
    rw [hcast, inv_eq_one_div, one_add_div hp1_ne]
    ring
  rw [div_totient_eq_prod_primeFactors hk, Finset.prod_congr rfl hterm, Finset.prod_one_add,
    Nat.sum_divisors_filter_squarefree hk0, hnorm]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_powerset] at hs
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
  rw [s.prod_val, Function.id_def, totient_prod_primes hs_prime, Nat.cast_prod,
    Finset.prod_inv_distrib]

/-- Divisor-sum upper bound on $k / \varphi(k)$ for $1 \le k$, obtained by dropping the
squarefreeness restriction: $\frac{k}{\varphi(k)} \le \sum_{d \mid k} \frac{1}{\varphi(d)}$. -/
theorem div_totient_le_sum_divisors {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) / (k.totient : ℝ) ≤ ∑ d ∈ k.divisors, (d.totient : ℝ)⁻¹ := by
  rw [div_totient_eq_sum_filter_squarefree hk]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity

end SqrtAndSquarefree

/-! ### 3. Cumulative Reciprocal-Totient Sums and Davenport's Conductor Rearrangement -/

section ConductorRearrangement

/-- Cumulative reciprocal Euler-totient sum up to $R$:
$\mathrm{recipTotientSum}(R) := \sum_{r=1}^R \varphi(r)^{-1}$. -/
noncomputable def recipTotientSum (R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, (r.totient : ℝ)⁻¹

/-- Definitional unfolding of `recipTotientSum`. -/
theorem recipTotientSum_def (R : ℕ) :
    recipTotientSum R = ∑ r ∈ Finset.Icc 1 R, (r.totient : ℝ)⁻¹ :=
  rfl

/-- At $R = 0$, the cumulative reciprocal-totient sum vanishes. -/
@[simp]
theorem recipTotientSum_zero : recipTotientSum 0 = 0 := by
  simp [recipTotientSum_def]

/-- At $R = 1$, the cumulative reciprocal-totient sum equals $1$. -/
@[simp]
theorem recipTotientSum_one : recipTotientSum 1 = 1 := by
  simp [recipTotientSum_def]

/-- Step recurrence for `recipTotientSum` at $R + 1$. -/
theorem recipTotientSum_succ (R : ℕ) :
    recipTotientSum (R + 1) = recipTotientSum R + ((R + 1).totient : ℝ)⁻¹ := by
  rw [recipTotientSum_def, recipTotientSum_def]
  have hsplit : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

/-- Nonnegativity of `recipTotientSum R` for every $R \in \mathbb{N}$. -/
theorem recipTotientSum_nonneg (R : ℕ) : 0 ≤ recipTotientSum R := by
  rw [recipTotientSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Monotonicity of `recipTotientSum` with respect to the upper limit. -/
theorem recipTotientSum_mono {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    recipTotientSum R₁ ≤ recipTotientSum R₂ := by
  rw [recipTotientSum_def, recipTotientSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  intro r hr
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hrR⟩
  exact Finset.mem_Icc.mpr ⟨hr1, hrR.trans h⟩

/-- Strict positivity of `recipTotientSum R` whenever $1 \le R$. -/
theorem recipTotientSum_pos {R : ℕ} (hR : 1 ≤ R) : 0 < recipTotientSum R := by
  have h1 : (1 : ℝ) = recipTotientSum 1 := recipTotientSum_one.symm
  linarith [recipTotientSum_mono hR]

/-- Helper identifying multiples of $d > 0$ in $[1, M]$ with the image of $[1, M / d]$ under
left multiplication by $d$. -/
private lemma filter_dvd_Icc_eq_image_mul {d : ℕ} (hd : 0 < d) (M : ℕ) :
    (Finset.Icc 1 M).filter (d ∣ ·) = (Finset.Icc 1 (M / d)).image (d * ·) := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hq1, hqM⟩, ⟨m, rfl⟩⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | _hm0
      · simp at hq1
      · omega
    exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d m ▸ hqM)⟩, rfl⟩
  · rintro ⟨m, ⟨hm1, hmM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hm1, mul_comm d m ▸ (Nat.le_div_iff_mul_le hd).mp hmM⟩,
      dvd_mul_right d m⟩

/-- Dirichlet hyperbola reindexing over all divisors $d \mid r$ on $[1, R]$. -/
private lemma sum_Icc_divisors_eq {β : Type*} [AddCommMonoid β] (R : ℕ) (g : ℕ → ℕ → β) :
    ∑ r ∈ Finset.Icc 1 R, ∑ d ∈ r.divisors, g d (r / d) =
      ∑ d ∈ Finset.Icc 1 R, ∑ m ∈ Finset.Icc 1 (R / d), g d m := by
  have h1 : ∀ r ∈ Finset.Icc 1 R,
      ∑ d ∈ r.divisors, g d (r / d) =
        ∑ d ∈ Finset.Icc 1 R, if d ∣ r then g d (r / d) else 0 := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrR⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨hdr, _⟩ ↦
      ⟨⟨Nat.pos_of_dvd_of_pos hdr hr1, (Nat.le_of_dvd hr1 hdr).trans hrR⟩, hdr⟩,
      fun ⟨_, hdr⟩ ↦ ⟨hdr, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul hd_pos R,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd_pos.ne' h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Nat.mul_div_cancel_left m hd_pos]

/-- Elementary harmonic upper bound: for every integer $R \ge 1$,
$\sum_{m=1}^R m^{-1} \le \log R + 1$. -/
theorem sum_Icc_inv_le_log_add_one {R : ℕ} (hR : 1 ≤ R) :
    ∑ m ∈ Finset.Icc 1 R, (m : ℝ)⁻¹ ≤ Real.log R + 1 := by
  induction R, hR using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hk1_pos.ne']
        ring
      linarith
    linarith

/-- Explicit logarithmic upper bound on `recipTotientSum` with constant $6$: for every
$R \in \mathbb{N}$ (including $R = 0$), $\mathrm{recipTotientSum}(R) \le 6 (\log R + 1)$. -/
theorem recipTotientSum_le_six_mul (R : ℕ) :
    recipTotientSum R ≤ 6 * (Real.log R + 1) := by
  rcases eq_or_ne R 0 with rfl | hR0
  · simp
  · have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
    rw [recipTotientSum_def]
    have h1 : ∑ r ∈ Finset.Icc 1 R, (r.totient : ℝ)⁻¹ ≤
        ∑ r ∈ Finset.Icc 1 R, ∑ d ∈ r.divisors,
          ((d : ℝ) * (d.totient : ℝ))⁻¹ * ((r / d : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
      have hdiv := div_le_div_of_nonneg_right (div_totient_le_sum_divisors hr1) hr_pos.le
      have hlhs : ((r : ℝ) / (r.totient : ℝ)) / (r : ℝ) = (r.totient : ℝ)⁻¹ := by
        field_simp [hr_pos.ne']
      rw [hlhs, div_eq_mul_inv, Finset.sum_mul] at hdiv
      refine hdiv.trans_eq (Finset.sum_congr rfl fun d hd ↦ ?_)
      have hprod : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)).symm
      rw [hprod, mul_inv, mul_inv (d : ℝ)]
      ring
    rw [sum_Icc_divisors_eq R
      (fun d m ↦ ((d : ℝ) * (d.totient : ℝ))⁻¹ * (m : ℝ)⁻¹)] at h1
    have h2 : ∑ d ∈ Finset.Icc 1 R, ∑ m ∈ Finset.Icc 1 (R / d),
          ((d : ℝ) * (d.totient : ℝ))⁻¹ * (m : ℝ)⁻¹ ≤
        (∑ d ∈ Finset.Icc 1 R, ((d : ℝ) * (d.totient : ℝ))⁻¹) *
          (∑ m ∈ Finset.Icc 1 R, (m : ℝ)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmR⟩
      exact Finset.mem_Icc.mpr ⟨hm1, hmR.trans (Nat.div_le_self R d)⟩
    have hharm_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 R, (m : ℝ)⁻¹ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact (h1.trans h2).trans
      (mul_le_mul (sum_Icc_inv_mul_totient_le_six R) (sum_Icc_inv_le_log_add_one hR1)
        hharm_nn (by norm_num))

/-- Davenport cumulative reciprocal-totient upper bound: for every $R \in \mathbb{N}$ (including
$R = 0$, where $0 \le 12$), $\mathrm{recipTotientSum}(R) \le 12 (\log R + 1)$. -/
theorem recipTotientSum_le (R : ℕ) :
    recipTotientSum R ≤ 12 * (Real.log R + 1) := by
  have hlog_nn : 0 ≤ Real.log (R : ℝ) + 1 := by
    rcases eq_or_ne R 0 with rfl | _hR0
    · simp
    · linarith [Real.log_natCast_nonneg R]
  linarith [recipTotientSum_le_six_mul R]

/-- Matching logarithmic lower bound on `recipTotientSum`: for every $R \in \mathbb{N}$,
$\log(R + 1) \le \mathrm{recipTotientSum}(R)$. -/
theorem log_add_one_le_recipTotientSum (R : ℕ) :
    Real.log ((R : ℝ) + 1) ≤ recipTotientSum R := by
  induction R with
  | zero => simp
  | succ k ih =>
    rw [recipTotientSum_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have hlog_step : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hquot : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) =
          1 + (((k + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hk1_pos.ne']
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      rw [Real.log_div hk2_pos.ne' hk1_pos.ne', hquot] at hlog
      linarith
    have htot_le : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ ((k + 1).totient : ℝ)⁻¹ := by
      have hpos : (0 : ℝ) < (k + 1).totient :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.succ_pos k))
      exact inv_anti₀ hpos (by exact_mod_cast Nat.totient_le (k + 1))
    linarith

/-- Exact reindexing identity for sums over nontrivial divisors $d \mid q$, $d > 1$, across moduli
$1 \le q \le Q$: setting $r = q / d$ bijects the index set with $2 \le d \le Q$ and
$1 \le r \le \lfloor Q / d \rfloor$. -/
theorem sum_Icc_divisors_gt_one_eq {β : Type*} [AddCommMonoid β] (Q : ℕ) (g : ℕ → ℕ → β) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ d ∈ q.divisors.filter (· > 1), g q d =
      ∑ d ∈ Finset.Icc 2 Q, ∑ r ∈ Finset.Icc 1 (Q / d), g (d * r) d := by
  have h1 : ∀ q ∈ Finset.Icc 1 Q,
      ∑ d ∈ q.divisors.filter (· > 1), g q d =
        ∑ d ∈ Finset.Icc 2 Q, if d ∣ q then g q d else 0 := by
    intro q hq
    rcases Finset.mem_Icc.mp hq with ⟨hq1, hqQ⟩
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, gt_iff_lt]
    exact ⟨fun ⟨⟨hdq, _⟩, hd1⟩ ↦ ⟨⟨by omega, (Nat.le_of_dvd hq1 hdq).trans hqQ⟩, hdq⟩,
      fun ⟨⟨hd2, _⟩, hdq⟩ ↦ ⟨⟨hdq, by omega⟩, by omega⟩⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_two (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul hd_pos Q,
    Finset.sum_image (fun _ _ _ _ h ↦ mul_right_injective₀ hd_pos.ne' h)]

/-- Quotient-sensitive form of Davenport's double-modulus conductor rearrangement inequality:
retaining the exact inner cutoff $\lfloor Q / d \rfloor$ yields
$\sum_{q=1}^Q \varphi(q)^{-1} \sum_{d \mid q,\, d > 1} F(d)
  \le \sum_{d=2}^Q \mathrm{recipTotientSum}(\lfloor Q / d \rfloor)\,\varphi(d)^{-1} F(d)$. -/
theorem sum_inv_totient_mul_divisors_le_tight (Q : ℕ) {F : ℕ → ℝ} (hF : ∀ d, 0 ≤ F d) :
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.filter (· > 1), F d) ≤
      ∑ d ∈ Finset.Icc 2 Q, recipTotientSum (Q / d) * ((d.totient : ℝ)⁻¹ * F d) := by
  simp_rw [Finset.mul_sum]
  rw [sum_Icc_divisors_gt_one_eq Q (fun q d ↦ (q.totient : ℝ)⁻¹ * F d)]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  calc
    ∑ r ∈ Finset.Icc 1 (Q / d), ((d * r).totient : ℝ)⁻¹ * F d
      ≤ ∑ r ∈ Finset.Icc 1 (Q / d), (r.totient : ℝ)⁻¹ * ((d.totient : ℝ)⁻¹ * F d) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hdr1 : 1 ≤ d * r := Nat.mul_pos (by omega) (Finset.mem_Icc.mp hr).1
        have hinv := inv_totient_le_mul_inv_totient_div hdr1 (dvd_mul_right d r)
        rw [Nat.mul_div_cancel_left r (by omega : 0 < d)] at hinv
        calc
          ((d * r).totient : ℝ)⁻¹ * F d
            ≤ ((d.totient : ℝ)⁻¹ * (r.totient : ℝ)⁻¹) * F d :=
              mul_le_mul_of_nonneg_right hinv (hF d)
          _ = (r.totient : ℝ)⁻¹ * ((d.totient : ℝ)⁻¹ * F d) := by ring
    _ = recipTotientSum (Q / d) * ((d.totient : ℝ)⁻¹ * F d) := by
        rw [← Finset.sum_mul, recipTotientSum_def]

/-- **Davenport's Double-Modulus Conductor Rearrangement Inequality** (Davenport, Ch. 28): for any
nonnegative weight $F : \mathbb{N} \to \mathbb{R}$ and any modulus cutoff $Q \in \mathbb{N}$,
$\sum_{q=1}^Q \frac{1}{\varphi(q)} \sum_{\substack{d \mid q \\ d > 1}} F(d)
  \le \mathrm{recipTotientSum}(Q) \sum_{d=2}^Q \frac{F(d)}{\varphi(d)}$. -/
theorem sum_inv_totient_mul_divisors_le (Q : ℕ) {F : ℕ → ℝ} (hF : ∀ d, 0 ≤ F d) :
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.filter (· > 1), F d) ≤
      (recipTotientSum Q) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * F d := by
  calc
    ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.filter (· > 1), F d)
      ≤ ∑ d ∈ Finset.Icc 2 Q, recipTotientSum (Q / d) * ((d.totient : ℝ)⁻¹ * F d) :=
        sum_inv_totient_mul_divisors_le_tight Q hF
    _ ≤ ∑ d ∈ Finset.Icc 2 Q, recipTotientSum Q * ((d.totient : ℝ)⁻¹ * F d) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (recipTotientSum_mono (Nat.div_le_self Q d))
          (mul_nonneg (by positivity) (hF d))
    _ = (recipTotientSum Q) * ∑ d ∈ Finset.Icc 2 Q, (d.totient : ℝ)⁻¹ * F d :=
        (Finset.mul_sum _ _ _).symm

/-- Pointwise upper bridge on a dyadic conductor shell: whenever $1 \le D$ and $D < d$,
$\varphi(d)^{-1} \le \frac{1}{D}\,\frac{d}{\varphi(d)}$. -/
theorem inv_totient_le_one_div_mul_div_totient {D d : ℕ} (hD : 1 ≤ D) (hd : D < d) :
    (d.totient : ℝ)⁻¹ ≤ (1 / (D : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h1 : (1 : ℝ) ≤ (d : ℝ) / (D : ℝ) := (one_le_div hD_pos).mpr (by exact_mod_cast hd.le)
  calc
    (d.totient : ℝ)⁻¹ = 1 * (d.totient : ℝ)⁻¹ := (one_mul _).symm
    _ ≤ ((d : ℝ) / (D : ℝ)) * (d.totient : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 / (D : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) := by ring

/-- Pointwise lower bridge on a dyadic conductor shell: whenever $1 \le D$ and $d \le 2 D$,
$\frac{1}{2 D}\,\frac{d}{\varphi(d)} \le \varphi(d)^{-1}$. -/
theorem one_div_two_mul_div_totient_le_inv_totient {D d : ℕ} (hD : 1 ≤ D) (hd : d ≤ 2 * D) :
    (1 / (2 * (D : ℝ))) * ((d : ℝ) / (d.totient : ℝ)) ≤ (d.totient : ℝ)⁻¹ := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have h2D_pos : (0 : ℝ) < 2 * (D : ℝ) := by linarith
  have h1 : (d : ℝ) / (2 * (D : ℝ)) ≤ 1 := (div_le_one h2D_pos).mpr (by exact_mod_cast hd)
  calc
    (1 / (2 * (D : ℝ))) * ((d : ℝ) / (d.totient : ℝ))
      = ((d : ℝ) / (2 * (D : ℝ))) * (d.totient : ℝ)⁻¹ := by ring
    _ ≤ 1 * (d.totient : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (d.totient : ℝ)⁻¹ := one_mul _

/-- Dyadic conductor-shell upper bridge from character-orthogonality weights $\varphi(d)^{-1}$ to
multiplicative large-sieve weights $d / \varphi(d)$ on $D < d \le \min(2 D, Q)$ ($1 \le D$). -/
theorem sum_Ioc_dyadic_inv_totient_mul_le {D : ℕ} (hD : 1 ≤ D) (Q : ℕ) {F : ℕ → ℝ}
    (hF : ∀ d, 0 ≤ F d) :
    ∑ d ∈ Finset.Ioc D (min (2 * D) Q), (d.totient : ℝ)⁻¹ * F d ≤
      (1 / (D : ℝ)) * ∑ d ∈ Finset.Ioc D (min (2 * D) Q), ((d : ℝ) / (d.totient : ℝ)) * F d := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  calc
    (d.totient : ℝ)⁻¹ * F d
      ≤ ((1 / (D : ℝ)) * ((d : ℝ) / (d.totient : ℝ))) * F d :=
        mul_le_mul_of_nonneg_right
          (inv_totient_le_one_div_mul_div_totient hD (Finset.mem_Ioc.mp hd).1) (hF d)
    _ = (1 / (D : ℝ)) * (((d : ℝ) / (d.totient : ℝ)) * F d) := by ring

/-- Matching dyadic conductor-shell lower bridge showing that replacing $\varphi(d)^{-1}$ by
$(1 / D)\,(d / \varphi(d))$ on $D < d \le \min(2 D, Q)$ is sharp up to at most a factor of $2$. -/
theorem sum_Ioc_dyadic_inv_totient_mul_ge {D : ℕ} (hD : 1 ≤ D) (Q : ℕ) {F : ℕ → ℝ}
    (hF : ∀ d, 0 ≤ F d) :
    (1 / (2 * (D : ℝ))) *
        ∑ d ∈ Finset.Ioc D (min (2 * D) Q), ((d : ℝ) / (d.totient : ℝ)) * F d ≤
      ∑ d ∈ Finset.Ioc D (min (2 * D) Q), (d.totient : ℝ)⁻¹ * F d := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  have hd_le : d ≤ 2 * D := (Finset.mem_Ioc.mp hd).2.trans (min_le_left _ _)
  calc
    (1 / (2 * (D : ℝ))) * (((d : ℝ) / (d.totient : ℝ)) * F d)
      = ((1 / (2 * (D : ℝ))) * ((d : ℝ) / (d.totient : ℝ))) * F d := by ring
    _ ≤ (d.totient : ℝ)⁻¹ * F d :=
        mul_le_mul_of_nonneg_right (one_div_two_mul_div_totient_le_inv_totient hD hd_le) (hF d)

end ConductorRearrangement

/-! ### 4. Coprime Prime-Power Defect Bound and Primitive Character Reduction -/

section CoprimePrimePowerDefect

/-- Sum of the von Mangoldt function $\Lambda(n)$ over integers $1 \le n \le N$ sharing a
nontrivial common factor with $q$:
$\mathrm{coprimeMangoldtDefect}(q, N) := \sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n)$. -/
noncomputable def coprimeMangoldtDefect (q N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q), ArithmeticFunction.vonMangoldt n

/-- Definitional unfolding of `coprimeMangoldtDefect`. -/
theorem coprimeMangoldtDefect_def (q N : ℕ) :
    coprimeMangoldtDefect q N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q),
        ArithmeticFunction.vonMangoldt n :=
  rfl

/-- At $N = 0$, the non-coprime von Mangoldt defect sum vanishes. -/
@[simp]
theorem coprimeMangoldtDefect_zero_right (q : ℕ) : coprimeMangoldtDefect q 0 = 0 := by
  simp [coprimeMangoldtDefect_def]

/-- At $N = 1$, the non-coprime von Mangoldt defect sum vanishes since $\gcd(1, q) = 1$. -/
@[simp]
theorem coprimeMangoldtDefect_one_right (q : ℕ) : coprimeMangoldtDefect q 1 = 0 := by
  rw [coprimeMangoldtDefect_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨hn1, hn_le⟩
  have hn_eq : n = 1 := by omega
  rw [hn_eq, ArithmeticFunction.vonMangoldt_apply_one]

/-- At modulus $q = 1$, every integer is coprime to $1$, so `coprimeMangoldtDefect 1 N = 0`. -/
@[simp]
theorem coprimeMangoldtDefect_one_left (N : ℕ) : coprimeMangoldtDefect 1 N = 0 := by
  rw [coprimeMangoldtDefect_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hgt : 1 < Nat.gcd n 1 := (Finset.mem_filter.mp hn).2
  rw [Nat.gcd_one_right] at hgt
  omega

/-- Nonnegativity of `coprimeMangoldtDefect q N` for all $q, N \in \mathbb{N}$. -/
theorem coprimeMangoldtDefect_nonneg (q N : ℕ) : 0 ≤ coprimeMangoldtDefect q N := by
  rw [coprimeMangoldtDefect_def]
  exact Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Exact prime-factor decomposition of the non-coprime von Mangoldt sum: for $1 \le q$ and any
$N \in \mathbb{N}$,
$\sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n)
  = \sum_{p \in \mathrm{primeFactors}(q)} \lfloor \log_p N \rfloor \log p$. -/
theorem coprimeMangoldtDefect_eq_sum_primeFactors {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    coprimeMangoldtDefect q N =
      ∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log p := by
  have hq0 : q ≠ 0 := by omega
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rw [coprimeMangoldtDefect_def]
    let S : Finset ℕ :=
      ((Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q)).filter IsPrimePow
    have hrestrict :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q),
            ArithmeticFunction.vonMangoldt n =
          ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
      symm
      dsimp [S]
      rw [Finset.sum_filter (p := IsPrimePow)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs with hpp
      · rfl
      · symm
        exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    rw [hrestrict]
    let T : Finset (Σ _ : ℕ, ℕ) := q.primeFactors.sigma fun p ↦ Finset.Icc 1 (Nat.log p N)
    have hbij : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
        ∑ pk ∈ T, ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) := by
      symm
      refine Finset.sum_bij (fun pk _ ↦ pk.1 ^ pk.2) ?_ ?_ ?_ ?_
      · rintro ⟨p, k⟩ hpk
        rcases Finset.mem_sigma.mp hpk with ⟨hpq, hk⟩
        dsimp at hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hk_log⟩
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
        have hk_ne : k ≠ 0 := by omega
        have hdvd_gcd : p ∣ Nat.gcd (p ^ k) q :=
          Nat.dvd_gcd (dvd_pow_self p hk_ne) (Nat.dvd_of_mem_primeFactors hpq)
        have hgcd_gt : 1 < Nat.gcd (p ^ k) q :=
          lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) hdvd_gcd)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pow_pos hp.pos, Nat.pow_le_of_le_log hN0 hk_log⟩, hgcd_gt⟩,
          hp.isPrimePow.pow hk_ne⟩
      · rintro ⟨p₁, k₁⟩ h₁ ⟨p₂, k₂⟩ h₂ heq
        dsimp at heq
        rcases Finset.mem_sigma.mp h₁ with ⟨hp₁q, hk₁⟩
        rcases Finset.mem_sigma.mp h₂ with ⟨hp₂q, hk₂⟩
        dsimp at hk₁ hk₂
        have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁q
        have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂q
        have hk₁_ne : k₁ ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk₁).1
        have hk₂_ne : k₂ ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk₂).1
        have hp_eq : p₁ = p₂ := by
          have hm := congr_arg Nat.minFac heq
          rwa [hp₁.pow_minFac hk₁_ne, hp₂.pow_minFac hk₂_ne] at hm
        subst hp_eq
        have hk_eq : k₁ = k₂ := by
          have hl := congr_arg (Nat.log p₁) heq
          rwa [Nat.log_pow hp₁.one_lt, Nat.log_pow hp₁.one_lt] at hl
        subst hk_eq
        rfl
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn_flt, hpp⟩
        rcases Finset.mem_filter.mp hn_flt with ⟨hn_Icc, hgcd_gt⟩
        rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hp, hk_pos, hpk_eq⟩
        have hnot_cop : ¬ Nat.Coprime (p ^ k) q := by
          rw [Nat.coprime_iff_gcd_eq_one, hpk_eq]
          omega
        have hnot_cop_p : ¬ Nat.Coprime p q := fun hcp ↦
          hnot_cop ((Nat.coprime_pow_left_iff hk_pos p q).mpr hcp)
        have hdvd_q : p ∣ q := by rwa [hp.coprime_iff_not_dvd, not_not] at hnot_cop_p
        have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd_q, hq0⟩
        have hk_le : k ≤ Nat.log p N :=
          Nat.le_log_of_pow_le hp.one_lt (hpk_eq ▸ (Finset.mem_Icc.mp hn_Icc).2)
        exact ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩, hpk_eq⟩
      · intro _ _
        rfl
    rw [hbij, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hpq ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpq
    have hconst : ∀ k ∈ Finset.Icc 1 (Nat.log p N),
        ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := fun k hk ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_pow
        (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1),
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]

/-- Sharp base-$2$ discrete-logarithm bound on the non-coprime von Mangoldt sum: for $1 \le q$ and
any $N \in \mathbb{N}$,
$\sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n) \le \log q \cdot \lfloor \log_2 N \rfloor$. -/
theorem sum_vonMangoldt_filter_one_lt_gcd_le_mul_natLog {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q), ArithmeticFunction.vonMangoldt n ≤
      Real.log q * (Nat.log 2 N : ℝ) := by
  rw [← coprimeMangoldtDefect_def, coprimeMangoldtDefect_eq_sum_primeFactors hq N]
  have h1 : ∑ p ∈ q.primeFactors, (Nat.log p N : ℝ) * Real.log p ≤
      ∑ p ∈ q.primeFactors, (Nat.log 2 N : ℝ) * Real.log p := by
    refine Finset.sum_le_sum fun p hpq ↦ ?_
    have hlog_le : Nat.log p N ≤ Nat.log 2 N :=
      Nat.log_anti_left Nat.one_lt_two (Nat.prime_of_mem_primeFactors hpq).two_le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlog_le) (Real.log_natCast_nonneg p)
  rw [← Finset.mul_sum] at h1
  have hpf_le : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    rw [← Real.log_prod (fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    have hprod_pos : (0 : ℝ) < ∏ p ∈ q.primeFactors, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    have hprod_le : (∏ p ∈ q.primeFactors, (p : ℝ)) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    exact Real.log_le_log hprod_pos hprod_le
  exact (h1.trans (mul_le_mul_of_nonneg_left hpf_le (Nat.cast_nonneg _))).trans_eq (mul_comm _ _)

/-- **Coprime Prime-Power Defect Bound** (discrete form): for $1 \le q$ and $N \in \mathbb{N}$,
$\sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n) \le \log q \, (\lfloor \log_2 N \rfloor + 1)$. -/
theorem sum_vonMangoldt_filter_one_lt_gcd_le {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q), ArithmeticFunction.vonMangoldt n ≤
      Real.log q * ((Nat.log 2 N : ℝ) + 1) :=
  (sum_vonMangoldt_filter_one_lt_gcd_le_mul_natLog hq N).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Real.log_natCast_nonneg q))

/-- Smooth real-logarithm form of the coprime prime-power defect bound: for $1 \le q$ and
$N \in \mathbb{N}$,
$\sum_{1 \le n \le N,\, \gcd(n, q) > 1} \Lambda(n) \le 2 \log(q + 1) \log(N + 2)$. -/
theorem sum_vonMangoldt_filter_one_lt_gcd_le_two_mul_log {q : ℕ} (hq : 1 ≤ q) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q), ArithmeticFunction.vonMangoldt n ≤
      2 * Real.log ((q : ℝ) + 1) * Real.log ((N : ℝ) + 2) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hlogq_le : Real.log (q : ℝ) ≤ Real.log ((q : ℝ) + 1) :=
    Real.log_le_log hq_pos (by linarith)
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
      linarith [Real.log_pos one_lt_two]
    · have hpow_le : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) + 2 := by
        have hcast : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 hN0
        simp only [Nat.cast_pow, Nat.cast_ofNat] at hcast
        linarith
      have hlog_pow : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) + 2) := by
        have h1 := Real.log_le_log (pow_pos two_pos (Nat.log 2 N)) hpow_le
        rwa [Real.log_pow] at h1
      have hlog2_gt : (0.5 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hlogq1_nn : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q), ArithmeticFunction.vonMangoldt n
      ≤ Real.log q * (Nat.log 2 N : ℝ) := sum_vonMangoldt_filter_one_lt_gcd_le_mul_natLog hq N
    _ ≤ Real.log ((q : ℝ) + 1) * (2 * Real.log ((N : ℝ) + 2)) :=
        mul_le_mul hlogq_le hnatlog_le (Nat.cast_nonneg _) hlogq1_nn
    _ = 2 * Real.log ((q : ℝ) + 1) * Real.log ((N : ℝ) + 2) := by ring

/-- When $\chi \bmod q$ is induced from $\chi_0 \bmod d$ ($d \mid q$) via
`DirichletCharacter.changeLevel`, $\chi(n)$ and $\chi_0(n)$ coincide whenever $\gcd(n, q) = 1$. -/
theorem changeLevel_sub_eq_zero_of_gcd_eq_one {d q : ℕ} (hdq : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) {n : ℕ} (hn : Nat.gcd n q = 1) :
    (DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d) = 0 := by
  have hcop_int : IsCoprime (n : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_iff_gcd_eq_one.mpr hn)
  have heq := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₀ hdq hcop_int
  simp only [Int.cast_natCast] at heq
  exact sub_eq_zero.mpr heq

/-- When $d \mid q$ and $1 < \gcd(n, q)$, $\mathrm{changeLevel}(d \mid q, \chi_0)$ vanishes at $n$,
so $\lVert \chi(n) - \chi_0(n) \rVert = \lVert \chi_0(n) \rVert \le 1$. -/
theorem norm_changeLevel_sub_le_one_of_one_lt_gcd {d q : ℕ} (hdq : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) {n : ℕ} (hn : 1 < Nat.gcd n q) :
    ‖(DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d)‖ ≤ 1 := by
  have hnot_cop : ¬ IsCoprime (n : ℤ) (q : ℤ) := by
    rw [Nat.isCoprime_iff_coprime, Nat.coprime_iff_gcd_eq_one]
    omega
  have hzero : (DirichletCharacter.changeLevel hdq χ₀) ((n : ℤ) : ZMod q) = 0 :=
    (DirichletCharacter.apply_eq_zero_iff (DirichletCharacter.changeLevel hdq χ₀) (n : ℤ)).mpr
      hnot_cop
  simp only [Int.cast_natCast] at hzero
  rw [hzero, zero_sub, norm_neg]
  exact DirichletCharacter.norm_le_one χ₀ (n : ZMod d)

/-- Replacing an induced Dirichlet character $\chi = \mathrm{changeLevel}(d \mid q, \chi_0)$ by
$\chi_0 \bmod d$ inside the twisted von Mangoldt sum up to $N$ changes the sum by at most
`coprimeMangoldtDefect q N`. -/
theorem norm_sum_vonMangoldt_changeLevel_sub_le_defect {d q : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d))‖ ≤
      coprimeMangoldtDefect q N := by
  rw [coprimeMangoldtDefect_def]
  calc
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
          ((DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d))‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q),
          ‖(ArithmeticFunction.vonMangoldt n : ℂ) *
            ((DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d))‖ := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs with hgt
        · rfl
        · have hgcd_pos : 1 ≤ Nat.gcd n q := Nat.gcd_pos_of_pos_right n hq
          rw [changeLevel_sub_eq_zero_of_gcd_eq_one hdq χ₀ (by omega), mul_zero, norm_zero]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ 1 < Nat.gcd n q),
          ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hgt : 1 < Nat.gcd n q := (Finset.mem_filter.mp hn).2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_left
          (norm_changeLevel_sub_le_one_of_one_lt_gcd hdq χ₀ hgt)
          ArithmeticFunction.vonMangoldt_nonneg).trans_eq (mul_one _)

/-- Logarithmic upper bound on the twisted von Mangoldt character-reduction error between
$\mathrm{changeLevel}(d \mid q, \chi_0)$ and $\chi_0$ on $[1, N]$. -/
theorem norm_sum_vonMangoldt_changeLevel_sub_le {d q : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q)
    (χ₀ : DirichletCharacter ℂ d) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((DirichletCharacter.changeLevel hdq χ₀) (n : ZMod q) - χ₀ (n : ZMod d))‖ ≤
      Real.log q * ((Nat.log 2 N : ℝ) + 1) := by
  refine (norm_sum_vonMangoldt_changeLevel_sub_le_defect hq hdq χ₀ N).trans ?_
  rw [coprimeMangoldtDefect_def]
  exact sum_vonMangoldt_filter_one_lt_gcd_le hq N

end CoprimePrimePowerDefect

/-! ### 5. Small-Parameter Sanity Checks, Non-Vacuity Witnesses, and Sharpness Counterexamples -/

section SanityAndSharpness

/-- Explicit totient evaluation $\varphi(4) = 2$. -/
theorem totient_four : Nat.totient 4 = 2 := by decide

/-- Explicit totient evaluation $\varphi(6) = 2$. -/
theorem totient_six : Nat.totient 6 = 2 := by decide

/-- Explicit totient evaluation $\varphi(12) = 4$. -/
theorem totient_twelve : Nat.totient 12 = 4 := by decide

/-- Coprime sanity check at $(2, 3)$: $\varphi(2)\,\varphi(3) = 2 = \varphi(6)$. -/
theorem totient_mul_two_three_eq : Nat.totient 2 * Nat.totient 3 = Nat.totient (2 * 3) := by decide

/-- Non-coprime sanity check at $(2, 2)$: $\varphi(2)\,\varphi(2) = 1 < 2 = \varphi(4)$. -/
theorem totient_mul_two_two_lt : Nat.totient 2 * Nat.totient 2 < Nat.totient (2 * 2) := by decide

/-- Non-coprime sanity check at $(6, 4)$: $\varphi(6)\,\varphi(4) = 4 < 8 = \varphi(24)$. -/
theorem totient_mul_six_four_lt : Nat.totient 6 * Nat.totient 4 < Nat.totient (6 * 4) := by decide

/-- Unitary conductor check at $q = 12, d = 4$: $\varphi(4)\,\varphi(3) = \varphi(12)$. -/
theorem totient_conductor_twelve_four_eq :
    Nat.totient 4 * Nat.totient (12 / 4) = Nat.totient 12 := by decide

/-- Non-unitary conductor check at $q = 12, d = 6$: $\varphi(6)\,\varphi(2) < \varphi(12)$. -/
theorem totient_conductor_twelve_six_lt :
    Nat.totient 6 * Nat.totient (12 / 6) < Nat.totient 12 := by decide

/-- Exact equality check at $n = 2$ for `le_two_mul_totient_sq`: $2 = 2\,\varphi(2)^2$. -/
theorem two_eq_two_mul_totient_two_sq : 2 = 2 * (Nat.totient 2) ^ 2 := by decide

/-- Explicit evaluation $\mathrm{recipTotientSum}(2) = 2$. -/
theorem recipTotientSum_two : recipTotientSum 2 = 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, recipTotientSum_succ, recipTotientSum_one, Nat.totient_two]
  norm_num

/-- Explicit evaluation $\mathrm{recipTotientSum}(4) = 3$. -/
theorem recipTotientSum_four : recipTotientSum 4 = 3 := by
  have h3 : Nat.totient 3 = 2 := by decide
  rw [show (4 : ℕ) = 3 + 1 from rfl, recipTotientSum_succ, totient_four,
    show (3 : ℕ) = 2 + 1 from rfl, recipTotientSum_succ, h3, recipTotientSum_two]
  norm_num

/-- Explicit evaluation $\mathrm{recipTotientSum}(6) = 15 / 4$. -/
theorem recipTotientSum_six : recipTotientSum 6 = 15 / 4 := by
  have h5 : Nat.totient 5 = 4 := by decide
  rw [show (6 : ℕ) = 5 + 1 from rfl, recipTotientSum_succ, totient_six,
    show (5 : ℕ) = 4 + 1 from rfl, recipTotientSum_succ, h5, recipTotientSum_four]
  norm_num

/-- Explicit evaluation $\mathrm{recipTotientSum}(12) = 74 / 15$. -/
theorem recipTotientSum_twelve : recipTotientSum 12 = 74 / 15 := by
  have h7 : Nat.totient 7 = 6 := by decide
  have h8 : Nat.totient 8 = 4 := by decide
  have h9 : Nat.totient 9 = 6 := by decide
  have h10 : Nat.totient 10 = 4 := by decide
  have h11 : Nat.totient 11 = 10 := by decide
  rw [show (12 : ℕ) = 11 + 1 from rfl, recipTotientSum_succ, totient_twelve,
    show (11 : ℕ) = 10 + 1 from rfl, recipTotientSum_succ, h11,
    show (10 : ℕ) = 9 + 1 from rfl, recipTotientSum_succ, h10,
    show (9 : ℕ) = 8 + 1 from rfl, recipTotientSum_succ, h9,
    show (8 : ℕ) = 7 + 1 from rfl, recipTotientSum_succ, h8,
    show (7 : ℕ) = 6 + 1 from rfl, recipTotientSum_succ, h7, recipTotientSum_six]
  norm_num

/-- Explicit evaluation $\mathrm{coprimeMangoldtDefect}(6, 6) = 2 \log 2 + \log 3$. -/
theorem coprimeMangoldtDefect_six_six :
    coprimeMangoldtDefect 6 6 = 2 * Real.log 2 + Real.log 3 := by
  rw [coprimeMangoldtDefect_eq_sum_primeFactors (by decide) 6]
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    ext p
    simp
  have hlog2 : Nat.log 2 6 = 2 := by decide
  have hlog3 : Nat.log 3 6 = 1 := by decide
  rw [hpf, Finset.sum_pair (by decide), hlog2, hlog3]
  push_cast
  ring

/-- **Sharpness Counterexample 1**: for $a, b \ge 1$ with $1 < \gcd(a, b)$,
$\varphi(a b) \ne \varphi(a)\,\varphi(b)$. -/
theorem totient_mul_ne_of_one_lt_gcd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hg : 1 < Nat.gcd a b) : (a * b).totient ≠ a.totient * b.totient :=
  ((totient_mul_lt_iff ha hb).mpr hg).ne'

/-- Concrete $(a, b) = (2, 2)$ failure of $\varphi(a b) = \varphi(a)\,\varphi(b)$ ($2 \ne 1$). -/
theorem totient_two_mul_two_ne : (2 * 2).totient ≠ Nat.totient 2 * Nat.totient 2 := by decide

/-- Existential counterexample witness for non-coprime totient multiplicativity failure. -/
theorem exists_totient_mul_ne :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 < Nat.gcd a b ∧ (a * b).totient ≠ a.totient * b.totient :=
  ⟨2, 2, by decide, by decide, by decide, totient_two_mul_two_ne⟩

/-- **Sharpness Counterexample 2**: for $c < 2$, $n \le c\,\varphi(n)^2$ fails at $n = 2$. -/
theorem not_forall_le_mul_totient_sq_of_lt_two {c : ℝ} (hc : c < 2) :
    ¬ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ c * (n.totient : ℝ) ^ 2 := by
  intro hall
  have h2 := hall 2 (by decide)
  rw [Nat.totient_two] at h2
  norm_num at h2
  linarith

/-- Positive witness form of sharpness of $2$ in $n \le 2\,\varphi(n)^2$ for $c < 2$. -/
theorem exists_gt_mul_totient_sq_of_lt_two {c : ℝ} (hc : c < 2) :
    ∃ n : ℕ, 1 ≤ n ∧ c * (n.totient : ℝ) ^ 2 < (n : ℝ) := by
  refine ⟨2, by decide, ?_⟩
  rw [Nat.totient_two]
  norm_num
  exact hc

/-- For $\kappa < \sqrt{2}$, $\varphi(n)^{-1} \le \kappa / \sqrt{n}$ fails at $n = 2$. -/
theorem not_forall_inv_totient_le_div_sqrt_of_lt_sqrt_two {κ : ℝ} (hκ : κ < Real.sqrt 2) :
    ¬ ∀ n : ℕ, 1 ≤ n → (n.totient : ℝ)⁻¹ ≤ κ / Real.sqrt n := by
  intro hall
  have h2 := hall 2 (by decide)
  rw [Nat.totient_two, Nat.cast_one, inv_one, Nat.cast_ofNat] at h2
  linarith [(one_le_div (Real.sqrt_pos.mpr two_pos)).mp h2]

/-- **Unboundedness of `recipTotientSum`**: exceeds every real threshold $B$. -/
theorem exists_recipTotientSum_gt (B : ℝ) : ∃ R : ℕ, B < recipTotientSum R := by
  let R : ℕ := ⌊Real.exp (max B 0)⌋₊ + 1
  refine ⟨R, ?_⟩
  have hexp_lt : Real.exp (max B 0) < (R : ℝ) := by
    dsimp [R]
    push_cast
    exact Nat.lt_floor_add_one _
  have hlog_gt : max B 0 < Real.log ((R : ℝ) + 1) := by
    rw [← Real.log_exp (max B 0)]
    exact Real.log_lt_log (Real.exp_pos _) (hexp_lt.trans (by linarith))
  exact (le_max_left B 0).trans_lt (hlog_gt.trans_le (log_add_one_le_recipTotientSum R))

/-- Joint non-vacuity witness at $(Q, N) = (6, 6)$ with strictly positive sums. -/
theorem exists_pos_coprimeMangoldtDefect_and_rearrangement :
    ∃ Q N : ℕ, 1 ≤ Q ∧ 0 < coprimeMangoldtDefect Q N ∧
      0 < ∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)⁻¹ *
        (∑ d ∈ q.divisors.filter (· > 1), (d : ℝ)) := by
  refine ⟨6, 6, by decide, ?_, ?_⟩
  · rw [coprimeMangoldtDefect_six_six]
    linarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  · have hmem6 : (6 : ℕ) ∈ Finset.Icc 1 6 := by decide
    let g : ℕ → ℝ := fun q ↦ (q.totient : ℝ)⁻¹ * (∑ d ∈ q.divisors.filter (· > 1), (d : ℝ))
    have hterm6 : 0 < g 6 := by
      dsimp [g]
      have hdiv6 : (6 : ℕ).divisors.filter (· > 1) = {2, 3, 6} := by decide
      rw [totient_six, hdiv6]
      norm_num
    have hle_sum : g 6 ≤ ∑ q ∈ Finset.Icc 1 6, g q :=
      Finset.single_le_sum (fun q _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q.totient))
        (Finset.sum_nonneg fun d _ ↦ Nat.cast_nonneg d)) hmem6
    exact lt_of_lt_of_le hterm6 hle_sum

end SanityAndSharpness

end NumberTheory.SieveMethods.VaughanDispersion.CoprimeTotientSums
