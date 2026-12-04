module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Waring–Goldbach Circle-Method Definitions, Modular Weights, and Singular Integrals

This module defines the foundational objects for the Waring–Goldbach problem of representing large
integers as sums of $s$ $k$-th powers of primes (including short-interval variants):

- **Vaughan's multiplicative prime-power weight (`PaperLib.CircleMethod.vaughanWeight`)**: the
  multiplicative weight $w_k(q)$ governing major-arc and complete-modular-sum estimates, equal to
  $k p^{-u - 1/2}$ on $p^{k u + 1}$ and $p^{-u - 1}$ on $p^{k u + v}$ ($2 \le v \le k$), with
  positivity, prime-power evaluation, coprime multiplicativity, and concrete witnesses.
- **Short-interval Weyl threshold (`PaperLib.CircleMethod.weylShortThreshold`)**: the baseline
  variable count threshold ($2$ for $k = 2$ and $k^2 - k + 1$ for $k \ge 3$).
- **Waring–Goldbach congruence modulus (`PaperLib.CircleMethod.waringGoldbachLocalExp`,
  `PaperLib.CircleMethod.waringGoldbachMod`)**: the local $p$-adic exponent $\gamma(k, p)$ and
  Hua's characteristic modulus $K(k) = \prod_{(p - 1) \mid k} p^{\gamma(k, p)}$, with divisibility
  and concrete evaluations at $k = 2, 3, 4$.
- **Coprime complete modular exponential sums (`PaperLib.CircleMethod.coprimeCompleteModSum`)**:
  the reduced-residue sum $C^\ast_k(q, a) = \sum_{\gcd(b, q) = 1} e(a b^k / q)$, its totient norm
  bound, periodicity in $a$, conjugation symmetry, identification with sums over
  $(\mathbb{Z}/q\mathbb{Z})^\times$, and concrete evaluation at $(k, q, a) = (2, 3, 1)$.
- **Singular series (`PaperLib.CircleMethod.waringGoldbachSingularTerm`,
  `PaperLib.CircleMethod.waringGoldbachSingularSeries`)**: the $q$-th singular-series term
  $A(n; q)$ and formal series $\mathfrak{S}_{s,k}(n)$, reality ($A(n; q) \in \mathbb{R}$), and norm
  bounds.
- **Short-interval discrete singular kernel and singular integral
  (`PaperLib.CircleMethod.waringGoldbachSingularKernel`,
  `PaperLib.CircleMethod.waringGoldbachSingularIntegral`)**: continuity, $1$-periodicity, exact
  evaluation of the singular integral as a finite nonnegative sum over $\sum_{i=1}^s m_i = n$, and
  nonnegativity for $k \ge 1$.

## Main declarations

- `PaperLib.CircleMethod.vaughanWeight`, `PaperLib.CircleMethod.vaughanWeight_prime_pow_one`,
  `PaperLib.CircleMethod.vaughanWeight_prime_pow_gt_one`,
  `PaperLib.CircleMethod.vaughanWeight_mul_of_coprime`: Vaughan's multiplicative prime-power weight
  and its algebraic properties.
- `PaperLib.CircleMethod.weylShortThreshold`, `PaperLib.CircleMethod.two_le_weylShortThreshold`:
  short-interval Weyl threshold.
- `PaperLib.CircleMethod.waringGoldbachLocalExp`, `PaperLib.CircleMethod.waringGoldbachMod`,
  `PaperLib.CircleMethod.dvd_waringGoldbachMod_of_prime`: Hua's Waring–Goldbach local exponents and
  modulus.
- `PaperLib.CircleMethod.coprimeCompleteModSum`,
  `PaperLib.CircleMethod.norm_coprimeCompleteModSum_le`,
  `PaperLib.CircleMethod.coprimeCompleteModSum_eq_sum_units_zmod`: reduced-residue modular
  exponential sums.
- `PaperLib.CircleMethod.waringGoldbachSingularTerm`,
  `PaperLib.CircleMethod.waringGoldbachSingularSeries`,
  `PaperLib.CircleMethod.waringGoldbachSingularTerm_im_eq_zero`,
  `PaperLib.CircleMethod.norm_waringGoldbachSingularTerm_le`: Waring–Goldbach singular-series
  terms, reality, and upper bounds.
- `PaperLib.CircleMethod.waringGoldbachSingularKernel`,
  `PaperLib.CircleMethod.waringGoldbachSingularIntegral`,
  `PaperLib.CircleMethod.waringGoldbachSingularIntegral_eq_sum`,
  `PaperLib.CircleMethod.waringGoldbachSingularIntegral_nonneg`: discrete short-interval singular
  kernel, singular integral representation, and nonnegativity.
-/

public section

namespace PaperLib.CircleMethod

open _root_.CircleMethod

/-! ### Vaughan's multiplicative weight -/

/-- Vaughan's multiplicative weight $w_k(q)$ for degree $k \ge 1$ and modulus $q \ge 1$,
equal to $\prod_{p^e \parallel q} w_k(p^e)$ with $w_k(p^{ku+1}) = k p^{-u - 1/2}$ and
$w_k(p^{ku+v}) = p^{-u - 1}$ for $2 \le v \le k$, and $0$ when $k = 0$ or $q = 0$. -/
noncomputable def vaughanWeight (k q : ℕ) : ℝ :=
  if k = 0 ∨ q = 0 then 0
  else q.factorization.prod fun p e ↦
    if e = 0 then 1
    else let u := (e - 1) / k
      if (e - 1) % k = 0 then (k : ℝ) * (p : ℝ) ^ (-(u : ℝ) - 1 / 2)
      else (p : ℝ) ^ (-(u : ℝ) - 1)

/-- Definitional equality for `PaperLib.CircleMethod.vaughanWeight`. -/
theorem vaughanWeight_def (k q : ℕ) :
    vaughanWeight k q =
      if k = 0 ∨ q = 0 then 0
      else q.factorization.prod fun p e ↦
        if e = 0 then 1
        else let u := (e - 1) / k
          if (e - 1) % k = 0 then (k : ℝ) * (p : ℝ) ^ (-(u : ℝ) - 1 / 2)
          else (p : ℝ) ^ (-(u : ℝ) - 1) := by rfl

/-- At degree $k = 0$, `PaperLib.CircleMethod.vaughanWeight` vanishes. -/
@[simp, grind =]
theorem vaughanWeight_zero_left (q : ℕ) : vaughanWeight 0 q = 0 := by simp [vaughanWeight_def]

/-- At modulus $q = 0$, `PaperLib.CircleMethod.vaughanWeight` vanishes. -/
@[simp, grind =]
theorem vaughanWeight_zero_right (k : ℕ) : vaughanWeight k 0 = 0 := by simp [vaughanWeight_def]

/-- At modulus $q = 1$ with $k \ge 1$, `PaperLib.CircleMethod.vaughanWeight k 1` equals $1$. -/
@[simp, grind =]
theorem vaughanWeight_one {k : ℕ} (hk : 1 ≤ k) : vaughanWeight k 1 = 1 := by
  have hk0 : k ≠ 0 := Nat.ne_zero_of_lt hk
  simp [vaughanWeight_def, hk0]

/-- Nonnegativity of `PaperLib.CircleMethod.vaughanWeight k q` for all $k, q \in \mathbb{N}$. -/
theorem vaughanWeight_nonneg (k q : ℕ) : 0 ≤ vaughanWeight k q := by
  rw [vaughanWeight_def]
  split_ifs with h
  · exact le_rfl
  · refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < p := by
      rw [Nat.support_factorization] at hp
      exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
    dsimp only
    split_ifs <;> positivity

/-- Strict positivity $0 < w_k(q)$ whenever $k \ge 1$ and $q \ge 1$. -/
theorem vaughanWeight_pos {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) : 0 < vaughanWeight k q := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnot : ¬(k = 0 ∨ q = 0) := by omega
  rw [vaughanWeight_def]
  simp only [hnot, ↓reduceIte]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < p := by
    rw [Nat.support_factorization] at hp
    exact Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  dsimp only
  split_ifs
  · exact one_pos
  · exact mul_pos hk_pos (Real.rpow_pos_of_pos hp_pos _)
  · exact Real.rpow_pos_of_pos hp_pos _

/-- Prime-power evaluation $w_k(p^{k u + 1}) = k p^{-u - 1/2}$ for prime $p$ and $k \ge 1$. -/
theorem vaughanWeight_prime_pow_one {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (u : ℕ) :
    vaughanWeight k (p ^ (k * u + 1)) = (k : ℝ) * (p : ℝ) ^ (-(u : ℝ) - 1 / 2) := by
  have hpow_ne : p ^ (k * u + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hk_ne : k ≠ 0 := Nat.ne_zero_of_lt hk
  have hnot : ¬(k = 0 ∨ p ^ (k * u + 1) = 0) := not_or.mpr ⟨hk_ne, hpow_ne⟩
  rw [vaughanWeight_def]
  simp only [hnot, ↓reduceIte, hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp)]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.mul_div_right u hk,
    Nat.mul_mod_right k u]

/-- Prime-power evaluation $w_k(p^{k u + v}) = p^{-u - 1}$ for prime $p$ and $2 \le v \le k$. -/
theorem vaughanWeight_prime_pow_gt_one {p k v : ℕ} (hp : p.Prime) (hv2 : 2 ≤ v) (hvk : v ≤ k)
    (u : ℕ) :
    vaughanWeight k (p ^ (k * u + v)) = (p : ℝ) ^ (-(u : ℝ) - 1) := by
  have hk : 1 ≤ k := by omega
  have hpow_ne : p ^ (k * u + v) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hk_ne : k ≠ 0 := Nat.ne_zero_of_lt hk
  have hnot : ¬(k = 0 ∨ p ^ (k * u + v) = 0) := not_or.mpr ⟨hk_ne, hpow_ne⟩
  have hne : k * u + v ≠ 0 := by omega
  rw [vaughanWeight_def]
  simp only [hnot, ↓reduceIte, hp.factorization_pow]
  rw [Finsupp.prod_single_index (by simp)]
  simp only [hne, ↓reduceIte]
  have hsub : k * u + v - 1 = k * u + (v - 1) := by omega
  have hvlt : v - 1 < k := by omega
  have hdiv : (k * u + (v - 1)) / k = u := by
    rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hvlt, add_zero]
  have hmod : (k * u + (v - 1)) % k = v - 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hvlt]
  have hmod_ne : v - 1 ≠ 0 := by omega
  rw [hsub, hdiv, hmod]
  simp only [hmod_ne, ↓reduceIte]

/-- Coprime multiplicativity $w_k(a b) = w_k(a)\,w_k(b)$ whenever $\gcd(a, b) = 1$. -/
theorem vaughanWeight_mul_of_coprime {k a b : ℕ} (hab : Nat.Coprime a b) :
    vaughanWeight k (a * b) = vaughanWeight k a * vaughanWeight k b := by
  by_cases hk : k = 0
  · subst hk; simp
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab0 : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  have hnot_ab : ¬(k = 0 ∨ a * b = 0) := not_or.mpr ⟨hk, hab0⟩
  have hnot_a : ¬(k = 0 ∨ a = 0) := not_or.mpr ⟨hk, ha⟩
  have hnot_b : ¬(k = 0 ∨ b = 0) := not_or.mpr ⟨hk, hb⟩
  have hdisj : Disjoint a.factorization.support b.factorization.support := by
    simpa only [Nat.support_factorization] using hab.disjoint_primeFactors
  simp_rw [vaughanWeight_def]
  simp only [hnot_ab, hnot_a, hnot_b, ↓reduceIte, Nat.factorization_mul_of_coprime hab]
  exact Finsupp.prod_add_index_of_disjoint hdisj _

/-- Concrete evaluation witness: $w_2(2) = \sqrt{2}$. -/
theorem vaughanWeight_two_two : vaughanWeight 2 2 = Real.sqrt 2 := by
  have h := vaughanWeight_prime_pow_one Nat.prime_two (by decide : 1 ≤ 2) 0
  have hpow : 2 ^ (2 * 0 + 1) = 2 := by decide
  rw [hpow] at h
  rw [h]
  norm_num
  rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne]
  linarith [hsq]

/-- Concrete evaluation witness: $w_2(4) = 1 / 2$. -/
theorem vaughanWeight_two_four : vaughanWeight 2 4 = 1 / 2 := by
  have h := vaughanWeight_prime_pow_gt_one Nat.prime_two (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) 0
  have hpow : 2 ^ (2 * 0 + 2) = 4 := by decide
  rw [hpow] at h
  rw [h]
  norm_num

/-! ### Short-interval Weyl threshold and Hua's congruence modulus -/

/-- Short-interval Weyl variable threshold, equal to $2$ for $k = 2$ and $k^2 - k + 1$
otherwise. -/
def weylShortThreshold (k : ℕ) : ℕ :=
  if k = 2 then 2 else k ^ 2 - k + 1

/-- Definitional equality for `PaperLib.CircleMethod.weylShortThreshold`. -/
theorem weylShortThreshold_def (k : ℕ) :
    weylShortThreshold k = if k = 2 then 2 else k ^ 2 - k + 1 := by rfl

/-- Evaluation of `PaperLib.CircleMethod.weylShortThreshold` at $k = 2$. -/
@[simp, grind =]
theorem weylShortThreshold_two : weylShortThreshold 2 = 2 := by simp [weylShortThreshold_def]

/-- Evaluation of `PaperLib.CircleMethod.weylShortThreshold` for $k \ge 3$. -/
theorem weylShortThreshold_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    weylShortThreshold k = k ^ 2 - k + 1 := by
  have hne : k ≠ 2 := by omega
  rw [weylShortThreshold_def]
  simp only [hne, ↓reduceIte]

/-- For every $k \ge 2$, the short-interval threshold satisfies
$2 \le \mathrm{weylShortThreshold}(k)$. -/
theorem two_le_weylShortThreshold {k : ℕ} (hk : 2 ≤ k) : 2 ≤ weylShortThreshold k := by
  by_cases hk2 : k = 2
  · subst hk2; simp
  · have hk3 : 3 ≤ k := by omega
    rw [weylShortThreshold_of_three_le hk3]
    have hsq : 3 * k ≤ k ^ 2 := by nlinarith
    omega

/-- Local exponent $\gamma(k, p)$ in Hua's Waring–Goldbach congruence modulus, equal to
$v_p(k) + 2$ when $p = 2$ and $2 \mid k$, and $v_p(k) + 1$ otherwise. -/
noncomputable def waringGoldbachLocalExp (k p : ℕ) : ℕ :=
  let τ := k.factorization p
  if p = 2 ∧ 0 < τ then τ + 2 else τ + 1

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachLocalExp`. -/
theorem waringGoldbachLocalExp_def (k p : ℕ) :
    waringGoldbachLocalExp k p =
      let τ := k.factorization p
      if p = 2 ∧ 0 < τ then τ + 2 else τ + 1 := by rfl

/-- Hua's Waring–Goldbach congruence modulus
$K(k) = \prod_{p \le k + 1,\, (p - 1) \mid k} p^{\gamma(k, p)}$. -/
noncomputable def waringGoldbachMod (k : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE (k + 1)).filter (fun p ↦ p - 1 ∣ k),
    p ^ waringGoldbachLocalExp k p

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachMod`. -/
theorem waringGoldbachMod_def (k : ℕ) :
    waringGoldbachMod k =
      ∏ p ∈ (Nat.primesLE (k + 1)).filter (fun p ↦ p - 1 ∣ k),
        p ^ waringGoldbachLocalExp k p := by rfl

/-- Hua's Waring–Goldbach modulus is always at least $1$. -/
theorem one_le_waringGoldbachMod (k : ℕ) : 1 ≤ waringGoldbachMod k := by
  rw [waringGoldbachMod_def]
  refine Finset.one_le_prod fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp.1).pos

/-- For $k \ge 1$ and every prime $p$ with $(p - 1) \mid k$, the local power
$p^{\gamma(k, p)}$ divides $K(k)$. -/
theorem dvd_waringGoldbachMod_of_prime {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hdvd : p - 1 ∣ k) : p ^ waringGoldbachLocalExp k p ∣ waringGoldbachMod k := by
  rw [waringGoldbachMod_def]
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Nat.mem_primesLE]
  have hp_le : p - 1 ≤ k := Nat.le_of_dvd hk hdvd
  exact ⟨⟨by omega, hp⟩, hdvd⟩

private lemma waringGoldbachLocalExp_of_not_dvd {k p : ℕ} (h : ¬p ∣ k) :
    waringGoldbachLocalExp k p = 1 := by
  rw [waringGoldbachLocalExp_def, Nat.factorization_eq_zero_of_not_dvd h]
  simp

/-- Concrete evaluation witness: $K(2) = 24$. -/
theorem waringGoldbachMod_two : waringGoldbachMod 2 = 24 := by
  have hset : (Nat.primesLE 3).filter (fun p ↦ p - 1 ∣ 2) = {2, 3} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp_le, hp⟩, hdvd⟩
      interval_cases p <;> revert hp hdvd <;> decide
    · rintro (rfl | rfl) <;> decide
  have he2 : waringGoldbachLocalExp 2 2 = 3 := by
    rw [waringGoldbachLocalExp_def, Nat.prime_two.factorization_self]
    simp
  have he3 : waringGoldbachLocalExp 2 3 = 1 := waringGoldbachLocalExp_of_not_dvd (by decide)
  rw [waringGoldbachMod_def, hset, Finset.prod_pair (by decide), he2, he3]
  norm_num

/-- Concrete evaluation witness: $K(3) = 2$. -/
theorem waringGoldbachMod_three : waringGoldbachMod 3 = 2 := by
  have hset : (Nat.primesLE 4).filter (fun p ↦ p - 1 ∣ 3) = {2} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp_le, hp⟩, hdvd⟩
      interval_cases p <;> revert hp hdvd <;> decide
    · rintro rfl; decide
  have he2 : waringGoldbachLocalExp 3 2 = 1 := waringGoldbachLocalExp_of_not_dvd (by decide)
  rw [waringGoldbachMod_def, hset, Finset.prod_singleton, he2, pow_one]

/-- Concrete evaluation witness: $K(4) = 240$. -/
theorem waringGoldbachMod_four : waringGoldbachMod 4 = 240 := by
  have hset : (Nat.primesLE 5).filter (fun p ↦ p - 1 ∣ 4) = {2, 3, 5} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hp_le, hp⟩, hdvd⟩
      interval_cases p <;> revert hp hdvd <;> decide
    · rintro (rfl | rfl | rfl) <;> decide
  have he2 : waringGoldbachLocalExp 4 2 = 4 := by
    rw [waringGoldbachLocalExp_def, show (4 : ℕ) = 2 ^ 2 by decide,
      Nat.factorization_pow_self Nat.prime_two]
    simp
  have he3 : waringGoldbachLocalExp 4 3 = 1 := waringGoldbachLocalExp_of_not_dvd (by decide)
  have he5 : waringGoldbachLocalExp 4 5 = 1 := waringGoldbachLocalExp_of_not_dvd (by decide)
  rw [waringGoldbachMod_def, hset, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    he2, he3, he5]
  norm_num

/-! ### Coprime complete modular exponential sums -/

private lemma card_filter_Icc_coprime (q : ℕ) :
    ((Finset.Icc 1 q).filter (Nat.Coprime · q)).card = Nat.totient q := by
  have hIcc : Finset.Icc 1 q = Finset.Ico 1 (1 + q) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hfilt : (Finset.Ico 1 (1 + q)).filter (Nat.Coprime · q) =
      (Finset.Ico 1 (1 + q)).filter (q.Coprime ·) := by
    ext x; simp only [Finset.mem_filter, Nat.coprime_comm]
  rw [hIcc, hfilt, Nat.filter_coprime_Ico_eq_totient q 1]

/-- Reduced-residue complete modular exponential sum
$C^\ast_k(q, a) = \sum_{\substack{1 \le b \le q \\ \gcd(b, q) = 1}} e(a b^k / q)$. -/
noncomputable def coprimeCompleteModSum (k q : ℕ) (a : ℤ) : ℂ :=
  ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    stdExp ((a : ℝ) * (b : ℝ) ^ k / q)

/-- Definitional equality for `PaperLib.CircleMethod.coprimeCompleteModSum`. -/
theorem coprimeCompleteModSum_def (k q : ℕ) (a : ℤ) :
    coprimeCompleteModSum k q a =
      ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        stdExp ((a : ℝ) * (b : ℝ) ^ k / q) := by rfl

/-- At modulus $q = 0$, `PaperLib.CircleMethod.coprimeCompleteModSum` vanishes. -/
@[simp, grind =]
theorem coprimeCompleteModSum_zero_mod (k : ℕ) (a : ℤ) : coprimeCompleteModSum k 0 a = 0 := by
  simp [coprimeCompleteModSum_def]

/-- At modulus $q = 1$, `PaperLib.CircleMethod.coprimeCompleteModSum k 1 a` equals $1$. -/
@[simp, grind =]
theorem coprimeCompleteModSum_one_mod (k : ℕ) (a : ℤ) : coprimeCompleteModSum k 1 a = 1 := by
  have hset : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
  rw [coprimeCompleteModSum_def, hset, Finset.sum_singleton]
  simp [stdExp_intCast]

/-- Trivial triangle-inequality bound $|C^\ast_k(q, a)| \le \varphi(q)$. -/
theorem norm_coprimeCompleteModSum_le (k q : ℕ) (a : ℤ) :
    ‖coprimeCompleteModSum k q a‖ ≤ Nat.totient q := by
  rw [coprimeCompleteModSum_def]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_stdExp, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_Icc_coprime,
    le_refl]

/-- Periodicity $C^\ast_k(q, a + m q) = C^\ast_k(q, a)$ in the numerator $a \in \mathbb{Z}$. -/
theorem coprimeCompleteModSum_add_mul (k q : ℕ) (a m : ℤ) :
    coprimeCompleteModSum k q (a + m * q) = coprimeCompleteModSum k q a := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [coprimeCompleteModSum_def, coprimeCompleteModSum_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have harg : ((a + m * q : ℤ) : ℝ) * (b : ℝ) ^ k / q =
      (a : ℝ) * (b : ℝ) ^ k / q + ((m * (b : ℤ) ^ k : ℤ) : ℝ) := by
    push_cast; field_simp [hqR]
  rw [harg, stdExp_add_intCast]

/-- Complex conjugation symmetry $\overline{C^\ast_k(q, a)} = C^\ast_k(q, -a)$. -/
theorem coprimeCompleteModSum_neg (k q : ℕ) (a : ℤ) :
    star (coprimeCompleteModSum k q a) = coprimeCompleteModSum k q (-a) := by
  rw [coprimeCompleteModSum_def, coprimeCompleteModSum_def, star_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [star_stdExp]
  congr 1
  push_cast
  ring

/-- Equivalence with summation over the unit group $(\mathbb{Z}/q\mathbb{Z})^\times$ for
$q \ge 1$. -/
theorem coprimeCompleteModSum_eq_sum_units_zmod (k q : ℕ) [NeZero q] (a : ℤ) :
    coprimeCompleteModSum k q a =
      ∑ u : (ZMod q)ˣ, stdExp ((a : ℝ) * ((u.val.val : ℝ) ^ k) / q) := by
  rcases eq_or_ne q 1 with rfl | hq1
  · rw [coprimeCompleteModSum_one_mod]
    have huniq : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext u
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim u 1),
        fun _ ↦ Finset.mem_univ _⟩
    rw [huniq, Finset.sum_singleton]
    have hval : ((1 : (ZMod 1)ˣ).val.val : ℕ) = 0 := by decide
    rw [hval]
    have heq : (a : ℝ) * (((0 : ℕ) : ℝ) ^ k) / ((1 : ℕ) : ℝ) =
        (((a * ((0 ^ k : ℕ) : ℤ) : ℤ) : ℝ)) := by
      push_cast; ring
    rw [heq, stdExp_intCast]
  · have hq2 : 2 ≤ q := by have := NeZero.one_le (n := q); omega
    rw [coprimeCompleteModSum_def]
    refine Finset.sum_bij (fun b hb ↦ ZMod.unitOfCoprime b (Finset.mem_filter.mp hb).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
      have hlt₁ : b₁ < q := lt_of_le_of_ne hb₁.1.2 (by
        rintro rfl; rw [Nat.coprime_self] at hb₁; omega)
      have hlt₂ : b₂ < q := lt_of_le_of_ne hb₂.1.2 (by
        rintro rfl; rw [Nat.coprime_self] at hb₂; omega)
      have hval := congrArg (fun u : (ZMod q)ˣ ↦ u.val.val) heq
      dsimp only [ZMod.coe_unitOfCoprime] at hval
      rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    · intro u _
      have hlt : u.val.val < q := ZMod.val_lt u.val
      have hcop : Nat.Coprime u.val.val q := ZMod.val_coe_unit_coprime u
      have hne0 : u.val.val ≠ 0 := by
        intro hz; rw [hz, Nat.coprime_zero_left] at hcop; omega
      refine ⟨u.val.val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩, hcop⟩, ?_⟩
      exact Units.ext (ZMod.natCast_zmod_val u.val)
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      have hlt : b < q := lt_of_le_of_ne hb.1.2 (by
        rintro rfl; rw [Nat.coprime_self] at hb; omega)
      dsimp only [ZMod.coe_unitOfCoprime]
      rw [ZMod.val_natCast_of_lt hlt]

/-- Concrete evaluation witness: $C^\ast_2(3, 1) = -1 + i\sqrt{3}$. -/
theorem coprimeCompleteModSum_two_three_one :
    coprimeCompleteModSum 2 3 1 = -1 + (Real.sqrt 3 : ℂ) * Complex.I := by
  have hset : (Finset.Icc 1 3).filter (Nat.Coprime · 3) = {1, 2} := by decide
  rw [coprimeCompleteModSum_def, hset, Finset.sum_pair (by decide)]
  have h1 : stdExp (((1 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 / ((3 : ℕ) : ℝ)) = stdExp (1 / 3) := by
    norm_num
  have h2 : stdExp (((1 : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / ((3 : ℕ) : ℝ)) = stdExp (1 / 3) := by
    rw [show ((1 : ℤ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 / ((3 : ℕ) : ℝ) =
        1 / 3 + ((1 : ℤ) : ℝ) by norm_num,
      stdExp_add_intCast]
  rw [h1, h2, ← two_mul, stdExp_def]
  have hexp : (2 * Real.pi * Complex.I * (1 / 3 : ℝ) : ℂ) =
      (((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

/-! ### Singular series terms and singular series -/

/-- The $q$-th term $A(n; q)$ of the Waring–Goldbach singular series, equal to
$\varphi(q)^{-s} \sum_{\gcd(a, q) = 1} C^\ast_k(q, a)^s e(-a n / q)$ for $q \ge 1$ and $0$ at
$q = 0$. -/
noncomputable def waringGoldbachSingularTerm (k s n q : ℕ) : ℂ :=
  if q = 0 then 0
  else ((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s *
    ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      (coprimeCompleteModSum k q a) ^ s * stdExp (-((a : ℝ) * n / q))

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachSingularTerm`. -/
theorem waringGoldbachSingularTerm_def (k s n q : ℕ) :
    waringGoldbachSingularTerm k s n q =
      if q = 0 then 0
      else ((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s *
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          (coprimeCompleteModSum k q a) ^ s * stdExp (-((a : ℝ) * n / q)) := by rfl

/-- The Waring–Goldbach singular series $\mathfrak{S}_{s,k}(n) = \sum_{q = 1}^{\infty} A(n; q)$. -/
noncomputable def waringGoldbachSingularSeries (k s n : ℕ) : ℂ :=
  ∑' q : ℕ, waringGoldbachSingularTerm k s n q

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachSingularSeries`. -/
theorem waringGoldbachSingularSeries_def (k s n : ℕ) :
    waringGoldbachSingularSeries k s n = ∑' q : ℕ, waringGoldbachSingularTerm k s n q := by rfl

/-- At $q = 0$, the singular-series term `PaperLib.CircleMethod.waringGoldbachSingularTerm`
vanishes. -/
@[simp, grind =]
theorem waringGoldbachSingularTerm_zero (k s n : ℕ) :
    waringGoldbachSingularTerm k s n 0 = 0 := by simp [waringGoldbachSingularTerm_def]

/-- At $q = 1$, the singular-series term
`PaperLib.CircleMethod.waringGoldbachSingularTerm k s n 1` equals $1$. -/
@[simp, grind =]
theorem waringGoldbachSingularTerm_one (k s n : ℕ) :
    waringGoldbachSingularTerm k s n 1 = 1 := by
  have hset : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
  rw [waringGoldbachSingularTerm_def]
  simp only [one_ne_zero, ↓reduceIte]
  rw [hset, Finset.sum_singleton]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, Complex.ofReal_one, one_pow,
    coprimeCompleteModSum_one_mod, one_mul]
  have harg : -((n : ℝ) / 1) = ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [harg, stdExp_intCast]

/-- Each singular-series term $A(n; q)$ is real-valued, by pairing reduced residues $a$ and
$q - a$. -/
theorem waringGoldbachSingularTerm_im_eq_zero (k s n q : ℕ) :
    (waringGoldbachSingularTerm k s n q).im = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  have hq2 : 2 ≤ q := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  set S : Finset ℕ := (Finset.Icc 1 q).filter (Nat.Coprime · q)
  let g : ℕ → ℂ := fun a ↦ (coprimeCompleteModSum k q a) ^ s * stdExp (-((a : ℝ) * n / q))
  have hstar_g : ∀ a ∈ S, star (g a) = g (q - a) := fun a ha ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    have haq : a ≤ q := ha.1.2
    have hmod_sum : coprimeCompleteModSum k q ((q - a : ℕ) : ℤ) =
        star (coprimeCompleteModSum k q a) := by
      rw [show ((q - a : ℕ) : ℤ) = (-a : ℤ) + 1 * q by omega,
        coprimeCompleteModSum_add_mul, coprimeCompleteModSum_neg]
    have hexp : stdExp (-(((q - a : ℕ) : ℝ) * n / q)) = star (stdExp (-((a : ℝ) * n / q))) := by
      rw [star_stdExp, Nat.cast_sub haq]
      have harg : -(((q : ℝ) - a) * n / q) = -(-((a : ℝ) * n / q)) - ((n : ℤ) : ℝ) := by
        push_cast; field_simp [hqR]; ring
      rw [harg, stdExp_sub_intCast]
    dsimp only [g]
    rw [hmod_sum, hexp, star_mul', star_pow]
  have hsum_star : star (∑ a ∈ S, g a) = ∑ a ∈ S, g a := by
    rw [star_sum]
    refine Finset.sum_bij (fun a _ ↦ q - a) ?_ ?_ ?_ hstar_g
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      have hlt : a < q := lt_of_le_of_ne ha.1.2 (by
        rintro rfl; rw [Nat.coprime_self] at ha; omega)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le q a⟩,
          (Nat.coprime_self_sub_left ha.1.2).mpr ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      omega
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      have hlt : b < q := lt_of_le_of_ne hb.1.2 (by
        rintro rfl; rw [Nat.coprime_self] at hb; omega)
      refine ⟨q - b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le q b⟩,
        (Nat.coprime_self_sub_left hb.1.2).mpr hb.2⟩, ?_⟩
      omega
  have hcoef_star : star (((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s) =
      ((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s := by
    rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hterm_star : star (waringGoldbachSingularTerm k s n q) =
      waringGoldbachSingularTerm k s n q := by
    rw [waringGoldbachSingularTerm_def]
    simp only [hq0, ↓reduceIte]
    change star (((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s * ∑ a ∈ S, g a) =
      ((Nat.totient q : ℝ)⁻¹ : ℂ) ^ s * ∑ a ∈ S, g a
    rw [star_mul', hsum_star, hcoef_star, mul_comm]
  have him : -((waringGoldbachSingularTerm k s n q).im) =
      (waringGoldbachSingularTerm k s n q).im := by
    simpa [Complex.star_def] using congrArg Complex.im hterm_star
  linarith

/-- Triangle-inequality bound on `PaperLib.CircleMethod.waringGoldbachSingularTerm` in terms of
`PaperLib.CircleMethod.coprimeCompleteModSum`. -/
theorem norm_waringGoldbachSingularTerm_le_sum (k s n q : ℕ) :
    ‖waringGoldbachSingularTerm k s n q‖ ≤
      (Nat.totient q : ℝ)⁻¹ ^ s *
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ‖coprimeCompleteModSum k q a‖ ^ s := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rw [waringGoldbachSingularTerm_def]
  simp only [hq0, ↓reduceIte, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [norm_mul, norm_pow, norm_stdExp, mul_one]

/-- Uniform upper bound $|A(n; q)| \le \varphi(q)$ for every $k, s, n, q \in \mathbb{N}$. -/
theorem norm_waringGoldbachSingularTerm_le (k s n q : ℕ) :
    ‖waringGoldbachSingularTerm k s n q‖ ≤ Nat.totient q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hphi_pos : (0 : ℝ) < Nat.totient q :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0))
  refine (norm_waringGoldbachSingularTerm_le_sum k s n q).trans ?_
  have hsum : (∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ‖coprimeCompleteModSum k q a‖ ^ s) ≤
      (Nat.totient q : ℝ) * (Nat.totient q : ℝ) ^ s := by
    calc ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), ‖coprimeCompleteModSum k q a‖ ^ s
        ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), (Nat.totient q : ℝ) ^ s :=
          Finset.sum_le_sum fun a _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_coprimeCompleteModSum_le k q (a : ℤ)) s
      _ = (Nat.totient q : ℝ) * (Nat.totient q : ℝ) ^ s := by
          rw [Finset.sum_const, card_filter_Icc_coprime, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  rw [inv_pow, mul_comm (Nat.totient q : ℝ), ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero s hphi_pos.ne'), one_mul]

/-! ### Short-interval discrete singular kernel and singular integral -/

/-- Short-interval discrete singular-integral kernel
$v_{k}(x, y; \beta) = k^{-1} \sum_{\max(0, x - y)^k \le m \le (x + y)^k,\, m \ge 1}
m^{-1 + 1/k} e(\beta m)$. -/
noncomputable def waringGoldbachSingularKernel (k : ℕ) (x y β : ℝ) : ℂ :=
  (k : ℂ)⁻¹ *
    ∑ m ∈ (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
        (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m),
      (((m : ℝ) ^ (-1 + 1 / (k : ℝ)) : ℝ) : ℂ) * stdExp (β * m)

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachSingularKernel`. -/
theorem waringGoldbachSingularKernel_def (k : ℕ) (x y β : ℝ) :
    waringGoldbachSingularKernel k x y β =
      (k : ℂ)⁻¹ *
        ∑ m ∈ (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
            (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m),
          (((m : ℝ) ^ (-1 + 1 / (k : ℝ)) : ℝ) : ℂ) * stdExp (β * m) := by rfl

/-- Short-interval discrete singular integral
$\mathfrak{J}_{s,k}(x, y; n) = \mathrm{Re}\!\left(\int_0^1 v_k(x, y; \beta)^s e(-\beta n)\,
\mathrm{d}\beta\right)$. -/
noncomputable def waringGoldbachSingularIntegral (k s : ℕ) (x y : ℝ) (n : ℕ) : ℝ :=
  (∫ β in (0 : ℝ)..1, (waringGoldbachSingularKernel k x y β) ^ s * stdExp (-β * n)).re

/-- Definitional equality for `PaperLib.CircleMethod.waringGoldbachSingularIntegral`. -/
theorem waringGoldbachSingularIntegral_def (k s : ℕ) (x y : ℝ) (n : ℕ) :
    waringGoldbachSingularIntegral k s x y n =
      (∫ β in (0 : ℝ)..1,
        (waringGoldbachSingularKernel k x y β) ^ s * stdExp (-β * n)).re := by rfl

/-- Continuity of `PaperLib.CircleMethod.waringGoldbachSingularKernel k x y` in the frequency
$\beta$. -/
@[fun_prop]
theorem continuous_waringGoldbachSingularKernel (k : ℕ) (x y : ℝ) :
    Continuous (waringGoldbachSingularKernel k x y) := by
  rw [show waringGoldbachSingularKernel k x y =
      fun β ↦ (k : ℂ)⁻¹ *
        ∑ m ∈ (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
            (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m),
          (((m : ℝ) ^ (-1 + 1 / (k : ℝ)) : ℝ) : ℂ) * stdExp (β * m)
    from funext (waringGoldbachSingularKernel_def k x y)]
  fun_prop

/-- Periodicity $v_k(x, y; \beta + 1) = v_k(x, y; \beta)$ of the discrete singular kernel. -/
theorem waringGoldbachSingularKernel_periodic (k : ℕ) (x y : ℝ) :
    Function.Periodic (waringGoldbachSingularKernel k x y) 1 := by
  intro β
  simp only [waringGoldbachSingularKernel_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (β + 1) * (m : ℝ) = β * (m : ℝ) + ((m : ℤ) : ℝ) by push_cast; ring,
    stdExp_add_intCast]

private lemma prod_stdExp {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, stdExp_add]

private lemma integral_zero_one_stdExp_int (z : ℤ) :
    ∫ β in (0 : ℝ)..1, stdExp (z * β) = if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (z : ℂ)
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hz)
    set F : ℝ → ℂ := fun β ↦ stdExp (z * β) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ β ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (z * β)) β := fun β _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (z : ℝ) * t) ((z : ℝ) * 1) β :=
        (hasDerivAt_id β).const_mul (z : ℝ)
      have hdiv := ((hasDerivAt_stdExp (z * β)).scomp β hlin).div_const c
      have hd_eq : (((z : ℝ) * 1) • (2 * Real.pi * Complex.I * stdExp (z * β))) / c =
          stdExp (z * β) := by
        rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc_ne]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun β : ℝ ↦ stdExp (z * β)) MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun β : ℝ ↦ stdExp (z * β)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [mul_one, mul_zero]

/-- Exact evaluation of the complex singular-kernel integral as the real cast of the finite
sum over $s$-tuples in the short-interval box summing to $n$. -/
theorem integral_waringGoldbachSingularKernel_eq_sum (k s : ℕ) (x y : ℝ) (n : ℕ) :
    ∫ β in (0 : ℝ)..1, (waringGoldbachSingularKernel k x y β) ^ s * stdExp (-β * n) =
      (((k : ℝ)⁻¹ ^ s *
        ∑ m ∈ (Fintype.piFinset fun _ : Fin s ↦
          (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
            (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m)).filter
            (fun m ↦ ∑ i, m i = n),
          ∏ i : Fin s, (m i : ℝ) ^ (-1 + 1 / (k : ℝ)) : ℝ) : ℂ) := by
  set M : Finset ℕ := (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
    (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m)
  set B : Finset (Fin s → ℕ) := Fintype.piFinset fun _ : Fin s ↦ M
  set w : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-1 + 1 / (k : ℝ))
  have hexpand : ∀ β : ℝ, (waringGoldbachSingularKernel k x y β) ^ s * stdExp (-β * n) =
      ((k : ℝ)⁻¹ ^ s : ℂ) * ∑ m ∈ B, ((∏ i : Fin s, w (m i) : ℝ) : ℂ) *
        stdExp ((((∑ i : Fin s, m i : ℕ) : ℤ) - (n : ℤ) : ℤ) * β) := fun β ↦ by
    have hpow : (waringGoldbachSingularKernel k x y β) ^ s =
        ((k : ℝ)⁻¹ ^ s : ℂ) *
          ∏ _i : Fin s, ∑ m ∈ M, ((w m : ℝ) : ℂ) * stdExp (β * m) := by
      rw [waringGoldbachSingularKernel_def, mul_pow, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      push_cast
      rfl
    rw [hpow, Finset.prod_univ_sum, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod, prod_stdExp, mul_assoc, ← stdExp_add]
    congr 1
    congr 1
    push_cast
    rw [← Finset.mul_sum]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun m _ ↦ (by fun_prop : Continuous fun β : ℝ ↦
      ((∏ i : Fin s, w (m i) : ℝ) : ℂ) *
        stdExp ((((∑ i : Fin s, m i : ℕ) : ℤ) - (n : ℤ) : ℤ) * β)).intervalIntegrable 0 1]
  have hterm : ∀ m ∈ B,
      (∫ β in (0 : ℝ)..1, ((∏ i : Fin s, w (m i) : ℝ) : ℂ) *
        stdExp ((((∑ i : Fin s, m i : ℕ) : ℤ) - (n : ℤ) : ℤ) * β)) =
      if ∑ i : Fin s, m i = n then ((∏ i : Fin s, w (m i) : ℝ) : ℂ) else 0 := fun m _ ↦ by
    rw [intervalIntegral.integral_const_mul, integral_zero_one_stdExp_int]
    by_cases hsum : ∑ i : Fin s, m i = n
    · have hz : ((∑ i : Fin s, m i : ℕ) : ℤ) - (n : ℤ) = 0 := by omega
      rw [hz]
      simp only [↓reduceIte, mul_one, hsum]
    · have hnz : ((∑ i : Fin s, m i : ℕ) : ℤ) - (n : ℤ) ≠ 0 := by omega
      simp only [hnz, hsum, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Complex.ofReal_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul]

/-- The complex singular-kernel integral is real and equals the cast of
`PaperLib.CircleMethod.waringGoldbachSingularIntegral`. -/
theorem ofReal_waringGoldbachSingularIntegral (k s : ℕ) (x y : ℝ) (n : ℕ) :
    (waringGoldbachSingularIntegral k s x y n : ℂ) =
      ∫ β in (0 : ℝ)..1, (waringGoldbachSingularKernel k x y β) ^ s * stdExp (-β * n) := by
  rw [waringGoldbachSingularIntegral_def, integral_waringGoldbachSingularKernel_eq_sum,
    Complex.ofReal_re]

/-- Exact finite-sum evaluation of `PaperLib.CircleMethod.waringGoldbachSingularIntegral`. -/
theorem waringGoldbachSingularIntegral_eq_sum (k s : ℕ) (x y : ℝ) (n : ℕ) :
    waringGoldbachSingularIntegral k s x y n =
      (k : ℝ)⁻¹ ^ s *
        ∑ m ∈ (Fintype.piFinset fun _ : Fin s ↦
          (Finset.Icc 1 ⌊(x + y) ^ k⌋₊).filter
            (fun m ↦ Nat.ceil ((max 0 (x - y)) ^ k) ≤ m)).filter
            (fun m ↦ ∑ i, m i = n),
          ∏ i : Fin s, (m i : ℝ) ^ (-1 + 1 / (k : ℝ)) := by
  rw [waringGoldbachSingularIntegral_def, integral_waringGoldbachSingularKernel_eq_sum,
    Complex.ofReal_re]

/-- Nonnegativity of `PaperLib.CircleMethod.waringGoldbachSingularIntegral` for $k \ge 1$. -/
theorem waringGoldbachSingularIntegral_nonneg {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (x y : ℝ) (n : ℕ) :
    0 ≤ waringGoldbachSingularIntegral k s x y n := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [waringGoldbachSingularIntegral_eq_sum]
  exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hk_pos.le) s)
    (Finset.sum_nonneg fun m _ ↦ Finset.prod_nonneg fun i _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _)

end PaperLib.CircleMethod
