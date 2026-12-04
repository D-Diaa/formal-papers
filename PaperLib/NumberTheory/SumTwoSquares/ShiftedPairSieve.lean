module

public import PaperLib.NumberTheory.SumTwoSquares.RepresentationCount

import PaperLib.NumberTheory.Sieve.BetaSieveLemma
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import PaperLib.NumberTheory.SumTwoSquares.LandauSieve
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shifted-Pair Sieve for Sums of Two Squares

Counting function, Euler-type multiplicative factor, mean-value and Dirichlet tail estimates, and
beta-sieve upper bound for shifted pairs $n, n + h \in S_2$ in `namespace Nat`:

- `Nat.sumTwoSqPairCount X h`: count of integers $1 \le n \le X$ with $n, n + h \in S_2$.
- `Nat.sumTwoSqPairFactor h`: Euler-type factor $\prod_{p \mid h} (1 + 3/p)$.
- Linear mean value $\sum_{1 \le h \le H} \prod_{p \mid h} (1 + 3/p) \le C H$, Dirichlet series
  summability for $s > 1$, and quantitative tail bound $\sum_{h \ge T} \mathfrak{S}_2(h) / h^s
  \le C T^{1 - s}$.
- Uniform beta-sieve upper bound
  $\#\{1 \le n \le X : n, n + h \in S_2\} \le C \prod_{p \mid h} (1 + 3/p) \cdot X / \log X$
  for all $X \ge 4$ and $1 \le h \le X$.

## Main declarations

- `Nat.sumTwoSqPairCount`, `Nat.sumTwoSqPairFactor`,
  `Nat.exists_sum_sumTwoSqPairFactor_le`, `Nat.summable_sumTwoSqPairFactor_div_rpow`,
  `Nat.exists_tsum_sumTwoSqPairFactor_div_rpow_le`, `Nat.exists_sumTwoSqPairCount_le`.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Private Elementary Helpers -/

private lemma one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [one_div_le_one_div_of_le two_pos hp2]

private lemma one_sub_two_div_pos {p : ℕ} (hp : 7 ≤ p) : 0 < 1 - 2 / (p : ℝ) := by
  have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hp7]

private lemma sum_Ioc_inv_mul_pred_le {U M : ℕ} (hU : 1 ≤ U) :
    ∑ k ∈ Ioc U M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 / (U : ℝ) := by
  have htel : ∀ N, U ≤ N →
      ∑ k ∈ Ioc U N, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) = 1 / (U : ℝ) - 1 / (N : ℝ) := by
    intro N hUN; induction N, hUN using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [sum_Ioc_succ_top hm, ih, Nat.cast_add, Nat.cast_one]; ring
  rcases le_or_gt U M with hUM | hMU
  · have hstep : ∑ k ∈ Ioc U M, 1 / ((k : ℝ) * ((k : ℝ) - 1)) =
        ∑ k ∈ Ioc U M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := sum_congr rfl fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
        have := (mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
      field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [hstep, htel M hUM]; linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity

private lemma sum_Ioc_inv_sq_le {U M : ℕ} (hU : 1 ≤ U) :
    ∑ k ∈ Ioc U M, 1 / (k : ℝ) ^ 2 ≤ 1 / (U : ℝ) := by
  refine (sum_le_sum fun k hk ↦ ?_).trans (sum_Ioc_inv_mul_pred_le hU)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
    have := (mem_Ioc.mp hk).1; exact_mod_cast (by omega : 2 ≤ k)
  rw [sq]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)

private lemma prod_primes_squarefree {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    rw [prod_cons]
    have hp := hS p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    exact Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun h ↦ hps (h ▸ hq), hp.squarefree, ih hs⟩

private lemma prod_one_add_eq_sum_divisors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 + f p) = ∑ d ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ d.primeFactors, f p := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hp := hS p (mem_cons_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_cons_of_mem hq)
    set Q := ∏ q ∈ s, q
    have hQsq : Squarefree Q := prod_primes_squarefree hs
    have hcop : Nat.Coprime p Q := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hs q hq)).mpr fun h ↦ hps (h ▸ hq)
    have hdiv : (p * Q).divisors = Q.divisors ∪ Q.divisors.image (p * ·) := by
      ext d; simp only [Nat.mem_divisors, mem_union, mem_image]; constructor
      · rintro ⟨hd, _⟩; by_cases hpd : p ∣ d
        · rcases hpd with ⟨q, rfl⟩
          exact Or.inr ⟨q, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hd, hQsq.ne_zero⟩, rfl⟩
        · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hQsq.ne_zero⟩
      · rintro (⟨hd, _⟩ | ⟨q, ⟨hq, _⟩, rfl⟩)
        · exact ⟨hd.trans (dvd_mul_left Q p), mul_ne_zero hp.ne_zero hQsq.ne_zero⟩
        · exact ⟨mul_dvd_mul_left p hq, mul_ne_zero hp.ne_zero hQsq.ne_zero⟩
    have hdisj : Disjoint Q.divisors (Q.divisors.image (p * ·)) :=
      disjoint_left.mpr fun d h1 h2 ↦ by
        rcases mem_image.mp h2 with ⟨q, _, rfl⟩
        exact hp.ne_one (Nat.eq_one_of_dvd_one
          (hcop ▸ Nat.dvd_gcd dvd_rfl ((dvd_mul_right p q).trans (Nat.dvd_of_mem_divisors h1))))
    rw [prod_cons, prod_cons, ih hs, hdiv, sum_union hdisj,
      sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h)]
    have hmul : ∑ d ∈ Q.divisors, ∏ q ∈ (p * d).primeFactors, f q =
        f p * ∑ d ∈ Q.divisors, ∏ q ∈ d.primeFactors, f q := by
      rw [mul_sum]; refine sum_congr rfl fun d hd ↦ ?_
      have hcd : Nat.Coprime p d := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
      have hp_not : p ∉ d.primeFactors := fun hm ↦ hp.ne_one (Nat.eq_one_of_dvd_one
        (hcd ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm)))
      rw [hcd.primeFactors_mul, hp.primeFactors, singleton_union, prod_insert hp_not]
    rw [hmul]; ring

private lemma card_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [show N / d = (Icc 1 (N / d)).card by simp [Nat.card_Icc]]
  refine Finset.card_bij (fun n _ ↦ n / d) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_) fun k hk ↦ ?_
  · rcases mem_filter.mp hn with ⟨hI, hdvd⟩; rcases mem_Icc.mp hI with ⟨hn1, hnN⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hd, Nat.div_le_div_right hnN⟩
  · rw [← Nat.mul_div_cancel' (mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (mem_filter.mp hn₂).2, h]
  · rcases mem_Icc.mp hk with ⟨hk1, hkN⟩
    exact ⟨d * k, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk1,
      (Nat.mul_le_mul_left d hkN).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d k⟩,
      Nat.mul_div_cancel_left k hd⟩

private lemma prod_le_prod_of_subset_one_le {s t : Finset ℕ} (hsub : s ⊆ t) {f : ℕ → ℝ}
    (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hsub]
  exact le_mul_of_one_le_left (prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (hsub hx)))
    (Finset.one_le_prod₀ fun x hx ↦ hf x (Finset.mem_sdiff.mp hx).1)

private lemma exists_mul_sq_of_isSumTwoSq {n : ℕ} (hn : 1 ≤ n) (h : IsSumTwoSq n) :
    ∃ m u : ℕ, 1 ≤ m ∧ 1 ≤ u ∧ n = m * u ^ 2 ∧
      (∀ p ∈ m.primeFactors, p % 4 ≠ 3) ∧ (∀ p ∈ u.primeFactors, p % 4 = 3) := by
  set m := ∏ p ∈ n.primeFactors with p % 4 ≠ 3, p ^ n.factorization p
  set u := ∏ p ∈ n.primeFactors with p % 4 = 3, p ^ (n.factorization p / 2)
  have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  have hu_pos : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero
  have hu_sq : u ^ 2 = ∏ p ∈ n.primeFactors with p % 4 = 3, p ^ n.factorization p := by
    rw [← Finset.prod_pow]; refine prod_congr rfl fun p hp ↦ ?_
    rw [← pow_mul]
    rcases isSumTwoSq_iff_factorization.mp h p (mem_filter.mp hp).1 (mem_filter.mp hp).2 with
      ⟨k, hk⟩
    congr 1; omega
  have hmul : m * u ^ 2 = n := by
    rw [hu_sq, mul_comm, prod_filter_mul_prod_filter_not n.primeFactors (fun p ↦ p % 4 = 3),
      ← Nat.support_factorization n]; exact Nat.prod_factorization_pow_eq_self (by omega)
  have hpdvd_prod : ∀ {p : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}, p.Prime → p ∣ ∏ q ∈ S, f q →
      ∃ q ∈ S, p ∣ f q := by
    intro p S f hp hdiv
    induction S using Finset.cons_induction with
    | empty => exact absurd (Nat.eq_one_of_dvd_one (by simpa using hdiv)) hp.ne_one
    | cons a s has ih =>
      rw [prod_cons] at hdiv
      rcases hp.dvd_mul.mp hdiv with ha | hs
      · exact ⟨a, mem_cons_self a s, ha⟩
      · rcases ih hs with ⟨q, hq, hqdiv⟩; exact ⟨q, mem_cons_of_mem hq, hqdiv⟩
  refine ⟨m, u, hm_pos, hu_pos, hmul.symm, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hpdvd_prod hpr (Nat.dvd_of_mem_primeFactors hp)
    exact ((Nat.prime_dvd_prime_iff_eq hpr
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp (hpr.dvd_of_dvd_pow hpd)) ▸
      (mem_filter.mp hq).2
  · have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q, hq, hpd⟩ := hpdvd_prod hpr (Nat.dvd_of_mem_primeFactors hp)
    exact ((Nat.prime_dvd_prime_iff_eq hpr
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp (hpr.dvd_of_dvd_pow hpd)) ▸
      (mem_filter.mp hq).2

/-! ### Shifted Sum-of-Two-Squares Pair Sieve -/

section ShiftedPairSieve

/-- Number of integers `1 ≤ n ≤ X` such that both `n` and `n + h` are sums of two squares. -/
def sumTwoSqPairCount (X h : ℕ) : ℕ :=
  ((Icc 1 X).filter fun n ↦ IsSumTwoSq n ∧ IsSumTwoSq (n + h)).card

/-- Definitional unfolding of `Nat.sumTwoSqPairCount`. -/
lemma sumTwoSqPairCount_def (X h : ℕ) :
    sumTwoSqPairCount X h =
      ((Icc 1 X).filter fun n ↦ IsSumTwoSq n ∧ IsSumTwoSq (n + h)).card := by rfl

/-- At `X = 0`, `Nat.sumTwoSqPairCount 0 h = 0`. -/
@[simp, grind =] lemma sumTwoSqPairCount_zero_left (h : ℕ) : sumTwoSqPairCount 0 h = 0 := by
  simp [sumTwoSqPairCount_def]

/-- Multiplicative Euler-type factor `∏_{p ∣ h} (1 + 3/p)` in the shifted-pair sieve bound. -/
noncomputable def sumTwoSqPairFactor (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors, (1 + 3 / (p : ℝ))

/-- Definitional unfolding of `Nat.sumTwoSqPairFactor`. -/
lemma sumTwoSqPairFactor_def (h : ℕ) :
    sumTwoSqPairFactor h = ∏ p ∈ h.primeFactors, (1 + 3 / (p : ℝ)) := by rfl

/-- At `h = 0`, `Nat.sumTwoSqPairFactor 0 = 1`. -/
@[simp, grind =] lemma sumTwoSqPairFactor_zero : sumTwoSqPairFactor 0 = 1 := by
  simp [sumTwoSqPairFactor_def]

/-- At `h = 1`, `Nat.sumTwoSqPairFactor 1 = 1`. -/
@[simp, grind =] lemma sumTwoSqPairFactor_one : sumTwoSqPairFactor 1 = 1 := by
  simp [sumTwoSqPairFactor_def]

/-- Lower bound `1 ≤ Nat.sumTwoSqPairFactor h` for all `h : ℕ`. -/
lemma one_le_sumTwoSqPairFactor (h : ℕ) : 1 ≤ sumTwoSqPairFactor h := by
  rw [sumTwoSqPairFactor_def]
  exact Finset.one_le_prod₀ fun p _ ↦ by linarith [show (0 : ℝ) ≤ 3 / (p : ℝ) by positivity]

/-- Positivity `0 < Nat.sumTwoSqPairFactor h` for all `h : ℕ`. -/
lemma sumTwoSqPairFactor_pos (h : ℕ) : 0 < sumTwoSqPairFactor h :=
  lt_of_lt_of_le zero_lt_one (one_le_sumTwoSqPairFactor h)

private lemma sumTwoSqPairFactor_mul_le (a b : ℕ) :
    sumTwoSqPairFactor (a * b) ≤ sumTwoSqPairFactor a * sumTwoSqPairFactor b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp [one_le_sumTwoSqPairFactor]
  rcases eq_or_ne b 0 with rfl | hb; · simp [one_le_sumTwoSqPairFactor]
  rw [sumTwoSqPairFactor_def, sumTwoSqPairFactor_def, sumTwoSqPairFactor_def,
    Nat.primeFactors_mul ha hb, ← union_sdiff_self_eq_union,
    Finset.prod_union disjoint_sdiff_self_right]
  exact mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_one_le sdiff_subset fun p _ ↦
    by linarith [show (0 : ℝ) ≤ 3 / (p : ℝ) by positivity]) (prod_nonneg fun _ _ ↦ by positivity)

/-- Linear mean-value upper bound for `Nat.sumTwoSqPairFactor`:
`∑_{1 ≤ h ≤ H} ∏_{p ∣ h} (1 + 3/p) ≤ C H` uniformly for `H ≥ 1`. -/
theorem exists_sum_sumTwoSqPairFactor_le :
    ∃ C > 0, ∀ H : ℕ, 1 ≤ H → ∑ h ∈ Icc 1 H, sumTwoSqPairFactor h ≤ C * (H : ℝ) := by
  refine ⟨Real.exp 3, Real.exp_pos 3, fun H hH ↦ ?_⟩
  set P := Nat.primesLE H; have hPpr : ∀ p ∈ P, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primesLE hp
  set Q := ∏ p ∈ P, p; have hQsq : Squarefree Q := prod_primes_squarefree hPpr
  have hpt : ∀ h ∈ Icc 1 H, sumTwoSqPairFactor h ≤
      ∑ d ∈ Q.divisors, if d ∣ h then ∏ p ∈ d.primeFactors, (3 / (p : ℝ)) else 0 := fun h hh ↦ by
    rcases mem_Icc.mp hh with ⟨hh1, hhH⟩
    rw [sumTwoSqPairFactor_def, prod_one_add_eq_sum_divisors (fun _ hp ↦
      Nat.prime_of_mem_primeFactors hp), ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun _ _ _ ↦ prod_nonneg fun _ _ ↦ by
      positivity
    have hsubP : h.primeFactors ⊆ P := fun p hp ↦ Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hh1 (Nat.dvd_of_mem_primeFactors hp)).trans hhH,
        Nat.prime_of_mem_primeFactors hp⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ hsubP), hQsq.ne_zero⟩,
      (Nat.dvd_of_mem_divisors hd).trans (Nat.prod_primeFactors_dvd h)⟩
  have hswap : ∑ h ∈ Icc 1 H, sumTwoSqPairFactor h ≤
      (H : ℝ) * ∑ d ∈ Q.divisors, ∏ p ∈ d.primeFactors, (3 / (p : ℝ) ^ 2) := by
    calc _ ≤ ∑ d ∈ Q.divisors, ∑ h ∈ Icc 1 H,
            if d ∣ h then ∏ p ∈ d.primeFactors, (3 / (p : ℝ)) else 0 :=
          (sum_le_sum hpt).trans_eq sum_comm
      _ ≤ ∑ d ∈ Q.divisors, ((H : ℝ) / (d : ℝ)) * ∏ p ∈ d.primeFactors, (3 / (p : ℝ)) :=
          sum_le_sum fun d hd ↦ by
            rw [← sum_filter, sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ ↦ by positivity)
            have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
            rw [card_Icc_dvd H d hdpos]
            exact (le_div_iff₀ (by exact_mod_cast hdpos)).mpr
              (by exact_mod_cast Nat.div_mul_le_self H d)
      _ = (H : ℝ) * ∑ d ∈ Q.divisors, ∏ p ∈ d.primeFactors, (3 / (p : ℝ) ^ 2) := by
          rw [mul_sum]; refine sum_congr rfl fun d hd ↦ ?_
          have hdeq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
            rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
              (hQsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))]
          rw [div_eq_mul_inv, mul_assoc]; congr 1
          rw [hdeq, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          exact prod_congr rfl fun _ _ ↦ by ring
  have hprod_le : ∑ d ∈ Q.divisors, ∏ p ∈ d.primeFactors, (3 / (p : ℝ) ^ 2) ≤ Real.exp 3 := by
    rw [← prod_one_add_eq_sum_divisors hPpr]
    have hexp : ∏ p ∈ P, (1 + 3 / (p : ℝ) ^ 2) ≤ Real.exp (3 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
      rw [mul_sum, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p _ ↦ by
        rw [show 3 * (1 / (p : ℝ) ^ 2) = 3 / (p : ℝ) ^ 2 by ring]
        linarith [Real.add_one_le_exp (3 / (p : ℝ) ^ 2)]
    have hsum_sq : ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (t := Ioc 1 H) (fun p hp ↦ mem_Ioc.mpr
        ⟨(Nat.prime_of_mem_primesLE hp).one_lt, Nat.le_of_mem_primesLE hp⟩)
        fun _ _ _ ↦ by positivity).trans ((sum_Ioc_inv_sq_le (M := H) le_rfl).trans (by norm_num))
    exact hexp.trans (Real.exp_le_exp.mpr (by linarith))
  exact (hswap.trans (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg H))).trans_eq
    (mul_comm _ _)

private lemma sum_Ico_sumTwoSqPairFactor_div_rpow_le {C₁ s : ℝ} (hC₁ : 0 < C₁) (hs : 1 < s)
    (hlin : ∀ H : ℕ, 1 ≤ H → ∑ h ∈ Icc 1 H, sumTwoSqPairFactor h ≤ C₁ * (H : ℝ))
    {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ h ∈ Ico M (2 ^ N * M), sumTwoSqPairFactor h / (h : ℝ) ^ s ≤
      (2 * C₁ / (1 - (2 : ℝ) ^ (1 - s))) * (M : ℝ) ^ (1 - s) := by
  set r : ℝ := (2 : ℝ) ^ (1 - s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hind : ∀ K : ℕ, ∑ h ∈ Ico M (2 ^ K * M), sumTwoSqPairFactor h / (h : ℝ) ^ s ≤
      2 * C₁ * (∑ k ∈ range K, r ^ k) * (M : ℝ) ^ (1 - s) := by
    intro K; induction K with
    | zero => simp
    | succ k ih =>
      have hle1 : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (by positivity)
      have hle2 : 2 ^ k * M ≤ 2 ^ (k + 1) * M :=
        Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
      have hpart : Ico M (2 ^ (k + 1) * M) =
          Ico M (2 ^ k * M) ∪ Ico (2 ^ k * M) (2 ^ (k + 1) * M) := by
        ext h; simp only [mem_Ico, mem_union]; omega
      have hblk : ∑ h ∈ Ico (2 ^ k * M) (2 ^ (k + 1) * M),
            sumTwoSqPairFactor h / (h : ℝ) ^ s ≤ 2 * C₁ * r ^ k * (M : ℝ) ^ (1 - s) := by
        have hpos_lo : (0 : ℝ) < ((2 ^ k * M : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (by positivity) hM
        have h1 : ∑ h ∈ Ico (2 ^ k * M) (2 ^ (k + 1) * M), sumTwoSqPairFactor h / (h : ℝ) ^ s ≤
            (∑ h ∈ Icc 1 (2 ^ (k + 1) * M), sumTwoSqPairFactor h) /
              ((2 ^ k * M : ℕ) : ℝ) ^ s := by
          rw [sum_div]
          refine (sum_le_sum fun h hh ↦ div_le_div_of_nonneg_left
            (sumTwoSqPairFactor_pos h).le (Real.rpow_pos_of_pos hpos_lo s)
            (Real.rpow_le_rpow hpos_lo.le (by exact_mod_cast (mem_Ico.mp hh).1)
              (by linarith))).trans
            (sum_le_sum_of_subset_of_nonneg (fun h hh ↦ mem_Icc.mpr
              ⟨hM.trans (hle1.trans (mem_Ico.mp hh).1), (mem_Ico.mp hh).2.le⟩)
              fun _ _ _ ↦ div_nonneg (sumTwoSqPairFactor_pos _).le (by positivity))
        have h2 := div_le_div_of_nonneg_right
          (hlin (2 ^ (k + 1) * M) (hM.trans (hle1.trans hle2)))
          (by positivity : 0 ≤ ((2 ^ k * M : ℕ) : ℝ) ^ s)
        refine (h1.trans h2).trans_eq ?_
        have hpow_eq : ((2 ^ k * M : ℕ) : ℝ) ^ (1 - s) = r ^ k * (M : ℝ) ^ (1 - s) := by
          push_cast; rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ),
            Real.rpow_mul two_pos.le, Real.rpow_natCast]
        have hcast : ((2 ^ (k + 1) * M : ℕ) : ℝ) = 2 * ((2 ^ k * M : ℕ) : ℝ) := by
          push_cast; rw [_root_.pow_succ]; ring
        rw [hcast, mul_assoc (2 * C₁), ← hpow_eq, Real.rpow_sub hpos_lo, Real.rpow_one]; ring
      rw [hpart, sum_union (disjoint_left.mpr fun h h1 h2 ↦ by rw [mem_Ico] at h1 h2; omega),
        sum_range_succ]; linarith
  have hgeom : ∑ k ∈ range N, r ^ k ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr_lt.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      field_simp [sub_ne_zero.mpr hr_lt.ne, h1mr.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le N]) h1mr.le
  have hstep : 2 * C₁ * (∑ k ∈ range N, r ^ k) * (M : ℝ) ^ (1 - s) ≤
      2 * C₁ * (1 / (1 - r)) * (M : ℝ) ^ (1 - s) := by gcongr
  exact ((hind N).trans hstep).trans_eq (by ring)

/-- Summability of the Dirichlet series `∑' h, sumTwoSqPairFactor h / h ^ s` for every `s > 1`. -/
theorem summable_sumTwoSqPairFactor_div_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun h : ℕ ↦ sumTwoSqPairFactor h / (h : ℝ) ^ s) := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_sumTwoSqPairFactor_le
  refine summable_of_sum_range_le (c := 2 * C₁ / (1 - (2 : ℝ) ^ (1 - s)))
    (fun h ↦ div_nonneg (sumTwoSqPairFactor_pos h).le (Real.rpow_nonneg (Nat.cast_nonneg h) s))
    fun N ↦ ?_
  have hsum_eq : ∑ h ∈ range N, sumTwoSqPairFactor h / (h : ℝ) ^ s =
      ∑ h ∈ (range N).filter (· ≠ 0), sumTwoSqPairFactor h / (h : ℝ) ^ s := by
    rw [sum_filter]; refine sum_congr rfl fun h _ ↦ ?_
    by_cases h0 : h = 0 <;> simp [h0, Real.zero_rpow (by linarith : s ≠ 0)]
  rw [hsum_eq]
  have hsub : (range N).filter (· ≠ 0) ⊆ Ico 1 (2 ^ N * 1) := fun h hh ↦ by
    rcases mem_filter.mp hh with ⟨hN, h0⟩
    exact mem_Ico.mpr ⟨by omega, by rw [mul_one]; exact (mem_range.mp hN).trans Nat.lt_two_pow_self⟩
  have hnn : ∀ h ∈ Ico 1 (2 ^ N * 1), h ∉ (range N).filter (· ≠ 0) →
      0 ≤ sumTwoSqPairFactor h / (h : ℝ) ^ s := fun h _ _ ↦
    div_nonneg (sumTwoSqPairFactor_pos h).le (Real.rpow_nonneg (Nat.cast_nonneg h) s)
  simpa using (sum_le_sum_of_subset_of_nonneg hsub hnn).trans
    (sum_Ico_sumTwoSqPairFactor_div_rpow_le hC₁ hs hlin le_rfl N)

/-- Quantitative Dirichlet tail bound for `Nat.sumTwoSqPairFactor`: for every `s > 1`, there exists
`C > 0` such that `∑'_{h ≥ T} sumTwoSqPairFactor h / h ^ s ≤ C T ^ (1 - s)` for all `T ≥ 1`. -/
theorem exists_tsum_sumTwoSqPairFactor_div_rpow_le {s : ℝ} (hs : 1 < s) :
    ∃ C > 0, ∀ T : ℝ, 1 ≤ T →
      (∑' h : ℕ, if T ≤ (h : ℝ) then sumTwoSqPairFactor h / (h : ℝ) ^ s else 0) ≤
        C * T ^ (1 - s) := by
  obtain ⟨C₁, hC₁, hlin⟩ := exists_sum_sumTwoSqPairFactor_le
  set r : ℝ := (2 : ℝ) ^ (1 - s)
  have h1mr : 0 < 1 - r :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  refine ⟨(2 : ℝ) ^ s * C₁ / (1 - r),
    _root_.div_pos (mul_pos (Real.rpow_pos_of_pos two_pos s) hC₁) h1mr, fun T hT ↦ ?_⟩
  set M : ℕ := ⌊T⌋₊
  have hM1 : 1 ≤ M := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hMT : T / 2 ≤ (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    linarith [Nat.lt_floor_add_one T]
  have hrpow_M : (M : ℝ) ^ (1 - s) ≤ (2 : ℝ) ^ (s - 1) * T ^ (1 - s) := by
    calc (M : ℝ) ^ (1 - s) ≤ (T / 2) ^ (1 - s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hMT (by linarith)
      _ = (2 : ℝ) ^ (s - 1) * T ^ (1 - s) := by
          rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg two_pos.le, show -(1 - s) = s - 1 by ring, mul_comm]
  have hbound : (2 * C₁ / (1 - r)) * (M : ℝ) ^ (1 - s) ≤
      ((2 : ℝ) ^ s * C₁ / (1 - r)) * T ^ (1 - s) := by
    refine (mul_le_mul_of_nonneg_left hrpow_M (_root_.div_pos (by positivity) h1mr).le).trans_eq ?_
    have h2s : (2 : ℝ) * (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos, add_sub_cancel]
    calc (2 * C₁ / (1 - r)) * ((2 : ℝ) ^ (s - 1) * T ^ (1 - s))
        = ((2 : ℝ) * (2 : ℝ) ^ (s - 1) * C₁ / (1 - r)) * T ^ (1 - s) := by ring
      _ = ((2 : ℝ) ^ s * C₁ / (1 - r)) * T ^ (1 - s) := by rw [h2s]
  refine (Real.tsum_le_of_sum_range_le (fun h ↦ by
    split_ifs
    · exact div_nonneg (sumTwoSqPairFactor_pos h).le (Real.rpow_nonneg (Nat.cast_nonneg h) s)
    · exact le_rfl) fun N ↦ ?_).trans hbound
  rw [← sum_filter]
  exact (sum_le_sum_of_subset_of_nonneg (fun h hh ↦ by
    rcases mem_filter.mp hh with ⟨hhN, hTh⟩
    exact mem_Ico.mpr ⟨Nat.floor_le_of_le hTh,
      (mem_range.mp hhN).trans_le (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hM1))⟩)
    fun h _ _ ↦ div_nonneg (sumTwoSqPairFactor_pos h).le
      (Real.rpow_nonneg (Nat.cast_nonneg h) s)).trans
    (sum_Ico_sumTwoSqPairFactor_div_rpow_le hC₁ hs hlin hM1 N)

private lemma linearFormSolutionCount_two_eq (M r₀ h p : ℕ) (hp : p.Prime) (hpM : ¬ p ∣ M) :
    Int.linearFormSolutionCount 2 (fun _ ↦ (M : ℤ))
      (fun i : Fin 2 ↦ if i = 0 then (r₀ : ℤ) else ((r₀ + h : ℕ) : ℤ)) p =
      if p ∣ h then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod]
  have hM0 : (M : ZMod p) ≠ 0 := fun h0 ↦ hpM ((ZMod.natCast_eq_zero_iff M p).mp h0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let x₁ : ZMod p := -(r₀ : ZMod p) * (M : ZMod p)⁻¹
  let x₂ : ZMod p := -((r₀ : ZMod p) + (h : ZMod p)) * (M : ZMod p)⁻¹
  have hsolve : ∀ x c : ZMod p, (M : ZMod p) * x + c = 0 ↔ x = -c * (M : ZMod p)⁻¹ := fun x c ↦ by
    have hmul : (M : ZMod p) * (-c * (M : ZMod p)⁻¹) = -c := by
      calc (M : ZMod p) * (-c * (M : ZMod p)⁻¹) = -c * ((M : ZMod p) * (M : ZMod p)⁻¹) := by ring
        _ = -c := by rw [mul_inv_cancel₀ hM0, mul_one]
    exact ⟨fun hx ↦ mul_left_cancel₀ hM0 (by rw [hmul]; linear_combination hx),
      fun hx ↦ by rw [hx, hmul, neg_add_cancel]⟩
  have hset : (Finset.univ.filter fun x : ZMod p ↦
      (∏ i : Fin 2, (((M : ℤ) : ZMod p) * x +
        (((if i = 0 then (r₀ : ℤ) else ((r₀ + h : ℕ) : ℤ)) : ℤ) : ZMod p))) = 0) = {x₁, x₂} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.prod_univ_two,
      Fin.isValue, ite_true, ite_eq_right h10, Int.cast_natCast, Nat.cast_add, Int.cast_add]
    rw [_root_.mul_eq_zero, hsolve, hsolve]
  have hiff : x₁ = x₂ ↔ p ∣ h := by
    rw [← ZMod.natCast_eq_zero_iff]
    exact ⟨fun heq ↦ by
      have h1 := congrArg (· * (M : ZMod p)) heq
      simp only [x₁, x₂, mul_assoc, inv_mul_cancel₀ hM0, mul_one] at h1; linear_combination h1,
      fun hh ↦ by simp [x₁, x₂, hh]⟩
  rw [hset]; by_cases hh : p ∣ h
  · rw [ite_eq_left hh, hiff.mpr hh, pair_eq_singleton, card_singleton]
  · rw [ite_eq_right hh, card_pair (mt hiff.mp hh)]

private lemma sum_Icc_divisors_card_le {D : ℝ} (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 ⌊D⌋₊, (d.divisors.card : ℝ) ≤ D * (1 + Real.log D) := by
  set N := ⌊D⌋₊
  have hN1 : 1 ≤ N := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hND : (N : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hdbl : ∑ d ∈ Icc 1 N, (d.divisors.card : ℝ) =
      ∑ a ∈ Icc 1 N, (((Icc 1 N).filter (a ∣ ·)).card : ℝ) := by
    have h1 : ∀ d ∈ Icc 1 N, (d.divisors.card : ℝ) =
        ∑ a ∈ Icc 1 N, if a ∣ d then (1 : ℝ) else 0 := fun d hd ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]; congr 2; ext a
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]; rcases mem_Icc.mp hd with ⟨hd1, hdN⟩
      exact ⟨fun ⟨had, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos had hd1,
        (Nat.le_of_dvd hd1 had).trans hdN⟩, had⟩, fun ⟨_, had⟩ ↦ ⟨had, by omega⟩⟩
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hharm : ∑ a ∈ Icc 1 N, (1 / (a : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
    have htel : ∀ K : ℕ, 1 ≤ K →
        ∑ a ∈ Ioc 1 K, (Real.log (a : ℝ) - Real.log ((a : ℝ) - 1)) = Real.log (K : ℝ) := by
      intro K hK; induction K, hK using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [sum_Ioc_succ_top hm, ih, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
    rw [show Icc 1 N = insert 1 (Ioc 1 N) by ext a; simp only [mem_Icc, mem_insert, mem_Ioc]; omega,
      sum_insert (by simp), Nat.cast_one, div_one, ← htel N hN1]
    gcongr with a ha
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by
      have := (mem_Ioc.mp ha).1; exact_mod_cast (by omega : 2 ≤ a)
    have hlog := Real.log_le_sub_one_of_pos (_root_.div_pos (by linarith : (0 : ℝ) < (a : ℝ) - 1)
      (by linarith : (0 : ℝ) < (a : ℝ)))
    have hfrac : ((a : ℝ) - 1) / (a : ℝ) - 1 = -(1 / (a : ℝ)) := by
      field_simp [show (a : ℝ) ≠ 0 by linarith]; ring
    rw [Real.log_div (by linarith) (by linarith), hfrac] at hlog
    linarith
  calc _ ≤ ∑ a ∈ Icc 1 N, (N : ℝ) / (a : ℝ) := hdbl ▸ sum_le_sum fun a ha ↦ by
        have ha1 : 1 ≤ a := (mem_Icc.mp ha).1; rw [card_Icc_dvd N a ha1]
        exact (le_div_iff₀ (by exact_mod_cast ha1)).mpr (by exact_mod_cast Nat.div_mul_le_self N a)
    _ = (N : ℝ) * ∑ a ∈ Icc 1 N, (1 / (a : ℝ)) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hharm (Nat.cast_nonneg N)
    _ ≤ D * (1 + Real.log D) := mul_le_mul hND
        (_root_.add_le_add le_rfl (Real.log_le_log (by exact_mod_cast hN1) hND))
        (by linarith [Real.log_natCast_nonneg N]) (by linarith)

private def pairFiber (X h u₁ u₂ : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun n ↦
    u₁ ^ 2 ∣ n ∧ (∀ p ∈ (n / u₁ ^ 2).primeFactors, p % 4 ≠ 3) ∧
    u₂ ^ 2 ∣ n + h ∧ (∀ p ∈ ((n + h) / u₂ ^ 2).primeFactors, p % 4 ≠ 3)

private lemma prod_pair_sieve_cmp {Q₀ : Finset ℕ} {h u₁ u₂ : ℕ} {ν : ℕ → ℝ}
    (hQ₀ : ∀ p ∈ Q₀, p.Prime ∧ 7 ≤ p) (hh1 : 1 ≤ h) (hu₁1 : 1 ≤ u₁) (hu₂1 : 1 ≤ u₂)
    (hν : ∀ p ∈ Q₀.filter (fun p ↦ ¬ p ∣ u₁ * u₂), ν p = (if p ∣ h then 1 else 2) / (p : ℝ)) :
    ∏ p ∈ Q₀.filter (fun p ↦ ¬ p ∣ u₁ * u₂), (1 - ν p) ≤
      sumTwoSqPairFactor h * sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Q₀, (1 - 2 / (p : ℝ)) := by
  set Pset := Q₀.filter (fun p ↦ ¬ p ∣ u₁ * u₂); set Pmiss := Q₀.filter (fun p ↦ p ∣ u₁ * u₂)
  have hpos_d : ∀ p ∈ Q₀, 0 < 1 - 2 / (p : ℝ) := fun p hp ↦ one_sub_two_div_pos (hQ₀ p hp).2
  have h1 : ∏ p ∈ Pset, (1 - ν p) ≤ sumTwoSqPairFactor h * ∏ p ∈ Pset, (1 - 2 / (p : ℝ)) := by
    have hdiv_le : ∏ p ∈ Pset, ((1 - ν p) / (1 - 2 / (p : ℝ))) ≤ sumTwoSqPairFactor h := by
      have hsplit_h : ∏ p ∈ Pset, ((1 - ν p) / (1 - 2 / (p : ℝ))) =
          ∏ p ∈ Pset.filter (· ∣ h), ((1 - ν p) / (1 - 2 / (p : ℝ))) :=
        (prod_subset (filter_subset _ _) fun p hp hnot ↦ by
          have hnd : ¬ p ∣ h := fun hd ↦ hnot (mem_filter.mpr ⟨hp, hd⟩)
          rw [hν p hp, ite_eq_right hnd, div_self (hpos_d p (mem_filter.mp hp).1).ne']).symm
      rw [hsplit_h, sumTwoSqPairFactor_def]
      refine (Finset.prod_le_prod₀ (fun p hp ↦ div_nonneg (by
          have hpP := (mem_filter.mp hp).1; rw [hν p hpP, ite_eq_left (mem_filter.mp hp).2]
          exact (one_sub_inv_pos (hQ₀ p (mem_filter.mp hpP).1).1.two_le).le)
        (hpos_d p (mem_filter.mp (mem_filter.mp hp).1).1).le) fun p hp ↦ by
          have hpP := (mem_filter.mp hp).1; have hpQ := (mem_filter.mp hpP).1
          have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQ₀ p hpQ).2
          rw [hν p hpP, ite_eq_left (mem_filter.mp hp).2, div_le_iff₀ (hpos_d p hpQ)]
          field_simp [show (p : ℝ) ≠ 0 by linarith]; nlinarith).trans
        (prod_le_prod_of_subset_one_le (fun p hp ↦ Nat.mem_primeFactors.mpr
          ⟨(hQ₀ p (mem_filter.mp (mem_filter.mp hp).1).1).1, (mem_filter.mp hp).2, by omega⟩)
          fun q _ ↦ by linarith [show (0 : ℝ) ≤ 3 / (q : ℝ) by positivity])
    rw [Finset.prod_div_distrib] at hdiv_le
    exact (div_le_iff₀ (prod_pos fun p hp ↦ hpos_d p (mem_filter.mp hp).1)).mp hdiv_le
  have h2 : 1 ≤ sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Pmiss, (1 - 2 / (p : ℝ)) := by
    calc (1 : ℝ) = ∏ _p ∈ Pmiss, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ Pmiss, ((1 + 3 / (p : ℝ)) * (1 - 2 / (p : ℝ))) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun p hp ↦ by
          have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQ₀ p (mem_filter.mp hp).1).2
          have : (1 + 3 / (p : ℝ)) * (1 - 2 / (p : ℝ)) - 1 = ((p : ℝ) - 6) / (p : ℝ) ^ 2 := by
            field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          linarith [div_nonneg (show (0 : ℝ) ≤ (p : ℝ) - 6 by linarith) (sq_nonneg (p : ℝ))]
      _ ≤ sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Pmiss, (1 - 2 / (p : ℝ)) := by
          rw [Finset.prod_mul_distrib, sumTwoSqPairFactor_def]
          exact mul_le_mul_of_nonneg_right (prod_le_prod_of_subset_one_le
            (fun p hp ↦ Nat.mem_primeFactors.mpr
              ⟨(hQ₀ p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2, by positivity⟩)
            fun q _ ↦ by linarith [show (0 : ℝ) ≤ 3 / (q : ℝ) by positivity])
            (prod_nonneg fun p hp ↦ (hpos_d p (mem_filter.mp hp).1).le)
  have hQ_prod : ∏ p ∈ Q₀, (1 - 2 / (p : ℝ)) =
      (∏ p ∈ Pset, (1 - 2 / (p : ℝ))) * ∏ p ∈ Pmiss, (1 - 2 / (p : ℝ)) := by
    have hpart : Q₀ = Pset ∪ Pmiss := by
      ext p; simp only [Pset, Pmiss, mem_union, mem_filter]; tauto
    conv_lhs => rw [hpart]
    exact prod_union (disjoint_left.mpr fun p h1 h2 ↦ (mem_filter.mp h1).2 (mem_filter.mp h2).2)
  have hPset_nn : 0 ≤ ∏ p ∈ Pset, (1 - 2 / (p : ℝ)) :=
    prod_nonneg fun p hp ↦ (hpos_d p (mem_filter.mp hp).1).le
  calc _ ≤ (sumTwoSqPairFactor h * ∏ p ∈ Pset, (1 - 2 / (p : ℝ))) * 1 := by linarith
    _ ≤ (sumTwoSqPairFactor h * ∏ p ∈ Pset, (1 - 2 / (p : ℝ))) *
          (sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Pmiss, (1 - 2 / (p : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (sumTwoSqPairFactor_pos h).le hPset_nn)
    _ = _ := by rw [hQ_prod]; ring

private lemma pair_fiber_sieve_le {K z D : ℝ}
    (hdimK : ∀ (P : ℕ) (g : ℕ → ℝ), (∀ p ∈ P.primeFactors, 7 ≤ p ∧ p % 4 = 3) →
      IsMultiplicativeOnDivisors P g → (∀ p ∈ P.primeFactors, 0 ≤ g p ∧ g p ≤ 2 / (p : ℝ)) →
      IsOneSidedSieveDimension P g 1 K)
    (hK1 : 1 ≤ K) (hz4 : 4 ≤ z) (hDz : z ^ (12 : ℝ) = D)
    {X h u₁ u₂ : ℕ} (hh1 : 1 ≤ h) (hu₁1 : 1 ≤ u₁) (hu₂1 : 1 ≤ u₂) :
    ((pairFiber X h u₁ u₂).card : ℝ) ≤
      ((X : ℝ) / (Nat.lcm (u₁ ^ 2) (u₂ ^ 2) : ℝ)) * (1 + Real.exp (-3) * K ^ 10) *
        (sumTwoSqPairFactor h * sumTwoSqPairFactor (u₁ * u₂) *
          ∏ p ∈ (Nat.primesLE ⌊z / 2⌋₊).filter (fun p ↦ 7 ≤ p ∧ p % 4 = 3),
            (1 - 2 / (p : ℝ))) + (1 + D * (1 + Real.log D)) := by
  set Q₀ := (Nat.primesLE ⌊z / 2⌋₊).filter (fun p ↦ 7 ≤ p ∧ p % 4 = 3)
  have hD1 : 1 ≤ D := hDz ▸ Real.one_le_rpow (by linarith) (by norm_num)
  by_cases hne : (pairFiber X h u₁ u₂).Nonempty
  · obtain ⟨n₀, hn₀⟩ := hne
    set M : ℕ := Nat.lcm (u₁ ^ 2) (u₂ ^ 2); set r₀ : ℕ := n₀ % M
    have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by positivity) (by positivity))
    have hmod_eq : ∀ n ∈ pairFiber X h u₁ u₂, n % M = r₀ := fun n hn ↦ by
      rcases (mem_filter.mp hn).2 with ⟨hd1, _, hd2, _⟩
      rcases (mem_filter.mp hn₀).2 with ⟨hd10, _, hd20, _⟩
      exact Nat.modEq_and_modEq_iff_modEq_lcm.mp
        ⟨by rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd1, Nat.mod_eq_zero_of_dvd hd10],
          Nat.ModEq.add_right_cancel' h
            (by rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd2, Nat.mod_eq_zero_of_dvd hd20])⟩
    set Pset := Q₀.filter (fun p ↦ ¬ p ∣ u₁ * u₂)
    have hPpr : ∀ p ∈ Pset, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp hp).1).1
    set P : ℕ := ∏ p ∈ Pset, p
    have hPsq : Squarefree P := prod_primes_squarefree hPpr
    have hPpf : P.primeFactors = Pset := Nat.primeFactors_prod hPpr
    let a : Fin 2 → ℤ := fun _ ↦ (M : ℤ)
    let b : Fin 2 → ℤ := fun i ↦ if i = 0 then (r₀ : ℤ) else ((r₀ + h : ℕ) : ℤ)
    have hsol : ∀ p, p.Prime → p ∣ P →
        Int.linearFormSolutionCount 2 a b p = if p ∣ h then 1 else 2 := fun p hp hpP ↦ by
      have hp_mem : p ∈ Pset := hPpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpP, hPsq.ne_zero⟩
      refine linearFormSolutionCount_two_eq M r₀ h p hp fun hpM ↦ ?_
      rcases hp.dvd_mul.mp (hpM.trans (Nat.lcm_dvd_mul _ _)) with h1 | h2
      · exact (mem_filter.mp hp_mem).2 ((hp.dvd_of_dvd_pow h1).trans (dvd_mul_right u₁ u₂))
      · exact (mem_filter.mp hp_mem).2 ((hp.dvd_of_dvd_pow h2).trans (dvd_mul_left u₂ u₁))
    have hpos : ∀ p, p.Prime → p ∣ P → 0 < Int.linearFormSolutionCount 2 a b p := fun p hp hpP ↦ by
      rw [hsol p hp hpP]; split_ifs <;> omega
    have hlt : ∀ p, p.Prime → p ∣ P → Int.linearFormSolutionCount 2 a b p < p := fun p hp hpP ↦ by
      have hp7 : 7 ≤ p := (mem_filter.mp (mem_filter.mp
        (hPpf ▸ Nat.mem_primeFactors.mpr ⟨hp, hpP, hPsq.ne_zero⟩)).1).2.1
      rw [hsol p hp hpP]; split_ifs <;> omega
    let bs := Int.linearFormsBoundingSieve 2 a b ((X / M : ℕ) : ℝ) P hPsq hpos hlt
    have hF_le : ((pairFiber X h u₁ u₂).card : ℝ) ≤
        1 + (Int.linearFormsSiftedCount 2 a b ((X / M : ℕ) : ℝ) P : ℝ) := by
      have hcard_er : (pairFiber X h u₁ u₂).card ≤ ((pairFiber X h u₁ u₂).erase r₀).card + 1 := by
        by_cases hr : r₀ ∈ pairFiber X h u₁ u₂
        · rw [Finset.card_erase_of_mem hr]; omega
        · rw [Finset.erase_eq_of_notMem hr]; omega
      have hinj : ((pairFiber X h u₁ u₂).erase r₀).card ≤
          Int.linearFormsSiftedCount 2 a b ((X / M : ℕ) : ℝ) P := by
        rw [Int.linearFormsSiftedCount_def, Nat.floor_natCast]
        refine Finset.card_le_card_of_injOn (· / M) (fun n hn ↦ ?_) fun n₁ h₁ n₂ h₂ heq ↦ ?_
        · rcases mem_erase.mp (Finset.mem_coe.mp hn) with ⟨hnr, hnF⟩
          have hdiv_eq : M * (n / M) + r₀ = n := by rw [← hmod_eq n hnF, Nat.div_add_mod]
          rcases mem_filter.mp hnF with ⟨hnI, hd1, hm1, hd2, hm2⟩
          have ht1 : 1 ≤ n / M := Nat.pos_of_ne_zero fun h0 ↦
            hnr (by rw [h0, mul_zero, zero_add] at hdiv_eq; exact hdiv_eq.symm)
          refine Finset.mem_coe.mpr (mem_filter.mpr
            ⟨mem_Icc.mpr ⟨ht1, Nat.div_le_div_right (mem_Icc.mp hnI).2⟩, ?_⟩)
          have hprod_eq : (∏ i : Fin 2, (a i * ((n / M : ℕ) : ℤ) + b i)).natAbs = n * (n + h) := by
            rw [Fin.prod_univ_two]
            simp only [a, b, Fin.isValue, ite_true, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
            have h1 : (M : ℤ) * ((n / M : ℕ) : ℤ) + (r₀ : ℤ) = (n : ℤ) := by exact_mod_cast hdiv_eq
            have h2 : (M : ℤ) * ((n / M : ℕ) : ℤ) + ((r₀ + h : ℕ) : ℤ) = ((n + h : ℕ) : ℤ) := by
              push_cast; linarith
            rw [h1, h2, ← Nat.cast_mul, Int.natAbs_natCast]
          rw [hprod_eq]; by_contra hne1
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
          have hp_mem : p ∈ Pset := hPpf ▸ Nat.mem_primeFactors.mpr
            ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), hPsq.ne_zero⟩
          have hp3 : p % 4 = 3 := (mem_filter.mp (mem_filter.mp hp_mem).1).2.2
          have hnot_u : ¬ p ∣ u₁ * u₂ := (mem_filter.mp hp_mem).2
          rcases hp.dvd_mul.mp (hpd.trans (Nat.gcd_dvd_left _ _)) with h1 | h2
          · rw [← Nat.div_mul_cancel hd1] at h1
            rcases hp.dvd_mul.mp h1 with h1a | h1b
            · exact hm1 p (Nat.mem_primeFactors.mpr ⟨hp, h1a,
                (Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hnI).1 hd1) (by positivity)).ne'⟩) hp3
            · exact hnot_u ((hp.dvd_of_dvd_pow h1b).trans (dvd_mul_right u₁ u₂))
          · rw [← Nat.div_mul_cancel hd2] at h2
            rcases hp.dvd_mul.mp h2 with h2a | h2b
            · exact hm2 p (Nat.mem_primeFactors.mpr ⟨hp, h2a,
                (Nat.div_pos (Nat.le_of_dvd (by omega) hd2) (by positivity)).ne'⟩) hp3
            · exact hnot_u ((hp.dvd_of_dvd_pow h2b).trans (dvd_mul_left u₂ u₁))
        · dsimp only at heq
          rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, heq,
            hmod_eq n₁ (mem_erase.mp (Finset.mem_coe.mp h₁)).2,
            hmod_eq n₂ (mem_erase.mp (Finset.mem_coe.mp h₂)).2]
      exact_mod_cast (by omega : (pairFiber X h u₁ u₂).card ≤
        1 + Int.linearFormsSiftedCount 2 a b ((X / M : ℕ) : ℝ) P)
    have hdim_bs : IsOneSidedSieveDimension bs.prodPrimes bs.nu 1 K := by
      dsimp only [bs]
      rw [Int.linearFormsBoundingSieve_prodPrimes, Int.linearFormsBoundingSieve_nu]
      exact hdimK P (Int.linearFormNu 2 a b)
        (fun p hp ↦ by
          have hp' : p ∈ Pset := hPpf ▸ hp
          exact (mem_filter.mp (mem_filter.mp hp').1).2)
        ⟨(Int.isMultiplicative_linearFormNu 2 a b).1,
          fun _ _ _ _ hcop ↦ (Int.isMultiplicative_linearFormNu 2 a b).2 hcop⟩
        fun p hp ↦ by
          have hpr := Nat.prime_of_mem_primeFactors hp
          simp only [Int.linearFormNu_apply, hpr.ne_zero, ↓reduceIte,
            hsol p hpr (Nat.dvd_of_mem_primeFactors hp)]
          refine ⟨by positivity, ?_⟩
          split_ifs; · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg p)
          · exact le_rfl
    have hbeta := bs.siftedSum_le_betaSieve_upper
      (by simp only [bs, Int.linearFormsBoundingSieve_totalMass]; exact le_max_right _ _)
      hdim_bs (by linarith)
      (fun p hp ↦ by
        rw [Int.linearFormsBoundingSieve_prodPrimes] at hp
        have h1 : (p : ℝ) ≤ z / 2 := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE
          (mem_filter.mp (mem_filter.mp (hPpf ▸ hp)).1).1)).trans (Nat.floor_le (by positivity))
        linarith)
      (by norm_num : 9 * (1 : ℝ) + 1 ≤ 12) hDz
    rw [Int.linearFormsBoundingSieve_siftedSum, Int.linearFormsBoundingSieve_prodPrimes] at hbeta
    have hprod_cmp : ∏ p ∈ P.primeFactors, (1 - bs.nu p) ≤
        sumTwoSqPairFactor h * sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Q₀, (1 - 2 / (p : ℝ)) := by
      rw [hPpf]
      refine prod_pair_sieve_cmp (fun p hp ↦ ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1,
        (mem_filter.mp hp).2.1⟩) hh1 hu₁1 hu₂1 fun p hp ↦ ?_
      have hpr := hPpr p hp
      simp only [bs, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, hpr.ne_zero,
        ↓reduceIte, hsol p hpr (Nat.dvd_of_mem_primeFactors (hPpf.symm ▸ hp))]
      split_ifs <;> norm_num
    have hrem_bd : ∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d| ≤
        D * (1 + Real.log D) := by
      have hpt_rem : ∀ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D),
          |bs.rem d| ≤ (d.divisors.card : ℝ) := fun d hd ↦ by
        have hdP := (mem_filter.mp hd).1
        have h1 := Int.abs_linearFormsBoundingSieve_rem_le 2 a b ((X / M : ℕ) : ℝ) P
          hPsq hpos hlt (Nat.pos_of_mem_divisors hdP)
        have hdsq : Squarefree d := hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hdP)
        have hmult_sol : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ P) →
            Int.linearFormSolutionCount 2 a b (∏ p ∈ S, p) ≤ 2 ^ S.card := by
          intro S hS; induction S using Finset.cons_induction with
          | empty => simp
          | cons p s hps ih =>
            have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
              (Nat.coprime_primes (hS p (mem_cons_self p s)).1
                (hS q (mem_cons_of_mem hq)).1).mpr fun heq ↦ hps (heq ▸ hq)
            rw [prod_cons, card_cons, pow_succ',
              Int.linearFormSolutionCount_mul_of_coprime 2 a b hcop]
            refine Nat.mul_le_mul ?_ (ih fun q hq ↦ hS q (mem_cons_of_mem hq))
            rw [hsol p (hS p (mem_cons_self p s)).1 (hS p (mem_cons_self p s)).2]
            split_ifs <;> omega
        have hle2 : Int.linearFormSolutionCount 2 a b d ≤ 2 ^ d.primeFactors.card := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hdsq]
          exact hmult_sol d.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hdP)⟩
        have h2eq : ((2 ^ d.primeFactors.card : ℕ) : ℝ) = (d.divisors.card : ℝ) := by
          have hexp := prod_one_add_eq_sum_divisors
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) (S := d.primeFactors) (fun _ ↦ (1 : ℝ))
          rw [Nat.prod_primeFactors_of_squarefree hdsq] at hexp
          simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hexp
        exact h1.trans ((Nat.cast_le.mpr hle2).trans h2eq.le)
      exact (sum_le_sum hpt_rem).trans ((sum_le_sum_of_subset_of_nonneg (fun d hd ↦ mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, Nat.le_floor (mem_filter.mp hd).2.le⟩)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans (sum_Icc_divisors_card_le hD1))
    have hmass : bs.totalMass ≤ (X : ℝ) / (M : ℝ) := by
      simp only [bs, Int.linearFormsBoundingSieve_totalMass, max_eq_left (Nat.cast_nonneg _)]
      exact (le_div_iff₀ (by exact_mod_cast hM1)).mpr (by exact_mod_cast Nat.div_mul_le_self X M)
    have hnu_nn : 0 ≤ ∏ p ∈ P.primeFactors, (1 - bs.nu p) := prod_nonneg fun p hp ↦ by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp7 : 7 ≤ p := (mem_filter.mp (mem_filter.mp (hPpf ▸ hp)).1).2.1
      simp only [bs, Int.linearFormsBoundingSieve_nu, Int.linearFormNu_apply, hpr.ne_zero,
        ↓reduceIte, hsol p hpr (Nat.dvd_of_mem_primeFactors hp)]
      split_ifs
      · simpa using (one_sub_inv_pos hpr.two_le).le
      · simpa using (one_sub_two_div_pos hp7).le
    have hmain : bs.totalMass * (1 + Real.exp (9 * (1 : ℝ) - 12) * K ^ 10) *
          (∏ p ∈ P.primeFactors, (1 - bs.nu p)) ≤
        ((X : ℝ) / (M : ℝ)) * (1 + Real.exp (-3) * K ^ 10) *
          (sumTwoSqPairFactor h * sumTwoSqPairFactor (u₁ * u₂) * ∏ p ∈ Q₀, (1 - 2 / (p : ℝ))) := by
      rw [show (9 * (1 : ℝ) - 12) = -3 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hmass (by positivity)) hprod_cmp hnu_nn
        (by positivity)
    linarith [hF_le, hbeta, hmain, hrem_bd]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    have hQ_nn : 0 ≤ ∏ p ∈ Q₀, (1 - 2 / (p : ℝ)) :=
      prod_nonneg fun p hp ↦ (one_sub_two_div_pos (mem_filter.mp hp).2.1).le
    have := sumTwoSqPairFactor_pos h; have := sumTwoSqPairFactor_pos (u₁ * u₂)
    have := Real.log_nonneg hD1; positivity

private lemma sum_lcm_pairFactor_le (U : ℕ) :
    ∑ u ∈ (Icc 1 U) ×ˢ (Icc 1 U),
      sumTwoSqPairFactor (u.1 * u.2) / (Nat.lcm (u.1 ^ 2) (u.2 ^ 2) : ℝ) ≤
      (∑' v : ℕ, sumTwoSqPairFactor v / (v : ℝ) ^ (2 : ℝ)) ^ 3 := by
  have hsum2 := summable_sumTwoSqPairFactor_div_rpow one_lt_two
  let ψ : ℕ × ℕ → ℕ × (ℕ × ℕ) :=
    fun u ↦ (Nat.gcd u.1 u.2, (u.1 / Nat.gcd u.1 u.2, u.2 / Nat.gcd u.1 u.2))
  let F : ℕ × (ℕ × ℕ) → ℝ := fun t ↦
    (sumTwoSqPairFactor t.1 / (t.1 : ℝ) ^ (2 : ℝ)) *
      ((sumTwoSqPairFactor t.2.1 / (t.2.1 : ℝ) ^ (2 : ℝ)) *
        (sumTwoSqPairFactor t.2.2 / (t.2.2 : ℝ) ^ (2 : ℝ)))
  have hsub_img : ((Icc 1 U) ×ˢ (Icc 1 U)).image ψ ⊆ (Icc 1 U) ×ˢ ((Icc 1 U) ×ˢ (Icc 1 U)) := by
    intro t ht; rcases mem_image.mp ht with ⟨⟨u₁, u₂⟩, hu, rfl⟩
    rcases mem_product.mp hu with ⟨hu₁, hu₂⟩
    rcases mem_Icc.mp hu₁ with ⟨hu₁1, hu₁U⟩; rcases mem_Icc.mp hu₂ with ⟨hu₂1, hu₂U⟩
    have hg1 : 1 ≤ Nat.gcd u₁ u₂ := Nat.gcd_pos_of_pos_left u₂ hu₁1
    refine mem_product.mpr ⟨mem_Icc.mpr ⟨hg1, (Nat.gcd_le_left u₂ hu₁1).trans hu₁U⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.gcd_le_left u₂ hu₁1) hg1,
        (Nat.div_le_self u₁ _).trans hu₁U⟩, mem_Icc.mpr
        ⟨Nat.div_pos (Nat.gcd_le_right u₁ hu₂1) hg1, (Nat.div_le_self u₂ _).trans hu₂U⟩⟩⟩
  have hinj : Set.InjOn ψ (((Icc 1 U) ×ˢ (Icc 1 U) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    fun ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _ heq ↦ by
      simp only [ψ, Prod.mk.injEq] at heq; rcases heq with ⟨hg, h1, h2⟩
      exact Prod.ext
        (by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ a₂),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂), h1, hg])
        (by rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ a₂),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂), h2, hg])
  have hterm_le : ∀ u ∈ (Icc 1 U) ×ˢ (Icc 1 U),
      sumTwoSqPairFactor (u.1 * u.2) / (Nat.lcm (u.1 ^ 2) (u.2 ^ 2) : ℝ) ≤ F (ψ u) := by
    intro ⟨u₁, u₂⟩ hu; rcases mem_product.mp hu with ⟨hu₁, hu₂⟩
    set g := Nat.gcd u₁ u₂; set v₁ := u₁ / g; set v₂ := u₂ / g
    have hu₁_eq : u₁ = g * v₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u₁ u₂)).symm
    have hu₂_eq : u₂ = g * v₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u₁ u₂)).symm
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u₂ (mem_Icc.mp hu₁).1
    have hv₁_pos : 0 < v₁ := Nat.div_pos (Nat.gcd_le_left u₂ (mem_Icc.mp hu₁).1) hg_pos
    have hv₂_pos : 0 < v₂ := Nat.div_pos (Nat.gcd_le_right u₁ (mem_Icc.mp hu₂).1) hg_pos
    have hlcm_eq : Nat.lcm (u₁ ^ 2) (u₂ ^ 2) = g ^ 2 * v₁ ^ 2 * v₂ ^ 2 := by
      have hgcd_sq : Nat.gcd (u₁ ^ 2) (u₂ ^ 2) = g ^ 2 := by
        rw [hu₁_eq, hu₂_eq, mul_pow, mul_pow, Nat.gcd_mul_left,
          ((Nat.coprime_div_gcd_div_gcd hg_pos).pow 2 2).gcd_eq_one, mul_one]
      have hprod := Nat.gcd_mul_lcm (u₁ ^ 2) (u₂ ^ 2); rw [hgcd_sq] at hprod
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < g ^ 2)
        (by rw [hprod, hu₁_eq, hu₂_eq]; ring)
    have hfac_le : sumTwoSqPairFactor (u₁ * u₂) ≤
        sumTwoSqPairFactor g * (sumTwoSqPairFactor v₁ * sumTwoSqPairFactor v₂) := by
      have hpf_eq : (u₁ * u₂).primeFactors = (g * (v₁ * v₂)).primeFactors := by
        rw [show u₁ * u₂ = g * (g * (v₁ * v₂)) by rw [hu₁_eq, hu₂_eq]; ring,
          Nat.primeFactors_mul hg_pos.ne' (by positivity),
          Nat.primeFactors_mul hg_pos.ne' (by positivity), ← union_assoc, union_idempotent]
      rw [sumTwoSqPairFactor_def, hpf_eq, ← sumTwoSqPairFactor_def]
      exact (sumTwoSqPairFactor_mul_le g (v₁ * v₂)).trans
        (mul_le_mul_of_nonneg_left (sumTwoSqPairFactor_mul_le v₁ v₂) (sumTwoSqPairFactor_pos g).le)
    have hcast : (Nat.lcm (u₁ ^ 2) (u₂ ^ 2) : ℝ) =
        (g : ℝ) ^ (2 : ℝ) * ((v₁ : ℝ) ^ (2 : ℝ) * (v₂ : ℝ) ^ (2 : ℝ)) := by
      rw [hlcm_eq]; push_cast
      simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    dsimp only [F, ψ]; rw [hcast, ← mul_div_mul_comm, ← mul_div_mul_comm]
    exact div_le_div_of_nonneg_right hfac_le (by positivity)
  have hU_le : ∑ v ∈ Icc 1 U, sumTwoSqPairFactor v / (v : ℝ) ^ (2 : ℝ) ≤
      ∑' v : ℕ, sumTwoSqPairFactor v / (v : ℝ) ^ (2 : ℝ) :=
    hsum2.sum_le_tsum (Icc 1 U) fun v _ ↦
      div_nonneg (sumTwoSqPairFactor_pos v).le (Real.rpow_nonneg (Nat.cast_nonneg v) 2)
  calc _ ≤ ∑ t ∈ ((Icc 1 U) ×ˢ (Icc 1 U)).image ψ, F t :=
        (sum_le_sum hterm_le).trans_eq (Finset.sum_image fun _ ha _ hb h ↦ hinj ha hb h).symm
    _ ≤ ∑ t ∈ (Icc 1 U) ×ˢ ((Icc 1 U) ×ˢ (Icc 1 U)), F t :=
        sum_le_sum_of_subset_of_nonneg hsub_img fun t _ _ ↦ by
          have := sumTwoSqPairFactor_pos t.1; have := sumTwoSqPairFactor_pos t.2.1
          have := sumTwoSqPairFactor_pos t.2.2; dsimp only [F]; positivity
    _ = (∑ v ∈ Icc 1 U, sumTwoSqPairFactor v / (v : ℝ) ^ (2 : ℝ)) ^ 3 := by
        simp only [F, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun v _ ↦ by have := sumTwoSqPairFactor_pos v; positivity)
        hU_le 3

/-- Shifted sum-of-two-squares pair sieve upper bound: there exists `C > 0` such that for all
`X ≥ 4` and `1 ≤ h ≤ X`,
`#{1 ≤ n ≤ X : n, n + h ∈ S₂} ≤ C · (∏_{p ∣ h} (1 + 3/p)) · X / log X`. -/
theorem exists_sumTwoSqPairCount_le :
    ∃ C > 0, ∀ X : ℕ, 4 ≤ X → ∀ h : ℕ, 1 ≤ h → h ≤ X →
      (sumTwoSqPairCount X h : ℝ) ≤
        C * sumTwoSqPairFactor h * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨K, hK1, hdimK⟩ := exists_isOneSidedSieveDimension_two_div_mod4_three
  obtain ⟨Cp, hCp, hprod2⟩ := exists_prod_primes_mod4_three_one_sub_two_div_le
  set S₂ : ℝ := ∑' v : ℕ, sumTwoSqPairFactor v / (v : ℝ) ^ (2 : ℝ)
  have hS₂nn : 0 ≤ S₂ := tsum_nonneg fun v ↦
    div_nonneg (sumTwoSqPairFactor_pos v).le (Real.rpow_nonneg (Nat.cast_nonneg v) 2)
  set Cmain : ℝ := 80 * Cp * (1 + Real.exp (-3) * K ^ 10) * S₂ ^ 3 + 4
  refine ⟨max Cmain 300, by positivity, fun X hX4 h hh1 hhX ↦ ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hbig : Real.exp 300 ≤ (X : ℝ)
  · set L : ℝ := Real.log (X : ℝ); set U : ℕ := ⌊L ^ 2⌋₊
    set z : ℝ := (X : ℝ) ^ (1 / 40 : ℝ); set D : ℝ := (X : ℝ) ^ (3 / 10 : ℝ)
    have hL300 : 300 ≤ L := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 300) hbig
    have hU_le : (U : ℝ) ≤ L ^ 2 := Nat.floor_le (by positivity)
    have hLU : L ≤ (U : ℝ) := by
      linarith [Nat.lt_floor_add_one (L ^ 2), show L + 1 ≤ L ^ 2 by nlinarith]
    have hU1 : 1 ≤ U := Nat.le_floor (by rw [Nat.cast_one]; nlinarith)
    have hz_log : Real.log z = L / 40 := by rw [Real.log_rpow hXpos]; ring
    have hz4 : 4 ≤ z := by
      have : Real.exp (7.5 : ℝ) ≤ z := by
        rw [← Real.exp_log (by positivity : 0 < z), hz_log]; exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp (7.5 : ℝ)]
    have hlog_z2 : L / 80 ≤ Real.log (z / 2) := by
      rw [Real.log_div (by positivity) two_pos.ne', hz_log]
      linarith [Real.log_le_sub_one_of_pos two_pos]
    have hDz : z ^ (12 : ℝ) = D := by
      simp only [z, D, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
    set Q₀ := (Nat.primesLE ⌊z / 2⌋₊).filter (fun p ↦ 7 ≤ p ∧ p % 4 = 3)
    have hQ₀_prod : ∏ p ∈ Q₀, (1 - 2 / (p : ℝ)) ≤ 80 * Cp / L :=
      (hprod2 (z / 2) (by linarith)).trans
        ((div_le_div_of_nonneg_left hCp.le (by linarith) hlog_z2).trans_eq (by ring))
    set A₁ := (Ioc U (Nat.sqrt X)).biUnion fun u₁ ↦ (Icc 1 X).filter (u₁ ^ 2 ∣ ·)
    set A₂ := (Ioc U (Nat.sqrt (2 * X))).biUnion fun u₂ ↦
      (Icc 1 X).filter fun n ↦ u₂ ^ 2 ∣ n + h
    set A₃ := ((Icc 1 U) ×ˢ (Icc 1 U)).biUnion fun u ↦ pairFiber X h u.1 u.2
    have hcov : ((Icc 1 X).filter fun n ↦ IsSumTwoSq n ∧ IsSumTwoSq (n + h)) ⊆
        A₁ ∪ A₂ ∪ A₃ := fun n hn ↦ by
      rcases mem_filter.mp hn with ⟨hnI, hn1, hn2⟩; rcases mem_Icc.mp hnI with ⟨hn_pos, hnX⟩
      obtain ⟨m₁, u₁, hm₁1, hu₁1, hmul₁, hm₁3, _⟩ := exists_mul_sq_of_isSumTwoSq hn_pos hn1
      obtain ⟨m₂, u₂, hm₂1, hu₂1, hmul₂, hm₂3, _⟩ := exists_mul_sq_of_isSumTwoSq (by omega) hn2
      rw [mem_union, mem_union]; by_cases h1 : U < u₁
      · exact Or.inl <| Or.inl <| mem_biUnion.mpr ⟨u₁, mem_Ioc.mpr ⟨h1, Nat.le_sqrt.mpr <|
          (by rw [sq]; exact Nat.le_mul_of_pos_left _ hm₁1 : u₁ * u₁ ≤ m₁ * u₁ ^ 2).trans
            (hmul₁ ▸ hnX)⟩, mem_filter.mpr ⟨hnI, ⟨m₁, by linarith⟩⟩⟩
      · by_cases h2 : U < u₂
        · exact Or.inl <| Or.inr <| mem_biUnion.mpr ⟨u₂, mem_Ioc.mpr ⟨h2, Nat.le_sqrt.mpr <|
            (by rw [sq]; exact Nat.le_mul_of_pos_left _ hm₂1 : u₂ * u₂ ≤ m₂ * u₂ ^ 2).trans
              (by omega)⟩, mem_filter.mpr ⟨hnI, ⟨m₂, by linarith⟩⟩⟩
        · exact Or.inr <| mem_biUnion.mpr ⟨(u₁, u₂), mem_product.mpr
            ⟨mem_Icc.mpr ⟨hu₁1, by omega⟩, mem_Icc.mpr ⟨hu₂1, by omega⟩⟩,
            mem_filter.mpr ⟨hnI, ⟨m₁, by linarith⟩,
              by rw [hmul₁, Nat.mul_div_cancel m₁ (by positivity)]; exact hm₁3,
              ⟨m₂, by linarith⟩,
              by rw [hmul₂, Nat.mul_div_cancel m₂ (by positivity)]; exact hm₂3⟩⟩
    have hA₁ : (A₁.card : ℝ) ≤ (X : ℝ) / L := by
      have h1 : (A₁.card : ℝ) ≤ (X : ℝ) * ∑ u₁ ∈ Ioc U (Nat.sqrt X), 1 / (u₁ : ℝ) ^ 2 := by
        rw [mul_sum]
        refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        rw [Nat.cast_sum]; refine sum_le_sum fun u₁ hu₁ ↦ ?_
        have hu₁_pos : 1 ≤ u₁ ^ 2 := by have := (mem_Ioc.mp hu₁).1; nlinarith
        rw [card_Icc_dvd X (u₁ ^ 2) hu₁_pos, mul_one_div]
        exact (le_div_iff₀ (by exact_mod_cast hu₁_pos)).mpr
          (by exact_mod_cast Nat.div_mul_le_self X (u₁ ^ 2))
      exact h1.trans ((mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hU1) hXpos.le).trans
        ((mul_one_div (X : ℝ) (U : ℝ)).le.trans (div_le_div_of_nonneg_left hXpos.le hlogX hLU)))
    have hA₂ : (A₂.card : ℝ) ≤ 2 * ((X : ℝ) / L) := by
      have h1 : (A₂.card : ℝ) ≤
          (2 * (X : ℝ)) * ∑ u₂ ∈ Ioc U (Nat.sqrt (2 * X)), 1 / (u₂ : ℝ) ^ 2 := by
        rw [mul_sum]; refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        rw [Nat.cast_sum]; refine sum_le_sum fun u₂ hu₂ ↦ ?_
        have hu₂_pos : 1 ≤ u₂ ^ 2 := by have := (mem_Ioc.mp hu₂).1; nlinarith
        have hinj : ((Icc 1 X).filter fun n ↦ u₂ ^ 2 ∣ n + h).card ≤
            ((Icc 1 (2 * X)).filter (u₂ ^ 2 ∣ ·)).card := Finset.card_le_card_of_injOn (· + h)
          (fun n hn ↦ by
            simp only [Finset.mem_coe, mem_filter, mem_Icc] at hn ⊢
            exact ⟨⟨by omega, by omega⟩, hn.2⟩)
          (fun _ _ _ _ heq ↦ by dsimp only at heq; omega)
        refine (Nat.cast_le.mpr hinj).trans ?_
        rw [card_Icc_dvd (2 * X) (u₂ ^ 2) hu₂_pos, mul_one_div]
        exact (le_div_iff₀ (by exact_mod_cast hu₂_pos)).mpr
          (by exact_mod_cast Nat.div_mul_le_self (2 * X) (u₂ ^ 2))
      exact h1.trans ((mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le hU1) (by positivity)).trans
        ((mul_one_div (2 * (X : ℝ)) (U : ℝ)).le.trans
          ((div_le_div_of_nonneg_left (by positivity) hlogX hLU).trans_eq (by ring))))
    have hrem_tot : ((U : ℝ) ^ 2) * (1 + D * (1 + Real.log D)) ≤ (X : ℝ) / L := by
      have hlogD : Real.log D = (3 / 10 : ℝ) * L := Real.log_rpow hXpos _
      have hD_ge1 : 1 ≤ D := Real.one_le_rpow hX1 (by norm_num)
      have hD_bd : 1 + D * (1 + Real.log D) ≤ 2 * D * L := by rw [hlogD]; nlinarith
      have h2 : (U : ℝ) ^ 2 * (1 + D * (1 + Real.log D)) ≤ 2 * D * L ^ 5 :=
        (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg U) hU_le 2) hD_bd
          (by rw [hlogD]; positivity) (by positivity)).trans_eq (by ring)
      have h3 : 2 * L ^ 6 ≤ (X : ℝ) ^ (7 / 10 : ℝ) := by
        set t : ℝ := (7 / 60 : ℝ) * L
        have hexp_t : t ^ 2 / 2 ≤ Real.exp t := by
          simpa [Nat.factorial] using Real.pow_div_factorial_le_exp t (by positivity) 2
        have hpow6 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * L)
          (by linarith [show 2 * L ≤ t ^ 2 / 2 by simp only [t]; nlinarith]) 6
        have hexp6 : (Real.exp t) ^ 6 = (X : ℝ) ^ (7 / 10 : ℝ) := by
          rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hXpos]
          congr 1; simp only [t]; push_cast; ring
        have : 2 * L ^ 6 ≤ (2 * L) ^ 6 := by rw [mul_pow]; nlinarith [pow_nonneg hlogX.le 6]
        linarith
      exact h2.trans ((le_div_iff₀ hlogX).mpr <| by
        calc 2 * D * L ^ 5 * L = D * (2 * L ^ 6) := by ring
          _ ≤ D * (X : ℝ) ^ (7 / 10 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (X : ℝ) := by simp only [D, ← Real.rpow_add hXpos]; norm_num)
    have hA₃ : (A₃.card : ℝ) ≤
        80 * Cp * (1 + Real.exp (-3) * K ^ 10) * S₂ ^ 3 * sumTwoSqPairFactor h * (X : ℝ) / L +
          (X : ℝ) / L := by
      have hcard_U : (((Icc 1 U) ×ˢ (Icc 1 U)).card : ℝ) = (U : ℝ) ^ 2 := by
        rw [Finset.card_product, Nat.card_Icc]; push_cast; ring
      have hF_bd : ∀ u ∈ (Icc 1 U) ×ˢ (Icc 1 U), ((pairFiber X h u.1 u.2).card : ℝ) ≤
          80 * Cp * (1 + Real.exp (-3) * K ^ 10) *
            (sumTwoSqPairFactor (u.1 * u.2) / (Nat.lcm (u.1 ^ 2) (u.2 ^ 2) : ℝ)) *
            sumTwoSqPairFactor h * (X : ℝ) / L + (1 + D * (1 + Real.log D)) := fun u hu ↦ by
        refine (pair_fiber_sieve_le (X := X) hdimK hK1 hz4 hDz hh1
          (mem_Icc.mp (mem_product.mp hu).1).1 (mem_Icc.mp (mem_product.mp hu).2).1).trans
          (_root_.add_le_add ?_ le_rfl)
        have := sumTwoSqPairFactor_pos h; have := sumTwoSqPairFactor_pos (u.1 * u.2)
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ₀_prod (by positivity))
          (by positivity)).trans_eq (by ring)
      calc (A₃.card : ℝ)
          ≤ ∑ u ∈ (Icc 1 U) ×ˢ (Icc 1 U), ((pairFiber X h u.1 u.2).card : ℝ) := by
            rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
        _ ≤ 80 * Cp * (1 + Real.exp (-3) * K ^ 10) *
              (∑ u ∈ (Icc 1 U) ×ˢ (Icc 1 U),
                sumTwoSqPairFactor (u.1 * u.2) / (Nat.lcm (u.1 ^ 2) (u.2 ^ 2) : ℝ)) *
              sumTwoSqPairFactor h * (X : ℝ) / L + ((U : ℝ) ^ 2) * (1 + D * (1 + Real.log D)) := by
            refine (sum_le_sum hF_bd).trans_eq ?_
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard_U]
            congr 1; rw [← sum_div, ← sum_mul, ← sum_mul, mul_sum]
        _ ≤ _ := by
            refine _root_.add_le_add ?_ hrem_tot
            have := sumTwoSqPairFactor_pos h; have := sum_lcm_pairFactor_le U; gcongr
    have htot_cov :
        (sumTwoSqPairCount X h : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) := by
      rw [sumTwoSqPairCount_def]
      exact_mod_cast (card_le_card hcov).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h1fh : (1 : ℝ) ≤ sumTwoSqPairFactor h := one_le_sumTwoSqPairFactor h
    have h4f : 4 * ((X : ℝ) / L) ≤ 4 * sumTwoSqPairFactor h * (X : ℝ) / L := by
      rw [show 4 * ((X : ℝ) / L) = 4 * 1 * (X : ℝ) / L by ring]; gcongr
    have hCeq : Cmain * sumTwoSqPairFactor h * (X : ℝ) / L =
        80 * Cp * (1 + Real.exp (-3) * K ^ 10) * S₂ ^ 3 * sumTwoSqPairFactor h * (X : ℝ) / L +
          4 * sumTwoSqPairFactor h * (X : ℝ) / L := by simp only [Cmain]; ring
    exact (by linarith [htot_cov, hA₁, hA₂, hA₃] :
      (sumTwoSqPairCount X h : ℝ) ≤ Cmain * sumTwoSqPairFactor h * (X : ℝ) / L).trans <| by
        have := sumTwoSqPairFactor_pos h; gcongr; exact le_max_left _ _
  · have htriv : (sumTwoSqPairCount X h : ℝ) ≤ (X : ℝ) := by
      rw [sumTwoSqPairCount_def]; exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hlog_le : Real.log (X : ℝ) ≤ 300 := by
      simpa [Real.log_exp] using Real.log_le_log hXpos (not_le.mp hbig).le
    have h1fh : (1 : ℝ) ≤ sumTwoSqPairFactor h := one_le_sumTwoSqPairFactor h
    calc _ ≤ (X : ℝ) := htriv
      _ ≤ (300 / Real.log (X : ℝ)) * (X : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right ((one_le_div hlogX).mpr hlog_le) hXpos.le
      _ = 300 * 1 * (X : ℝ) / Real.log (X : ℝ) := by ring
      _ ≤ max Cmain 300 * sumTwoSqPairFactor h * (X : ℝ) / Real.log (X : ℝ) := by
          gcongr; exact le_max_right _ _

end ShiftedPairSieve

end Nat
