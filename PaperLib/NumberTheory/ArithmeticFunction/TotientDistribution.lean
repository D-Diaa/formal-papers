module

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import PaperLib.Probability.Cdf.LatticeOscillation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Primorial
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Schoenberg's Limiting Distribution for the Totient Quotient $n / \varphi(n)$

Proves I. Schoenberg's 1928 theorem (*Über die asymptotische Verteilung reeller Zahlen mod 1*,
Math. Z. 28 (1928), 171--199) unconditionally under standard Lean axioms: the reciprocal Euler
totient quotient
`Nat.totientRatio n = n / φ(n)` possesses an everywhere-defined, uniformly continuous limiting
upper-tail distribution function `Nat.totientDistribution : ℝ → ℝ`.

1. **Prime subset-sum uniqueness** (`Nat.eq_of_sum_log_prime_div_sub_one_eq`): clearing denominators
   and inspecting the largest prime in $S \triangle T$ proves injectivity of
   $S \mapsto \sum_{p \in S} \log(p / (p - 1))$ on finite sets of primes.
2. **Primorial-periodic truncations and tail Markov bounds**: truncating $\log(n / \varphi(n))$ at
   primes $p \le K$ yields a $K\#$-periodic sequence $g_K$ with periodic upper-tail density
   $\Psi_K(u)$ and first-moment bound $\sum_{n=1}^N (\log(n / \varphi(n)) - g_K(n)) \le N / K$.
3. **Chinese remainder fiber bounds and uniform continuity**: prime subset-sum separation on
   $\mathcal{P}_{\le L}$ and Mertens' divergence $\varphi(L\#) / L\# \to 0$ make $(\Psi_K)_K$
   uniformly Cauchy with a uniformly continuous limit on $\mathbb{R}$.
4. **Schoenberg's distribution and uniform convergence**: `Nat.totientDistribution` is an antitone,
   uniformly continuous survival function from $1$ to $0$ giving the asymptotic natural density of
   `Nat.totientRatioUpperTail t` for all $t \in \mathbb{R}$, with uniform empirical convergence
   (`Nat.tendstoUniformly_card_Icc_totientRatio_ge`), explicit logarithmic tail bound
   `totientDistribution t ≤ 1 / Real.log t` for $t > 1$, and `1 / 2 ≤ totientDistribution 2 < 1`.

## Main declarations

- `Nat.totientRatio`, `Nat.totientRatioUpperTail`: $n / \varphi(n)$ and its upper-tail sets.
- `Nat.eq_of_prod_prime_div_sub_one_eq`, `Nat.eq_of_sum_log_prime_div_sub_one_eq`: injectivity of
  prime Euler-factor multiplicative products and logarithmic sums.
- `Nat.totientLogDistribution`, `Nat.totientDistribution`: logarithmic and multiplicative Schoenberg
  upper-tail distribution functions (`Nat.totientLogDistribution_eq_totientDistribution_exp`,
  `Nat.hasAsymptoticDensity_log_totientRatio_ge`, `Nat.totientLogDistribution_of_nonpos`,
  `Nat.uniformContinuous_totientLogDistribution`).
- `Nat.continuous_totientDistribution`, `Nat.uniformContinuous_totientDistribution`,
  `Nat.antitone_totientDistribution`, `Nat.totientDistribution_of_le_one`,
  `Nat.totientDistribution_le_one_div_log`, `Nat.tendsto_totientDistribution_atBot`,
  `Nat.tendsto_totientDistribution_atTop`: analytic properties and explicit tail bound of
  `Nat.totientDistribution`.
- `Nat.hasAsymptoticDensity_totientRatioUpperTail`, `Nat.tendsto_card_Icc_totientRatio_ge`,
  `Nat.tendsto_card_Iic_totientRatio_ge`, `Nat.tendstoUniformly_card_Icc_totientRatio_ge`,
  `Nat.one_half_le_totientDistribution_two`, `Nat.totientDistribution_two_lt_one`: pointwise/uniform
  density convergence and interior non-degeneracy bounds.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Nat

/-! ### Part 1: Reciprocal Totient Quotient and Upper-Tail Sets -/

section TotientRatio

/-- The reciprocal Euler totient quotient $n / \varphi(n)$ for $n \in \mathbb{N}$ ($0$ at $0$). -/
noncomputable def totientRatio (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ)

/-- Definitional equation for `Nat.totientRatio`. -/
lemma totientRatio_def (n : ℕ) : totientRatio n = (n : ℝ) / (n.totient : ℝ) := rfl

/-- Evaluation of `Nat.totientRatio` as `(n : ℝ) / (n.totient : ℝ)`. -/
@[simp, grind =]
lemma totientRatio_apply (n : ℕ) : totientRatio n = (n : ℝ) / (n.totient : ℝ) := rfl

/-- Normalization of `Nat.totientRatio` at $0$. -/
@[simp high, grind =]
lemma totientRatio_zero : totientRatio 0 = 0 := by simp

/-- Normalization of `Nat.totientRatio` at $1$. -/
@[simp high, grind =]
lemma totientRatio_one : totientRatio 1 = 1 := by simp

/-- For every natural number $n$, `totientRatio n` is nonnegative. -/
theorem totientRatio_nonneg (n : ℕ) : 0 ≤ totientRatio n := by rw [totientRatio_def]; positivity

/-- For every positive integer $n \ge 1$, $1 \le n / \varphi(n)$. -/
theorem one_le_totientRatio {n : ℕ} (hn : 1 ≤ n) : 1 ≤ totientRatio n := by
  have hpos : (0 : ℝ) < (n.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  rw [totientRatio_def, one_le_div hpos]; exact_mod_cast Nat.totient_le n

/-- Concrete evaluation witness: $6 / \varphi(6) = 3$. -/
theorem totientRatio_six : totientRatio 6 = 3 := by
  rw [totientRatio_def, show (6 : ℕ).totient = 2 by decide]; norm_num

/-- Positive-integer upper-tail set $\{n \in \mathbb{N} \mid 1 \le n \wedge t \le n / \varphi(n)\}$
of the reciprocal totient quotient at threshold $t \in \mathbb{R}$. -/
def totientRatioUpperTail (t : ℝ) : Set ℕ := {n : ℕ | 1 ≤ n ∧ t ≤ totientRatio n}

/-- Definitional equation for `Nat.totientRatioUpperTail`. -/
lemma totientRatioUpperTail_def (t : ℝ) :
    totientRatioUpperTail t = {n : ℕ | 1 ≤ n ∧ t ≤ totientRatio n} := rfl

/-- Membership characterization for `Nat.totientRatioUpperTail`. -/
@[simp, grind =]
lemma mem_totientRatioUpperTail_iff {t : ℝ} {n : ℕ} :
    n ∈ totientRatioUpperTail t ↔ 1 ≤ n ∧ t ≤ totientRatio n := Iff.rfl

/-- Concrete positive witness: `6 ∈ totientRatioUpperTail 3` since $6 / \varphi(6) = 3$. -/
theorem six_mem_totientRatioUpperTail_three : 6 ∈ totientRatioUpperTail 3 := by
  rw [mem_totientRatioUpperTail_iff, totientRatio_six]; exact ⟨by omega, le_rfl⟩

/-- Concrete negative witness: `3 ∉ totientRatioUpperTail 2` since $3 / \varphi(3) = 3 / 2$. -/
theorem three_notMem_totientRatioUpperTail_two : 3 ∉ totientRatioUpperTail 2 := by
  rw [mem_totientRatioUpperTail_iff, totientRatio_def, show (3 : ℕ).totient = 2 by decide]; norm_num

end TotientRatio

/-! ### Part 2: Algebraic Uniqueness of Prime Logarithmic Weights -/

section PrimeSubsetUniqueness

private lemma not_mem_of_prod_prime_eq_of_max {A B : Finset ℕ}
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ r ∈ B, r.Prime) (hdisj : Disjoint A B)
    (heq : (∏ p ∈ A, p) * (∏ r ∈ B, (r - 1)) = (∏ r ∈ B, r) * (∏ p ∈ A, (p - 1)))
    {q : ℕ} (hqA : q ∈ A) (hmax : ∀ p ∈ A, p ≤ q) : False := by
  have hq_prime : q.Prime := hA q hqA
  have hdvd : q ∣ (∏ p ∈ A, p) * (∏ r ∈ B, (r - 1)) :=
    dvd_mul_of_dvd_left (dvd_prod_of_mem _ hqA) _
  rw [heq] at hdvd
  rcases hq_prime.dvd_mul.mp hdvd with hdvdB | hdvdA1
  · obtain ⟨r, hrB, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hdvdB
    have hreq : q = r := ((Nat.dvd_prime (hB r hrB)).mp hqr).resolve_left hq_prime.ne_one
    exact Finset.disjoint_left.mp hdisj hqA (hreq ▸ hrB)
  · obtain ⟨p, hpA, hqp⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hdvdA1
    have hp1 : 1 < p := (hA p hpA).one_lt
    have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hqp
    have hpq : p ≤ q := hmax p hpA
    omega

/-- **Uniqueness of prime Euler-factor products**: if $S$ and $T$ are finite sets of prime numbers
satisfying $\prod_{p \in S} p / (p - 1) = \prod_{p \in T} p / (p - 1)$, then $S = T$. -/
theorem eq_of_prod_prime_div_sub_one_eq {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (hprod : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) = ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1))) :
    S = T := by
  have hfac_pos : ∀ {p : ℕ}, p.Prime → 0 < (p : ℝ) / ((p : ℝ) - 1) := fun {p} hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact _root_.div_pos (by linarith) (by linarith)
  let A := S \ T; let B := T \ S
  have hA : ∀ p ∈ A, p.Prime := fun p hp ↦ hS p (mem_sdiff.mp hp).1
  have hB : ∀ r ∈ B, r.Prime := fun r hr ↦ hT r (mem_sdiff.mp hr).1
  have hI_pos : 0 < ∏ p ∈ S ∩ T, ((p : ℝ) / ((p : ℝ) - 1)) :=
    prod_pos fun p hp ↦ hfac_pos (hS p (mem_inter.mp hp).1)
  have hAB_real : ∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1)) = ∏ r ∈ B, ((r : ℝ) / ((r : ℝ) - 1)) := by
    have hS_eq : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ A, ((p : ℝ) / ((p : ℝ) - 1))) * ∏ p ∈ S ∩ T, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [← prod_union (disjoint_sdiff_inter S T), sdiff_union_inter]
    have hT_eq : ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1)) =
        (∏ r ∈ B, ((r : ℝ) / ((r : ℝ) - 1))) * ∏ p ∈ S ∩ T, ((p : ℝ) / ((p : ℝ) - 1)) := by
      rw [inter_comm S T, ← prod_union (disjoint_sdiff_inter T S), sdiff_union_inter]
    exact mul_right_cancel₀ hI_pos.ne' (hS_eq.symm.trans (hprod.trans hT_eq))
  have hsub_cast : ∀ {U : Finset ℕ}, (∀ p ∈ U, p.Prime) →
      ∏ p ∈ U, ((p : ℝ) - 1) = ∏ p ∈ U, ((p - 1 : ℕ) : ℝ) := fun hU ↦
    prod_congr rfl fun p hp ↦ by simpa using (Nat.cast_sub (R := ℝ) (hU p hp).one_le).symm
  have hden_ne : ∀ {U : Finset ℕ}, (∀ p ∈ U, p.Prime) → (∏ p ∈ U, ((p : ℝ) - 1)) ≠ 0 := fun hU ↦
    (prod_pos fun p hp ↦ by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hU p hp).two_le
      linarith).ne'
  rw [prod_div_distrib, prod_div_distrib, div_eq_div_iff (hden_ne hA) (hden_ne hB),
    hsub_cast hA, hsub_cast hB, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_prod,
    ← Nat.cast_prod, ← Nat.cast_mul, ← Nat.cast_mul] at hAB_real
  have hAB_nat := Nat.cast_injective hAB_real
  have hdisj : Disjoint A B :=
    disjoint_left.mpr fun _ hxA hxB ↦ (mem_sdiff.mp hxA).2 (mem_sdiff.mp hxB).1
  by_contra hne
  have hunion_ne : (A ∪ B).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦
    hne (Subset.antisymm
      (sdiff_eq_empty_iff_subset.mp (subset_empty.mp (hemp ▸ subset_union_left)))
      (sdiff_eq_empty_iff_subset.mp (subset_empty.mp (hemp ▸ subset_union_right))))
  rcases mem_union.mp ((A ∪ B).max'_mem hunion_ne) with hqA | hqB
  · exact not_mem_of_prod_prime_eq_of_max hA hB hdisj hAB_nat hqA
      fun p hp ↦ le_max' (A ∪ B) p (mem_union_left B hp)
  · exact not_mem_of_prod_prime_eq_of_max hB hA hdisj.symm hAB_nat.symm hqB
      fun r hr ↦ le_max' (A ∪ B) r (mem_union_right A hr)

/-- **Uniqueness of prime Euler-factor logarithmic sums**: if $S$ and $T$ are finite sets of prime
numbers satisfying $\sum_{p \in S} \log(p / (p - 1)) = \sum_{p \in T} \log(p / (p - 1))$, then
$S = T$. -/
theorem eq_of_sum_log_prime_div_sub_one_eq {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ p ∈ T, p.Prime)
    (hsum : ∑ p ∈ S, Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
      ∑ p ∈ T, Real.log ((p : ℝ) / ((p : ℝ) - 1))) :
    S = T := by
  have hfac_pos : ∀ {p : ℕ}, p.Prime → 0 < (p : ℝ) / ((p : ℝ) - 1) := fun {p} hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact _root_.div_pos (by linarith) (by linarith)
  have hexp := congrArg Real.exp hsum; rw [Real.exp_sum, Real.exp_sum] at hexp
  exact eq_of_prod_prime_div_sub_one_eq hS hT
    ((prod_congr rfl fun p hp ↦ (Real.exp_log (hfac_pos (hS p hp))).symm).trans
      (hexp.trans (prod_congr rfl fun p hp ↦ Real.exp_log (hfac_pos (hT p hp)))))

end PrimeSubsetUniqueness

/-! ### Part 3: Primorial-Periodic Truncations and Tail Markov Bounds -/

section PeriodicTruncations

private noncomputable def primeLogWeight (p : ℕ) : ℝ := Real.log ((p : ℝ) / ((p : ℝ) - 1))

private lemma primeLogWeight_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ primeLogWeight p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))

private lemma primeLogWeight_le_inv_sub_one {p : ℕ} (hp : p.Prime) :
    primeLogWeight p ≤ 1 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  exact (Real.log_le_sub_one_of_pos (_root_.div_pos (by linarith) hp1)).trans_eq
    (by field_simp [hp1.ne']; ring)

private noncomputable def truncLogTotient (K n : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE K).filter (· ∣ n), primeLogWeight p

private lemma truncLogTotient_nonneg (K n : ℕ) : 0 ≤ truncLogTotient K n :=
  sum_nonneg fun _ hp ↦ primeLogWeight_nonneg (prime_of_mem_primesLE (mem_filter.mp hp).1)

private lemma truncLogTotient_one_left (n : ℕ) : truncLogTotient 1 n = 0 :=
  sum_eq_zero fun _ hp ↦ False.elim <| by
    have h := mem_primesLE.mp (mem_filter.mp hp).1; have := h.2.two_le; omega

private lemma dvd_mod_iff_of_dvd {p M : ℕ} (hpM : p ∣ M) (n : ℕ) : p ∣ (n % M) ↔ p ∣ n := by
  conv_rhs => rw [← Nat.div_add_mod n M]
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpM (n / M))).symm

private lemma truncLogTotient_mod_primorial (K n : ℕ) :
    truncLogTotient K (n % primorial K) = truncLogTotient K n := by
  dsimp only [truncLogTotient]; congr 1; ext p; simp only [mem_filter]
  exact and_congr_right fun hp ↦ dvd_mod_iff_of_dvd
    ((prime_of_mem_primesLE hp).dvd_primorial_iff.mpr (mem_primesLE.mp hp).1) n

private noncomputable def periodicTail (K : ℕ) (u : ℝ) : ℝ :=
  (((Finset.range (primorial K)).filter (fun m ↦ u ≤ truncLogTotient K m)).card : ℝ) /
    (primorial K : ℝ)

private lemma periodicTail_nonneg (K : ℕ) (u : ℝ) : 0 ≤ periodicTail K u :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma antitone_periodicTail (K : ℕ) : Antitone (periodicTail K) := fun _ _ huv ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun _ hm ↦
    mem_filter.mpr ⟨(mem_filter.mp hm).1, huv.trans (mem_filter.mp hm).2⟩)) (Nat.cast_nonneg _)

private lemma periodicTail_of_nonpos (K : ℕ) {u : ℝ} (hu : u ≤ 0) : periodicTail K u = 1 := by
  have hpos : (0 : ℝ) < primorial K := Nat.cast_pos.mpr (primorial_pos K)
  have hflt : (Finset.range (primorial K)).filter (fun m ↦ u ≤ truncLogTotient K m) =
      Finset.range (primorial K) :=
    filter_true_of_mem fun m _ ↦ hu.trans (truncLogTotient_nonneg K m)
  dsimp only [periodicTail]; rw [hflt, card_range, div_self hpos.ne']

private lemma periodicTail_one_of_pos {u : ℝ} (hu : 0 < u) : periodicTail 1 u = 0 := by
  have hflt : (Finset.range (primorial 1)).filter (fun m ↦ u ≤ truncLogTotient 1 m) = ∅ := by
    ext m; simp only [mem_filter, truncLogTotient_one_left, notMem_empty, iff_false, not_and]
    exact fun _ ↦ not_le_of_gt hu
  dsimp only [periodicTail]; rw [hflt, card_empty, Nat.cast_zero, zero_div]

private lemma tendsto_empTrunc (K : ℕ) (u : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ truncLogTotient K n)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (periodicTail K u)) := by
  classical
  let M := primorial K; have hM_pos : 0 < M := primorial_pos K
  let R := (Finset.range M).filter (fun m ↦ u ≤ truncLogTotient K m)
  let B : ℕ → Set ℕ := fun r ↦ {n : ℕ | n % M = r % M}
  have hdisj : (R : Set ℕ).PairwiseDisjoint B := fun r₁ hr₁ r₂ hr₂ hne ↦
    Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne <| by
      have h1 := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₁).1)
      have h2 := Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr₂).1)
      dsimp [B] at hn₁ hn₂; omega
  have hunion : (⋃ r ∈ R, B r) = {n : ℕ | u ≤ truncLogTotient K n} := by
    ext n; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_filter, mem_range, B, M, R]
    refine ⟨fun ⟨r, ⟨hrM, hru⟩, hmod⟩ ↦ ?_, fun hnu ↦ ⟨n % primorial K,
      ⟨Nat.mod_lt n hM_pos, by rwa [truncLogTotient_mod_primorial]⟩,
      (Nat.mod_eq_of_lt (Nat.mod_lt n hM_pos)).symm⟩⟩
    rw [Nat.mod_eq_of_lt hrM] at hmod; rwa [← truncLogTotient_mod_primorial K n, hmod]
  have hd := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint R hdisj
    fun r _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod hM_pos.ne' r
  rw [hunion, sum_const, nsmul_eq_mul, mul_one_div] at hd
  refine (PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc.mp hd).congr
    fun N ↦ ?_
  congr 2; rw [Dynamics.prefixCardIcc_eq_card_filter]; rfl

private lemma log_totientRatio_sub_truncLogTotient {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    Real.log (totientRatio n) - truncLogTotient K n =
      ∑ p ∈ n.primeFactors.filter (K < ·), primeLogWeight p := by
  have hn0 : n ≠ 0 := by omega
  rw [totientRatio_def, Nat.log_div_totient_eq_sum_primeFactors hn0]
  have hflt : (Nat.primesLE K).filter (· ∣ n) = n.primeFactors.filter (· ≤ K) := by
    ext p; rw [mem_filter, mem_primesLE, mem_filter, Nat.mem_primeFactors_of_ne_zero hn0]
    exact ⟨fun ⟨⟨hpK, hp⟩, hd⟩ ↦ ⟨⟨hp, hd⟩, hpK⟩, fun ⟨⟨hp, hd⟩, hpK⟩ ↦ ⟨⟨hpK, hp⟩, hd⟩⟩
  have hpart := sum_filter_add_sum_filter_not n.primeFactors (· ≤ K) primeLogWeight
  have hnot : n.primeFactors.filter (fun p ↦ ¬ p ≤ K) = n.primeFactors.filter (K < ·) := by
    ext p; simp only [mem_filter, not_le]
  rw [hnot] at hpart; dsimp only [truncLogTotient]; rw [hflt]
  change (∑ p ∈ n.primeFactors, primeLogWeight p) -
      ∑ p ∈ n.primeFactors.filter (· ≤ K), primeLogWeight p = _
  linarith

private lemma truncLogTotient_le_log_totientRatio {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    truncLogTotient K n ≤ Real.log (totientRatio n) := by
  have h := log_totientRatio_sub_truncLogTotient hn K
  have hnn : 0 ≤ ∑ p ∈ n.primeFactors.filter (K < ·), primeLogWeight p :=
    sum_nonneg fun _ hp ↦ primeLogWeight_nonneg (prime_of_mem_primeFactors (mem_filter.mp hp).1)
  linarith

private lemma sum_Ioc_inv_mul_sub_one_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ Ioc K N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / (K : ℝ) := by
  have htel : ∀ d : ℕ, ∑ m ∈ Ioc K (K + d), 1 / ((m : ℝ) * ((m : ℝ) - 1)) =
      1 / (K : ℝ) - 1 / ((K + d : ℕ) : ℝ) := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      have hins : Ioc K (K + (d + 1)) = insert (K + (d + 1)) (Ioc K (K + d)) := by
        ext m; simp only [mem_Ioc, mem_insert]; omega
      rw [hins, sum_insert (by simp), ih]
      let a : ℝ := ((K + d : ℕ) : ℝ)
      have ha : 0 < a := by dsimp [a]; positivity
      have hc : ((K + (d + 1) : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
      rw [hc, add_sub_cancel_right]
      field_simp [ha.ne', (show 0 < a + 1 by positivity).ne']; ring
  rcases le_or_gt N K with hNK | hKN
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  · rw [show N = K + (N - K) by omega, htel (N - K)]
    linarith [show (0 : ℝ) ≤ 1 / ((K + (N - K) : ℕ) : ℝ) by positivity]

private lemma card_Icc_filter_dvd_le {p : ℕ} (hp : 0 < p) (N : ℕ) :
    ((Icc 1 N).filter (p ∣ ·)).card ≤ N / p := by
  have hsub : (Icc 1 N).filter (p ∣ ·) ⊆ (Icc 1 (N / p)).image (p * ·) := fun k hk ↦ by
    rcases mem_filter.mp hk with ⟨hkIcc, j, rfl⟩; rw [mem_Icc] at hkIcc
    have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun hj0 ↦ by subst hj0; simp at hkIcc
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj1, (Nat.le_div_iff_mul_le hp).mpr
      (mul_comm p j ▸ hkIcc.2)⟩, rfl⟩
  exact (card_le_card hsub).trans (Finset.card_image_le.trans_eq
    (by rw [Nat.card_Icc, Nat.add_sub_cancel]))

private lemma sum_Icc_log_totientRatio_sub_trunc_le {K : ℕ} (hK : 1 ≤ K) (N : ℕ) :
    ∑ n ∈ Icc 1 N, (Real.log (totientRatio n) - truncLogTotient K n) ≤ (N : ℝ) / (K : ℝ) := by
  have h_each : ∀ n ∈ Icc 1 N, Real.log (totientRatio n) - truncLogTotient K n =
      ∑ p ∈ (Ioc K N).filter Nat.Prime, if p ∣ n then primeLogWeight p else 0 := by
    intro n hn; rcases mem_Icc.mp hn with ⟨hn1, hnN⟩
    rw [log_totientRatio_sub_truncLogTotient hn1 K, ← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext p; rw [mem_filter, Nat.mem_primeFactors_of_ne_zero (by omega), mem_filter, mem_filter,
      mem_Ioc]
    exact ⟨fun ⟨⟨hp, hd⟩, hpK⟩ ↦ ⟨⟨⟨hpK, (Nat.le_of_dvd hn1 hd).trans hnN⟩, hp⟩, hd⟩,
      fun ⟨⟨⟨hpK, _⟩, hp⟩, hd⟩ ↦ ⟨⟨hp, hd⟩, hpK⟩⟩
  rw [sum_congr rfl h_each, sum_comm]
  calc ∑ p ∈ (Ioc K N).filter Nat.Prime, ∑ n ∈ Icc 1 N, (if p ∣ n then primeLogWeight p else 0)
      ≤ ∑ p ∈ (Ioc K N).filter Nat.Prime, (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        refine sum_le_sum fun p hp ↦ ?_
        have hp_prime : p.Prime := (mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcard : (((Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) :=
          (Nat.cast_le.mpr (card_Icc_filter_dvd_le hp_prime.pos N)).trans Nat.cast_div_le
        refine (mul_le_mul hcard (primeLogWeight_le_inv_sub_one hp_prime)
          (primeLogWeight_nonneg hp_prime) (by positivity)).trans_eq ?_
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    _ = (N : ℝ) * ∑ p ∈ (Ioc K N).filter Nat.Prime, 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [mul_sum]
    _ ≤ (N : ℝ) * ∑ m ∈ Ioc K N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        refine mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ ↦ ?_) (Nat.cast_nonneg N)
        have hm2 : (2 : ℝ) ≤ m := by
          have := (mem_Ioc.mp hm).1; exact_mod_cast (show 2 ≤ m by omega)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
    _ ≤ (N : ℝ) * (1 / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_mul_sub_one_le hK N) (Nat.cast_nonneg N)
    _ = (N : ℝ) / (K : ℝ) := by ring

private lemma empFull_le_empTrunc_add {K N : ℕ} (hK : 1 ≤ K) (hN : 1 ≤ N) (u : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))).card : ℝ) / (N : ℝ) ≤
      (((Icc 1 N).filter (fun n : ℕ ↦ u - δ ≤ truncLogTotient K n)).card : ℝ) / (N : ℝ) +
        1 / ((K : ℝ) * δ) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let A := (Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))
  let B := (Icc 1 N).filter (fun n : ℕ ↦ u - δ ≤ truncLogTotient K n)
  let E := (Icc 1 N).filter (fun n : ℕ ↦ δ ≤ Real.log (totientRatio n) - truncLogTotient K n)
  have hsub : A ⊆ B ∪ E := fun n hn ↦ by
    rcases mem_filter.mp hn with ⟨hnIcc, hnu⟩
    by_cases hB : u - δ ≤ truncLogTotient K n
    · exact mem_union_left E (mem_filter.mpr ⟨hnIcc, hB⟩)
    · exact mem_union_right B (mem_filter.mpr ⟨hnIcc, by linarith⟩)
  have hcard : (A.card : ℝ) ≤ (B.card : ℝ) + (E.card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le B E)
  have hmarkov : δ * (E.card : ℝ) ≤ (N : ℝ) / (K : ℝ) :=
    (by rw [sum_const, nsmul_eq_mul, mul_comm] : δ * (E.card : ℝ) = ∑ _n ∈ E, δ).trans_le <|
      (sum_le_sum fun _ hn ↦ (mem_filter.mp hn).2).trans <|
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ hn _ ↦
        sub_nonneg.mpr (truncLogTotient_le_log_totientRatio (mem_Icc.mp hn).1 K)).trans
      (sum_Icc_log_totientRatio_sub_trunc_le hK N)
  have hE_div : (E.card : ℝ) / (N : ℝ) ≤ 1 / ((K : ℝ) * δ) :=
    (div_le_div_of_nonneg_right ((le_div_iff₀ hδ).mpr (by linarith)) hN_pos.le).trans_eq
      (by field_simp [hN_pos.ne', hδ.ne'])
  exact (div_le_div_of_nonneg_right hcard hN_pos.le).trans
    ((add_div _ _ _).trans_le (add_le_add_right hE_div _))

private lemma empTrunc_le_empFull (K N : ℕ) (u : ℝ) :
    (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ truncLogTotient K n)).card : ℝ) / (N : ℝ) ≤
      (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))).card : ℝ) / (N : ℝ) :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun _ hn ↦
    mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans
      (truncLogTotient_le_log_totientRatio (mem_Icc.mp (mem_filter.mp hn).1).1 K)⟩))
    (Nat.cast_nonneg N)

private lemma periodicTail_le_periodicTail_add (K : ℕ) {K' : ℕ} (hK' : 1 ≤ K') (u : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    periodicTail K u ≤ periodicTail K' (u - δ) + 1 / ((K' : ℝ) * δ) := by
  refine le_of_tendsto_of_tendsto (tendsto_empTrunc K u)
    ((tendsto_empTrunc K' (u - δ)).add tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (empTrunc_le_empFull K N u).trans (empFull_le_empTrunc_add hK' hN u hδ)

end PeriodicTruncations

/-! ### Part 4: Chinese Remainder Fiber Bounds and Uniform Continuity -/

section SmallBallAndConvergence

private lemma exists_prime_subset_gap {L : ℕ} (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {S T : Finset ℕ}, S ⊆ Nat.primesLE L → T ⊆ Nat.primesLE L →
      |(∑ p ∈ S, primeLogWeight p) - (∑ p ∈ T, primeLogWeight p)| ≤ 2 * δ → S = T := by
  classical
  let P := Nat.primesLE L
  let pairs := (P.powerset ×ˢ P.powerset).filter (fun ST ↦ ST.1 ≠ ST.2)
  have hne : pairs.Nonempty := ⟨(∅, {2}), mem_filter.mpr ⟨mem_product.mpr
    ⟨empty_mem_powerset P, mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_primesLE.mpr ⟨hL, Nat.prime_two⟩))⟩, by simp⟩⟩
  let diff : Finset ℕ × Finset ℕ → ℝ := fun ST ↦
    |(∑ p ∈ ST.1, primeLogWeight p) - (∑ p ∈ ST.2, primeLogWeight p)|
  have hdiff_pos : ∀ ST ∈ pairs, 0 < diff ST := fun ST hST ↦ by
    rcases mem_filter.mp hST with ⟨hprod, hneST⟩
    rcases mem_product.mp hprod with ⟨hS, hT⟩
    exact abs_sub_pos.mpr fun heq ↦ hneST (eq_of_sum_log_prime_div_sub_one_eq
      (fun p hp ↦ prime_of_mem_primesLE (mem_powerset.mp hS hp))
      (fun p hp ↦ prime_of_mem_primesLE (mem_powerset.mp hT hp)) heq)
  let m := (pairs.image diff).min' (hne.image diff)
  obtain ⟨ST₀, hST₀, hm_eq⟩ := mem_image.mp ((pairs.image diff).min'_mem (hne.image diff))
  have hm_pos : 0 < m := (hdiff_pos ST₀ hST₀).trans_eq hm_eq
  refine ⟨m / 3, by linarith, fun {S T} hS hT hle ↦ ?_⟩
  by_contra hST_ne
  have hm_le : m ≤ diff (S, T) := min'_le (pairs.image diff) (diff (S, T)) (mem_image_of_mem diff
    (mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hS, mem_powerset.mpr hT⟩, hST_ne⟩))
  linarith

private lemma card_range_primorial_fiber_le_totient (L : ℕ) {T : Finset ℕ}
    (hT : T ⊆ Nat.primesLE L) :
    ((Finset.range (primorial L)).filter
      (fun a ↦ (Nat.primesLE L).filter (· ∣ a) = T)).card ≤ (primorial L).totient := by
  let P := Nat.primesLE L; let d := ∏ p ∈ T, p; let c := ∏ p ∈ P \ T, p
  have hd_pos : 0 < d := prod_pos fun p hp ↦ (prime_of_mem_primesLE (hT hp)).pos
  have hdc : d * c = primorial L := by
    rw [mul_comm, primorial_eq_prod_primesLE]; exact prod_sdiff hT
  have hd_dvd : ∀ {a : ℕ}, P.filter (· ∣ a) = T → d ∣ a := fun ha ↦
    prod_primes_dvd _ (fun p hp ↦ (prime_of_mem_primesLE (hT hp)).prime) fun p hp ↦ by
      rw [← ha] at hp; exact (mem_filter.mp hp).2
  have hcard_le : ((Finset.range (primorial L)).filter (fun a ↦ P.filter (· ∣ a) = T)).card ≤
      ((Finset.range c).filter c.Coprime).card := by
    refine card_le_card_of_injOn (fun a ↦ a / d) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
    · rcases mem_filter.mp ha with ⟨ha_lt, haT⟩; rw [mem_range, ← hdc] at ha_lt
      have hmul : d * (a / d) = a := Nat.mul_div_cancel' (hd_dvd haT)
      have hq_lt : a / d < c := lt_of_mul_lt_mul_left (hmul.trans_lt ha_lt) hd_pos.le
      refine mem_filter.mpr ⟨mem_range.mpr hq_lt, Nat.coprime_prod_left_iff.mpr fun r hr ↦ ?_⟩
      rw [(prime_of_mem_primesLE (mem_sdiff.mp hr).1).coprime_iff_not_dvd]
      exact fun hrdvd ↦ (mem_sdiff.mp hr).2
        (haT ▸ mem_filter.mpr ⟨(mem_sdiff.mp hr).1, hmul ▸ dvd_mul_of_dvd_right hrdvd d⟩)
    · dsimp only at heq
      rw [← Nat.mul_div_cancel' (hd_dvd (mem_filter.mp ha₁).2),
        ← Nat.mul_div_cancel' (hd_dvd (mem_filter.mp ha₂).2), heq]
  exact hcard_le.trans (Nat.le_of_dvd (Nat.totient_pos.mpr (primorial_pos L))
    (Nat.totient_dvd_of_dvd ⟨d, by rw [← hdc, mul_comm]⟩))

private lemma exists_card_range_primorial_interval_le {L : ℕ} (hL : 2 ≤ L) :
    ∃ δ > 0, ∀ {K' : ℕ}, L ≤ K' → ∀ w : ℝ,
      (((Finset.range (primorial K')).filter
        (fun n ↦ w ≤ truncLogTotient K' n ∧ truncLogTotient K' n ≤ w + 2 * δ)).card : ℝ) /
          (primorial K' : ℝ) ≤
        ((primorial L).totient : ℝ) / (primorial L : ℝ) := by
  classical
  obtain ⟨δ, hδ_pos, hsep⟩ := exists_prime_subset_gap hL
  refine ⟨δ, hδ_pos, fun {K'} hLK' w ↦ ?_⟩
  let P_L := Nat.primesLE L; let P_K := Nat.primesLE K'; let R := P_K \ P_L
  have hsub_P : P_L ⊆ P_K := fun p hp ↦
    mem_primesLE.mpr ⟨(mem_primesLE.mp hp).1.trans hLK', (mem_primesLE.mp hp).2⟩
  let M_L := primorial L; let Q := ∏ r ∈ R, r
  have hML_pos : 0 < M_L := primorial_pos L
  have hQ_pos : 0 < Q := prod_pos fun r hr ↦ (prime_of_mem_primesLE (mem_sdiff.mp hr).1).pos
  have hMK_eq : M_L * Q = primorial K' := by
    dsimp [M_L, Q, R, P_L, P_K]
    rw [mul_comm, primorial_eq_prod_primesLE, primorial_eq_prod_primesLE]; exact prod_sdiff hsub_P
  have hcop : M_L.Coprime Q := by
    dsimp [M_L]; rw [primorial_eq_prod_primesLE]
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ Nat.coprime_prod_right_iff.mpr fun r hr ↦ ?_
    exact (Nat.coprime_primes (prime_of_mem_primesLE hp)
      (prime_of_mem_primesLE (mem_sdiff.mp hr).1)).mpr fun hpr ↦ (mem_sdiff.mp hr).2 (hpr ▸ hp)
  let tailR : ℕ → ℝ := fun b ↦ ∑ r ∈ R.filter (· ∣ b), primeLogWeight r
  have hsplit : ∀ n : ℕ, truncLogTotient K' n = truncLogTotient L (n % M_L) + tailR (n % Q) := by
    intro n; have hP_union : P_K = P_L ∪ R := (union_sdiff_of_subset hsub_P).symm
    have h1 := truncLogTotient_mod_primorial L n
    dsimp only [truncLogTotient, M_L] at h1 ⊢
    rw [show Nat.primesLE K' = P_K from rfl, hP_union, filter_union,
      sum_union (disjoint_filter_filter disjoint_sdiff_self_right), ← h1]
    congr 1; refine sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [mem_filter]
    exact and_congr_right fun hr ↦ (dvd_mod_iff_of_dvd (dvd_prod_of_mem id hr) n).symm
  let F : ℕ → Finset ℕ := fun b ↦ (Finset.range M_L).filter
    (fun a ↦ w ≤ truncLogTotient L a + tailR b ∧ truncLogTotient L a + tailR b ≤ w + 2 * δ)
  let S := (Finset.range (primorial K')).filter
    (fun n ↦ w ≤ truncLogTotient K' n ∧ truncLogTotient K' n ≤ w + 2 * δ)
  have hS_le : S.card ≤ ((Finset.range Q).sigma F).card := by
    refine card_le_card_of_injOn (fun n ↦ ⟨n % Q, n % M_L⟩) (fun n hn ↦ ?_)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
    · rcases mem_filter.mp hn with ⟨_, hnw⟩; rw [hsplit n] at hnw
      exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt n hQ_pos),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hML_pos), hnw⟩⟩
    · dsimp only at heq; rw [Sigma.mk.inj_iff] at heq; rcases heq with ⟨hQ_eq, heq_ML⟩
      have hmod : n₁ ≡ n₂ [MOD M_L * Q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨eq_of_heq heq_ML, hQ_eq⟩
      have hn₁_lt : n₁ < M_L * Q := hMK_eq ▸ mem_range.mp (mem_filter.mp hn₁).1
      have hn₂_lt : n₂ < M_L * Q := hMK_eq ▸ mem_range.mp (mem_filter.mp hn₂).1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hn₁_lt, Nat.mod_eq_of_lt hn₂_lt] using hmod
  have hF_le : ∀ b ∈ Finset.range Q, (F b).card ≤ M_L.totient := fun b _ ↦ by
    by_cases hFb : (F b).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hFb
      have hsubF : F b ⊆ (Finset.range M_L).filter
          (fun a ↦ P_L.filter (· ∣ a) = P_L.filter (· ∣ a₀)) := fun a ha ↦ by
        rcases mem_filter.mp ha with ⟨ha_rng, ha_lo, ha_hi⟩
        rcases mem_filter.mp ha₀ with ⟨_, ha₀_lo, ha₀_hi⟩
        refine mem_filter.mpr ⟨ha_rng, hsep (filter_subset _ _) (filter_subset _ _) ?_⟩
        change |truncLogTotient L a - truncLogTotient L a₀| ≤ 2 * δ
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact (card_le_card hsubF).trans (card_range_primorial_fiber_le_totient L (filter_subset _ _))
    · rw [not_nonempty_iff_eq_empty.mp hFb, card_empty]; exact Nat.zero_le _
  have htot_bound : S.card ≤ Q * M_L.totient :=
    hS_le.trans ((Finset.card_sigma _ _).trans_le ((sum_le_sum hF_le).trans_eq
      (by rw [sum_const, card_range, smul_eq_mul])))
  have hQ_real : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ_pos
  have hML_real : (0 : ℝ) < M_L := Nat.cast_pos.mpr hML_pos
  calc (S.card : ℝ) / (primorial K' : ℝ)
      ≤ ((Q : ℝ) * (M_L.totient : ℝ)) / ((M_L : ℝ) * (Q : ℝ)) := by
        rw [← hMK_eq, Nat.cast_mul]
        exact div_le_div_of_nonneg_right (by exact_mod_cast htot_bound) (by positivity)
    _ = (M_L.totient : ℝ) / (M_L : ℝ) := by field_simp [hQ_real.ne', hML_real.ne']

private lemma totient_div_primorial_eq_prod (n : ℕ) :
    ((primorial n).totient : ℝ) / (primorial n : ℝ) =
      ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹) := by
  have hpos : (0 : ℝ) < primorial n := Nat.cast_pos.mpr (primorial_pos n)
  have htotR : ((primorial n).totient : ℝ) =
      (primorial n : ℝ) * ∏ p ∈ (primorial n).primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primorial n))
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one, Rat.cast_inv,
      Rat.cast_natCast] using hq
  rw [htotR, mul_div_cancel_left₀ _ hpos.ne', primeFactors_primorial n]

private lemma tendsto_totient_div_primorial_zero :
    Tendsto (fun n : ℕ ↦ ((primorial n).totient : ℝ) / (primorial n : ℝ)) atTop (𝓝 0) := by
  simp_rw [totient_div_primorial_eq_prod]
  have ht := Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop ∅
  have ht' : Tendsto (fun n ↦ (∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹))⁻¹) atTop atTop := by
    simpa [Finset.prod_inv_distrib] using ht
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp ht'

private lemma exists_periodicTail_osc_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ L : ℕ, ∀ {K : ℕ}, L ≤ K → ∀ u : ℝ,
      periodicTail K (u - η) - periodicTail K u ≤ ε / 2 := by
  classical
  obtain ⟨L₁, hL₁⟩ := (tendsto_totient_div_primorial_zero.eventually
    (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  let L := max 2 L₁
  have htotL : ((primorial L).totient : ℝ) / (primorial L : ℝ) < ε / 2 := hL₁ L (le_max_right 2 L₁)
  obtain ⟨δ, hδ_pos, hbound⟩ := exists_card_range_primorial_interval_le (le_max_left 2 L₁)
  refine ⟨2 * δ, by positivity, L, fun {K} hLK u ↦ ?_⟩
  let M := primorial K; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (primorial_pos K)
  let A := (Finset.range M).filter (fun m ↦ u - 2 * δ ≤ truncLogTotient K m)
  let B := (Finset.range M).filter (fun m ↦ u ≤ truncLogTotient K m)
  let C := (Finset.range M).filter
    (fun m ↦ u - 2 * δ ≤ truncLogTotient K m ∧ truncLogTotient K m ≤ (u - 2 * δ) + 2 * δ)
  have hsub : A ⊆ B ∪ C := fun m hm ↦ by
    rcases mem_filter.mp hm with ⟨hm_rng, hmlo⟩
    by_cases hB : u ≤ truncLogTotient K m
    · exact mem_union_left C (mem_filter.mpr ⟨hm_rng, hB⟩)
    · exact mem_union_right B (mem_filter.mpr ⟨hm_rng, hmlo, by linarith⟩)
  have hcard : (A.card : ℝ) - (B.card : ℝ) ≤ (C.card : ℝ) := by
    have hreal : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le B C)
    linarith
  dsimp only [periodicTail]
  exact ((sub_div _ _ _).symm.trans_le
    ((div_le_div_of_nonneg_right hcard hM_pos.le).trans (hbound hLK (u - 2 * δ)))).trans htotL.le

private lemma cauchySeq_periodicTail (u : ℝ) : CauchySeq (fun K ↦ periodicTail K u) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨η, hη_pos, L, hosc⟩ := exists_periodicTail_osc_lt hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ((ε / 2) * η))
  let K₀ := max 1 (max L M₀); refine ⟨K₀, fun K hK K' hK' ↦ ?_⟩
  have hinv : ∀ {J : ℕ}, K₀ ≤ J → 1 / ((J : ℝ) * η) < ε / 2 := fun {J} hJ ↦ by
    have hgt : 1 / ((ε / 2) * η) < (J : ℝ) := hM₀.trans_le
      (by exact_mod_cast (le_max_right L M₀).trans ((le_max_right 1 (max L M₀)).trans hJ))
    have hJ_pos : (0 : ℝ) < J := lt_trans (by positivity) hgt
    have hmul : 1 < (ε / 2) * ((J : ℝ) * η) := by
      linarith [(div_lt_iff₀ (show 0 < (ε / 2) * η by positivity)).mp hgt]
    exact (div_lt_iff₀ (_root_.mul_pos hJ_pos hη_pos)).mpr (by linarith)
  rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr
    ⟨by linarith [periodicTail_le_periodicTail_add K ((le_max_left 1 _).trans hK') u hη_pos,
        hosc ((le_max_left L M₀).trans ((le_max_right 1 _).trans hK')) u, hinv hK'],
     by linarith [periodicTail_le_periodicTail_add K' ((le_max_left 1 _).trans hK) u hη_pos,
        hosc ((le_max_left L M₀).trans ((le_max_right 1 _).trans hK)) u, hinv hK]⟩

private noncomputable def logTailLim (u : ℝ) : ℝ :=
  (cauchySeq_tendsto_of_complete (cauchySeq_periodicTail u)).choose

private lemma tendsto_periodicTail (u : ℝ) :
    Tendsto (fun K ↦ periodicTail K u) atTop (𝓝 (logTailLim u)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_periodicTail u)).choose_spec

private lemma logTailLim_of_nonpos {u : ℝ} (hu : u ≤ 0) : logTailLim u = 1 :=
  tendsto_nhds_unique (tendsto_periodicTail u)
    (by simp_rw [periodicTail_of_nonpos _ hu]; exact tendsto_const_nhds)

private lemma antitone_logTailLim : Antitone logTailLim := fun u v huv ↦
  le_of_tendsto_of_tendsto (tendsto_periodicTail v) (tendsto_periodicTail u)
    (Eventually.of_forall fun K ↦ antitone_periodicTail K huv)

private lemma logTailLim_le_periodicTail_add {K' : ℕ} (hK' : 1 ≤ K') (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    logTailLim u ≤ periodicTail K' (u - δ) + 1 / ((K' : ℝ) * δ) :=
  le_of_tendsto (tendsto_periodicTail u)
    (Eventually.of_forall fun K ↦ periodicTail_le_periodicTail_add K hK' u hδ)

private lemma logTailLim_le_one_div {u : ℝ} (hu : 0 < u) : logTailLim u ≤ 1 / u := by
  have hcont : Tendsto (fun δ : ℝ ↦ 1 / δ) (𝓝[<] u) (𝓝 (1 / u)) :=
    (continuousAt_const.div continuousAt_id hu.ne').mono_left inf_le_left
  refine ge_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hu] with δ hδ
  have h := logTailLim_le_periodicTail_add le_rfl u hδ.1
  rwa [periodicTail_one_of_pos (sub_pos.mpr hδ.2), zero_add, Nat.cast_one, one_mul] at h

private lemma uniformContinuous_logTailLim : UniformContinuous logTailLim := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨η, hη_pos, L, hosc⟩ := exists_periodicTail_osc_lt hε
  have hlim_osc : ∀ y : ℝ, logTailLim (y - η) - logTailLim y ≤ ε / 2 := fun y ↦ by
    refine le_of_tendsto ((tendsto_periodicTail (y - η)).sub (tendsto_periodicTail y)) ?_
    filter_upwards [eventually_ge_atTop L] with K hKL using hosc hKL y
  refine ⟨η, hη_pos, fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with hle | hge
  · have hyx : y - η ≤ x := by
      have : y - x < η := (le_abs_self (y - x)).trans_lt (abs_sub_comm x y ▸ hxy); linarith
    rw [abs_of_nonneg (sub_nonneg.mpr (antitone_logTailLim hle))]
    linarith [antitone_logTailLim hyx, hlim_osc y]
  · have hxy' : x - η ≤ y := by
      have : x - y < η := (le_abs_self (x - y)).trans_lt hxy; linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (antitone_logTailLim hge))]
    linarith [antitone_logTailLim hxy', hlim_osc x]

private lemma tendsto_empFull_logTailLim (u : ℝ) :
    Tendsto
      (fun N : ℕ ↦
        (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))).card : ℝ) / (N : ℝ))
      atTop (𝓝 (logTailLim u)) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K₁, hK₁⟩ := ((tendsto_periodicTail u).eventually
    (lt_mem_nhds (sub_lt_self (logTailLim u) (half_pos hε)))).exists
  have hev_lo : ∀ᶠ N : ℕ in atTop, logTailLim u - ε <
      (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))).card : ℝ) / (N : ℝ) := by
    filter_upwards [(tendsto_empTrunc K₁ u).eventually
      (lt_mem_nhds (sub_lt_self (periodicTail K₁ u) (half_pos hε)))] with N hN
    linarith [empTrunc_le_empFull K₁ N u]
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀_cont⟩ :=
    Metric.continuousAt_iff.mp uniformContinuous_logTailLim.continuous.continuousAt (ε / 4) hε4
  let δ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hcont_step : logTailLim (u - δ) < logTailLim u + ε / 4 := by
    have hd : dist (u - δ) u < δ₀ := by
      rw [Real.dist_eq, show (u - δ) - u = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact half_lt_self hδ₀_pos
    have hlt := hδ₀_cont hd; rw [Real.dist_eq] at hlt
    linarith [le_abs_self (logTailLim (u - δ) - logTailLim u)]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ((ε / 4) * δ))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp ((tendsto_periodicTail (u - δ)).eventually
    (gt_mem_nhds (lt_add_of_pos_right (logTailLim (u - δ)) hε4)))
  let K := max 1 (max M₀ K₂); have hK1 : 1 ≤ K := le_max_left _ _
  have hK_tail : periodicTail K (u - δ) < logTailLim (u - δ) + ε / 4 :=
    hK₂ K ((le_max_right M₀ K₂).trans (le_max_right 1 (max M₀ K₂)))
  have hK_inv : 1 / ((K : ℝ) * δ) < ε / 4 := by
    have hgt : 1 / ((ε / 4) * δ) < (K : ℝ) := hM₀.trans_le
      (by exact_mod_cast (le_max_left M₀ K₂).trans (le_max_right 1 (max M₀ K₂)))
    have hmul : 1 < (ε / 4) * ((K : ℝ) * δ) := by
      linarith [(div_lt_iff₀ (_root_.mul_pos hε4 hδ_pos)).mp hgt]
    exact (div_lt_iff₀ (_root_.mul_pos (Nat.cast_pos.mpr hK1) hδ_pos)).mpr (by linarith)
  have hev_hi : ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter (fun n : ℕ ↦ u ≤ Real.log (totientRatio n))).card : ℝ) / (N : ℝ) <
        logTailLim u + ε := by
    filter_upwards [eventually_ge_atTop 1, (tendsto_empTrunc K (u - δ)).eventually
      (gt_mem_nhds (lt_add_of_pos_right (periodicTail K (u - δ)) hε4))] with N hN1 hN_emp
    linarith [empFull_le_empTrunc_add hK1 hN1 u hδ_pos]
  filter_upwards [hev_lo, hev_hi] with N hlo hhi
  rw [Real.dist_eq]; exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end SmallBallAndConvergence

/-! ### Part 5: Schoenberg's Totient Distribution and Uniform Convergence -/

section SchoenbergDistribution

private lemma tendsto_card_Icc_aux (t : ℝ) :
    Tendsto (fun N : ℕ ↦
      (((Icc 1 N).filter (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ))).card : ℝ) / (N : ℝ))
      atTop (𝓝 (if t ≤ 1 then 1 else logTailLim (Real.log t))) := by
  classical
  rcases le_or_gt t 1 with ht | ht
  · rw [ite_eq_left ht]; refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hflt : (Icc 1 N).filter (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ)) = Icc 1 N :=
      filter_true_of_mem fun n hn ↦ ht.trans (one_le_totientRatio (mem_Icc.mp hn).1)
    rw [hflt, Nat.card_Icc, Nat.add_sub_cancel, div_self (Nat.cast_pos.mpr hN).ne']
  · rw [ite_eq_right ht.not_ge]
    refine (tendsto_empFull_logTailLim (Real.log t)).congr fun N ↦ ?_
    congr 3; refine filter_congr fun n hn ↦ ?_
    rw [← totientRatio_def, ← Real.log_le_log_iff (zero_lt_one.trans ht)
      (zero_lt_one.trans_le (one_le_totientRatio (mem_Icc.mp hn).1))]

private lemma hasAsymptoticDensity_aux (t : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity (totientRatioUpperTail t)
      (if t ≤ 1 then 1 else logTailLim (Real.log t)) := by
  classical
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  refine (tendsto_card_Icc_aux t).congr fun N ↦ ?_
  congr 2; rw [Dynamics.prefixCardIcc_eq_card_filter]; congr 1
  exact filter_congr fun n hn ↦ by
    simp only [mem_totientRatioUpperTail_iff, (mem_Icc.mp hn).1, true_and, totientRatio_def]

/-- Schoenberg's limiting upper-tail distribution function on the logarithmic scale: for each
$u \in \mathbb{R}$, `totientLogDistribution u` is the asymptotic natural density of
$\{n \ge 1 \mid u \le \log(n / \varphi(n))\}$. -/
noncomputable def totientLogDistribution (u : ℝ) : ℝ :=
  ProbabilityTheory.setAsymptoticDensity {n : ℕ | 1 ≤ n ∧ u ≤ Real.log (totientRatio n)}

/-- Definitional equation for `Nat.totientLogDistribution`. -/
lemma totientLogDistribution_def (u : ℝ) :
    totientLogDistribution u =
      ProbabilityTheory.setAsymptoticDensity {n : ℕ | 1 ≤ n ∧ u ≤ Real.log (totientRatio n)} := rfl

/-- **Schoenberg's totient distribution function**: the limiting upper-tail distribution function of
$n / \varphi(n)$ on $\mathbb{R}$, defined as the asymptotic natural density of
`totientRatioUpperTail t`. -/
noncomputable def totientDistribution (t : ℝ) : ℝ :=
  ProbabilityTheory.setAsymptoticDensity (totientRatioUpperTail t)

/-- Definitional equation for `Nat.totientDistribution`. -/
lemma totientDistribution_def (t : ℝ) :
    totientDistribution t = ProbabilityTheory.setAsymptoticDensity (totientRatioUpperTail t) := rfl

private lemma totientDistribution_eq_ite (t : ℝ) :
    totientDistribution t = if t ≤ 1 then 1 else logTailLim (Real.log t) :=
  (hasAsymptoticDensity_aux t).setAsymptoticDensity_eq

/-- For every $t \le 1$, `totientDistribution t = 1`. -/
theorem totientDistribution_of_le_one {t : ℝ} (ht : t ≤ 1) : totientDistribution t = 1 := by
  rw [totientDistribution_eq_ite, ite_eq_left ht]

/-- Normalization of `Nat.totientDistribution` at threshold $1$. -/
@[simp, grind =]
lemma totientDistribution_one : totientDistribution 1 = 1 := totientDistribution_of_le_one le_rfl

private lemma totientDistribution_eq_log_max (t : ℝ) :
    totientDistribution t = logTailLim (Real.log (max 1 t)) := by
  rw [totientDistribution_eq_ite]; rcases le_or_gt t 1 with ht | ht
  · rw [ite_eq_left ht, max_eq_left ht, Real.log_one, logTailLim_of_nonpos le_rfl]
  · rw [ite_eq_right ht.not_ge, max_eq_right ht.le]

/-- **Schoenberg's theorem (asymptotic natural density)**: for every $t \in \mathbb{R}$, the
upper-tail set `totientRatioUpperTail t = {n ≥ 1 | t ≤ n / φ(n)}` has asymptotic natural density
`totientDistribution t`. -/
theorem hasAsymptoticDensity_totientRatioUpperTail (t : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity (totientRatioUpperTail t) (totientDistribution t) := by
  rw [totientDistribution_eq_ite]; exact hasAsymptoticDensity_aux t

private lemma setOf_log_totientRatio_ge_eq (u : ℝ) :
    {n : ℕ | 1 ≤ n ∧ u ≤ Real.log (totientRatio n)} = totientRatioUpperTail (Real.exp u) := by
  ext n
  simp only [Set.mem_ofPred_eq, mem_totientRatioUpperTail_iff, and_congr_right_iff]
  intro hn
  exact Real.le_log_iff_exp_le (zero_lt_one.trans_le (one_le_totientRatio hn))

/-- Relation between `Nat.totientLogDistribution` and `Nat.totientDistribution`:
`totientLogDistribution u = totientDistribution (Real.exp u)`. -/
theorem totientLogDistribution_eq_totientDistribution_exp (u : ℝ) :
    totientLogDistribution u = totientDistribution (Real.exp u) := by
  rw [totientLogDistribution_def, setOf_log_totientRatio_ge_eq, totientDistribution_def]

private lemma totientLogDistribution_eq_logTailLim (u : ℝ) :
    totientLogDistribution u = logTailLim u := by
  rw [totientLogDistribution_eq_totientDistribution_exp, totientDistribution_eq_ite]
  rcases le_or_gt u 0 with hu | hu
  · rw [ite_eq_left (Real.exp_le_one_iff.mpr hu), logTailLim_of_nonpos hu]
  · rw [ite_eq_right (Real.one_lt_exp_iff.mpr hu).not_ge, Real.log_exp]

/-- For every $u \in \mathbb{R}$, the logarithmic upper-tail set
`{n ≥ 1 | u ≤ log(n / φ(n))}` has asymptotic natural density `totientLogDistribution u`. -/
theorem hasAsymptoticDensity_log_totientRatio_ge (u : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ u ≤ Real.log (totientRatio n)}
      (totientLogDistribution u) := by
  rw [setOf_log_totientRatio_ge_eq, totientLogDistribution_eq_totientDistribution_exp]
  exact hasAsymptoticDensity_totientRatioUpperTail (Real.exp u)

/-- For every $u \le 0$, `totientLogDistribution u = 1`. -/
theorem totientLogDistribution_of_nonpos {u : ℝ} (hu : u ≤ 0) : totientLogDistribution u = 1 := by
  rw [totientLogDistribution_eq_logTailLim, logTailLim_of_nonpos hu]

/-- Normalization of `Nat.totientLogDistribution` at threshold $0$. -/
@[simp, grind =]
lemma totientLogDistribution_zero : totientLogDistribution 0 = 1 :=
  totientLogDistribution_of_nonpos le_rfl

/-- `Nat.totientLogDistribution` is uniformly continuous on $\mathbb{R}$. -/
theorem uniformContinuous_totientLogDistribution : UniformContinuous totientLogDistribution := by
  rw [funext totientLogDistribution_eq_logTailLim]; exact uniformContinuous_logTailLim

/-- **Schoenberg's theorem (positive-interval empirical convergence)**: for every $t \in
\mathbb{R}$, the proportion of integers $1 \le n \le N$ satisfying $t \le n / \varphi(n)$ converges
to `totientDistribution t` as $N \to \infty$. -/
theorem tendsto_card_Icc_totientRatio_ge (t : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ))).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (totientDistribution t)) := by
  rw [totientDistribution_eq_ite]; exact tendsto_card_Icc_aux t

/-- For every $t \in \mathbb{R}$, `0 ≤ totientDistribution t`. -/
theorem totientDistribution_nonneg (t : ℝ) : 0 ≤ totientDistribution t :=
  ProbabilityTheory.setAsymptoticDensity_nonneg _

/-- For every $t \in \mathbb{R}$, `totientDistribution t ≤ 1`. -/
theorem totientDistribution_le_one (t : ℝ) : totientDistribution t ≤ 1 :=
  ProbabilityTheory.setAsymptoticDensity_le_one _

/-- `totientDistribution` is antitone on $\mathbb{R}$. -/
theorem antitone_totientDistribution : Antitone totientDistribution := fun x y hxy ↦
  ProbabilityTheory.HasAsymptoticDensity.le_of_subset
    (fun (_ : ℕ) hn ↦ by rw [mem_totientRatioUpperTail_iff] at hn ⊢; exact ⟨hn.1, hxy.trans hn.2⟩)
    (hasAsymptoticDensity_totientRatioUpperTail y) (hasAsymptoticDensity_totientRatioUpperTail x)

/-- `totientDistribution t` converges to $1$ as $t \to -\infty$. -/
theorem tendsto_totientDistribution_atBot : Tendsto totientDistribution atBot (𝓝 1) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_le_atBot (1 : ℝ)] with _ ht
    using (totientDistribution_of_le_one ht).symm

/-- **Schoenberg's theorem (explicit logarithmic upper-tail bound)**: for every $t > 1$,
`totientDistribution t ≤ 1 / Real.log t`. -/
theorem totientDistribution_le_one_div_log {t : ℝ} (ht : 1 < t) :
    totientDistribution t ≤ 1 / Real.log t := by
  rw [totientDistribution_eq_ite, ite_eq_right ht.not_ge]
  exact logTailLim_le_one_div (Real.log_pos ht)

/-- `totientDistribution t` converges to $0$ as $t \to +\infty$. -/
theorem tendsto_totientDistribution_atTop : Tendsto totientDistribution atTop (𝓝 0) := by
  have hup : Tendsto (fun t : ℝ ↦ 1 / Real.log t) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop Real.tendsto_log_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall totientDistribution_nonneg) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  exact totientDistribution_le_one_div_log ht

private lemma abs_log_max_one_sub_le (x y : ℝ) :
    |Real.log (max 1 x) - Real.log (max 1 y)| ≤ |x - y| := by
  have hlog_lip : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → Real.log b - Real.log a ≤ b - a :=
      fun {a b} ha hab ↦ by
    have ha_pos : 0 < a := zero_lt_one.trans_le ha; have hb_pos : 0 < b := ha_pos.trans_le hab
    linarith [(Real.log_div hb_pos.ne' ha_pos.ne').symm,
      Real.log_le_sub_one_of_pos (_root_.div_pos hb_pos ha_pos),
      (by field_simp [ha_pos.ne'] : b / a - 1 = (b - a) / a),
      _root_.div_le_self (sub_nonneg.mpr hab) ha]
  have hmax_lip : |max 1 x - max 1 y| ≤ |x - y| := by
    rw [max_def, max_def]
    split_ifs <;> refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  rcases le_total (max 1 x) (max 1 y) with hle | hge
  · rw [abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 x)) hle))]
    exact (hlog_lip (le_max_left 1 x) hle).trans
      ((le_abs_self _).trans (abs_sub_comm (max 1 x) (max 1 y) ▸ hmax_lip))
  · rw [abs_of_nonneg
      (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 y)) hge))]
    exact (hlog_lip (le_max_left 1 y) hge).trans ((le_abs_self _).trans hmax_lip)

/-- **Schoenberg's theorem (uniform continuity)**: `totientDistribution` is uniformly continuous. -/
theorem uniformContinuous_totientDistribution : UniformContinuous totientDistribution := by
  have hlip : UniformContinuous (fun t : ℝ ↦ Real.log (max 1 t)) :=
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦ by
      rw [Real.dist_eq] at hxy ⊢; exact (abs_log_max_one_sub_le x y).trans_lt hxy⟩
  rw [funext totientDistribution_eq_log_max]; exact uniformContinuous_logTailLim.comp hlip

/-- **Schoenberg's theorem (continuity)**: `totientDistribution` is continuous on $\mathbb{R}$. -/
theorem continuous_totientDistribution : Continuous totientDistribution :=
  uniformContinuous_totientDistribution.continuous

/-- Zero-included interval empirical convergence: for every $t \in \mathbb{R}$, the empirical upper
tail on `Finset.Iic N = {0, ..., N}` divided by $N$ converges to `totientDistribution t` as
$N \to \infty$. -/
theorem tendsto_card_Iic_totientRatio_ge (t : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦
      (((Finset.Iic N).filter (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ))).card : ℝ) / (N : ℝ))
      Filter.atTop (𝓝 (totientDistribution t)) := by
  classical
  let P : ℕ → Prop := fun n ↦ t ≤ (n : ℝ) / (n.totient : ℝ)
  let diff : ℕ → ℝ := fun N ↦
    ((((Iic N).filter P).card : ℝ) - (((Icc 1 N).filter P).card : ℝ)) / (N : ℝ)
  have hdiff_zero : Tendsto diff atTop (𝓝 0) :=
    squeeze_zero
      (fun N ↦ div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter P fun _ hn ↦ mem_Iic.mpr (mem_Icc.mp hn).2)))) (Nat.cast_nonneg N))
      (fun N ↦ by
        have hIic : Iic N = insert 0 (Icc 1 N) := by
          ext n; simp only [mem_Iic, mem_insert, mem_Icc]; omega
        have hcard_le : ((Iic N).filter P).card ≤ ((Icc 1 N).filter P).card + 1 := by
          rw [hIic, filter_insert]; split_ifs
          · rw [card_insert_of_notMem (by simp)]
          · omega
        have hc : (((Iic N).filter P).card : ℝ) ≤ (((Icc 1 N).filter P).card : ℝ) + 1 := by
          exact_mod_cast hcard_le
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg N))
      tendsto_one_div_atTop_nhds_zero_nat
  have hsum := (tendsto_card_Icc_totientRatio_ge t).add hdiff_zero; rw [add_zero] at hsum
  exact hsum.congr fun N ↦ by dsimp only [diff, P]; ring

/-- **Uniform Pólya--Schoenberg convergence on $\mathbb{R}$**: the empirical upper-tail survival
functions $t \mapsto N^{-1} \#\{1 \le n \le N \mid t \le n / \varphi(n)\}$ converge uniformly on
$\mathbb{R}$ to `totientDistribution` as $N \to \infty$. -/
theorem tendstoUniformly_card_Icc_totientRatio_ge :
    TendstoUniformly (fun (N : ℕ) (t : ℝ) ↦
      (((Finset.Icc 1 N).filter (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ))).card : ℝ) / (N : ℝ))
      totientDistribution Filter.atTop := by
  classical
  refine ProbabilityTheory.tendstoUniformly_of_antitone_tendsto
    (Eventually.of_forall fun N x y hxy ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card fun _ hn ↦
        mem_filter.mpr ⟨(mem_filter.mp hn).1, hxy.trans (mem_filter.mp hn).2⟩))
      (Nat.cast_nonneg N))
    (Eventually.of_forall fun N t ↦ ⟨by positivity, ?_⟩)
    antitone_totientDistribution continuous_totientDistribution
    tendsto_totientDistribution_atBot tendsto_totientDistribution_atTop
    tendsto_card_Icc_totientRatio_ge
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · refine (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr ?_
    have hle := card_filter_le (Icc 1 N) (fun n : ℕ ↦ t ≤ (n : ℝ) / (n.totient : ℝ))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle; exact_mod_cast hle

/-! ### Part 6: Interior Non-Degeneracy Bounds at $t = 2$ -/

/-- Every positive even integer satisfies $2 \le n / \varphi(n)$, so
`1 / 2 ≤ totientDistribution 2`. -/
theorem one_half_le_totientDistribution_two : 1 / 2 ≤ totientDistribution 2 := by
  have hsub : {n : ℕ | Even n} ⊆ totientRatioUpperTail 2 ∪ {0} := fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Set.mem_union_right _ (Set.mem_singleton 0)
    · refine Set.mem_union_left _ (mem_totientRatioUpperTail_iff.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩)
      have h2_mem : 2 ∈ n.primeFactors :=
        mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp hn, hn0⟩
      rw [totientRatio_def, Nat.div_totient_eq_prod_primeFactors hn0]
      have hle := prod_le_prod_of_subset_of_one_le₀ (f := fun p : ℕ ↦ (p : ℝ) / ((p : ℝ) - 1))
        (singleton_subset_iff.mpr h2_mem)
        (fun p hp ↦ by rw [mem_singleton.mp hp]; norm_num)
        (fun p hp _ ↦ by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (prime_of_mem_primeFactors hp).two_le
          exact (one_le_div (by linarith)).mpr (by linarith))
      rw [prod_singleton] at hle
      exact (by norm_num : (2 : ℝ) ≤ (2 : ℝ) / ((2 : ℝ) - 1)).trans hle
  have hdisj : Disjoint (totientRatioUpperTail 2) {0} :=
    Set.disjoint_singleton_right.mpr fun h0 ↦ by
      have := (mem_totientRatioUpperTail_iff.mp h0).1; omega
  have hd_union := (hasAsymptoticDensity_totientRatioUpperTail 2).union_disjoint hdisj
    (ProbabilityTheory.hasAsymptoticDensity_singleton 0)
  rw [add_zero] at hd_union
  exact ProbabilityTheory.HasAsymptoticDensity.le_of_subset hsub
    ProbabilityTheory.hasAsymptoticDensity_even hd_union

/-- Strict upper non-degeneracy witness: `totientDistribution 2 < 1` (combining coprime
residue classes modulo $7\# = 210$ with the first-moment tail bound gives
`totientDistribution 2 ≤ 69 / 70 < 1`). -/
theorem totientDistribution_two_lt_one : totientDistribution 2 < 1 := by
  rw [totientDistribution_eq_ite, ite_eq_right (not_le.mpr one_lt_two)]
  let v := Real.log 2 - 2 / 3; have hv_pos : 0 < v := by dsimp [v]; linarith [Real.log_two_gt_d9]
  let M := primorial 7; have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (primorial_pos 7)
  let A := (Finset.range M).filter (fun m ↦ v ≤ truncLogTotient 7 m)
  let C := (Finset.range M).filter M.Coprime
  have hdisj : Disjoint A C := disjoint_left.mpr fun m hmA hmC ↦ by
    have hemp : (Nat.primesLE 7).filter (· ∣ m) = ∅ := by
      ext p; simp only [mem_filter, notMem_empty, iff_false, not_and]; intro hp7 hpm
      have hp_prime : p.Prime := prime_of_mem_primesLE hp7
      exact hp_prime.not_dvd_one ((mem_filter.mp hmC).2.gcd_eq_one ▸
        Nat.dvd_gcd (hp_prime.dvd_primorial_iff.mpr (mem_primesLE.mp hp7).1) hpm)
    have hzero : truncLogTotient 7 m = 0 := by dsimp [truncLogTotient]; rw [hemp, sum_empty]
    linarith [(mem_filter.mp hmA).2]
  have hcard_sum : A.card + M.totient ≤ M := by
    have hC_card : C.card = M.totient := rfl
    rw [← hC_card, ← card_union_of_disjoint hdisj]
    exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans_eq
      (card_range M)
  have hprod7 : ((primorial 7).totient : ℝ) / (primorial 7 : ℝ) = 8 / 35 := by
    rw [totient_div_primorial_eq_prod 7, show Nat.primesLE 7 = {2, 3, 5, 7} by decide]; norm_num
  have htail7 : periodicTail 7 v ≤ 27 / 35 := by
    have h1 : (A.card : ℝ) / (M : ℝ) + (M.totient : ℝ) / (M : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hM_pos]; exact_mod_cast hcard_sum
    change (A.card : ℝ) / (M : ℝ) ≤ 27 / 35; dsimp [M] at h1 ⊢; linarith
  have hmarkov : logTailLim (Real.log 2) ≤ periodicTail 7 v + 1 / ((7 : ℝ) * (2 / 3)) :=
    logTailLim_le_periodicTail_add (by decide : 1 ≤ 7) (Real.log 2) (by norm_num : (0 : ℝ) < 2 / 3)
  linarith

end SchoenbergDistribution
end Nat
