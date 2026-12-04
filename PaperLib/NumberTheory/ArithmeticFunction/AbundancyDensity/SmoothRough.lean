module

public import PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.RoughSieve

import PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.SpernerConcentration
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Smooth–Rough Factorization, Smooth-Part Density, and Truncated Abundancy Intervals

This module develops smooth–rough prime-power factorization, exact asymptotic natural densities
for smooth-part level and subset events, and uniform narrow-interval density bounds for truncated
abundancy:
* canonical smooth–rough prime-power factorization $n = n_{\le y} \cdot n_{> y}$ into
  `PaperLib.Nat.smoothPart y n` and `PaperLib.Nat.roughPart y n`, coprimality, multiplicativity of
  `Nat.abundancyIndex`, monotonicity $I(n_{\le y}) \le I(n)$, and logarithmic rough-tail control
  $\log I(n_{> y}) \le G_y(n)$;
* exact asymptotic densities $\rho_y / s$ for individual $y$-smooth level sets
  $\{n \ge 1 : n_{\le y} = s\}$ and $\sum_{s \in W} \rho_y / s$ for arbitrary $y$-smooth subsets
  $W$ via bounded-valuation truncation;
* uniform narrow-interval density bound for $I(n_{\le y})$ via prime-square tail sieving and
  two-stage Sperner antichain concentration
  (`PaperLib.Nat.exists_cutoff_abundancy_smoothPart_Icc_lt`).

## Main declarations

* Smooth–rough factorization & truncated abundancy: `PaperLib.Nat.smoothPart`,
  `PaperLib.Nat.roughPart`, `PaperLib.Nat.smoothPart_def`, `PaperLib.Nat.roughPart_def`,
  `PaperLib.Nat.smoothPart_zero`, `PaperLib.Nat.roughPart_zero`, `PaperLib.Nat.smoothPart_one`,
  `PaperLib.Nat.roughPart_one`, `PaperLib.Nat.smoothPart_pos`, `PaperLib.Nat.roughPart_pos`,
  `PaperLib.Nat.smoothPart_mul_roughPart`, `PaperLib.Nat.coprime_smoothPart_roughPart`,
  `PaperLib.Nat.roughPart_mem_roughSet`, `PaperLib.Nat.abundancyIndex_eq_smoothPart_mul_roughPart`,
  `PaperLib.Nat.one_le_abundancyIndex`, `PaperLib.Nat.smoothPart_abundancyIndex_le`,
  `PaperLib.Nat.log_roughPart_abundancyIndex_le`.
* Exact density of smooth-part events: `PaperLib.Nat.IsSmooth`, `PaperLib.Nat.isSmooth_def`,
  `PaperLib.Nat.isSmooth_iff`, `PaperLib.Nat.smoothPart_isSmooth`, `PaperLib.Nat.smoothPart_eq_iff`,
  `PaperLib.Nat.hasAsymptoticDensity_smoothPart_eq`,
  `PaperLib.Nat.upperNaturalDensity_exists_prime_pow_le_dvd_le`,
  `PaperLib.Nat.tendsto_sum_primesLE_inv_pow`, `PaperLib.Nat.summable_inv_of_isSmooth`,
  `PaperLib.Nat.hasAsymptoticDensity_smoothPart_mem`.
* Narrow-interval Sperner bound & evaluations:
  `PaperLib.Nat.hasAsymptoticDensity_abundancy_smoothPart_Icc`,
  `PaperLib.Nat.exists_cutoff_abundancy_smoothPart_Icc_lt`,
  `PaperLib.Nat.smoothPart_twelve_three`, `PaperLib.Nat.roughPart_thirtyFive_three`.

## References

* P. Erdős, *On the density of the abundant numbers*, J. London Math. Soc. 9 (1934), 278–282,
  `doi:10.1112/jlms/s1-9.4.278`.
* R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, Cambridge University
  Press, 1988, `doi:10.1017/cbo9780511566004`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Graduate
  Studies in Mathematics 163, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.
-/

public section

open Filter Finset Set
open scoped Topology

namespace PaperLib.Nat

open _root_.Nat PaperLib

/-! ### Part 1: Smooth–rough factorization and truncated abundancy -/

section SmoothRoughFactorization

/-- The $y$-smooth part $n_{\le y} = \prod_{p \mid n,\, p \le \lfloor y \rfloor_+} p^{v_p(n)}$
of a natural number $n$ (equal to $1$ at $n = 0$ by the empty-product convention). -/
noncomputable def smoothPart (y : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ ⌊y⌋₊), p ^ n.factorization p

/-- The $y$-rough part $n_{> y} = \prod_{p \mid n,\, \lfloor y \rfloor_+ < p} p^{v_p(n)}$
of a natural number $n$ (equal to $1$ at $n = 0$ by the empty-product convention). -/
noncomputable def roughPart (y : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (⌊y⌋₊ < ·), p ^ n.factorization p

/-- Definitional unfolding of `PaperLib.Nat.smoothPart`. -/
theorem smoothPart_def (y : ℝ) (n : ℕ) :
    Nat.smoothPart y n = ∏ p ∈ n.primeFactors.filter (· ≤ ⌊y⌋₊), p ^ n.factorization p := by
  rfl

/-- Definitional unfolding of `PaperLib.Nat.roughPart`. -/
theorem roughPart_def (y : ℝ) (n : ℕ) :
    Nat.roughPart y n = ∏ p ∈ n.primeFactors.filter (⌊y⌋₊ < ·), p ^ n.factorization p := by
  rfl

/-- At $n = 0$, `Nat.smoothPart y 0 = 1`. -/
@[simp, grind =]
theorem smoothPart_zero (y : ℝ) : Nat.smoothPart y 0 = 1 := by simp [smoothPart_def]

/-- At $n = 0$, `Nat.roughPart y 0 = 1`. -/
@[simp, grind =]
theorem roughPart_zero (y : ℝ) : Nat.roughPart y 0 = 1 := by simp [roughPart_def]

/-- At $n = 1$, `Nat.smoothPart y 1 = 1`. -/
@[simp, grind =]
theorem smoothPart_one (y : ℝ) : Nat.smoothPart y 1 = 1 := by simp [smoothPart_def]

/-- At $n = 1$, `Nat.roughPart y 1 = 1`. -/
@[simp, grind =]
theorem roughPart_one (y : ℝ) : Nat.roughPart y 1 = 1 := by simp [roughPart_def]

/-- `Nat.smoothPart y n` is strictly positive for all $y \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem smoothPart_pos (y : ℝ) (n : ℕ) : 0 < Nat.smoothPart y n :=
  Finset.prod_pos fun p hp ↦
    pow_pos (prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos _

/-- `Nat.roughPart y n` is strictly positive for all $y \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem roughPart_pos (y : ℝ) (n : ℕ) : 0 < Nat.roughPart y n :=
  Finset.prod_pos fun p hp ↦
    pow_pos (prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos _

private lemma prod_primeFactors_pow_factorization_eq {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  simpa [Finsupp.prod, support_factorization] using prod_factorization_pow_eq_self hn

/-- Canonical smooth–rough factorization: for every nonzero $n \in \mathbb{N}$,
$n_{\le y} \cdot n_{> y} = n$. -/
theorem smoothPart_mul_roughPart {y : ℝ} {n : ℕ} (hn : n ≠ 0) :
    Nat.smoothPart y n * Nat.roughPart y n = n := by
  have hflt : n.primeFactors.filter (⌊y⌋₊ < ·) = n.primeFactors.filter (fun p ↦ ¬ p ≤ ⌊y⌋₊) :=
    Finset.filter_congr fun _ _ ↦ not_le.symm
  rw [smoothPart_def, roughPart_def, hflt, Finset.prod_filter_mul_prod_filter_not,
    prod_primeFactors_pow_factorization_eq hn]

/-- For nonzero $n$, `Nat.smoothPart y n` divides $n$. -/
private lemma smoothPart_dvd {y : ℝ} {n : ℕ} (hn : n ≠ 0) : Nat.smoothPart y n ∣ n :=
  ⟨Nat.roughPart y n, (smoothPart_mul_roughPart hn).symm⟩

/-- For nonzero $n$, `Nat.roughPart y n` divides $n$. -/
private lemma roughPart_dvd {y : ℝ} {n : ℕ} (hn : n ≠ 0) : Nat.roughPart y n ∣ n :=
  ⟨Nat.smoothPart y n, by rw [mul_comm, smoothPart_mul_roughPart hn]⟩

/-- `Nat.smoothPart y n` and `Nat.roughPart y n` are coprime for all $y \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem coprime_smoothPart_roughPart (y : ℝ) (n : ℕ) :
    (Nat.smoothPart y n).Coprime (Nat.roughPart y n) := by
  rw [smoothPart_def, roughPart_def]
  refine Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun q hq ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_le⟩
  rcases Finset.mem_filter.mp hq with ⟨hq_pf, hq_gt⟩
  have hne : p ≠ q := by omega
  exact ((Nat.coprime_primes (prime_of_mem_primeFactors hp_pf)
    (prime_of_mem_primeFactors hq_pf)).mpr hne).pow _ _

/-- The $y$-rough part `Nat.roughPart y n` belongs to `Nat.roughSet y` for all $y \in \mathbb{R}$
and $n \in \mathbb{N}$. -/
theorem roughPart_mem_roughSet {y : ℝ} (n : ℕ) : Nat.roughPart y n ∈ Nat.roughSet y := by
  rw [mem_roughSet]
  refine ⟨roughPart_pos y n, ?_⟩
  rw [roughPart_def]
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gt⟩
  have hpr : p.Prime := prime_of_mem_primeFactors hp_pf
  exact (hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_primorial_iff.mp (by omega))).pow_left _

/-- Multiplicativity of `Nat.abundancyIndex` across the smooth–rough factorization: for $n \ne 0$,
$I(n) = I(n_{\le y}) \cdot I(n_{> y})$. -/
theorem abundancyIndex_eq_smoothPart_mul_roughPart {y : ℝ} {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      (Nat.smoothPart y n).abundancyIndex * (Nat.roughPart y n).abundancyIndex := by
  conv_lhs => rw [← smoothPart_mul_roughPart (y := y) hn]
  exact (coprime_smoothPart_roughPart y n).abundancyIndex_mul

/-- Every nonzero natural number satisfies $1 \le I(n)$. -/
theorem one_le_abundancyIndex {n : ℕ} (hn : n ≠ 0) : 1 ≤ n.abundancyIndex := by
  simpa only [abundancyIndex_one] using abundancyIndex_le_of_dvd hn (one_dvd n)

/-- Truncated abundancy lower-bounds full abundancy: for $n \ne 0$, $I(n_{\le y}) \le I(n)$. -/
theorem smoothPart_abundancyIndex_le {y : ℝ} {n : ℕ} (hn : n ≠ 0) :
    (Nat.smoothPart y n).abundancyIndex ≤ n.abundancyIndex := by
  rw [abundancyIndex_eq_smoothPart_mul_roughPart (y := y) hn]
  exact le_mul_of_one_le_right (abundancyIndex_nonneg _)
    (one_le_abundancyIndex (roughPart_pos y n).ne')

/-- Logarithmic upper bound on the rough-part abundancy factor:
$\log I(n_{> y}) \le G_y(n)$ for all $y \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem log_roughPart_abundancyIndex_le {y : ℝ} (n : ℕ) :
    Real.log ((Nat.roughPart y n).abundancyIndex : ℝ) ≤ Nat.tailPrimePredSum y n := by
  refine (log_abundancyIndex_le_tailPrimePredSum (roughPart_mem_roughSet n)).trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [tailPrimePredSum_def, tailPrimePredSum_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (primeFactors_mono (roughPart_dvd hn) hn)) fun p hp _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).two_le
    exact div_nonneg zero_le_one (by linarith)

end SmoothRoughFactorization

/-! ### Part 2: Exact asymptotic density of smooth-part events -/

section SmoothPartDensity

/-- A natural number $s$ is $y$-smooth (`Nat.IsSmooth y s`) if $1 \le s$ and every prime factor
$p \mid s$ satisfies $p \le \lfloor y \rfloor_+$. -/
def IsSmooth (y : ℝ) (s : ℕ) : Prop :=
  1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊y⌋₊

/-- Definitional unfolding of `PaperLib.Nat.IsSmooth`. -/
theorem isSmooth_def (y : ℝ) (s : ℕ) :
    Nat.IsSmooth y s = (1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊y⌋₊) := by rfl

/-- Equivalence characterization of `PaperLib.Nat.IsSmooth`. -/
@[grind =]
theorem isSmooth_iff {y : ℝ} {s : ℕ} :
    Nat.IsSmooth y s ↔ 1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊y⌋₊ := by rfl

/-- Classical decidability instance for `Nat.IsSmooth y s`. -/
noncomputable instance instDecidableIsSmooth (y : ℝ) (s : ℕ) : Decidable (Nat.IsSmooth y s) :=
  inferInstanceAs (Decidable (1 ≤ s ∧ ∀ p ∈ s.primeFactors, p ≤ ⌊y⌋₊))

private lemma primeFactors_prod_pow_subset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    (∏ p ∈ S, p ^ f p).primeFactors ⊆ S := fun q hq ↦ by
  by_contra hqS
  have hq_pr : q.Prime := prime_of_mem_primeFactors hq
  have hcop : q.Coprime (∏ p ∈ S, p ^ f p) := Nat.Coprime.prod_right fun p hp ↦
    ((Nat.coprime_primes hq_pr (hS p hp)).mpr fun h ↦ hqS (h ▸ hp)).pow_right _
  exact hq_pr.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl (dvd_of_mem_primeFactors hq))

/-- For every $y \in \mathbb{R}$ and $n \in \mathbb{N}$, `Nat.smoothPart y n` is $y$-smooth. -/
theorem smoothPart_isSmooth (y : ℝ) (n : ℕ) : Nat.IsSmooth y (Nat.smoothPart y n) := by
  refine ⟨smoothPart_pos y n, fun q hq ↦ ?_⟩
  rw [smoothPart_def] at hq
  have hmem := primeFactors_prod_pow_subset
    (fun p hp ↦ prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)) _ hq
  exact (Finset.mem_filter.mp hmem).2

/-- For $1 \le n$ and $y$-smooth $s$, $n_{\le y} = s$ holds if and only if $n = s m$ for some
$m \in \mathrm{roughSet}(y)$. -/
theorem smoothPart_eq_iff {y : ℝ} {n s : ℕ} (hn : 1 ≤ n) (hs : Nat.IsSmooth y s) :
    Nat.smoothPart y n = s ↔ ∃ m ∈ Nat.roughSet y, n = s * m := by
  refine ⟨fun heq ↦ ⟨Nat.roughPart y n, roughPart_mem_roughSet n, ?_⟩, ?_⟩
  · rw [← heq, smoothPart_mul_roughPart (by omega)]
  · rintro ⟨m, hm, rfl⟩
    rw [mem_roughSet] at hm
    have hs0 : s ≠ 0 := by have := hs.1; omega
    have hm0 : m ≠ 0 := by have := hm.1; omega
    have hm_gt : ∀ p ∈ m.primeFactors, ¬ p ≤ ⌊y⌋₊ := fun p hp hle ↦
      (prime_of_mem_primeFactors hp).not_dvd_one
        (hm.2 ▸ Nat.dvd_gcd (dvd_of_mem_primeFactors hp)
          ((prime_of_mem_primeFactors hp).dvd_primorial_iff.mpr hle))
    have hflt : (s * m).primeFactors.filter (· ≤ ⌊y⌋₊) = s.primeFactors := by
      ext p
      simp only [Finset.mem_filter, primeFactors_mul hs0 hm0, Finset.mem_union]
      exact ⟨fun ⟨hpm, hle⟩ ↦ hpm.elim id fun hmp ↦ (hm_gt p hmp hle).elim,
        fun hps ↦ ⟨Or.inl hps, hs.2 p hps⟩⟩
    rw [smoothPart_def, hflt]
    calc ∏ p ∈ s.primeFactors, p ^ (s * m).factorization p
        = ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hndvd : ¬ p ∣ m := fun hdm ↦
            hm_gt p (mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hp, hdm, hm0⟩) (hs.2 p hp)
          rw [factorization_mul hs0 hm0, Finsupp.add_apply,
            factorization_eq_zero_of_not_dvd hndvd, add_zero]
      _ = s := prod_primeFactors_pow_factorization_eq hs0

/-- For every $y$-smooth integer $s$, the level set $\{n \ge 1 : n_{\le y} = s\}$ has exact
asymptotic natural density $\rho_y / s$. -/
theorem hasAsymptoticDensity_smoothPart_eq {y : ℝ} {s : ℕ} (hs : Nat.IsSmooth y s) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n = s}
      (Nat.roughDensity y / (s : ℝ)) := by
  have hset : {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n = s} =
      (fun m ↦ s * m) '' Nat.roughSet y := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    refine ⟨fun ⟨hn, heq⟩ ↦ ?_, fun ⟨m, hm, hnm⟩ ↦ ?_⟩
    · obtain ⟨m, hm, rfl⟩ := (smoothPart_eq_iff hn hs).mp heq
      exact ⟨m, hm, rfl⟩
    · subst hnm
      have hn1 : 1 ≤ s * m := Nat.mul_pos hs.1 (mem_roughSet.mp hm).1
      exact ⟨hn1, (smoothPart_eq_iff hn1 hs).mpr ⟨m, hm, rfl⟩⟩
  rw [hset]
  exact PaperLib.ProbabilityTheory.HasAsymptoticDensity.image_mul hs.1
    (hasAsymptoticDensity_roughSet y)

/-- Subadditivity of upper natural density across finite indexed unions. -/
theorem upperNaturalDensity_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℕ) :
    Dynamics.upperNaturalDensity (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, Dynamics.upperNaturalDensity (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    have hcons : (⋃ i ∈ Finset.cons a t hat, f i) = f a ∪ ⋃ i ∈ t, f i := by ext; simp
    rw [hcons, Finset.sum_cons]
    exact (Dynamics.upperNaturalDensity_union_le _ _).trans (by gcongr)

/-- The set of multiples of a nonzero natural number $k$ has upper natural density $1 / k$. -/
theorem upperNaturalDensity_dvd_eq {k : ℕ} (hk : k ≠ 0) :
    Dynamics.upperNaturalDensity {n : ℕ | k ∣ n} = (1 : ℝ) / (k : ℝ) := by
  have hset : {n : ℕ | k ∣ n} = {n : ℕ | n % k = 0 % k} := by
    ext n; simp [Nat.dvd_iff_mod_eq_zero]
  rw [hset]
  exact (ProbabilityTheory.hasAsymptoticDensity_mod hk 0).upperNaturalDensity_eq

/-- Upper natural density bound on integers divisible by $p^{B+1}$ for some prime
$p \le \lfloor y \rfloor_+$. -/
theorem upperNaturalDensity_exists_prime_pow_le_dvd_le (y : ℝ) (B : ℕ) :
    Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ ∃ p ∈ Nat.primesLE ⌊y⌋₊, p ^ (B + 1) ∣ n} ≤
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1) := by
  have hsub : {n : ℕ | 1 ≤ n ∧ ∃ p ∈ Nat.primesLE ⌊y⌋₊, p ^ (B + 1) ∣ n} ⊆
      ⋃ p ∈ Nat.primesLE ⌊y⌋₊, {n : ℕ | p ^ (B + 1) ∣ n} := fun n ⟨_, p, hp, hd⟩ ↦
    Set.mem_iUnion₂.mpr ⟨p, hp, hd⟩
  refine (Dynamics.upperNaturalDensity_mono hsub).trans
    ((upperNaturalDensity_biUnion_le _ _).trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [upperNaturalDensity_dvd_eq (pow_ne_zero _ (prime_of_mem_primesLE hp).ne_zero), Nat.cast_pow]

/-- For every $y \in \mathbb{R}$, $\sum_{p \le \lfloor y \rfloor_+} p^{-(B+1)} \to 0$ as
$B \to \infty$. -/
theorem tendsto_sum_primesLE_inv_pow (y : ℝ) :
    Filter.Tendsto (fun B : ℕ ↦ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1))
      Filter.atTop (nhds 0) := by
  have hmain : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Tendsto (fun B : ℕ ↦ ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ (B + 1)) atTop (𝓝 0) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | cons p t hpt ih =>
      have hp_pr : p.Prime := hs p (Finset.mem_cons_self p t)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hpow : Tendsto (fun B : ℕ ↦ (1 : ℝ) / (p : ℝ) ^ (B + 1)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun B : ℕ ↦ ((p : ℝ)⁻¹) ^ (B + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).comp (tendsto_add_atTop_nat 1)
        exact h1.congr fun B ↦ by rw [one_div, inv_pow]
      have hsum : Tendsto (fun B : ℕ ↦
          (1 : ℝ) / (p : ℝ) ^ (B + 1) + ∑ q ∈ t, (1 : ℝ) / (q : ℝ) ^ (B + 1))
          atTop (𝓝 (0 + 0)) :=
        hpow.add (ih fun q hq ↦ hs q (Finset.mem_cons_of_mem hq))
      rw [add_zero] at hsum
      simpa only [Finset.sum_cons] using hsum
  exact hmain (Nat.primesLE ⌊y⌋₊) fun p hp ↦ prime_of_mem_primesLE hp

private lemma sum_roughDensity_div_le_one (y : ℝ) (u : Finset ℕ) (hu : ∀ s ∈ u, Nat.IsSmooth y s) :
    ∑ s ∈ u, Nat.roughDensity y / (s : ℝ) ≤ 1 := by
  let B : ℕ → Set ℕ := fun s ↦ {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n = s}
  have hdisj : (u : Set ℕ).PairwiseDisjoint B := fun s₁ _ s₂ _ hne ↦
    Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne (hn₁.2.symm.trans hn₂.2)
  exact (ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint u hdisj
    fun s hs ↦ hasAsymptoticDensity_smoothPart_eq (hu s hs)).le_one

/-- Summability of the $y$-smooth reciprocal weights $\rho_y / s$ over $s \in \mathbb{N}$. -/
theorem summable_inv_of_isSmooth (y : ℝ) :
    Summable (fun s : ℕ ↦ if Nat.IsSmooth y s then Nat.roughDensity y / (s : ℝ) else 0) := by
  refine summable_of_sum_le (c := 1) (fun s ↦ ?_) (fun u ↦ ?_)
  · split_ifs <;> positivity [roughDensity_pos y]
  · rw [← Finset.sum_filter]
    exact sum_roughDensity_div_le_one y _ fun _ hs ↦ (Finset.mem_filter.mp hs).2

private lemma isSmooth_le_primorial_pow {y : ℝ} {s B : ℕ} (hs : Nat.IsSmooth y s)
    (hndvd : ∀ p ∈ Nat.primesLE ⌊y⌋₊, ¬ p ^ (B + 1) ∣ s) :
    s ≤ (primorial ⌊y⌋₊) ^ B := by
  have hs0 : s ≠ 0 := by have := hs.1; omega
  have hsub : s.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦
    mem_primesLE.mpr ⟨hs.2 p hp, prime_of_mem_primeFactors hp⟩
  calc s = ∏ p ∈ s.primeFactors, p ^ s.factorization p :=
        (prod_primeFactors_pow_factorization_eq hs0).symm
    _ ≤ ∏ p ∈ s.primeFactors, p ^ B := by
        refine Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_right
          (prime_of_mem_primeFactors hp).pos ?_
        have hlt : ¬ B + 1 ≤ s.factorization p :=
          mt ((prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hs0).mpr
            (hndvd p (hsub hp))
        omega
    _ ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, p ^ B :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
          one_le_pow₀ (prime_of_mem_primesLE hp).one_le
    _ = (primorial ⌊y⌋₊) ^ B := by rw [Finset.prod_pow, primorial_eq_prod_primesLE]

/-- For every subset $W$ of $y$-smooth integers, $\{n \ge 1 : n_{\le y} \in W\}$ has exact
asymptotic natural density $\sum_{s \in W} \rho_y / s$. -/
theorem hasAsymptoticDensity_smoothPart_mem (y : ℝ) (W : Set ℕ)
    (hW : ∀ s ∈ W, Nat.IsSmooth y s) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈ W}
      (∑' s : ℕ, W.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ)) s) := by
  classical
  let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈ W}
  let f : ℕ → ℝ := W.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ))
  have hf_nn : ∀ s, 0 ≤ f s := fun s ↦ by
    by_cases hsW : s ∈ W
    · simp only [f, Set.indicator_of_mem hsW]; positivity [roughDensity_pos y]
    · simp only [f, Set.indicator_of_notMem hsW, le_refl]
  have hf_sum : Summable f := (summable_inv_of_isSmooth y).of_nonneg_of_le hf_nn fun s ↦ by
    dsimp only [f]
    by_cases hsW : s ∈ W
    · rw [Set.indicator_of_mem hsW]
      split_ifs with hsm
      · exact le_rfl
      · exact absurd (hW s hsW) hsm
    · simp only [Set.indicator_of_notMem hsW]
      split_ifs <;> positivity [roughDensity_pos y]
  let Lv : ℕ → Set ℕ := fun s ↦ {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n = s}
  have hpart : ∀ N : ℕ, ProbabilityTheory.HasAsymptoticDensity
      (⋃ s ∈ (Finset.range N).filter (· ∈ W), Lv s) (∑ s ∈ Finset.range N, f s) := fun N ↦ by
    have hdisj : (((Finset.range N).filter (· ∈ W) : Finset ℕ) : Set ℕ).PairwiseDisjoint Lv :=
      fun s₁ _ s₂ _ hne ↦ Set.disjoint_left.mpr fun n hn₁ hn₂ ↦ hne (hn₁.2.symm.trans hn₂.2)
    have h := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint
      ((Finset.range N).filter (· ∈ W)) hdisj
      fun s hs ↦ hasAsymptoticDensity_smoothPart_eq (hW s (Finset.mem_filter.mp hs).2)
    have hsum_eq : ∑ s ∈ (Finset.range N).filter (· ∈ W), Nat.roughDensity y / (s : ℝ) =
        ∑ s ∈ Finset.range N, f s := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hsW : s ∈ W <;> simp [f, hsW]
    rwa [hsum_eq] at h
  have hlo : (∑' s, f s) ≤ ProbabilityTheory.lowerAsymptoticDensity E :=
    le_of_tendsto hf_sum.hasSum.tendsto_sum_nat <| Eventually.of_forall fun N ↦
      (hpart N).le_lowerAsymptoticDensity_of_subset <| Set.iUnion₂_subset fun s hs n hn ↦
        ⟨hn.1, hn.2 ▸ (Finset.mem_filter.mp hs).2⟩
  have hhi : Dynamics.upperNaturalDensity E ≤ ∑' s, f s := by
    have hB : ∀ B : ℕ, Dynamics.upperNaturalDensity E ≤
        (∑' s, f s) + ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1) := fun B ↦ by
      set NB := (primorial ⌊y⌋₊) ^ B + 1
      have hsub : E ⊆ (⋃ s ∈ (Finset.range NB).filter (· ∈ W), Lv s) ∪
          {n : ℕ | 1 ≤ n ∧ ∃ p ∈ Nat.primesLE ⌊y⌋₊, p ^ (B + 1) ∣ n} := fun n ⟨hn1, hnW⟩ ↦ by
        by_cases hdvd : ∃ p ∈ Nat.primesLE ⌊y⌋₊, p ^ (B + 1) ∣ n
        · exact Or.inr ⟨hn1, hdvd⟩
        · push Not at hdvd
          have hle := isSmooth_le_primorial_pow (smoothPart_isSmooth y n) fun p hp hps ↦
            hdvd p hp (hps.trans (smoothPart_dvd (by omega)))
          exact Or.inl (Set.mem_iUnion₂.mpr ⟨Nat.smoothPart y n,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnW⟩, hn1, rfl⟩)
      calc Dynamics.upperNaturalDensity E
          ≤ Dynamics.upperNaturalDensity (⋃ s ∈ (Finset.range NB).filter (· ∈ W), Lv s) +
              Dynamics.upperNaturalDensity
                {n : ℕ | 1 ≤ n ∧ ∃ p ∈ Nat.primesLE ⌊y⌋₊, p ^ (B + 1) ∣ n} :=
            (Dynamics.upperNaturalDensity_mono hsub).trans
              (Dynamics.upperNaturalDensity_union_le _ _)
        _ ≤ (∑ s ∈ Finset.range NB, f s) +
              ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1) := by
            rw [(hpart NB).upperNaturalDensity_eq]
            gcongr
            exact upperNaturalDensity_exists_prime_pow_le_dvd_le y B
        _ ≤ (∑' s, f s) + ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1) := by
            gcongr
            exact hf_sum.sum_le_tsum _ fun _ _ ↦ hf_nn _
    have htend : Tendsto (fun B : ℕ ↦ (∑' s, f s) +
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 : ℝ) / (p : ℝ) ^ (B + 1)) atTop (𝓝 (∑' s, f s)) := by
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_sum_primesLE_inv_pow y)
    exact ge_of_tendsto htend (Eventually.of_forall hB)
  have hlu := ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity E
  exact ProbabilityTheory.hasAsymptoticDensity_iff_lower_eq_upper.mpr
    ⟨le_antisymm (hlu.trans hhi) hlo, le_antisymm hhi (hlo.trans hlu)⟩

end SmoothPartDensity

/-! ### Part 3: Uniform narrow-interval bound for truncated abundancy -/

section TruncatedIntervalBound

private lemma one_sub_inv_mul_geom_sum_le_one {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    (1 - (1 : ℝ) / (p : ℝ)) * (∑ j ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid : ∀ k : ℕ, (1 - (1 : ℝ) / (p : ℝ)) *
      (∑ j ∈ Finset.range (k + 1), (1 : ℝ) / (p : ℝ) ^ j) =
        1 - (1 : ℝ) / (p : ℝ) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      field_simp [hp_pos.ne']
      ring
  rw [hid K]
  exact sub_le_self 1 (by positivity)

private lemma prod_one_sub_inv_mul_sum_inv_le_one (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∀ (M : Finset ℕ), (∀ m ∈ M, 1 ≤ m ∧ m.primeFactors ⊆ P) →
      (∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))) * (∑ m ∈ M, (1 : ℝ) / (m : ℝ)) ≤ 1 := by
  induction P using Finset.cons_induction with
  | empty =>
    intro M hM
    have hsub1 : M ⊆ {1} := fun m hm ↦ by
      rcases hM m hm with ⟨hm1, hmp⟩
      have hemp : m.primeFactors = ∅ := Finset.subset_empty.mp hmp
      rcases Nat.primeFactors_eq_empty.mp hemp with rfl | rfl <;> [omega; simp]
    rw [Finset.prod_empty, one_mul]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p P' hpP' ih =>
    intro M hM
    have hp_pr : p.Prime := hP p (Finset.mem_cons_self p P')
    have hP'_pr : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_cons_of_mem hq)
    set K := M.sup (fun m ↦ m.factorization p)
    let ordComplP : ℕ → ℕ := fun m ↦ m / p ^ m.factorization p
    let M' : Finset ℕ := M.image ordComplP
    have hm_eq : ∀ m ∈ M, p ^ m.factorization p * ordComplP m = m := fun m _ ↦
      Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
    have hM' : ∀ m' ∈ M', 1 ≤ m' ∧ m'.primeFactors ⊆ P' := by
      intro m' hm'
      obtain ⟨m, hmM, rfl⟩ := Finset.mem_image.mp hm'
      rcases hM m hmM with ⟨hm1, hmP⟩
      have hm'_pos : 0 < ordComplP m :=
        Nat.pos_of_ne_zero fun h0 ↦ by have := hm_eq m hmM; rw [h0, mul_zero] at this; omega
      refine ⟨hm'_pos, fun q hq ↦ ?_⟩
      have hq_dvd_m : q ∣ m :=
        (dvd_of_mem_primeFactors hq).trans ⟨p ^ m.factorization p, by
          rw [mul_comm]; exact (hm_eq m hmM).symm⟩
      have hq_mem : q ∈ Finset.cons p P' hpP' :=
        hmP (mem_primeFactors.mpr ⟨prime_of_mem_primeFactors hq, hq_dvd_m, by omega⟩)
      rcases Finset.mem_cons.mp hq_mem with rfl | hqP'
      · exact False.elim (Nat.not_dvd_ordCompl hp_pr (by omega) (dvd_of_mem_primeFactors hq))
      · exact hqP'
    let splitPair : ℕ → ℕ × ℕ := fun m ↦ (m.factorization p, ordComplP m)
    have hsplit_mem : ∀ m ∈ M, splitPair m ∈ Finset.range (K + 1) ×ˢ M' := fun m hm ↦
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun x ↦ x.factorization p) hm)),
        Finset.mem_image_of_mem _ hm⟩
    have hsplit_inj : Set.InjOn splitPair (M : Set ℕ) := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      rcases Prod.mk.inj heq with ⟨h₁, h₂⟩
      rw [← hm_eq m₁ hm₁, ← hm_eq m₂ hm₂, h₁, h₂]
    have hsum_le : ∑ m ∈ M, (1 : ℝ) / (m : ℝ) ≤
        (∑ j ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) *
          (∑ m' ∈ M', (1 : ℝ) / (m' : ℝ)) := by
      have himg : ∑ m ∈ M, (1 : ℝ) / (m : ℝ) =
          ∑ z ∈ M.image splitPair, ((1 : ℝ) / (p : ℝ) ^ z.1) * ((1 : ℝ) / (z.2 : ℝ)) := by
        rw [Finset.sum_image hsplit_inj]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        conv_lhs => rw [← hm_eq m hm]
        push_cast
        simp only [splitPair, one_div, mul_inv]
      rw [himg, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun z hz ↦ by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz; exact hsplit_mem m hm)
        fun _ _ _ ↦ by positivity
    have hp1_nn : 0 ≤ 1 - (1 : ℝ) / (p : ℝ) := sub_nonneg.mpr <| by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hP'_nn : 0 ≤ ∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ)) := Finset.prod_nonneg fun q hq ↦
      sub_nonneg.mpr <| by
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hP'_pr q hq).two_le
        exact div_le_one_of_le₀ (by linarith) (by positivity)
    rw [Finset.prod_cons]
    calc ((1 - (1 : ℝ) / (p : ℝ)) * ∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ))) *
            (∑ m ∈ M, (1 : ℝ) / (m : ℝ))
        ≤ ((1 - (1 : ℝ) / (p : ℝ)) * ∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ))) *
            ((∑ j ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) *
              (∑ m' ∈ M', (1 : ℝ) / (m' : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hp1_nn hP'_nn)
      _ = ((1 - (1 : ℝ) / (p : ℝ)) * ∑ j ∈ Finset.range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) *
            ((∏ q ∈ P', (1 - (1 : ℝ) / (q : ℝ))) * ∑ m' ∈ M', (1 : ℝ) / (m' : ℝ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul (one_sub_inv_mul_geom_sum_le_one hp_pr.two_le K)
          (ih hP'_pr M' hM')
          (mul_nonneg hP'_nn (Finset.sum_nonneg fun _ _ ↦ by positivity)) zero_le_one
      _ = 1 := one_mul 1

private lemma sq_free_on_set_factorization (Q : Finset ℕ) {s : ℕ} (hs0 : s ≠ 0)
    (hsq : ∀ q ∈ Q, ¬ q ^ 2 ∣ s) :
    (∏ p ∈ s.primeFactors.filter (· ∉ Q), p ^ s.factorization p) *
      (∏ q ∈ s.primeFactors ∩ Q, q) = s := by
  have hflt : s.primeFactors.filter (· ∈ Q) = s.primeFactors ∩ Q := by
    ext q; simp
  have hpow1 : ∏ q ∈ s.primeFactors ∩ Q, q ^ s.factorization q = ∏ q ∈ s.primeFactors ∩ Q, q := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rcases Finset.mem_inter.mp hq with ⟨hq_pf, hqQ⟩
    have hpr : q.Prime := prime_of_mem_primeFactors hq_pf
    have hge1 : 1 ≤ s.factorization q :=
      (hpr.dvd_iff_one_le_factorization hs0).mp (dvd_of_mem_primeFactors hq_pf)
    have hlt2 : ¬ 2 ≤ s.factorization q :=
      mt (hpr.pow_dvd_iff_le_factorization hs0).mpr (hsq q hqQ)
    have heq1 : s.factorization q = 1 := by omega
    rw [heq1, pow_one]
  rw [← hpow1, ← hflt, Finset.prod_filter_not_mul_prod_filter,
    prod_primeFactors_pow_factorization_eq hs0]

private lemma roughDensity_div_mul_prod_le {y : ℝ} {Q A : Finset ℕ}
    (hQ : Q ⊆ Nat.primesLE ⌊y⌋₊) (hAQ : A ⊆ Q) (m : ℕ) :
    Nat.roughDensity y / ((m * ∏ q ∈ A, q : ℕ) : ℝ) ≤
      ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) / (m : ℝ)) *
        Nat.primePowSetProb Q A := by
  have hsplit_y : Nat.roughDensity y =
      (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ))) := by
    rw [roughDensity_def, ← Finset.prod_sdiff hQ, mul_comm]
  have hsplit_Q : ∏ q ∈ Q, (1 - (1 : ℝ) / (q : ℝ)) =
      (∏ q ∈ A, (1 - (1 : ℝ) / (q : ℝ))) * (∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ))) := by
    rw [← Finset.prod_sdiff hAQ, mul_comm]
  have hrem_nn : 0 ≤ (∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) / (m : ℝ) := by
    refine div_nonneg (Finset.prod_nonneg fun p hp ↦ sub_nonneg.mpr ?_) (Nat.cast_nonneg m)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast two_le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hsdiff_nn : 0 ≤ ∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ)) := Finset.prod_nonneg fun q hq ↦
    sub_nonneg.mpr <| by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast two_le_of_mem_primesLE (hQ (Finset.mem_sdiff.mp hq).1)
      exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hA_le : ∏ q ∈ A, ((1 - (1 : ℝ) / (q : ℝ)) / (q : ℝ)) ≤ ∏ q ∈ A, (1 : ℝ) / (q : ℝ) := by
    refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) (fun q _ ↦ ?_)
    · have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast two_le_of_mem_primesLE (hQ (hAQ hq))
      exact div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
        (by positivity)
    · exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) (Nat.cast_nonneg q)
  rw [hsplit_y, hsplit_Q, Nat.cast_mul, Finset.prod_natCast, primePowSetProb_def]
  have hrew : ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) *
      ((∏ q ∈ A, (1 - (1 : ℝ) / (q : ℝ))) * ∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ)))) /
      ((m : ℝ) * ∏ q ∈ A, (q : ℝ)) =
      ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) / (m : ℝ)) *
        ((∏ q ∈ A, ((1 - (1 : ℝ) / (q : ℝ)) / (q : ℝ))) *
          ∏ q ∈ Q \ A, (1 - (1 : ℝ) / (q : ℝ))) := by
    rw [Finset.prod_div_distrib]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_le hsdiff_nn) hrem_nn

/-- For any $y, c_1, c_2 \in \mathbb{R}$, the truncated-abundancy band
$\{n \ge 1 : c_1 \le I(n_{\le y}) \le c_2\}$ admits its `setAsymptoticDensity` as exact asymptotic
natural density. -/
theorem hasAsymptoticDensity_abundancy_smoothPart_Icc (y c₁ c₂ : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
        ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂}
      (ProbabilityTheory.setAsymptoticDensity
        {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
          ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂}) := by
  let W : Set ℕ := {s : ℕ | Nat.IsSmooth y s ∧ c₁ ≤ (s.abundancyIndex : ℝ) ∧
    (s.abundancyIndex : ℝ) ≤ c₂}
  have hset : {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
      ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂} =
      {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈ W} := by
    ext n
    simp only [Set.mem_ofPred_eq, W]
    exact ⟨fun ⟨hn, h1, h2⟩ ↦ ⟨hn, smoothPart_isSmooth y n, h1, h2⟩,
      fun ⟨hn, _, h1, h2⟩ ↦ ⟨hn, h1, h2⟩⟩
  have hd : ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
        ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂}
      (∑' s : ℕ, W.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ)) s) := by
    rw [hset]
    exact hasAsymptoticDensity_smoothPart_mem y W fun _ hs ↦ hs.1
  rwa [hd.setAsymptoticDensity_eq]

private lemma exists_prime_slice_sperner_small {α y₀ : ℝ} (hα : 0 < α) (hy₀ : 3 ≤ y₀) :
    ∃ n₁ : ℕ, y₀ < (n₁ : ℝ) ∧
      let Q := (Nat.primesLE n₁).filter (fun q : ℕ ↦ y₀ < (q : ℝ))
      0 < ∑ q ∈ Q, (2 : ℝ) / (q : ℝ) ∧
        4 / (∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) +
          1 / Real.sqrt ((∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) / 2) < α / 2 := by
  set M : ℝ := max (16 / α + 1) (2 * (4 / α + 1) ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hdiv := tendsto_atTop.mp
    (Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop (Nat.primesLE ⌊y₀⌋₊)) (M / 2)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdiv
  set n₁ := max N₁ (⌊y₀⌋₊ + 1)
  refine ⟨n₁, ?_, ?_⟩
  · exact (Nat.lt_floor_add_one y₀).trans_le (by exact_mod_cast le_max_right N₁ (⌊y₀⌋₊ + 1))
  · dsimp only
    set Q := (Nat.primesLE n₁).filter (fun q : ℕ ↦ y₀ < (q : ℝ))
    have hQ_eq : Q = (Nat.primesLE n₁).filter (· ∉ Nat.primesLE ⌊y₀⌋₊) := by
      refine Finset.filter_congr fun q hq ↦ ?_
      have hpr : q.Prime := prime_of_mem_primesLE hq
      simp only [mem_primesLE, hpr, and_true, not_le]
      exact (Nat.floor_lt (by linarith)).symm
    have hsum_ge : M ≤ ∑ q ∈ Q, (2 : ℝ) / (q : ℝ) := by
      have h1 := hN₁ n₁ (le_max_left _ _)
      have h2 : ∑ q ∈ Q, (2 : ℝ) / (q : ℝ) =
          2 * ∑ q ∈ (Nat.primesLE n₁).filter (· ∉ Nat.primesLE ⌊y₀⌋₊), (q : ℝ)⁻¹ := by
        rw [hQ_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ div_eq_mul_inv 2 _
      linarith
    set μ := ∑ q ∈ Q, (2 : ℝ) / (q : ℝ)
    have hμ_pos : 0 < μ := hM_pos.trans_le hsum_ge
    refine ⟨hμ_pos, ?_⟩
    have hterm1 : 4 / μ < α / 4 := by
      have hμ_gt : 16 / α < μ := (lt_of_lt_of_le (by linarith) (le_max_left _ _)).trans_le hsum_ge
      rw [div_lt_div_iff₀ hμ_pos (by linarith)]
      linarith [(div_lt_iff₀ hα).mp hμ_gt]
    have hterm2 : 1 / Real.sqrt (μ / 2) < α / 4 := by
      have hsq_le : (4 / α + 1) ^ 2 ≤ μ / 2 := by
        have hM2 : 2 * (4 / α + 1) ^ 2 ≤ μ := (le_max_right _ _).trans hsum_ge
        linarith
      have hsqrt_gt : 4 / α < Real.sqrt (μ / 2) := by
        calc 4 / α < 4 / α + 1 := by linarith
          _ = Real.sqrt ((4 / α + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (μ / 2) := Real.sqrt_le_sqrt hsq_le
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by linarith)]
      linarith [(div_lt_iff₀ hα).mp hsqrt_gt]
    linarith

private lemma tsum_indicator_smooth_sqFree_Icc_le {Q : Finset ℕ} {y y₁ c₁ c₂ α : ℝ}
    (hQ_sub : Q ⊆ Nat.primesLE ⌊y⌋₊) (hy₁_pos : 0 < y₁)
    (hQ_le_y₁ : ∀ q ∈ Q, (q : ℝ) ≤ y₁) (hc₁ : 0 < c₁) (hc_rat : c₂ / c₁ < 1 + 1 / y₁)
    (hα : 0 < α) (hμ_pos : 0 < ∑ q ∈ Q, (2 : ℝ) / (q : ℝ))
    (hsperner_lt :
      4 / (∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) +
        1 / Real.sqrt ((∑ q ∈ Q, (2 : ℝ) / (q : ℝ)) / 2) < α / 2) :
    let Wsf : Set ℕ := {s : ℕ | Nat.IsSmooth y s ∧ (∀ q ∈ Q, ¬ q ^ 2 ∣ s) ∧
      c₁ ≤ (s.abundancyIndex : ℝ) ∧ (s.abundancyIndex : ℝ) ≤ c₂}
    (∑' s : ℕ, Wsf.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ)) s) ≤ α / 2 := by
  classical
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq ↦ prime_of_mem_primesLE (hQ_sub hq)
  have hQ_two : ∀ q ∈ Q, 2 ≤ q := fun q hq ↦ (hQ_pr q hq).two_le
  let Wsf : Set ℕ := {s : ℕ | Nat.IsSmooth y s ∧ (∀ q ∈ Q, ¬ q ^ 2 ∣ s) ∧
    c₁ ≤ (s.abundancyIndex : ℝ) ∧ (s.abundancyIndex : ℝ) ≤ c₂}
  let g : ℕ → ℝ := Wsf.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ))
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
    by_cases hs : s ∈ Wsf
    · simp only [g, Set.indicator_of_mem hs]; positivity [roughDensity_pos y]
    · simp only [g, Set.indicator_of_notMem hs, le_refl]
  refine Real.tsum_le_of_sum_le hg_nn fun S ↦ ?_
  set S' := S.filter (· ∈ Wsf)
  have hS'_eq : ∑ s ∈ S, g s = ∑ s ∈ S', Nat.roughDensity y / (s : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ Wsf <;> simp [g, hs]
  rw [hS'_eq]
  let qFree : ℕ → ℕ := fun s ↦ ∏ p ∈ s.primeFactors.filter (· ∉ Q), p ^ s.factorization p
  let M : Finset ℕ := S'.image qFree
  let ℱ : ℕ → Finset (Finset ℕ) := fun m ↦ Q.powerset.filter fun A ↦
    c₁ ≤ ((m * ∏ q ∈ A, q).abundancyIndex : ℝ) ∧ ((m * ∏ q ∈ A, q).abundancyIndex : ℝ) ≤ c₂
  have hM_props : ∀ m ∈ M, 1 ≤ m ∧ m.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ \ Q ∧
      ∀ q ∈ Q, q.Coprime m := by
    intro m hm
    obtain ⟨s, hsS', rfl⟩ := Finset.mem_image.mp hm
    have hsW : s ∈ Wsf := (Finset.mem_filter.mp hsS').2
    have hm_pos : 0 < qFree s := Finset.prod_pos fun p hp ↦
      pow_pos (prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos _
    have hm_pf : (qFree s).primeFactors ⊆ Nat.primesLE ⌊y⌋₊ \ Q := fun p hp ↦ by
      have hmem := primeFactors_prod_pow_subset
        (fun r hr ↦ prime_of_mem_primeFactors (Finset.mem_of_mem_filter r hr)) _ hp
      rcases Finset.mem_filter.mp hmem with ⟨hp_s, hp_nQ⟩
      exact Finset.mem_sdiff.mpr ⟨mem_primesLE.mpr ⟨hsW.1.2 p hp_s,
        prime_of_mem_primeFactors hp_s⟩, hp_nQ⟩
    refine ⟨hm_pos, hm_pf, fun q hq ↦ (hQ_pr q hq).coprime_iff_not_dvd.mpr fun hd ↦ ?_⟩
    exact (Finset.mem_sdiff.mp (hm_pf (mem_primeFactors.mpr
      ⟨hQ_pr q hq, hd, hm_pos.ne'⟩))).2 hq
  have hS'_sub : S' ⊆ (M.sigma ℱ).image (fun z ↦ z.1 * ∏ q ∈ z.2, q) := fun s hsS' ↦ by
    have hsW : s ∈ Wsf := (Finset.mem_filter.mp hsS').2
    have hs0 : s ≠ 0 := by have := hsW.1.1; omega
    have hfac := sq_free_on_set_factorization Q hs0 hsW.2.1
    change qFree s * ∏ q ∈ s.primeFactors ∩ Q, q = s at hfac
    refine Finset.mem_image.mpr ⟨⟨qFree s, s.primeFactors ∩ Q⟩, ?_, hfac⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hsS', Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩⟩
    simpa only [hfac] using hsW.2.2
  calc ∑ s ∈ S', Nat.roughDensity y / (s : ℝ)
      ≤ ∑ s ∈ (M.sigma ℱ).image (fun z : Σ _ : ℕ, Finset ℕ ↦ z.1 * ∏ q ∈ z.2, q),
          Nat.roughDensity y / (s : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ ↦ by
          positivity [roughDensity_pos y]
    _ ≤ ∑ z ∈ M.sigma ℱ, Nat.roughDensity y / ((z.1 * ∏ q ∈ z.2, q : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity [roughDensity_pos y]
    _ = ∑ m ∈ M, ∑ A ∈ ℱ m, Nat.roughDensity y / ((m * ∏ q ∈ A, q : ℕ) : ℝ) :=
        (Finset.sum_sigma' M ℱ fun m A ↦ Nat.roughDensity y / ((m * ∏ q ∈ A, q : ℕ) : ℝ)).symm
    _ ≤ ∑ m ∈ M, ∑ A ∈ ℱ m,
          ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) / (m : ℝ)) *
            Nat.primePowSetProb Q A :=
        Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun A hA ↦
          roughDensity_div_mul_prod_le hQ_sub
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) m
    _ ≤ ∑ m ∈ M, ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) / (m : ℝ)) *
          (α / 2) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [← Finset.mul_sum]
        rcases hM_props m hm with ⟨hm1, _, hm_cop⟩
        have hanti : IsAntichain (· ⊆ ·) (ℱ m : Set (Finset ℕ)) := by
          have h0 := isAntichain_abundancyIndex_Icc (by omega)
            (fun q hq ↦ ⟨hQ_pr q hq, hm_cop q hq⟩) hy₁_pos hQ_le_y₁ hc₁ hc_rat
          convert h0 using 1
          ext A
          simp [ℱ]
        have hsp := (sum_primePowSetProb_antichain_le Q hQ_two (Finset.filter_subset _ _)
          hanti hμ_pos).trans hsperner_lt.le
        refine mul_le_mul_of_nonneg_left hsp (div_nonneg (Finset.prod_nonneg fun p hp ↦ ?_)
          (Nat.cast_nonneg m))
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast two_le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
    _ = ((∏ p ∈ Nat.primesLE ⌊y⌋₊ \ Q, (1 - (1 : ℝ) / (p : ℝ))) *
          ∑ m ∈ M, (1 : ℝ) / (m : ℝ)) * (α / 2) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 1 * (α / 2) := mul_le_mul_of_nonneg_right
        (prod_one_sub_inv_mul_sum_inv_le_one (Nat.primesLE ⌊y⌋₊ \ Q)
          (fun p hp ↦ prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1) M
          (fun m hm ↦ ⟨(hM_props m hm).1, (hM_props m hm).2.1⟩)) (by positivity)
    _ = α / 2 := one_mul _

/-- **Uniform Narrow-Interval Bound for Truncated Abundancy**: for every $\alpha > 0$, there exist
$y_1 \ge 3$ and $\delta_0 > 0$ such that for all $y \ge y_1$ and all $0 < c_1 \le c_2$ with
$c_2 / c_1 < 1 + \delta_0$, the asymptotic density of $\{n \ge 1 : c_1 \le I(n_{\le y}) \le c_2\}$
is strictly less than $\alpha$. -/
theorem exists_cutoff_abundancy_smoothPart_Icc_lt {α : ℝ} (hα : 0 < α) :
    ∃ y₁ : ℝ, 3 ≤ y₁ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ y : ℝ, y₁ ≤ y → ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ ≤ c₂ → c₂ / c₁ < 1 + δ₀ →
        ProbabilityTheory.setAsymptoticDensity
          {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
            ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂} < α := by
  classical
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp
    (tendsto_tsum_prime_gt_one_div_mul_pred.eventually (gt_mem_nhds (by positivity : 0 < α / 4)))
  set y₀ := max 3 Y₀
  have hy₀3 : 3 ≤ y₀ := le_max_left 3 Y₀
  have htail_lt : (∑' p : ℕ, if p.Prime ∧ y₀ < (p : ℝ) then
      (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) < α / 4 := hY₀ y₀ (le_max_right 3 Y₀)
  obtain ⟨n₁, hn₁_gt, hμ_pos, hsperner_lt⟩ := exists_prime_slice_sperner_small hα hy₀3
  set Q := (Nat.primesLE n₁).filter (fun q : ℕ ↦ y₀ < (q : ℝ))
  set y₁ : ℝ := (n₁ : ℝ)
  have hy₁3 : 3 ≤ y₁ := hy₀3.trans hn₁_gt.le
  have hy₁_pos : 0 < y₁ := by linarith
  refine ⟨y₁, hy₁3, 1 / y₁, by positivity, fun y hy c₁ c₂ hc₁ _ hc_rat ↦ ?_⟩
  have hQ_sub : Q ⊆ Nat.primesLE ⌊y⌋₊ := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq_le, _⟩
    exact mem_primesLE.mpr ⟨(le_of_mem_primesLE hq_le).trans
      ((Nat.le_floor_iff (by linarith)).mpr hy), prime_of_mem_primesLE hq_le⟩
  have hQ_pr : ∀ q ∈ Q, q.Prime := fun q hq ↦ prime_of_mem_primesLE (Finset.mem_filter.mp hq).1
  have hQ_two : ∀ q ∈ Q, 2 ≤ q := fun q hq ↦ (hQ_pr q hq).two_le
  have hQ_le_y₁ : ∀ q ∈ Q, (q : ℝ) ≤ y₁ := fun q hq ↦
    Nat.cast_le.mpr (le_of_mem_primesLE (Finset.mem_filter.mp hq).1)
  let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ c₁ ≤ ((Nat.smoothPart y n).abundancyIndex : ℝ) ∧
    ((Nat.smoothPart y n).abundancyIndex : ℝ) ≤ c₂}
  let Esq : Set ℕ := ⋃ q ∈ Q, {n : ℕ | q ^ 2 ∣ n}
  let Wsf : Set ℕ := {s : ℕ | Nat.IsSmooth y s ∧ (∀ q ∈ Q, ¬ q ^ 2 ∣ s) ∧
    c₁ ≤ (s.abundancyIndex : ℝ) ∧ (s.abundancyIndex : ℝ) ≤ c₂}
  have hEsq_lt : Dynamics.upperNaturalDensity Esq < α / 4 := by
    have h1 : Dynamics.upperNaturalDensity Esq ≤ ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ^ 2 := by
      refine (upperNaturalDensity_biUnion_le Q _).trans
        (le_of_eq (Finset.sum_congr rfl fun q hq ↦ ?_))
      rw [upperNaturalDensity_dvd_eq (pow_ne_zero 2 (hQ_pr q hq).ne_zero), Nat.cast_pow]
    have h2 : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ^ 2 ≤
        ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hQ_two q hq
      exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
    have h3 : ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        ∑' p : ℕ, if p.Prime ∧ y₀ < (p : ℝ) then (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
      have hcongr : ∑ q ∈ Q, (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) =
          ∑ q ∈ Q, (if q.Prime ∧ y₀ < (q : ℝ) then (1 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) else 0) :=
        Finset.sum_congr rfl fun q hq ↦
          (ite_eq_left ⟨hQ_pr q hq, (Finset.mem_filter.mp hq).2⟩).symm
      rw [hcongr]
      exact (summable_prime_gt_one_div_mul_pred y₀).sum_le_tsum Q fun p _ ↦ by
        split_ifs with hp
        · exact div_nonneg zero_le_one (by
            have _hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.two_le
            nlinarith)
        · exact le_rfl
    exact (h1.trans (h2.trans h3)).trans_lt htail_lt
  have htsum_le :
      (∑' s : ℕ, Wsf.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ)) s) ≤ α / 2 :=
    tsum_indicator_smooth_sqFree_Icc_le hQ_sub hy₁_pos hQ_le_y₁ hc₁ hc_rat hα hμ_pos hsperner_lt
  have hE_sub : E ⊆ Esq ∪ {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈ Wsf} := fun n ⟨hn1, hc1n, hc2n⟩ ↦ by
    by_cases hsq : ∃ q ∈ Q, q ^ 2 ∣ n
    · rcases hsq with ⟨q, hq, hd⟩
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨q, hq, hd⟩)
    · push Not at hsq
      exact Or.inr ⟨hn1, smoothPart_isSmooth y n,
        fun q hq hd ↦ hsq q hq (hd.trans (smoothPart_dvd (by omega))), hc1n, hc2n⟩
  have hEdens := hasAsymptoticDensity_abundancy_smoothPart_Icc y c₁ c₂
  have hWdens := hasAsymptoticDensity_smoothPart_mem y Wsf fun _ hs ↦ hs.1
  calc ProbabilityTheory.setAsymptoticDensity E
      = Dynamics.upperNaturalDensity E := hEdens.upperNaturalDensity_eq.symm
    _ ≤ Dynamics.upperNaturalDensity Esq +
          Dynamics.upperNaturalDensity {n : ℕ | 1 ≤ n ∧ Nat.smoothPart y n ∈ Wsf} :=
        (Dynamics.upperNaturalDensity_mono hE_sub).trans (Dynamics.upperNaturalDensity_union_le _ _)
    _ = Dynamics.upperNaturalDensity Esq +
          (∑' s : ℕ, Wsf.indicator (fun s ↦ Nat.roughDensity y / (s : ℝ)) s) := by
        rw [hWdens.upperNaturalDensity_eq]
    _ < α / 4 + α / 2 := add_lt_add_of_lt_of_le hEsq_lt htsum_le
    _ < α := by linarith

end TruncatedIntervalBound

/-! ### Concrete witnesses -/

/-- Concrete evaluation witness: `Nat.smoothPart 3 12 = 12`. -/
theorem smoothPart_twelve_three : Nat.smoothPart 3 12 = 12 := by
  have hrough : Nat.roughPart 3 12 = 1 := by
    have hempty : (12 : ℕ).primeFactors.filter (⌊(3 : ℝ)⌋₊ < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hp_dvd : p ∣ 12 := dvd_of_mem_primeFactors hp
      have hpr : p.Prime := prime_of_mem_primeFactors hp
      rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, not_lt]
      have h23 : p ∣ 2 * 2 * 3 := by simpa only [show 2 * 2 * 3 = 12 by decide] using hp_dvd
      rcases (hpr.dvd_mul.mp h23) with h22 | h3
      · rcases (hpr.dvd_mul.mp h22) with h2 | h2
        · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2; omega
        · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_three).mp h3; omega
    rw [roughPart_def, hempty, Finset.prod_empty]
  have hmul := smoothPart_mul_roughPart (y := 3) (by decide : (12 : ℕ) ≠ 0)
  simpa only [hrough, mul_one] using hmul

/-- Concrete evaluation witness: `Nat.roughPart 3 35 = 35`. -/
theorem roughPart_thirtyFive_three : Nat.roughPart 3 35 = 35 := by
  have hsmooth : Nat.smoothPart 3 35 = 1 := by
    have hempty : (35 : ℕ).primeFactors.filter (· ≤ ⌊(3 : ℝ)⌋₊) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      have hp_dvd : p ∣ 35 := dvd_of_mem_primeFactors hp
      have hpr : p.Prime := prime_of_mem_primeFactors hp
      rw [show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, not_le]
      have h57 : p ∣ 5 * 7 := by simpa only [show 5 * 7 = 35 by decide] using hp_dvd
      rcases (hpr.dvd_mul.mp h57) with h5 | h7
      · have := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_five).mp h5; omega
      · have := (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 7)).mp h7; omega
    rw [smoothPart_def, hempty, Finset.prod_empty]
  have hmul := smoothPart_mul_roughPart (y := 3) (by decide : (35 : ℕ) ≠ 0)
  simpa only [hsmooth, one_mul] using hmul

end PaperLib.Nat
