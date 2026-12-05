module

public import PaperLib.NumberTheory.Sieve.BrunPureSieve

/-!
# Buchstab Sieve Identity, Type I and II Decompositions, and Iterated Prime-Tuple Expansions

This module develops Buchstab's sieve identity, Type I and Type II sifted difference
decompositions, and Harman's iterated prime-tuple expansions:
* **Primorials, sifted counts, and Möbius sifted expansions**: the strict prime finset
  `Nat.primesLt`, the real-indexed primorial `Nat.primorialLt`, the sifted counting function
  `Finset.siftedCount`, and the weighted sifted series `Nat.primorialSiftedSeries`, with
  finite-support bridges to `Finset.siftedSum` and `Nat.siftedSeqSum` and the Möbius divisor
  expansion `Nat.primorialSiftedSeries_eq_sum_divisors_moebius`;
* **Classical Buchstab identity and Type I/II remainder decomposition**: least-prime-factor
  characterizations on $a \ge 2$, the weighted and counting Buchstab identities
  `Nat.primorialSiftedSeries_eq_add_sum_primorialSiftedSeries` and
  `Finset.siftedCount_sub_eq_sum_minFac`, the sieve remainder `Nat.buchstabSieveDelta`, Type I and
  Type II divisor sums `Nat.buchstabSharpSum` and `Nat.buchstabFlatSum`, exact sifted-difference
  decomposition, and the Type I $L^2$ reduction `Nat.sum_buchstabSharpSum_sq_le`;
* **Iterated Buchstab identity on decreasing prime tuples**: decreasing prime-tuple families
  `Nat.buchstabPrimeTuplesAll`, stopped Type II tuples `Nat.buchstabPrimeTuplesStopped`,
  continuing tuples `Nat.buchstabPrimeTuplesCont`, unique-factorization injectivity of `List.prod`,
  dyadic product localization $(x^\alpha, x^\alpha z)$, the $t$-step iterated identity
  `Nat.buchstab_iteration`, the termination step count `Nat.buchstabIterationSteps`, and the exact
  remainder-free identity `Nat.buchstab_iteration_exact`.

## Main declarations

- `Nat.primesLt`, `Nat.primorialLt`, `Finset.siftedCount`, `Nat.primorialSiftedSeries`,
  `Nat.primorialSiftedSeries_eq_sum_divisors_moebius`
- `Nat.primorialSiftedSeries_eq_add_sum_primorialSiftedSeries`,
  `Finset.siftedCount_sub_eq_sum_minFac`
- `Nat.buchstabSieveDelta`, `Nat.buchstabSharpSum`, `Nat.buchstabFlatSum`,
  `Nat.primorialSiftedSeries_sub_eq_buchstabSharpSum_add_buchstabFlatSum`,
  `Nat.sum_buchstabSharpSum_sq_le`
- `Nat.sum_divisors_primorialLt_moebius`, `Nat.buchstabPrimeTuplesAll`,
  `Nat.buchstabPrimeTuplesStopped`, `Nat.buchstabPrimeTuplesCont`, `Nat.buchstabTupleSum`,
  `Nat.buchstab_iteration`, `Nat.buchstabIterationSteps`, `Nat.buchstab_iteration_exact`
-/

@[expose] public section

namespace Nat

open ArithmeticFunction
/-- The finite set $\mathbb{P}(z) := \{p \in \mathbb{N} : p \text{ prime},\, p < z\}$ of rational
primes strictly less than $z$. -/
noncomputable def primesLt (z : ℝ) : Finset ℕ := Nat.primesBelow ⌈z⌉₊

/-- Unfolding of `Nat.primesLt` to `Nat.primesBelow ⌈z⌉₊`. -/
@[grind =] theorem primesLt_eq_primesBelow (z : ℝ) : primesLt z = Nat.primesBelow ⌈z⌉₊ := rfl

/-- Identification of `Nat.primesLt z` with `Nat.primesLE (⌈z⌉₊ - 1)`. -/
@[grind =] theorem primesLt_eq_primesLE (z : ℝ) : primesLt z = Nat.primesLE (⌈z⌉₊ - 1) := by
  rw [primesLt_eq_primesBelow, Nat.primesBelow_eq_primesLE_sub_one]

/-- Membership characterization for `Nat.primesLt`. -/
@[simp, grind =] theorem mem_primesLt {z : ℝ} {p : ℕ} : p ∈ primesLt z ↔ p.Prime ∧ (p : ℝ) < z := by
  rw [primesLt_eq_primesBelow, Nat.mem_primesBelow, Nat.lt_ceil, and_comm]

/-- At a natural number threshold $n$, `Nat.primesLt` agrees with `Nat.primesBelow`. -/
@[simp, grind =] theorem primesLt_natCast (n : ℕ) : primesLt (n : ℝ) = Nat.primesBelow n := by
  rw [primesLt_eq_primesBelow, Nat.ceil_natCast]

/-- At threshold $n + 1$, `Nat.primesLt` agrees with `Nat.primesLE n`. -/
@[simp, grind =] theorem primesLt_natCast_add_one (n : ℕ) :
    primesLt ((n : ℝ) + 1) = Nat.primesLE n := by
  rw [primesLt_eq_primesBelow, ← Nat.cast_add_one, Nat.ceil_natCast, Nat.primesLE]

/-- For $z \le 2$, `Nat.primesLt z` is empty. -/
theorem primesLt_eq_empty_of_le_two {z : ℝ} (hz : z ≤ 2) : primesLt z = ∅ := by
  ext p; simp only [mem_primesLt, Finset.notMem_empty, iff_false, not_and]
  intro hp; have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  linarith

/-- The real-indexed primorial $P(z) := \prod_{p \in \mathbb{P}(z)} p$ of all primes $< z$. -/
noncomputable def primorialLt (z : ℝ) : ℕ := ∏ p ∈ primesLt z, p

/-- Unfolding of `Nat.primorialLt` as the product over `Nat.primesLt`. -/
@[grind =] theorem primorialLt_eq_prod_primesLt (z : ℝ) : primorialLt z = ∏ p ∈ primesLt z, p := rfl

/-- Representation of `Nat.primorialLt` via `Nat.primesBelow ⌈z⌉₊`. -/
@[grind =] theorem primorialLt_eq_prod_primesBelow (z : ℝ) :
    primorialLt z = ∏ p ∈ Nat.primesBelow ⌈z⌉₊, p := rfl

/-- Agreement of `Nat.primorialLt z` with `primorial (⌈z⌉₊ - 1)`. -/
@[grind =] theorem primorialLt_eq_primorial (z : ℝ) : primorialLt z = primorial (⌈z⌉₊ - 1) := by
  rw [primorialLt_eq_prod_primesBelow, Nat.primesBelow_eq_primesLE_sub_one,
    primorial_eq_prod_primesLE]

/-- At a natural number threshold $n$, `Nat.primorialLt` is the product over `Nat.primesBelow n`. -/
@[simp, grind =] theorem primorialLt_natCast (n : ℕ) :
    primorialLt (n : ℝ) = ∏ p ∈ Nat.primesBelow n, p := by
  rw [primorialLt_eq_prod_primesLt, primesLt_natCast]

/-- At threshold $n + 1$, `Nat.primorialLt` equals `primorial n`. -/
@[simp, grind =] theorem primorialLt_natCast_add_one (n : ℕ) :
    primorialLt ((n : ℝ) + 1) = primorial n := by
  rw [primorialLt_eq_prod_primesLt, primesLt_natCast_add_one, primorial_eq_prod_primesLE]

/-- Bridge from `Nat.siftingPrimes ∅ z` to `Nat.primesLt`. -/
theorem siftingPrimes_empty_eq_primesLt (z : ℝ) :
    siftingPrimes ∅ z = primesLt ((⌊z⌋₊ : ℝ) + 1) := by
  rw [siftingPrimes_empty, primesLt_natCast_add_one]

/-- Bridge from `Nat.siftingPrimeProd ∅ z` to `Nat.primorialLt`. -/
theorem siftingPrimeProd_empty_eq_primorialLt (z : ℝ) :
    siftingPrimeProd ∅ z = primorialLt ((⌊z⌋₊ : ℝ) + 1) := by
  rw [siftingPrimeProd_empty, primorialLt_natCast_add_one]

/-- Strict positivity $P(z) > 0$ for every $z \in \mathbb{R}$. -/
@[simp] theorem primorialLt_pos (z : ℝ) : 0 < primorialLt z :=
  Finset.prod_pos fun _ hp ↦ (mem_primesLt.mp hp).1.pos

/-- Non-vanishing $P(z) \ne 0$ for every $z \in \mathbb{R}$. -/
@[simp] theorem primorialLt_ne_zero (z : ℝ) : primorialLt z ≠ 0 := (primorialLt_pos z).ne'

/-- Squarefreeness of `Nat.primorialLt z` for every $z \in \mathbb{R}$. -/
theorem squarefree_primorialLt (z : ℝ) : Squarefree (primorialLt z) := by
  rw [primorialLt_eq_primorial, ← Nat.floor_natCast (R := ℝ) (⌈z⌉₊ - 1), ← siftingPrimeProd_empty]
  exact squarefree_siftingPrimeProd ∅ _

/-- Divisibility into `Nat.primorialLt z` is equivalent to squarefreeness and prime factors $< z$.
-/
theorem dvd_primorialLt_iff {z : ℝ} {d : ℕ} :
    d ∣ primorialLt z ↔ Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z := by
  refine ⟨fun hd ↦ ⟨(squarefree_primorialLt z).squarefree_of_dvd hd, fun p hp hpd ↦ ?_⟩,
    fun ⟨hsq, hprimes⟩ ↦ ?_⟩
  · rcases (Prime.dvd_finsetProd_iff hp.prime _).mp (dvd_trans hpd hd) with ⟨q, hq, hpq⟩
    rcases mem_primesLt.mp hq with ⟨hq_prime, hqz⟩
    exact (((Nat.dvd_prime hq_prime).mp hpq).resolve_left hp.ne_one) ▸ hqz
  · rw [← Nat.prod_primeFactors_of_squarefree hsq, primorialLt_eq_prod_primesLt]
    refine Finset.prod_dvd_prod_of_subset d.primeFactors (primesLt z) id fun p hp ↦ ?_
    rw [Nat.mem_primeFactors] at hp; exact mem_primesLt.mpr ⟨hp.1, hprimes p hp.1 hp.2.1⟩

/-- Coprimality to `Nat.primorialLt z` holds iff every prime divisor $p \mid a$ satisfies
$z \le p$. -/
theorem coprime_primorialLt_iff {z : ℝ} {a : ℕ} :
    a.Coprime (primorialLt z) ↔ ∀ p : ℕ, p.Prime → p ∣ a → z ≤ (p : ℝ) := by
  refine ⟨fun hcop p hp hpa ↦ ?_, fun hall ↦ Nat.coprime_of_dvd fun p hp hpa hpP ↦
    not_le_of_gt ((dvd_primorialLt_iff.mp hpP).2 p hp dvd_rfl) (hall p hp hpa)⟩
  by_contra! hlt
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸
    Nat.dvd_gcd hpa (Finset.dvd_prod_of_mem _ (mem_primesLt.mpr ⟨hp, hlt⟩)))

end Nat

namespace Finset

/-- The sifted counting function $S(M, z)$ counting elements $n \in M$ coprime to $P(z)$. -/
noncomputable def siftedCount (M : Finset ℕ) (z : ℝ) : ℕ :=
  (M.filter fun n : ℕ ↦ n.Coprime (Nat.primorialLt z)).card

/-- Cardinality representation of `Finset.siftedCount`. -/
@[simp, grind =] theorem siftedCount_eq_card_filter_coprime (M : Finset ℕ) (z : ℝ) :
    siftedCount M z = (M.filter fun n : ℕ ↦ n.Coprime (Nat.primorialLt z)).card := rfl

/-- Characterization of `Finset.siftedCount` via prime divisors $p \ge z$. -/
theorem siftedCount_eq_card_filter_prime_dvd (M : Finset ℕ) (z : ℝ)
    [DecidablePred fun n : ℕ ↦ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)] :
    siftedCount M z = (M.filter fun n : ℕ ↦ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)).card := by
  rw [siftedCount_eq_card_filter_coprime]; congr 1; ext n
  simp only [Finset.mem_filter, Nat.coprime_primorialLt_iff]

/-- Bridge identifying `Finset.siftedCount` with unit-weight `Finset.siftedSum`. -/
theorem siftedCount_eq_siftedSum_one (M : Finset ℕ) (z : ℝ) :
    (siftedCount M z : ℝ) = M.siftedSum (fun _ ↦ 1) (Nat.gcd · (Nat.primorialLt z)) := by
  rw [siftedCount_eq_card_filter_coprime, siftedSum_one]

/-- Summability of `Set.indicator` on any `Finset ℕ`. -/
theorem summable_indicator (M : Finset ℕ) (w : ℕ → ℝ) : Summable ((M : Set ℕ).indicator w) :=
  summable_of_ne_finset_zero (s := M) fun _ hn ↦
    Set.indicator_of_notMem (Finset.mem_coe.not.mpr hn) w

end Finset

namespace Nat

open ArithmeticFunction
/-- The weighted sifted series $S(w, z) := \sum_{a > 0,\, \gcd(a, P(z)) = 1} w(a)$. -/
noncomputable def primorialSiftedSeries (w : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑' a : ℕ, if 0 < a ∧ a.Coprime (primorialLt z) then w a else 0

/-- Unfolding of `Nat.primorialSiftedSeries` as an infinite series over `ℕ`. -/
@[simp, grind =] theorem primorialSiftedSeries_eq_tsum (w : ℕ → ℝ) (z : ℝ) :
    primorialSiftedSeries w z = ∑' a : ℕ, if 0 < a ∧ a.Coprime (primorialLt z) then w a else 0 :=
  rfl

/-- Finite-support bridge from `Nat.primorialSiftedSeries` to `Finset.siftedSum`. -/
theorem primorialSiftedSeries_eq_siftedSum_of_support {M : Finset ℕ} (hM : ∀ n ∈ M, 0 < n)
    {w : ℕ → ℝ} (hw : ∀ a : ℕ, 0 < a → a ∉ M → w a = 0) (z : ℝ) :
    primorialSiftedSeries w z = M.siftedSum w (Nat.gcd · (primorialLt z)) := by
  rw [primorialSiftedSeries_eq_tsum, tsum_eq_sum (s := M)]
  · rw [Finset.siftedSum_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a ha ↦ by simp [hM a ha, Nat.Coprime]
  · intro a ha; split_ifs with h
    · exact hw a h.1 ha
    · rfl

/-- `Set.indicator` bridge from `Nat.primorialSiftedSeries` to `Finset.siftedSum`. -/
theorem primorialSiftedSeries_indicator_eq_siftedSum {M : Finset ℕ} (hM : ∀ n ∈ M, 0 < n)
    (w : ℕ → ℝ) (z : ℝ) :
    primorialSiftedSeries ((M : Set ℕ).indicator w) z =
      M.siftedSum w (Nat.gcd · (primorialLt z)) := by
  rw [primorialSiftedSeries_eq_siftedSum_of_support hM
    (fun _ _ ha ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr ha) w), Finset.siftedSum_def,
    Finset.siftedSum_def]
  exact Finset.sum_congr rfl fun a ha ↦
    Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_of_mem_filter a ha)) w

/-- Interval `Set.indicator` bridge to `Nat.siftedSeqSum` on `Finset.Icc 1 N`. -/
theorem primorialSiftedSeries_indicator_Icc_eq_siftedSeqSum (w : ℕ → ℝ) (N : ℕ) (z : ℝ) :
    primorialSiftedSeries ((Finset.Icc 1 N : Set ℕ).indicator w) z =
      siftedSeqSum w N (primorialLt z) :=
  (primorialSiftedSeries_indicator_eq_siftedSum (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) w z).trans
    (siftedSeqSum_eq_siftedSum w N (primorialLt z)).symm

/-- Unit `Set.indicator` bridge from `Nat.primorialSiftedSeries` to `Finset.siftedCount`. -/
theorem primorialSiftedSeries_indicator_one {M : Finset ℕ} (hM : ∀ n ∈ M, 0 < n) (z : ℝ) :
    primorialSiftedSeries ((M : Set ℕ).indicator 1) z = (M.siftedCount z : ℝ) :=
  (primorialSiftedSeries_indicator_eq_siftedSum hM 1 z).trans
    (M.siftedCount_eq_siftedSum_one z).symm

/-- Möbius indicator identity $\sum_{d \mid P(z),\, d \mid b} \mu(d) = \mathbf{1}_{\gcd(b,
P(z))=1}$. -/
theorem sum_divisors_primorialLt_dvd_moebius (z : ℝ) (b : ℕ) :
    (∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ)) =
      if b.Coprime (primorialLt z) then 1 else 0 := by
  have hpz : primorialLt z ≠ 0 := primorialLt_ne_zero z
  have hgpos : b.gcd (primorialLt z) ≠ 0 := Nat.gcd_ne_zero_right hpz
  have hfilter : (primorialLt z).divisors.filter (fun d ↦ d ∣ b) =
      (b.gcd (primorialLt z)).divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h2, h1⟩, hgpos⟩, fun ⟨⟨h2, h1⟩, _⟩ ↦ ⟨⟨h1, hpz⟩, h2⟩⟩
  rw [hfilter]; simpa [Nat.Coprime] using sum_divisors_moebiusSieveWeight (b.gcd (primorialLt z))

/-- Summability of the coprimality-sifted summand for summable $w$. -/
theorem summable_primorialSiftedSeries_term {w : ℕ → ℝ} (hw : Summable w) (z : ℝ) :
    Summable (fun a : ℕ ↦ if 0 < a ∧ a.Coprime (primorialLt z) then w a else 0) :=
  (hw.indicator {a | 0 < a ∧ a.Coprime (primorialLt z)}).congr fun _ ↦ Set.indicator_apply _ _ _

private lemma primorialSiftedSeries_term_eq (w : ℕ → ℝ) (z : ℝ) :
    (fun a : ℕ ↦ if 0 < a ∧ a.Coprime (primorialLt z) then w a else 0) =
      (fun b : ℕ ↦ if 0 < b then
        w b * ∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ) else 0) := by
  funext b; rw [sum_divisors_primorialLt_dvd_moebius]
  by_cases hb : 0 < b <;> by_cases hcop : b.Coprime (primorialLt z) <;> simp [hb, hcop]

/-- Summability of the Möbius-weighted divisor summand for summable $w$. -/
theorem summable_mul_sum_divisors_primorialLt_moebius {w : ℕ → ℝ} (hw : Summable w) (z : ℝ) :
    Summable (fun b : ℕ ↦ if 0 < b then
      w b * ∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ) else 0) :=
  primorialSiftedSeries_term_eq w z ▸ summable_primorialSiftedSeries_term hw z

/-- Series expansion $S(w, z) = \sum_{b > 0} w(b) \sum_{d \mid P(z),\, d \mid b} \mu(d)$. -/
theorem primorialSiftedSeries_eq_tsum_sum_moebius {w : ℕ → ℝ} (hw : Summable w) (z : ℝ) :
    primorialSiftedSeries w z = ∑' b : ℕ, if 0 < b then
      w b * ∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ) else 0 := by
  have hhas : HasSum (fun b : ℕ ↦ if 0 < b then w b *
      ∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ) else 0)
      (primorialSiftedSeries w z) :=
    primorialSiftedSeries_term_eq w z ▸ (summable_primorialSiftedSeries_term hw z).hasSum
  exact hhas.tsum_eq.symm

/-- Summability of $b \mapsto w(b)\mathbf{1}_{b > 0,\, d \mid b}$ for summable $w$. -/
theorem summable_ite_pos_and_dvd {w : ℕ → ℝ} (hw : Summable w) (d : ℕ) :
    Summable (fun b : ℕ ↦ if 0 < b ∧ d ∣ b then w b else 0) :=
  (hw.indicator {b | 0 < b ∧ d ∣ b}).congr fun _ ↦ Set.indicator_apply _ _ _

/-- Summability of $a \mapsto w(a d)$ for summable $w$ and $d \ne 0$. -/
theorem summable_mul_right {w : ℕ → ℝ} (hw : Summable w) {d : ℕ} (hd : d ≠ 0) :
    Summable (fun a : ℕ ↦ w (a * d)) := hw.comp_injective (mul_left_injective₀ hd)

/-- Summability of $a \mapsto w(a d)\mathbf{1}_{a > 0}$ for summable $w$ and $d \ne 0$. -/
theorem summable_ite_pos_mul_right {w : ℕ → ℝ} (hw : Summable w) {d : ℕ} (hd : d ≠ 0) :
    Summable (fun a : ℕ ↦ if 0 < a then w (a * d) else 0) :=
  ((summable_mul_right hw hd).indicator {a | 0 < a}).congr fun _ ↦ Set.indicator_apply _ _ _

/-- Re-indexing $\sum_{b > 0,\, d \mid b} w(b) = \sum_{a > 0} w(a d)$ for $d \ne 0$. -/
theorem tsum_dvd_eq_tsum_mul {w : ℕ → ℝ} (hw : Summable w) {d : ℕ} (hd : d ≠ 0) :
    (∑' b : ℕ, if 0 < b ∧ d ∣ b then w b else 0) =
      ∑' a : ℕ, if 0 < a then w (a * d) else 0 := by
  let f : ℕ → ℝ := fun b ↦ if 0 < b ∧ d ∣ b then w b else 0
  have heq : (fun a : ℕ ↦ if 0 < a then w (a * d) else 0) = (f ∘ fun a ↦ a * d) := by
    funext a; simp [f, Nat.mul_pos_iff_of_pos_right (Nat.pos_of_ne_zero hd)]
  have hhas : HasSum (f ∘ fun a ↦ a * d) (∑' a : ℕ, if 0 < a then w (a * d) else 0) :=
    heq ▸ (summable_ite_pos_mul_right hw hd).hasSum
  refine ((Function.Injective.hasSum_iff (mul_left_injective₀ hd) ?_).mp hhas).tsum_eq
  intro b hb; simp only [f, ite_eq_right_iff]; rintro ⟨_, k, rfl⟩
  exact False.elim (hb ⟨k, mul_comm k d⟩)

/-- Möbius divisor expansion $S(w, z) = \sum_{d \mid P(z)} \mu(d) \sum_{a > 0} w(a d)$. -/
theorem primorialSiftedSeries_eq_sum_divisors_moebius {w : ℕ → ℝ} (hw : Summable w) (z : ℝ) :
    primorialSiftedSeries w z = ∑ d ∈ (primorialLt z).divisors,
      (moebius d : ℝ) * ∑' a : ℕ, if 0 < a then w (a * d) else 0 := by
  rw [primorialSiftedSeries_eq_tsum_sum_moebius hw z]
  have hterm : ∀ b : ℕ, (if 0 < b then
      w b * ∑ d ∈ (primorialLt z).divisors.filter (fun d ↦ d ∣ b), (moebius d : ℝ) else 0) =
      ∑ d ∈ (primorialLt z).divisors, (moebius d : ℝ) * (if 0 < b ∧ d ∣ b then w b else 0) := by
    intro b; rw [Finset.sum_filter]; by_cases hb : 0 < b
    · simp only [hb, true_and, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by by_cases hd : d ∣ b <;> simp [hd, mul_comm]
    · simp [hb]
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum fun d _ ↦ Summable.mul_left _ (summable_ite_pos_and_dvd hw d)]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [tsum_mul_left, tsum_dvd_eq_tsum_mul hw (Nat.pos_of_mem_divisors hd).ne']

/-- Monotonicity of coprimality to `Nat.primorialLt`: $z_1 \le z_2$ transfers coprimality down. -/
theorem coprime_primorialLt_of_le {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) {a : ℕ}
    (ha : a.Coprime (primorialLt z₂)) : a.Coprime (primorialLt z₁) := by
  rw [coprime_primorialLt_iff] at ha ⊢; exact fun p hp hpa ↦ hz.trans (ha p hp hpa)

/-- Least-prime-factor interval criterion for $\gcd(a, P(z_1)) = 1$ and $\gcd(a, P(z_2)) > 1$. -/
theorem minFac_mem_Ico_iff_coprime_primorialLt {z₁ z₂ : ℝ} {a : ℕ} (ha : 2 ≤ a) :
    (a.Coprime (primorialLt z₁) ∧ ¬ a.Coprime (primorialLt z₂)) ↔
      (z₁ ≤ (a.minFac : ℝ) ∧ (a.minFac : ℝ) < z₂) := by
  have hm_prime : a.minFac.Prime := Nat.minFac_prime (by omega)
  rw [coprime_primorialLt_iff, coprime_primorialLt_iff]
  refine ⟨fun ⟨hc1, hnc2⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦ ⟨fun p hp hpa ↦ hz1.trans
    (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpa),
    fun h2 ↦ not_le_of_gt hz2 (h2 a.minFac hm_prime (Nat.minFac_dvd a))⟩⟩
  push Not at hnc2; rcases hnc2 with ⟨p, hp, hpa, hpz2⟩
  exact ⟨hc1 a.minFac hm_prime (Nat.minFac_dvd a),
    (show (a.minFac : ℝ) ≤ p by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpa).trans_lt hpz2⟩

/-- Factorization criterion $p_{\min}(a) = p \iff \exists b > 0,\, a = p b \wedge \gcd(b,
P(p))=1$. -/
theorem minFac_eq_prime_iff_coprime_primorialLt {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    a.minFac = p ↔ ∃ b : ℕ, 0 < b ∧ a = p * b ∧ b.Coprime (primorialLt (p : ℝ)) := by
  constructor
  · intro hmin
    have ha_pos : 0 < a := by omega
    rcases (hmin ▸ Nat.minFac_dvd a : p ∣ a) with ⟨b, rfl⟩
    refine ⟨b, Nat.pos_of_mul_pos_left ha_pos, rfl,
      coprime_primorialLt_iff.mpr fun q hq hqb ↦ ?_⟩
    exact_mod_cast (hmin ▸ Nat.minFac_le_of_dvd hq.two_le (dvd_mul_of_dvd_right hqb p))
  · rintro ⟨b, _, rfl, hcop⟩
    have hm_prime : (p * b).minFac.Prime :=
      Nat.minFac_prime fun h ↦ hp.ne_one (Nat.eq_one_of_mul_eq_one_right h)
    have hm_le : (p * b).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p b)
    rcases hm_prime.dvd_mul.mp (Nat.minFac_dvd (p * b)) with hmp | hmb
    · exact ((Nat.dvd_prime hp).mp hmp).resolve_left hm_prime.ne_one
    · exact le_antisymm hm_le (by exact_mod_cast (coprime_primorialLt_iff.mp hcop) _ hm_prime hmb)

/-- Summability of $b \mapsto w(d b)$ for summable $w$ and $d \ne 0$. -/
theorem summable_mul_left {w : ℕ → ℝ} (hw : Summable w) {d : ℕ} (hd : d ≠ 0) :
    Summable (fun b : ℕ ↦ w (d * b)) := hw.comp_injective (mul_right_injective₀ hd)

/-- Summability of $a \mapsto w(a)\mathbf{1}_{a \ge 2,\, p_{\min}(a) = p}$ for summable $w$. -/
theorem summable_ite_two_le_and_minFac_eq {w : ℕ → ℝ} (hw : Summable w) (p : ℕ) :
    Summable (fun a : ℕ ↦ if 2 ≤ a ∧ a.minFac = p then w a else 0) :=
  (hw.indicator {a | 2 ≤ a ∧ a.minFac = p}).congr fun _ ↦ Set.indicator_apply _ _ _

/-- Least-prime-factor fiber identity $\sum_{a \ge 2,\, p_{\min}(a)=p} w(a) = S(b \mapsto w(pb),
p)$. -/
theorem tsum_minFac_eq_primorialSiftedSeries {w : ℕ → ℝ} (hw : Summable w) {p : ℕ} (hp : p.Prime) :
    (∑' a : ℕ, if 2 ≤ a ∧ a.minFac = p then w a else 0) =
      primorialSiftedSeries (fun b ↦ w (p * b)) (p : ℝ) := by
  let f : ℕ → ℝ := fun a ↦ if 2 ≤ a ∧ a.minFac = p then w a else 0
  have heq : (fun b : ℕ ↦ if 0 < b ∧ b.Coprime (primorialLt (p : ℝ)) then w (p * b) else 0) =
      (f ∘ fun b ↦ p * b) := by
    funext b; by_cases hb : 0 < b
    · have hpb : 2 ≤ p * b := hp.two_le.trans (Nat.le_mul_of_pos_right p hb)
      have hiff : (p * b).minFac = p ↔ b.Coprime (primorialLt (p : ℝ)) :=
        (minFac_eq_prime_iff_coprime_primorialLt hp hpb).trans
          ⟨fun ⟨_, _, heq', hcop⟩ ↦ (Nat.eq_of_mul_eq_mul_left hp.pos heq') ▸ hcop,
            fun hcop ↦ ⟨b, hb, rfl, hcop⟩⟩
      simp [f, hb, hpb, hiff]
    · simp [f, Nat.eq_zero_of_not_pos hb]
  have hhas : HasSum (f ∘ fun b ↦ p * b) (primorialSiftedSeries (fun b ↦ w (p * b)) (p : ℝ)) :=
    heq ▸ (summable_primorialSiftedSeries_term (summable_mul_left hw hp.ne_zero) (p : ℝ)).hasSum
  refine ((Function.Injective.hasSum_iff (mul_right_injective₀ hp.ne_zero) ?_).mp hhas).tsum_eq
  intro a ha; simp only [f, ite_eq_right_iff]; rintro ⟨_, hmin⟩
  rcases hmin ▸ Nat.minFac_dvd a with ⟨b, rfl⟩; exact False.elim (ha ⟨b, rfl⟩)

/-- Least-prime-factor partition of $S(w, z_1) - S(w, z_2)$ for $z_1 \le z_2$. -/
theorem primorialSiftedSeries_sub_eq_sum_minFac {w : ℕ → ℝ} (hw : Summable w)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    primorialSiftedSeries w z₁ - primorialSiftedSeries w z₂ =
      ∑ p ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ)),
        ∑' a : ℕ, if 2 ≤ a ∧ a.minFac = p then w a else 0 := by
  rw [primorialSiftedSeries_eq_tsum, primorialSiftedSeries_eq_tsum,
    ← (summable_primorialSiftedSeries_term hw z₁).tsum_sub
      (summable_primorialSiftedSeries_term hw z₂)]
  have hterm : ∀ a : ℕ,
      (if 0 < a ∧ a.Coprime (primorialLt z₁) then w a else 0) -
        (if 0 < a ∧ a.Coprime (primorialLt z₂) then w a else 0) =
      ∑ p ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ)),
        if 2 ≤ a ∧ a.minFac = p then w a else 0 := by
    intro a
    have hsum : (∑ p ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ)),
        if 2 ≤ a ∧ a.minFac = p then w a else 0) =
        if 2 ≤ a ∧ a.minFac ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ))
        then w a else 0 := by by_cases ha2 : 2 ≤ a <;> simp [ha2]
    rw [hsum]; by_cases ha2 : 2 ≤ a
    · have ha_pos : 0 < a := by omega
      have hm_prime : a.minFac.Prime := Nat.minFac_prime (by omega)
      have hiff : (a.minFac ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ))) ↔
          (a.Coprime (primorialLt z₁) ∧ ¬ a.Coprime (primorialLt z₂)) := by
        rw [Finset.mem_filter, mem_primesLt, minFac_mem_Ico_iff_coprime_primorialLt ha2]
        exact ⟨fun ⟨⟨_, hz2⟩, hz1⟩ ↦ ⟨hz1, hz2⟩, fun ⟨hz1, hz2⟩ ↦ ⟨⟨hm_prime, hz2⟩, hz1⟩⟩
      simp only [hiff]; by_cases hc2 : a.Coprime (primorialLt z₂)
      · have hc1 := coprime_primorialLt_of_le hz hc2
        rw [ite_eq_left ⟨ha_pos, hc1⟩, ite_eq_left ⟨ha_pos, hc2⟩, sub_self,
          ite_eq_right (by tauto)]
      · by_cases hc1 : a.Coprime (primorialLt z₁) <;> simp [ha_pos, ha2, hc1, hc2]
    · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp
  simp_rw [hterm]
  exact Summable.tsum_finsetSum fun p _ ↦ summable_ite_two_le_and_minFac_eq hw p

/-- Classical weighted Buchstab identity: for $z_1 \le z_2$ and summable $w$,
$S(w, z_1) = S(w, z_2) + \sum_{z_1 \le p < z_2} S(b \mapsto w(p b), p)$. -/
theorem primorialSiftedSeries_eq_add_sum_primorialSiftedSeries {w : ℕ → ℝ} (hw : Summable w)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    primorialSiftedSeries w z₁ = primorialSiftedSeries w z₂ +
      ∑ p ∈ (primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ)),
        primorialSiftedSeries (fun b ↦ w (p * b)) (p : ℝ) := by
  rw [← sub_eq_iff_eq_add', primorialSiftedSeries_sub_eq_sum_minFac hw hz]
  exact Finset.sum_congr rfl fun p hp ↦
    tsum_minFac_eq_primorialSiftedSeries hw (mem_primesLt.mp (Finset.mem_filter.mp hp).1).1

end Nat

namespace Finset

/-- Counting Buchstab identity on any finite set $M$ of positive integers for $z_1 \le z_2$. -/
theorem siftedCount_sub_eq_sum_minFac {M : Finset ℕ} (hM : ∀ n ∈ M, 0 < n)
    {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    (M.siftedCount z₁ : ℝ) - (M.siftedCount z₂ : ℝ) =
      ∑ p ∈ (Nat.primesLt z₂).filter (fun p : ℕ ↦ z₁ ≤ (p : ℝ)),
        ((M.filter (fun n : ℕ ↦ 2 ≤ n ∧ n.minFac = p)).card : ℝ) := by
  rw [← Nat.primorialSiftedSeries_indicator_one hM z₁,
    ← Nat.primorialSiftedSeries_indicator_one hM z₂,
    Nat.primorialSiftedSeries_sub_eq_sum_minFac (M.summable_indicator 1) hz]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [tsum_eq_sum (s := M) fun a ha ↦ by
    split_ifs
    · exact Set.indicator_of_notMem (Finset.mem_coe.not.mpr ha) 1
    · rfl, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a ha ↦ by simp [Set.indicator_of_mem (Finset.mem_coe.mpr ha)]

end Finset

namespace Nat

open ArithmeticFunction
/-- The sieve remainder $\Delta(\omega, \omega'; d) := \sum_{a > 0} (\omega(a d) - \omega'(a d))$.
-/
noncomputable def buchstabSieveDelta (ω ω' : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑' a : ℕ, if 0 < a then ω (a * d) - ω' (a * d) else 0

/-- Pointwise evaluation of `Nat.buchstabSieveDelta`. -/
@[simp, grind =] theorem buchstabSieveDelta_apply (ω ω' : ℕ → ℝ) (d : ℕ) :
    buchstabSieveDelta ω ω' d = ∑' a : ℕ, if 0 < a then ω (a * d) - ω' (a * d) else 0 := rfl

/-- Summability of the `Nat.buchstabSieveDelta` summand for summable $\omega, \omega'$ and
$d \ne 0$. -/
theorem summable_buchstabSieveDelta_term {ω ω' : ℕ → ℝ} (hω : Summable ω) (hω' : Summable ω')
    {d : ℕ} (hd : d ≠ 0) :
    Summable (fun a : ℕ ↦ if 0 < a then ω (a * d) - ω' (a * d) else 0) := by
  have heq : (fun a : ℕ ↦ (if 0 < a then ω (a * d) else 0) -
      (if 0 < a then ω' (a * d) else 0)) =
      (fun a : ℕ ↦ if 0 < a then ω (a * d) - ω' (a * d) else 0) := by
    funext a; split_ifs <;> ring
  exact heq ▸ (summable_ite_pos_mul_right hω hd).sub (summable_ite_pos_mul_right hω' hd)

/-- Splitting of `Nat.buchstabSieveDelta` as a difference of multiple series for $d \ne 0$. -/
theorem buchstabSieveDelta_eq_sub {ω ω' : ℕ → ℝ} (hω : Summable ω) (hω' : Summable ω')
    {d : ℕ} (hd : d ≠ 0) :
    buchstabSieveDelta ω ω' d =
      (∑' a : ℕ, if 0 < a then ω (a * d) else 0) -
        (∑' a : ℕ, if 0 < a then ω' (a * d) else 0) := by
  rw [buchstabSieveDelta_apply,
    ← (summable_ite_pos_mul_right hω hd).tsum_sub (summable_ite_pos_mul_right hω' hd)]
  congr 1 with a; split_ifs <;> ring

/-- Type I divisor sum $S^\sharp := \sum_{d \mid P(z),\, d < M} \mu(d)\Delta(\omega, \omega'; d)$.
-/
noncomputable def buchstabSharpSum (ω ω' : ℕ → ℝ) (z M : ℝ) : ℝ :=
  ∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < M),
    (moebius d : ℝ) * buchstabSieveDelta ω ω' d

/-- Pointwise evaluation of `Nat.buchstabSharpSum`. -/
@[simp, grind =] theorem buchstabSharpSum_apply (ω ω' : ℕ → ℝ) (z M : ℝ) :
    buchstabSharpSum ω ω' z M =
      ∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < M),
        (moebius d : ℝ) * buchstabSieveDelta ω ω' d := rfl

/-- Type II divisor sum $S^\flat := \sum_{d \mid P(z),\, d \ge M} \mu(d)\Delta(\omega, \omega';
d)$. -/
noncomputable def buchstabFlatSum (ω ω' : ℕ → ℝ) (z M : ℝ) : ℝ :=
  ∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ M ≤ (d : ℝ)),
    (moebius d : ℝ) * buchstabSieveDelta ω ω' d

/-- Pointwise evaluation of `Nat.buchstabFlatSum`. -/
@[simp, grind =] theorem buchstabFlatSum_apply (ω ω' : ℕ → ℝ) (z M : ℝ) :
    buchstabFlatSum ω ω' z M =
      ∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ M ≤ (d : ℝ)),
        (moebius d : ℝ) * buchstabSieveDelta ω ω' d := rfl

/-- Type I and Type II sifted-difference decomposition $S(\omega, z) - S(\omega', z) = S^\sharp +
S^\flat$. -/
theorem primorialSiftedSeries_sub_eq_buchstabSharpSum_add_buchstabFlatSum {ω ω' : ℕ → ℝ}
    (hω : Summable ω) (hω' : Summable ω') (z M : ℝ) :
    primorialSiftedSeries ω z - primorialSiftedSeries ω' z =
      buchstabSharpSum ω ω' z M + buchstabFlatSum ω ω' z M := by
  rw [primorialSiftedSeries_eq_sum_divisors_moebius hω,
    primorialSiftedSeries_eq_sum_divisors_moebius hω', ← Finset.sum_sub_distrib,
    buchstabSharpSum_apply, buchstabFlatSum_apply,
    ← Finset.sum_filter_add_sum_filter_not (primorialLt z).divisors (fun d : ℕ ↦ (d : ℝ) < M)]
  congr 1
  · exact Finset.sum_congr rfl fun d hd ↦ by
      have hd0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
      rw [buchstabSieveDelta_eq_sub hω hω' hd0,
        mul_sub]
  · exact Finset.sum_congr (by ext d; simp [not_lt]) fun d hd ↦ by
      have hd0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1).ne'
      rw [buchstabSieveDelta_eq_sub hω hω' hd0,
        mul_sub]

/-- Divisor-bounded Type I $L^2$ reduction $\sum_{p \in P} |S_p^\sharp|^2 \le Y$. -/
theorem sum_buchstabSharpSum_sq_le {ι : Type*} (P : Finset ι)
    (ω ω' : ι → ℕ → ℝ) (z M Y : ℝ)
    (htypeI : ∀ a : ℕ → ℝ, (∀ d : ℕ, 0 < d → |a d| ≤ (Nat.divisors d).card) →
      ∑ p ∈ P, |∑ d ∈ Finset.Icc 1 ⌊M⌋₊, a d * buchstabSieveDelta (ω p) (ω' p) d| ^ 2 ≤ Y) :
    ∑ p ∈ P, |buchstabSharpSum (ω p) (ω' p) z M| ^ 2 ≤ Y := by
  let a : ℕ → ℝ := fun d ↦
    if d ∈ (primorialLt z).divisors ∧ (d : ℝ) < M then (moebius d : ℝ) else 0
  have ha : ∀ d : ℕ, 0 < d → |a d| ≤ (Nat.divisors d).card := fun d hd ↦ by
    dsimp [a]; split_ifs
    · exact (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one : |(moebius d : ℝ)| ≤ 1).trans
        (by exact_mod_cast Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hd.ne'⟩)
    · rw [abs_zero]; exact Nat.cast_nonneg _
  refine (le_of_eq ?_).trans (htypeI a ha)
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2; rw [buchstabSharpSum_apply]
  have hsub : (primorialLt z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < M) ⊆ Finset.Icc 1 ⌊M⌋₊ :=
    fun d hd ↦ Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1,
      Nat.le_floor (Finset.mem_filter.mp hd).2.le⟩
  have heq : (∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < M),
      (moebius d : ℝ) * buchstabSieveDelta (ω p) (ω' p) d) =
      ∑ d ∈ (primorialLt z).divisors.filter (fun d : ℕ ↦ (d : ℝ) < M),
        a d * buchstabSieveDelta (ω p) (ω' p) d :=
    Finset.sum_congr rfl fun d hd ↦ by rw [show a d = (moebius d : ℝ) from
      ite_eq_left (Finset.mem_filter.mp hd)]
  rw [heq]
  refine Finset.sum_subset hsub fun d _ hdnot ↦ ?_
  have had : a d = 0 := ite_eq_right (Finset.mem_filter.not.mp hdnot)
  rw [had, zero_mul]

/-- Prime-step divisor Möbius identity for $p \nmid m$, $m \ne 0$. -/
theorem sum_divisors_mul_prime_moebius {R : Type*} [AddCommGroup R]
    {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (hm : m ≠ 0) (g : ℕ → R) :
    (∑ d ∈ (p * m).divisors, moebius d • g d) =
      (∑ d ∈ m.divisors, moebius d • g d) - ∑ d ∈ m.divisors, moebius d • g (p * d) := by
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
  have hbij : (p * m).divisors =
      m.divisors ∪ m.divisors.map ⟨fun d ↦ p * d, mul_right_injective₀ hp.ne_zero⟩ := by
    ext x; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hx, _⟩ ↦ ?_, ?_⟩
    · by_cases hpx : p ∣ x
      · rcases hpx with ⟨d, rfl⟩
        exact Or.inr ⟨d, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp hx, hm⟩, rfl⟩
      · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpx).symm.dvd_of_dvd_mul_left hx, hm⟩
    · rintro (⟨hx, _⟩ | ⟨d, ⟨hd, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hx p, mul_ne_zero hp.ne_zero hm⟩
      · exact ⟨mul_dvd_mul_left p hd, mul_ne_zero hp.ne_zero hm⟩
  have hdisj : Disjoint m.divisors
      (m.divisors.map ⟨fun d ↦ p * d, mul_right_injective₀ hp.ne_zero⟩) := by
    rw [Finset.disjoint_left]; intro x hx; simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
      not_exists, not_and]; rintro d _ rfl
    exact hpm ((dvd_mul_right p d).trans (Nat.dvd_of_mem_divisors hx))
  rw [hbij, Finset.sum_union hdisj, Finset.sum_map, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hmu : moebius (p * d) = -moebius d := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)),
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
  rw [Function.Embedding.coeFn_mk, hmu, neg_zsmul]

/-- Natural-number combinatorial Buchstab identity over `Nat.primesBelow n`. -/
theorem sum_divisors_prod_primesBelow_moebius {R : Type*} [AddCommGroup R] (n : ℕ) (g : ℕ → R) :
    (∑ d ∈ (∏ p ∈ Nat.primesBelow n, p).divisors, moebius d • g d) =
      g 1 - ∑ p₁ ∈ Nat.primesBelow n,
        ∑ d ∈ (∏ p ∈ Nat.primesBelow p₁, p).divisors, moebius d • g (p₁ * d) := by
  induction n with
  | zero => simp [Nat.primesBelow]
  | succ n ih =>
    rw [Nat.primesBelow_succ]; split_ifs with hn
    · have hnotMem : n ∉ Nat.primesBelow n := fun h ↦ (Nat.mem_primesBelow.mp h).1.ne rfl
      have hndvd : ¬ n ∣ ∏ p ∈ Nat.primesBelow n, p := fun hdvd ↦ by
        rcases (Prime.dvd_finsetProd_iff hn.prime _).mp hdvd with ⟨q, hq, hnq⟩
        exact hnotMem ((((Nat.dvd_prime (Nat.mem_primesBelow.mp hq).2).mp hnq).resolve_left
          hn.ne_one) ▸ hq)
      have hpos : (∏ p ∈ Nat.primesBelow n, p) ≠ 0 :=
        (Finset.prod_pos fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2.pos).ne'
      rw [Finset.prod_insert hnotMem, sum_divisors_mul_prime_moebius hn hndvd hpos, ih,
        Finset.sum_insert hnotMem, sub_sub, add_comm]
    · exact ih

/-- Combinatorial Buchstab identity on divisors of `Nat.primorialLt z`. -/
theorem sum_divisors_primorialLt_moebius {R : Type*} [AddCommGroup R] (z : ℝ) (g : ℕ → R) :
    (∑ d ∈ (primorialLt z).divisors, moebius d • g d) =
      g 1 - ∑ p₁ ∈ primesLt z, ∑ d ∈ (primorialLt (p₁ : ℝ)).divisors, moebius d • g (p₁ * d) := by
  simp only [primorialLt_eq_prod_primesBelow, primesLt_eq_primesBelow, Nat.ceil_natCast]
  exact sum_divisors_prod_primesBelow_moebius ⌈z⌉₊ g

/-- Admissible decreasing prime $s$-tuples $\mathcal{Q}'_s(z, x^\alpha)$ below $z$. -/
noncomputable def buchstabPrimeTuplesAll (z xα : ℝ) : ℕ → Finset (List ℕ)
  | 0 => ∅
  | 1 => (primesLt z).image (fun p ↦ [p])
  | s + 2 =>
    ((buchstabPrimeTuplesAll z xα (s + 1)).filter (fun l : List ℕ ↦ (l.prod : ℝ) ≤ xα)).biUnion
      (fun l ↦ (primesLt (l.getLastD 0 : ℝ)).image (fun p ↦ l ++ [p]))

/-- Stopped (Type II) prime $s$-tuples $\mathcal{P}_s(z, x^\alpha)$ with $\prod l > x^\alpha$. -/
noncomputable def buchstabPrimeTuplesStopped (z xα : ℝ) (s : ℕ) : Finset (List ℕ) :=
  (buchstabPrimeTuplesAll z xα s).filter (fun l : List ℕ ↦ xα < (l.prod : ℝ))

/-- Definitional formula for `Nat.buchstabPrimeTuplesStopped`. -/
lemma buchstabPrimeTuplesStopped_def (z xα : ℝ) (s : ℕ) :
    buchstabPrimeTuplesStopped z xα s =
      (buchstabPrimeTuplesAll z xα s).filter (fun l : List ℕ ↦ xα < (l.prod : ℝ)) := rfl

/-- Membership characterization for `Nat.buchstabPrimeTuplesStopped`. -/
@[simp, grind =] theorem mem_buchstabPrimeTuplesStopped {z xα : ℝ} {s : ℕ} {l : List ℕ} :
    l ∈ buchstabPrimeTuplesStopped z xα s ↔
      l ∈ buchstabPrimeTuplesAll z xα s ∧ xα < (l.prod : ℝ) := Finset.mem_filter

/-- Continuing prime $s$-tuples $\mathcal{Q}_s(z, x^\alpha)$ with $\prod l \le x^\alpha$. -/
noncomputable def buchstabPrimeTuplesCont (z xα : ℝ) (s : ℕ) : Finset (List ℕ) :=
  (buchstabPrimeTuplesAll z xα s).filter (fun l : List ℕ ↦ (l.prod : ℝ) ≤ xα)

/-- Definitional formula for `Nat.buchstabPrimeTuplesCont`. -/
lemma buchstabPrimeTuplesCont_def (z xα : ℝ) (s : ℕ) :
    buchstabPrimeTuplesCont z xα s =
      (buchstabPrimeTuplesAll z xα s).filter (fun l : List ℕ ↦ (l.prod : ℝ) ≤ xα) := rfl

/-- Membership characterization for `Nat.buchstabPrimeTuplesCont`. -/
@[simp, grind =] theorem mem_buchstabPrimeTuplesCont {z xα : ℝ} {s : ℕ} {l : List ℕ} :
    l ∈ buchstabPrimeTuplesCont z xα s ↔
      l ∈ buchstabPrimeTuplesAll z xα s ∧ (l.prod : ℝ) ≤ xα := Finset.mem_filter

/-- Base evaluation $\mathcal{Q}'_0 = \emptyset$. -/
@[simp, grind =] theorem buchstabPrimeTuplesAll_zero (z xα : ℝ) :
    buchstabPrimeTuplesAll z xα 0 = ∅ := rfl

/-- Singleton evaluation $\mathcal{Q}'_1 = \{[p] : p \in \mathbb{P}(z)\}$. -/
@[simp, grind =] theorem buchstabPrimeTuplesAll_one (z xα : ℝ) :
    buchstabPrimeTuplesAll z xα 1 = (primesLt z).image (fun p ↦ [p]) := rfl

/-- Step recursion of `Nat.buchstabPrimeTuplesAll` at $s + 2$. -/
@[simp, grind =] theorem buchstabPrimeTuplesAll_add_two (z xα : ℝ) (s : ℕ) :
    buchstabPrimeTuplesAll z xα (s + 2) =
      (buchstabPrimeTuplesCont z xα (s + 1)).biUnion
        (fun l ↦ (primesLt (l.getLastD 0 : ℝ)).image (fun p ↦ l ++ [p])) := rfl

/-- Partition $\mathcal{Q}'_s = \mathcal{P}_s \cup \mathcal{Q}_s$. -/
theorem buchstabPrimeTuplesAll_eq_union (z xα : ℝ) (s : ℕ) :
    buchstabPrimeTuplesAll z xα s =
      buchstabPrimeTuplesStopped z xα s ∪ buchstabPrimeTuplesCont z xα s := by
  ext l; simp only [Finset.mem_union, mem_buchstabPrimeTuplesStopped, mem_buchstabPrimeTuplesCont]
  exact ⟨fun hl ↦ (lt_or_ge xα (l.prod : ℝ)).imp (⟨hl, ·⟩) (⟨hl, ·⟩),
    fun h ↦ h.elim And.left And.left⟩

/-- Disjointness of $\mathcal{P}_s$ and $\mathcal{Q}_s$. -/
theorem disjoint_buchstabPrimeTuplesStopped_cont (z xα : ℝ) (s : ℕ) :
    Disjoint (buchstabPrimeTuplesStopped z xα s) (buchstabPrimeTuplesCont z xα s) :=
  Finset.disjoint_left.mpr fun _ hP hQ ↦
    not_lt_of_ge (mem_buchstabPrimeTuplesCont.mp hQ).2 (mem_buchstabPrimeTuplesStopped.mp hP).2

/-- Additive splitting over $\mathcal{Q}'_s = \mathcal{P}_s \sqcup \mathcal{Q}_s$. -/
theorem sum_buchstabPrimeTuplesAll_eq_add {R : Type*} [AddCommMonoid R]
    (z xα : ℝ) (s : ℕ) (f : List ℕ → R) :
    ∑ l ∈ buchstabPrimeTuplesAll z xα s, f l =
      (∑ l ∈ buchstabPrimeTuplesStopped z xα s, f l) +
        ∑ l ∈ buchstabPrimeTuplesCont z xα s, f l := by
  rw [buchstabPrimeTuplesAll_eq_union,
    Finset.sum_union (disjoint_buchstabPrimeTuplesStopped_cont z xα s)]

private lemma getLastD_le_of_pairwise_gt :
    ∀ {l : List ℕ}, l.Pairwise (· > ·) → ∀ {a : ℕ}, a ∈ l → ∀ d : ℕ, l.getLastD d ≤ a
  | [], _, _, ha, _ => by simp at ha
  | [_], _, a, ha, _ => by simp [List.mem_singleton.mp ha]
  | x :: y :: t, hp, a, ha, _ => by
    rw [List.pairwise_cons] at hp; rw [List.getLastD_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [List.getLastD_cons]; exact (hp.1 _ List.getLastD_mem_cons).le
    · exact getLastD_le_of_pairwise_gt hp.2 ha' x

private lemma length_of_mem_buchstabPrimeTuplesAll {z xα : ℝ} :
    ∀ {s : ℕ} {l : List ℕ}, l ∈ buchstabPrimeTuplesAll z xα s → l.length = s
  | 0, _, hl => by simp at hl
  | 1, _, hl => by rcases Finset.mem_image.mp hl with ⟨_, _, rfl⟩; rfl
  | s + 2, _, hl => by
    rcases Finset.mem_biUnion.mp hl with ⟨l₀, hl₀, hp⟩
    rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
    simp [length_of_mem_buchstabPrimeTuplesAll (mem_buchstabPrimeTuplesCont.mp hl₀).1]

private lemma mem_primesLt_of_mem_buchstabPrimeTuplesAll {z xα : ℝ} :
    ∀ {s : ℕ} {l : List ℕ}, l ∈ buchstabPrimeTuplesAll z xα s → ∀ p ∈ l, p ∈ primesLt z
  | 0, _, hl => by simp at hl
  | 1, _, hl => by
    rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
    exact fun _ hq ↦ List.mem_singleton.mp hq ▸ hp
  | s + 2, _, hl => by
    rcases Finset.mem_biUnion.mp hl with ⟨l₀, hl₀, hp⟩
    rcases Finset.mem_image.mp hp with ⟨p, hp_mem, rfl⟩
    have hl₀' := (mem_buchstabPrimeTuplesCont.mp hl₀).1
    have hih := mem_primesLt_of_mem_buchstabPrimeTuplesAll hl₀'
    have hlen : l₀ ≠ [] := fun hnil ↦ by
      simpa [hnil] using length_of_mem_buchstabPrimeTuplesAll hl₀'
    have hlast_mem : l₀.getLastD 0 ∈ l₀ := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hlen]
      exact List.getLast_mem hlen
    have hlast_z : ((l₀.getLastD 0 : ℕ) : ℝ) < z := (mem_primesLt.mp (hih _ hlast_mem)).2
    intro q hq; rcases List.mem_append.mp hq with hq | hq
    · exact hih q hq
    · rw [List.mem_singleton.mp hq]; rw [mem_primesLt] at hp_mem ⊢
      exact ⟨hp_mem.1, hp_mem.2.trans hlast_z⟩

private lemma pairwise_gt_of_mem_buchstabPrimeTuplesAll {z xα : ℝ} :
    ∀ {s : ℕ} {l : List ℕ}, l ∈ buchstabPrimeTuplesAll z xα s → l.Pairwise (· > ·)
  | 0, _, hl => by simp at hl
  | 1, _, hl => by rcases Finset.mem_image.mp hl with ⟨p, _, rfl⟩; exact List.pairwise_singleton _ p
  | s + 2, _, hl => by
    rcases Finset.mem_biUnion.mp hl with ⟨l₀, hl₀, hp⟩
    rcases Finset.mem_image.mp hp with ⟨p, hp_mem, rfl⟩
    have hih := pairwise_gt_of_mem_buchstabPrimeTuplesAll (mem_buchstabPrimeTuplesCont.mp hl₀).1
    have hplt : p < l₀.getLastD 0 := by exact_mod_cast (mem_primesLt.mp hp_mem).2
    rw [List.pairwise_append]
    exact ⟨hih, List.pairwise_singleton _ _, fun a ha b hb ↦
      List.mem_singleton.mp hb ▸ hplt.trans_le (getLastD_le_of_pairwise_gt hih ha 0)⟩

private lemma two_pow_le_prod_of_all_prime :
    ∀ {l : List ℕ}, (∀ p ∈ l, p.Prime) → 2 ^ l.length ≤ l.prod
  | [], _ => by simp
  | p :: t, hp => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hp p List.mem_cons_self).two_le
      (two_pow_le_prod_of_all_prime fun q hq ↦ hp q (List.mem_cons_of_mem p hq))

private lemma two_pow_le_prod_of_mem_buchstabPrimeTuplesAll {z xα : ℝ} {s : ℕ} {l : List ℕ}
    (hl : l ∈ buchstabPrimeTuplesAll z xα s) : 2 ^ s ≤ l.prod := by
  rw [← length_of_mem_buchstabPrimeTuplesAll hl]
  exact two_pow_le_prod_of_all_prime fun p hp ↦
    (mem_primesLt.mp (mem_primesLt_of_mem_buchstabPrimeTuplesAll hl p hp)).1

private lemma head_le_of_dvd_prod {p q : ℕ} {t : List ℕ} (hp : p.Prime)
    (h₂ : ∀ r ∈ q :: t, r.Prime) (hp₂ : (q :: t).Pairwise (· > ·)) (hdvd : p ∣ (q :: t).prod) :
    p ≤ q := by
  rcases hp.prime.dvd_prod_iff.mp hdvd with ⟨r, hr_mem, hpr⟩
  have hpr_eq : p = r := ((Nat.dvd_prime (h₂ r hr_mem)).mp hpr).resolve_left hp.ne_one
  subst hpr_eq; rcases List.mem_cons.mp hr_mem with rfl | hr_t
  · exact le_rfl
  · exact ((List.pairwise_cons.mp hp₂).1 p hr_t).le

private lemma eq_of_prod_eq_of_pairwise_gt :
    ∀ {l₁ l₂ : List ℕ}, (∀ p ∈ l₁, p.Prime) → (∀ p ∈ l₂, p.Prime) →
      l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) → l₁.prod = l₂.prod → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl
  | [], q :: t₂, _, h₂, _, _, hprod =>
    False.elim ((h₂ q List.mem_cons_self).not_dvd_one ⟨t₂.prod, hprod⟩)
  | p :: t₁, [], h₁, _, _, _, hprod =>
    False.elim ((h₁ p List.mem_cons_self).not_dvd_one ⟨t₁.prod, hprod.symm⟩)
  | p :: t₁, q :: t₂, h₁, h₂, hp₁, hp₂, hprod => by
    have hp_prime := h₁ p List.mem_cons_self
    have hpq : p = q := le_antisymm
      (head_le_of_dvd_prod hp_prime h₂ hp₂ (hprod ▸ dvd_mul_right p t₁.prod))
      (head_le_of_dvd_prod (h₂ q List.mem_cons_self) h₁ hp₁ (hprod.symm ▸ dvd_mul_right q t₂.prod))
    subst hpq
    rw [eq_of_prod_eq_of_pairwise_gt (fun x hx ↦ h₁ x (List.mem_cons_of_mem p hx))
      (fun x hx ↦ h₂ x (List.mem_cons_of_mem p hx)) (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 (Nat.eq_of_mul_eq_mul_left hp_prime.pos hprod)]

/-- Injectivity of `List.prod` on $\mathcal{Q}'_s(z, x^\alpha)$. -/
theorem prod_injective_on_buchstabPrimeTuplesAll {z xα : ℝ} {s : ℕ} {l₁ l₂ : List ℕ}
    (hl₁ : l₁ ∈ buchstabPrimeTuplesAll z xα s) (hl₂ : l₂ ∈ buchstabPrimeTuplesAll z xα s)
    (hprod : l₁.prod = l₂.prod) : l₁ = l₂ :=
  eq_of_prod_eq_of_pairwise_gt
    (fun p hp ↦ (mem_primesLt.mp (mem_primesLt_of_mem_buchstabPrimeTuplesAll hl₁ p hp)).1)
    (fun p hp ↦ (mem_primesLt.mp (mem_primesLt_of_mem_buchstabPrimeTuplesAll hl₂ p hp)).1)
    (pairwise_gt_of_mem_buchstabPrimeTuplesAll hl₁)
    (pairwise_gt_of_mem_buchstabPrimeTuplesAll hl₂) hprod

/-- Injectivity of `List.prod` on $\mathcal{P}_s(z, x^\alpha)$. -/
theorem prod_injective_on_buchstabPrimeTuplesStopped {z xα : ℝ} {s : ℕ} {l₁ l₂ : List ℕ}
    (hl₁ : l₁ ∈ buchstabPrimeTuplesStopped z xα s)
    (hl₂ : l₂ ∈ buchstabPrimeTuplesStopped z xα s) (hprod : l₁.prod = l₂.prod) : l₁ = l₂ :=
  prod_injective_on_buchstabPrimeTuplesAll
    (mem_buchstabPrimeTuplesStopped.mp hl₁).1 (mem_buchstabPrimeTuplesStopped.mp hl₂).1 hprod

private lemma prod_lt_mul_of_mem_buchstabPrimeTuplesAll {z xα : ℝ} (hxα : 1 ≤ xα) :
    ∀ {s : ℕ} {l : List ℕ}, l ∈ buchstabPrimeTuplesAll z xα s → (l.prod : ℝ) < xα * z
  | 0, _, hl => by simp at hl
  | 1, _, hl => by
    rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩; simp only [List.prod_singleton]
    exact (by linarith [mul_le_mul_of_nonneg_right hxα (Nat.cast_nonneg (α := ℝ) p)] :
      (p : ℝ) ≤ xα * p).trans_lt (mul_lt_mul_of_pos_left (mem_primesLt.mp hp).2
        (zero_lt_one.trans_le hxα))
  | s + 2, _, hl => by
    have hall := mem_primesLt_of_mem_buchstabPrimeTuplesAll hl
    rcases Finset.mem_biUnion.mp hl with ⟨l₀, hl₀, hp⟩
    rcases Finset.mem_image.mp hp with ⟨p, _, rfl⟩
    have hmem_z : p ∈ primesLt z := hall p (by simp)
    rw [List.prod_append, List.prod_singleton, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (mem_buchstabPrimeTuplesCont.mp hl₀).2
      (Nat.cast_nonneg p)).trans_lt (mul_lt_mul_of_pos_left (mem_primesLt.mp hmem_z).2
        (zero_lt_one.trans_le hxα))

/-- Lower product bound $x^\alpha < \prod l$ for every stopped tuple $l \in \mathcal{P}_s$. -/
theorem lt_prod_of_mem_buchstabPrimeTuplesStopped {z xα : ℝ} {s : ℕ} {l : List ℕ}
    (hl : l ∈ buchstabPrimeTuplesStopped z xα s) : xα < (l.prod : ℝ) :=
  (mem_buchstabPrimeTuplesStopped.mp hl).2

/-- Upper product bound $\prod l < x^\alpha z$ for stopped tuples $l \in \mathcal{P}_s$ when
$1 \le x^\alpha$. -/
theorem prod_lt_mul_of_mem_buchstabPrimeTuplesStopped {z xα : ℝ} (hxα : 1 ≤ xα) {s : ℕ}
    {l : List ℕ} (hl : l ∈ buchstabPrimeTuplesStopped z xα s) : (l.prod : ℝ) < xα * z :=
  prod_lt_mul_of_mem_buchstabPrimeTuplesAll hxα (mem_buchstabPrimeTuplesStopped.mp hl).1

/-- Inner tuple divisor sum $T(g, l) := \sum_{d \mid P(\mathrm{last}(l))} \mu(d) g((\prod l) d)$. -/
noncomputable def buchstabTupleSum {R : Type*} [AddCommGroup R] (g : ℕ → R) (l : List ℕ) : R :=
  ∑ d ∈ (primorialLt (l.getLastD 0 : ℝ)).divisors, moebius d • g (l.prod * d)

/-- Pointwise evaluation of `Nat.buchstabTupleSum`. -/
@[grind =] theorem buchstabTupleSum_apply {R : Type*} [AddCommGroup R] (g : ℕ → R) (l : List ℕ) :
    buchstabTupleSum g l =
      ∑ d ∈ (primorialLt (l.getLastD 0 : ℝ)).divisors, moebius d • g (l.prod * d) := rfl

/-- Evaluation of `Nat.buchstabTupleSum` on a singleton prime tuple $[p]$. -/
@[simp, grind =] theorem buchstabTupleSum_singleton {R : Type*} [AddCommGroup R]
    (g : ℕ → R) (p : ℕ) :
    buchstabTupleSum g [p] = ∑ d ∈ (primorialLt (p : ℝ)).divisors, moebius d • g (p * d) := by
  simp [buchstabTupleSum_apply]

/-- Single-step Buchstab recurrence on a prime tuple $l$. -/
theorem buchstabTupleSum_eq_sub {R : Type*} [AddCommGroup R] (g : ℕ → R) (l : List ℕ) :
    buchstabTupleSum g l =
      g l.prod - ∑ p ∈ primesLt (l.getLastD 0 : ℝ), buchstabTupleSum g (l ++ [p]) := by
  rw [buchstabTupleSum_apply]
  have h := sum_divisors_primorialLt_moebius (l.getLastD 0 : ℝ) (fun d ↦ g (l.prod * d))
  rw [mul_one] at h; rw [h]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [buchstabTupleSum_apply, List.getLastD_concat, List.prod_append, List.prod_singleton]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]

/-- Expansion $\sum_{l \in \mathcal{Q}_{s+1}} T(g, l) = -\sum_{l \in \mathcal{Q}'_{s+2}} T(g, l)$
when $g(a) = 0$ for $0 < a \le x^\alpha$. -/
theorem sum_buchstabPrimeTuplesCont_buchstabTupleSum {R : Type*} [AddCommGroup R]
    (z xα : ℝ) (s : ℕ) (g : ℕ → R) (hg : ∀ a : ℕ, 0 < a → (a : ℝ) ≤ xα → g a = 0) :
    (∑ l ∈ buchstabPrimeTuplesCont z xα (s + 1), buchstabTupleSum g l) =
      -∑ l ∈ buchstabPrimeTuplesAll z xα (s + 2), buchstabTupleSum g l := by
  rw [buchstabPrimeTuplesAll_add_two, Finset.sum_biUnion]
  · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_pos : 0 < l.prod := (by positivity : 0 < 2 ^ (s + 1)).trans_le
      (two_pow_le_prod_of_mem_buchstabPrimeTuplesAll (mem_buchstabPrimeTuplesCont.mp hl).1)
    rw [buchstabTupleSum_eq_sub, hg l.prod hl_pos (mem_buchstabPrimeTuplesCont.mp hl).2, zero_sub,
      Finset.sum_image fun _ _ _ _ h ↦ by simpa using h]
  · intro l₁ _ l₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨p₂, _, heq⟩
    have hdrop := congrArg List.dropLast heq
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil p₁ []),
      List.dropLast_append_of_ne_nil (List.cons_ne_nil p₂ [])] at hdrop
    simp only [List.dropLast_singleton, List.append_nil] at hdrop; exact hne hdrop.symm

/-- $t$-step iterated Buchstab identity for $1 \le x^\alpha$ and $1 \le t$. -/
theorem buchstab_iteration {R : Type*} [AddCommGroup R] (z xα : ℝ) (hxα : 1 ≤ xα) (g : ℕ → R)
    (hg : ∀ a : ℕ, 0 < a → (a : ℝ) ≤ xα → g a = 0) :
    ∀ {t : ℕ}, 1 ≤ t →
      (∑ d ∈ (primorialLt z).divisors, moebius d • g d) =
        (∑ s ∈ Finset.Icc 1 t, (-1 : ℤ) ^ s •
          ∑ l ∈ buchstabPrimeTuplesStopped z xα s, buchstabTupleSum g l) +
        (-1 : ℤ) ^ t • ∑ l ∈ buchstabPrimeTuplesCont z xα t, buchstabTupleSum g l
  | 0, ht => by omega
  | 1, _ => by
    rw [sum_divisors_primorialLt_moebius, hg 1 zero_lt_one (by exact_mod_cast hxα), zero_sub]
    have h1 : (∑ p₁ ∈ primesLt z, ∑ d ∈ (primorialLt (p₁ : ℝ)).divisors, moebius d • g (p₁ * d)) =
        ∑ l ∈ buchstabPrimeTuplesAll z xα 1, buchstabTupleSum g l := by
      rw [buchstabPrimeTuplesAll_one, Finset.sum_image fun _ _ _ _ h ↦ by simpa using h]
      exact Finset.sum_congr rfl fun p _ ↦ (buchstabTupleSum_singleton g p).symm
    rw [h1, sum_buchstabPrimeTuplesAll_eq_add, Finset.Icc_self, Finset.sum_singleton]
    simp [neg_add_rev, add_comm]
  | t + 2, _ => by
    have ih := buchstab_iteration z xα hxα g hg (Nat.le_add_left 1 t)
    have hIcc : Finset.Icc 1 (t + 2) = insert (t + 2) (Finset.Icc 1 (t + 1)) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [ih, sum_buchstabPrimeTuplesCont_buchstabTupleSum z xα t g hg,
      sum_buchstabPrimeTuplesAll_eq_add, hIcc, Finset.sum_insert (by simp),
      show (-1 : ℤ) ^ (t + 2) = -((-1 : ℤ) ^ (t + 1)) by rw [pow_succ, mul_neg_one],
      neg_zsmul, neg_zsmul, zsmul_neg, zsmul_add]; abel

/-- When $x^\alpha < 2^t$, the continuing tuple set $\mathcal{Q}_t(z, x^\alpha)$ is empty. -/
theorem buchstabPrimeTuplesCont_eq_empty_of_two_pow_gt {z xα : ℝ} {t : ℕ}
    (ht : xα < (2 : ℝ) ^ t) : buchstabPrimeTuplesCont z xα t = ∅ := by
  ext l; simp only [mem_buchstabPrimeTuplesCont, Finset.notMem_empty, iff_false, not_and, not_le]
  exact fun hl ↦ ht.trans_le (by exact_mod_cast two_pow_le_prod_of_mem_buchstabPrimeTuplesAll hl)

/-- Buchstab iteration termination step count $t := \lfloor \alpha \log x / \log 2 \rfloor_+ + 1$.
-/
noncomputable def buchstabIterationSteps (x α : ℝ) : ℕ := ⌊α * Real.log x / Real.log 2⌋₊ + 1

/-- Pointwise evaluation of `Nat.buchstabIterationSteps`. -/
@[simp, grind =] theorem buchstabIterationSteps_apply (x α : ℝ) :
    buchstabIterationSteps x α = ⌊α * Real.log x / Real.log 2⌋₊ + 1 := rfl

/-- Positivity `1 ≤ buchstabIterationSteps x α`. -/
theorem one_le_buchstabIterationSteps (x α : ℝ) : 1 ≤ buchstabIterationSteps x α :=
  Nat.le_add_left 1 _

/-- Logarithmic domination $\log(x^\alpha) / \log 2 < t_{\mathrm{iter}}(x, \alpha)$ for $x > 0$. -/
theorem lt_buchstabIterationSteps {x : ℝ} (hx : 0 < x) (α : ℝ) :
    Real.log (x ^ α) / Real.log 2 < (buchstabIterationSteps x α : ℝ) := by
  rw [Real.log_rpow hx, buchstabIterationSteps_apply, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

/-- Power domination $x^\alpha < 2^{t_{\mathrm{iter}}(x, \alpha)}$ for $x > 0$. -/
theorem rpow_lt_two_pow_buchstabIterationSteps {x : ℝ} (hx : 0 < x) (α : ℝ) :
    x ^ α < (2 : ℝ) ^ buchstabIterationSteps x α := by
  have hlt := (div_lt_iff₀ (Real.log_pos one_lt_two)).mp (lt_buchstabIterationSteps hx α)
  rw [Real.log_rpow hx] at hlt
  rw [Real.rpow_def_of_pos hx, ← Real.rpow_natCast 2 (buchstabIterationSteps x α),
    Real.rpow_def_of_pos zero_lt_two]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- At $t = t_{\mathrm{iter}}(x, \alpha)$, $\mathcal{Q}_t(z, x^\alpha) = \emptyset$ for $x > 0$. -/
theorem buchstabPrimeTuplesCont_buchstabIterationSteps_eq_empty (z : ℝ) {x : ℝ} (hx : 0 < x)
    (α : ℝ) : buchstabPrimeTuplesCont z (x ^ α) (buchstabIterationSteps x α) = ∅ :=
  buchstabPrimeTuplesCont_eq_empty_of_two_pow_gt (rpow_lt_two_pow_buchstabIterationSteps hx α)

/-- Exact remainder-free Buchstab iteration when $\mathcal{Q}_t(z, x^\alpha) = \emptyset$. -/
theorem buchstab_iteration_exact {R : Type*} [AddCommGroup R] (z xα : ℝ) (hxα : 1 ≤ xα)
    (g : ℕ → R) (hg : ∀ a : ℕ, 0 < a → (a : ℝ) ≤ xα → g a = 0) {t : ℕ} (ht1 : 1 ≤ t)
    (htQ : buchstabPrimeTuplesCont z xα t = ∅) :
    (∑ d ∈ (primorialLt z).divisors, moebius d • g d) =
      ∑ s ∈ Finset.Icc 1 t, (-1 : ℤ) ^ s •
        ∑ l ∈ buchstabPrimeTuplesStopped z xα s, buchstabTupleSum g l := by
  rw [buchstab_iteration z xα hxα g hg ht1, htQ, Finset.sum_empty, zsmul_zero, add_zero]

end Nat
