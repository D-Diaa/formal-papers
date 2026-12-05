module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve

import PaperLib.NumberTheory.Sieve.VaughanCharacterSum
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two-Step Prime Linear-Form Sieve and Convergent Reciprocal Sums

Unconditional Selberg $g = 2$ upper-bound sieve estimates for $(k, r)$-two-step primes—primes $p$
for which $k p + r > 0$ ($k \ge 1$, $r \ne 0$) is simultaneously prime, including twin primes
($k = 1, r = 2$) and Sophie Germain primes ($k = 2, r = 1$)—together with quantitative
$O(1 / \log T)$ reciprocal tail bounds and Brun's convergent reciprocal series theorem.

## Main declarations

- `Nat.IsTwoStepPrime`, `Nat.twoStepPrimeCount`, `Nat.twoStepSiftingProd`: $(k, r)$-two-step prime
  predicate, counting function $\pi_{k, r}(y)$, and sifting product $P_{k, r}(z)$
- `BoundingSieve.twoStep`,
  `BoundingSieve.log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_twoStep`: two-step Selberg
  bounding sieve and quadratic harmonic lower bound on its Selberg sum
- `Nat.twoStepPrimeCount_le`, `Nat.sum_Ioc_twoStepPrime_inv_le`,
  `Nat.sum_Ioc_zero_twoStepPrime_inv_le`, `Nat.summable_twoStepPrime_inv`: unconditional
  Brun–Selberg upper bound, reciprocal tail bound, uniform partial-sum bound, and summability
-/

@[expose] public section

open Finset

namespace Nat

/-- Predicate that $p$ is prime, $k p + r > 0$ in $\mathbb{Z}$, and $|k p + r|$ is prime. -/
def IsTwoStepPrime (k : ℕ) (r : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 0 < (k : ℤ) * p + r ∧ ((k : ℤ) * p + r).natAbs.Prime

/-- Logical characterization of `Nat.IsTwoStepPrime`. -/
@[simp, grind =] lemma isTwoStepPrime_iff {k : ℕ} {r : ℤ} {p : ℕ} :
    IsTwoStepPrime k r p ↔ p.Prime ∧ 0 < (k : ℤ) * p + r ∧ ((k : ℤ) * p + r).natAbs.Prime :=
  Iff.rfl

/-- Decidability of `Nat.IsTwoStepPrime` for every $k \in \mathbb{N}$ and $r \in \mathbb{Z}$. -/
instance instDecidablePredIsTwoStepPrime (k : ℕ) (r : ℤ) : DecidablePred (IsTwoStepPrime k r) :=
  fun _ ↦ decidable_of_iff _ isTwoStepPrime_iff.symm

/-- Zero is never a $(k, r)$-two-step prime. -/
lemma not_isTwoStepPrime_zero (k : ℕ) (r : ℤ) : ¬ IsTwoStepPrime k r 0 := by
  simp [Nat.not_prime_zero]

/-- One is never a $(k, r)$-two-step prime. -/
lemma not_isTwoStepPrime_one (k : ℕ) (r : ℤ) : ¬ IsTwoStepPrime k r 1 := by
  simp [Nat.not_prime_one]

/-- Positive witness for `Nat.IsTwoStepPrime`: $p = 3$ and $1 \cdot 3 + 2 = 5$ are both prime. -/
theorem isTwoStepPrime_one_two_three : IsTwoStepPrime 1 2 3 := by
  rw [isTwoStepPrime_iff]; exact ⟨Nat.prime_three, by norm_num, by decide⟩

/-- Negative witness for `Nat.IsTwoStepPrime`: $p = 7$ has composite image $1 \cdot 7 + 2 = 9$. -/
theorem not_isTwoStepPrime_one_two_seven : ¬ IsTwoStepPrime 1 2 7 := by
  rw [isTwoStepPrime_iff]; decide

/-- Existential positive witness for `Nat.IsTwoStepPrime` on $\mathbb{N}$ at $(k, r) = (1, 2)$. -/
theorem exists_isTwoStepPrime_one_two : ∃ p, IsTwoStepPrime 1 2 p :=
  ⟨3, isTwoStepPrime_one_two_three⟩

/-- Existential negative witness for `Nat.IsTwoStepPrime` on $\mathbb{N}$ at $(k, r) = (1, 2)$. -/
theorem exists_not_isTwoStepPrime_one_two : ∃ p, ¬ IsTwoStepPrime 1 2 p :=
  ⟨7, not_isTwoStepPrime_one_two_seven⟩

/-- Existential positive witness for `Nat.IsTwoStepPrime`. -/
theorem exists_isTwoStepPrime : ∃ k r p, IsTwoStepPrime k r p :=
  ⟨1, 2, 3, isTwoStepPrime_one_two_three⟩

/-- Existential negative witness for `Nat.IsTwoStepPrime`. -/
theorem exists_not_isTwoStepPrime : ∃ k r p, ¬ IsTwoStepPrime k r p :=
  ⟨1, 2, 7, not_isTwoStepPrime_one_two_seven⟩

/-- Counting function $\pi_{k, r}(y)$ of $(k, r)$-two-step primes in $(0, \lfloor y \rfloor_+]$. -/
noncomputable def twoStepPrimeCount (k : ℕ) (r : ℤ) (y : ℝ) : ℕ :=
  ((Ioc 0 ⌊y⌋₊).filter (IsTwoStepPrime k r)).card

/-- Definitional unfolding of `Nat.twoStepPrimeCount`. -/
lemma twoStepPrimeCount_def (k : ℕ) (r : ℤ) (y : ℝ) :
    twoStepPrimeCount k r y = ((Ioc 0 ⌊y⌋₊).filter (IsTwoStepPrime k r)).card := rfl

/-- At $y = 0$, `Nat.twoStepPrimeCount` vanishes. -/
@[simp, grind =] lemma twoStepPrimeCount_zero (k : ℕ) (r : ℤ) : twoStepPrimeCount k r 0 = 0 := by
  simp [twoStepPrimeCount_def]

/-- For nonpositive cutoffs $y \le 0$, `Nat.twoStepPrimeCount` vanishes. -/
lemma twoStepPrimeCount_of_nonpos (k : ℕ) (r : ℤ) {y : ℝ} (hy : y ≤ 0) :
    twoStepPrimeCount k r y = 0 := by rw [twoStepPrimeCount_def, Nat.floor_of_nonpos hy]; simp

/-- Sifting product $P_{k, r}(z) = \prod_{1 \le q \le z,\; q\text{ prime},\; q \nmid 2 k |r|} q$. -/
def twoStepSiftingProd (k : ℕ) (r : ℤ) (z : ℕ) : ℕ :=
  ∏ p ∈ (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 2 * k * r.natAbs), p

/-- Definitional unfolding of `Nat.twoStepSiftingProd`. -/
lemma twoStepSiftingProd_def (k : ℕ) (r : ℤ) (z : ℕ) :
    twoStepSiftingProd k r z =
      ∏ p ∈ (Icc 1 z).filter (fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ 2 * k * r.natAbs), p := rfl

/-- At sifting level $z = 0$, `Nat.twoStepSiftingProd` equals $1$. -/
@[simp, grind =] lemma twoStepSiftingProd_zero (k : ℕ) (r : ℤ) : twoStepSiftingProd k r 0 = 1 := by
  simp [twoStepSiftingProd_def]

/-- Every $(k, r)$-two-step prime up to $y$ makes $n$ and $k n + r$ take positive prime values,
bounding `Nat.twoStepPrimeCount` by `Int.linearFormsPrimeCount`. -/
theorem twoStepPrimeCount_le_linearFormsPrimeCount (k : ℕ) (r : ℤ) (y : ℝ) :
    twoStepPrimeCount k r y ≤
      Int.linearFormsPrimeCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) y := by
  rw [twoStepPrimeCount_def, ← Int.primeLinearFormsCount_eq_linearFormsPrimeCount_cons,
    Int.primeLinearFormsCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hI, hpr, hpos, hq_pr⟩
  rw [Int.mem_primeLinearFormsFinset_iff, Fin.forall_fin_one]
  exact ⟨⟨hpr.one_le, (mem_Ioc.mp hI).2⟩, hpr,
    ⟨((k : ℤ) * p + r).natAbs, hq_pr, (Int.natAbs_of_nonneg hpos.le).symm⟩⟩

/-- Being a product of distinct primes, `Nat.twoStepSiftingProd` is squarefree. -/
theorem squarefree_twoStepSiftingProd (k : ℕ) (r : ℤ) (z : ℕ) :
    Squarefree (twoStepSiftingProd k r z) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1).mpr hne))
    (fun _ hp ↦ (mem_filter.mp hp).2.1.squarefree)

private lemma not_dvd_two_mul_mul_natAbs_of_prime_dvd {z k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hpP : p ∣ twoStepSiftingProd k r z) : ¬ p ∣ 2 * k * r.natAbs := by
  rw [twoStepSiftingProd_def] at hpP
  rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
  exact ((mem_filter.mp hqS).2.1.dvd_iff_eq hp.ne_one).mp hpq |>.symm ▸ (mem_filter.mp hqS).2.2

/-- Every prime divisor $p$ of `Nat.twoStepSiftingProd` satisfies $p \ge 3$. -/
theorem three_le_of_prime_dvd_twoStepSiftingProd {z k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hpP : p ∣ twoStepSiftingProd k r z) : 3 ≤ p := by
  have hnotE := not_dvd_two_mul_mul_natAbs_of_prime_dvd hp hpP
  have hp_ne2 : p ≠ 2 := fun h2 ↦ hnotE ⟨k * r.natAbs, by rw [h2]; ring⟩
  have hp2 := hp.two_le; omega

/-- No prime divisor $p$ of `Nat.twoStepSiftingProd` divides $k$. -/
theorem not_dvd_left_of_prime_dvd_twoStepSiftingProd {z k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hpP : p ∣ twoStepSiftingProd k r z) : ¬ p ∣ k := fun ⟨c, hc⟩ ↦
  not_dvd_two_mul_mul_natAbs_of_prime_dvd hp hpP ⟨2 * c * r.natAbs, by rw [hc]; ring⟩

/-- No prime divisor $p$ of `Nat.twoStepSiftingProd` divides $|r|$. -/
theorem not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd {z k p : ℕ} {r : ℤ}
    (hp : p.Prime) (hpP : p ∣ twoStepSiftingProd k r z) : ¬ p ∣ r.natAbs := fun ⟨c, hc⟩ ↦
  not_dvd_two_mul_mul_natAbs_of_prime_dvd hp hpP ⟨2 * k * c, by rw [hc]; ring⟩

/-- Arithmetico-geometric bound $\sum_{e=0}^z (e + 1) x^e \le (1 - x)^{-2}$ ($x \in [0, 1)$). -/
theorem sum_range_add_one_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (z : ℕ) :
    (∑ e ∈ range (z + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) ≤ (1 - x)⁻¹ ^ 2 := by
  have hid : ∀ n : ℕ, (1 - x) ^ 2 * (∑ e ∈ range (n + 1), ((e + 1 : ℕ) : ℝ) * x ^ e) =
      1 - ((n + 2 : ℕ) : ℝ) * x ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * x ^ (n + 2) := fun n ↦ by
    induction n with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, pow_one]; norm_num; ring
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (sub_pos.mpr hx1) 2), mul_comm, hid z,
    show 1 - ((z + 2 : ℕ) : ℝ) * x ^ (z + 1) + ((z + 1 : ℕ) : ℝ) * x ^ (z + 2) =
      1 - x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) by push_cast; ring]
  have hrem_nn : 0 ≤ x ^ (z + 1) * (1 + ((z + 1 : ℕ) : ℝ) * (1 - x)) := by
    have : 0 ≤ 1 - x := sub_nonneg.mpr hx1.le; positivity
  linarith only [hrem_nn]

/-- Shifted prime-power bound $\sum_{e=0}^z (e + 2)p^{-(e+1)} \le \frac{2}{p}(1 - 2/p)^{-1}$
for $p \ge 3$. -/
theorem sum_range_add_two_mul_pow_succ_le {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    (∑ e ∈ range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) ≤
      (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [show (∑ e ∈ range (z + 1), ((e + 2 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + 1)) =
      (∑ k ∈ range (z + 2), ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) - 1 by
    rw [Finset.sum_range_succ' (fun k ↦ ((k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ k) (z + 1)]
    simp only [zero_add, Nat.cast_one, pow_zero, mul_one, add_sub_cancel_right]]
  refine (sub_le_sub_right (sum_range_add_one_mul_pow_le (by positivity) hinv_lt1 (z + 1)) 1).trans
    ?_
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h1_sub_inv : (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    have : (1 : ℝ) - (p : ℝ)⁻¹ ≠ 0 := by linarith [hinv_lt1]
    have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
    field_simp; ring
  have h2_rhs : (2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹ = 2 / ((p : ℝ) - 2) := by
    have : (1 : ℝ) - 2 / (p : ℝ) ≠ 0 := by
      linarith [(div_lt_one hp_pos).mpr (by linarith : (2 : ℝ) < p)]
    have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : (p : ℝ) - 2 ≠ 0 := hp2_pos.ne'
    field_simp
  rw [h1_sub_inv, h2_rhs, div_le_div_iff₀ (pow_pos hp1_pos 2) hp2_pos]; nlinarith only [hp3]

private lemma filter_primeFactors_subset_empty_subset (z : ℕ) :
    (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ ∅) ⊆ {1} := fun u hu ↦ by
  rcases mem_filter.mp hu with ⟨huI, hpf⟩
  have hu1 : 1 ≤ u := (mem_Icc.mp huI).1
  rw [mem_singleton]; by_contra hne
  obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  exact Finset.notMem_empty p (hpf (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, by omega⟩))

private lemma sum_filter_primeFactors_cons_mul_le {p : ℕ} (hp : p.Prime) {T : Finset ℕ}
    (hpT : p ∉ T) (k b z : ℕ) :
    (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT),
      (((p ^ k * b) * u).divisors.card : ℝ) / (((p ^ k * b) * u : ℕ) : ℝ)) ≤
      (∑ e ∈ range (z + 1), ((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
        (∑ v ∈ (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T),
          ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
  let U_T := (Icc 1 z).filter (fun v : ℕ ↦ v.primeFactors ⊆ T)
  have hsub : (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT) ⊆
      (range (z + 1) ×ˢ U_T).image (fun ev : ℕ × ℕ ↦ p ^ ev.1 * ev.2) := fun u hu ↦ by
    rcases mem_filter.mp hu with ⟨huI, hpf⟩
    rcases mem_Icc.mp huI with ⟨hu1, huz⟩
    let e : ℕ := u.factorization p
    have hdvd_pe : p ^ e ∣ u := Nat.ordProj_dvd u p
    let v : ℕ := u / p ^ e
    have huv : p ^ e * v = u := Nat.mul_div_cancel' hdvd_pe
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ by rw [hv0, mul_zero] at huv; omega
    have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v (pow_pos hp.pos e)).trans (huv ▸ huz)
    have he_lt : e < z + 1 := by
      have hpe_le : p ^ e ≤ z := (Nat.le_of_dvd hu1 hdvd_pe).trans huz
      have he_le_pe : e < 2 ^ e := Nat.lt_pow_self (by decide)
      have h2p : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e; omega
    have hv_not_dvd : ¬ p ∣ v := Nat.not_dvd_ordCompl hp (by omega)
    have hv_pf : v.primeFactors ⊆ T := fun q hq ↦ by
      have hqu : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd hdvd_pe), by omega⟩
      exact (mem_cons.mp (hpf hqu)).resolve_left fun hqp ↦
        hv_not_dvd (hqp ▸ Nat.dvd_of_mem_primeFactors hq)
    exact mem_image.mpr ⟨(e, v), mem_product.mpr ⟨mem_range.mpr he_lt,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hv_pos, hv_le⟩, hv_pf⟩⟩, huv⟩
  calc (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ cons p T hpT),
        (((p ^ k * b) * u).divisors.card : ℝ) / (((p ^ k * b) * u : ℕ) : ℝ))
      ≤ ∑ ev ∈ range (z + 1) ×ˢ U_T, (((p ^ k * b * (p ^ ev.1 * ev.2)).divisors.card : ℝ) /
          ((p ^ k * b * (p ^ ev.1 * ev.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ ev ∈ range (z + 1) ×ˢ U_T, ((((ev.1 + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (ev.1 + k)) *
          (((b * ev.2).divisors.card : ℝ) / ((b * ev.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨e, v⟩ _ ↦ by
          have hcard : ((p ^ (e + k) * (b * v)).divisors.card : ℝ) ≤
              ((e + k + 1 : ℕ) : ℝ) * (b * v).divisors.card := by
            have h1 := Nat.card_divisors_mul_le (p ^ (e + k)) (b * v)
            rw [Nat.divisors_prime_pow hp, card_map, card_range] at h1; exact_mod_cast h1
          rw [show p ^ k * b * (p ^ e * v) = p ^ (e + k) * (b * v) by ring, Nat.cast_mul,
            Nat.cast_pow, show (((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
              (((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) =
              (((e + k + 1 : ℕ) : ℝ) * (b * v).divisors.card) /
                ((p : ℝ) ^ (e + k) * ((b * v : ℕ) : ℝ)) by rw [inv_pow]; ring]
          exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = (∑ e ∈ range (z + 1), ((e + k + 1 : ℕ) : ℝ) * ((p : ℝ)⁻¹) ^ (e + k)) *
          (∑ v ∈ U_T, ((b * v).divisors.card : ℝ) / ((b * v : ℕ) : ℝ)) := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Divisor-weighted smooth sum bound $\sum_{1 \le u \le z,\; p \mid u \implies p \in S} \tau(u)/u
\le \prod_{p \in S} (1 - p^{-1})^{-2}$ for any finite set $S$ of primes. -/
theorem sum_divisors_card_div_primeFactors_subset_le {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (z : ℕ) :
    (∑ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ S),
      (u.divisors.card : ℝ) / (u : ℝ)) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ ^ 2 := by
  induction S using Finset.cons_induction with
  | empty =>
    rw [prod_empty]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_primeFactors_subset_empty_subset z)
      fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p T hpT ih =>
    rw [prod_cons]
    have hp : p.Prime := hS p (mem_cons_self p T)
    have hstep := sum_filter_primeFactors_cons_mul_le hp hpT 0 1 z
    simp only [pow_zero, one_mul, add_zero] at hstep
    exact hstep.trans (mul_le_mul (sum_range_add_one_mul_pow_le (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) z)
      (ih fun q hq ↦ hS q (mem_cons_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))

/-- Radical-shifted smooth sum bound $\sum_{1 \le w \le z,\; p \mid w \implies p \in T}
\tau(l_T w)/(l_T w) \le \prod_{p \in T} \frac{2}{p}(1 - 2/p)^{-1}$ for primes $p \ge 3$ in $T$. -/
theorem sum_divisors_card_div_mul_primeFactors_subset_le {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) (z : ℕ) :
    (∑ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ T),
      (((∏ p ∈ T, p) * w).divisors.card : ℝ) / (((∏ p ∈ T, p) * w : ℕ) : ℝ)) ≤
      ∏ p ∈ T, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
  induction T using Finset.cons_induction with
  | empty =>
    rw [prod_empty, prod_empty]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (filter_primeFactors_subset_empty_subset z)
      fun _ _ _ ↦ by positivity).trans (by simp)
  | cons p R hpR ih =>
    rw [prod_cons, prod_cons]
    have hp : p.Prime := (hT p (mem_cons_self p R)).1
    have hp3 : 3 ≤ p := (hT p (mem_cons_self p R)).2
    have hstep := sum_filter_primeFactors_cons_mul_le hp hpR 1 (∏ q ∈ R, q) z
    simp only [pow_one] at hstep
    have hp_gt2 : 2 / (p : ℝ) < 1 :=
      (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast (by omega : 2 < p))
    exact hstep.trans (mul_le_mul (sum_range_add_two_mul_pow_succ_le hp3 z)
      (ih fun q hq ↦ hT q (mem_cons_of_mem hq))
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))))

/-- Totient ratio squared $\prod_{p \mid q} (1 - p^{-1})^{-2} = (q / \varphi(q))^2$ ($q \ge 1$). -/
theorem prod_primeFactors_inv_one_sub_inv_sq_eq_div_totient_sq {q : ℕ} (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ ^ 2) = ((q : ℝ) / q.totient) ^ 2 := by
  rw [Nat.div_totient_eq_prod_primeFactors (by omega), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one)
  congr 1; field_simp

/-- Harmonic-square lower bound for $\sum_{m = 1}^{z} \tau(m) / m$: for every $z \in \mathbb{N}$,
$(\log(\lfloor \sqrt{z} \rfloor_+ + 1))^2 \le \sum_{m = 1}^{z} \frac{\tau(m)}{m}$. -/
theorem log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      ∑ m ∈ Icc 1 z, (m.divisors.card : ℝ) / (m : ℝ) := by
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hz₀_sq : z₀ * z₀ ≤ z := by
    have hmul := _root_.mul_self_le_mul_self (Nat.cast_nonneg z₀)
      (Nat.floor_le (Real.sqrt_nonneg z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z)] at hmul; exact_mod_cast hmul
  have hz₀_le : z₀ ≤ z := (Nat.le_mul_self z₀).trans hz₀_sq
  have hlog_nn : 0 ≤ Real.log ((z₀ : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) z₀])
  rw [show (∑ m ∈ Icc 1 z, (m.divisors.card : ℝ) / (m : ℝ)) =
      ∑ a ∈ Icc 1 z, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ by
    rw [← Nat.sum_Icc_sum_divisors z (fun a q ↦ (a : ℝ)⁻¹ * (q : ℝ)⁻¹)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show (∑ a ∈ m.divisors, (a : ℝ)⁻¹ * ((m / a : ℕ) : ℝ)⁻¹) = ∑ _a ∈ m.divisors, (m : ℝ)⁻¹ by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]]
    simp [div_eq_mul_inv]]
  calc (Real.log ((z₀ : ℝ) + 1)) ^ 2
      ≤ (∑ a ∈ Icc 1 z₀, (a : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ hlog_nn (Nat.log_one_add_le_sum_Icc_inv z₀) 2
    _ = ∑ a ∈ Icc 1 z₀, ∑ q ∈ Icc 1 z₀, (a : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ Icc 1 z₀, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right ((Nat.le_div_iff_mul_le (mem_Icc.mp ha).1).mpr
            (mul_comm z₀ a ▸ (Nat.mul_le_mul_right z₀ (mem_Icc.mp ha).2).trans hz₀_sq)))
          fun _ _ _ ↦ by positivity
    _ ≤ ∑ a ∈ Icc 1 z, ∑ q ∈ Icc 1 (z / a), (a : ℝ)⁻¹ * (q : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hz₀_le)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

end Nat

namespace Int

/-- For any prime $p$ dividing neither $k$ nor $|r|$, the congruence $x (k x + r) \equiv 0 \pmod p$
has exactly $2$ solutions in $\mathbb{Z}/p\mathbb{Z}$. -/
theorem linearFormSolutionCount_two_eq_two_of_prime {k p : ℕ} {r : ℤ} (hp : p.Prime)
    (hpk : ¬ p ∣ k) (hpr : ¬ p ∣ r.natAbs) :
    linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) p = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  have hk0 : (k : ZMod p) ≠ 0 := fun h0 ↦ hpk ((ZMod.natCast_eq_zero_iff k p).mp h0)
  have hr0 : (r : ZMod p) ≠ 0 := fun h0 ↦
    hpr (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd r p).mp h0))
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (k : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ r)
  let x₀ : ZMod p := -(r : ZMod p) * (k : ZMod p)⁻¹
  have hx₀_ne : x₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr0) (inv_ne_zero hk0)
  have hset : (Finset.univ : Finset (ZMod p)).filter (fun x : ZMod p ↦
      ∏ i : Fin 2, ((a₂ i : ZMod p) * x + (b₂ i : ZMod p)) = 0) = {0, x₀} := by
    ext x; dsimp only [a₂, b₂]
    simp only [mem_filter, mem_univ, true_and, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one,
      Int.cast_one, one_mul, Int.cast_zero, add_zero, Int.cast_natCast, mul_eq_zero,
      mem_insert, mem_singleton]
    refine ⟨fun h ↦ h.imp_right fun hkx ↦ ?_, fun h ↦ h.imp_right fun hx ↦ ?_⟩
    · rw [← inv_mul_cancel_left₀ hk0 x, eq_neg_of_add_eq_zero_left hkx]; dsimp only [x₀]; ring
    · rw [hx]; dsimp only [x₀]
      calc (k : ZMod p) * (-(r : ZMod p) * (k : ZMod p)⁻¹) + (r : ZMod p)
          = -((r : ZMod p) * ((k : ZMod p) * (k : ZMod p)⁻¹)) + (r : ZMod p) := by ring
        _ = 0 := by rw [mul_inv_cancel₀ hk0, mul_one, neg_add_cancel]
  rw [hset, Finset.card_pair hx₀_ne.symm]

/-- For every squarefree $d \in \mathbb{N}$ whose prime factors divide neither $k$ nor $|r|$,
multiplicativity yields $\rho(d) = \tau(d)$. -/
theorem linearFormSolutionCount_two_eq_card_divisors {k d : ℕ} {r : ℤ}
    (hd : Squarefree d) (hcop : ∀ p ∈ d.primeFactors, ¬ p ∣ k ∧ ¬ p ∣ r.natAbs) :
    linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) d =
      d.divisors.card := by
  have hpf : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ ¬ p ∣ k ∧ ¬ p ∣ r.natAbs) →
      linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r))
        (∏ p ∈ S, p) = (∏ p ∈ S, p).divisors.card := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons p T hpT ih =>
      intro hST
      have hp_i := hST p (mem_cons_self p T)
      have hT_i : ∀ q ∈ T, q.Prime ∧ ¬ q ∣ k ∧ ¬ q ∣ r.natAbs :=
        fun q hq ↦ hST q (mem_cons_of_mem hq)
      have hcop_pT : p.Coprime (∏ q ∈ T, q) := Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp_i.1 (hT_i q hq).1).mpr fun heq ↦ hpT (heq ▸ hq)
      rw [prod_cons, linearFormSolutionCount_mul_of_coprime _ _ _ hcop_pT,
        linearFormSolutionCount_two_eq_two_of_prime hp_i.1 hp_i.2.1 hp_i.2.2,
        ih hT_i, hcop_pT.card_divisors_mul, hp_i.1.divisors, Finset.card_pair hp_i.1.ne_one.symm]
  have key := hpf d.primeFactors fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, (hcop p hp).1, (hcop p hp).2⟩
  rwa [Nat.prod_primeFactors_of_squarefree hd] at key

/-- Positivity $\rho(p) > 0$ for every prime divisor $p$ of `Nat.twoStepSiftingProd`. -/
theorem linearFormSolutionCount_two_pos_of_dvd {z k p : ℕ} {r : ℤ} (hp : p.Prime)
    (hpP : p ∣ Nat.twoStepSiftingProd k r z) :
    0 < linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) p := by
  rw [linearFormSolutionCount_two_eq_two_of_prime hp
    (Nat.not_dvd_left_of_prime_dvd_twoStepSiftingProd hp hpP)
    (Nat.not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd hp hpP)]; decide

/-- Strict upper bound $\rho(p) < p$ for every prime divisor $p$ of `Nat.twoStepSiftingProd`. -/
theorem linearFormSolutionCount_two_lt_of_dvd {z k p : ℕ} {r : ℤ} (hp : p.Prime)
    (hpP : p ∣ Nat.twoStepSiftingProd k r z) :
    linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) p < p := by
  have hp3 := Nat.three_le_of_prime_dvd_twoStepSiftingProd hp hpP
  rw [linearFormSolutionCount_two_eq_two_of_prime hp
    (Nat.not_dvd_left_of_prime_dvd_twoStepSiftingProd hp hpP)
    (Nat.not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd hp hpP)]; omega

/-- Upper bound $z^2 (1 + \log(2 z))^3$ for the two-step Selberg remainder sum
$\sum_{d_1 \mid P,\, d_1 \le z} \sum_{d_2 \mid P,\, d_2 \le z} \rho(\mathrm{lcm}(d_1, d_2))$
for $z \ge 1$, where $P = P_{k, r}(z)$. -/
theorem sum_divisors_twoStepSiftingProd_lcm_le (k : ℕ) (r : ℤ) {z : ℕ} (hz : 1 ≤ z) :
    (∑ d₁ ∈ (Nat.twoStepSiftingProd k r z).divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∑ d₂ ∈ (Nat.twoStepSiftingProd k r z).divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ)))
          (Fin.cons 0 (fun _ ↦ r)) (d₁.lcm d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 := by
  let P : ℕ := Nat.twoStepSiftingProd k r z
  have hP_sq : Squarefree P := Nat.squarefree_twoStepSiftingProd k r z
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (k : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ r)
  have hpt : ∀ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
      ∀ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
        (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ) ≤
          (d₁.divisors.card : ℝ) * d₂.divisors.card := fun d₁ hd₁ d₂ hd₂ ↦ by
    have hdvd : d₁.lcm d₂ ∣ P := Nat.lcm_dvd
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1)
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1)
    rw [linearFormSolutionCount_two_eq_card_divisors (hP_sq.squarefree_of_dvd hdvd) fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
      exact ⟨Nat.not_dvd_left_of_prime_dvd_twoStepSiftingProd hp_pr hpP,
        Nat.not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd hp_pr hpP⟩]
    have hd1_ne : d₁ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1).ne'
    have hd2_ne : d₂ ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hd₂).1).ne'
    exact_mod_cast (Finset.card_le_card (Nat.divisors_subset_of_dvd (mul_ne_zero hd1_ne hd2_ne)
      (Nat.lcm_dvd_mul d₁ d₂))).trans (Nat.card_divisors_mul_le d₁ d₂)
  have hsum_d : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (d.divisors.card : ℝ)) ≤
      (z : ℝ) * (1 + Real.log (2 * (z : ℝ))) :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩)
      fun _ _ _ ↦ by positivity).trans (Nat.sum_Icc_card_divisors_le hz)
  have h1log : 1 ≤ 1 + Real.log (2 * (z : ℝ)) := by
    linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
  calc (∑ d₁ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
          ∑ d₂ ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z),
            (linearFormSolutionCount 2 a₂ b₂ (d₁.lcm d₂) : ℝ))
      ≤ (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ d ≤ z), (d.divisors.card : ℝ)) ^ 2 := by
        refine (Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum (hpt d₁ hd₁)).trans_eq ?_
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ((z : ℝ) * (1 + Real.log (2 * (z : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d 2
    _ = (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 2 := by ring
    _ ≤ (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1log (by decide)) (sq_nonneg _)

end Int

namespace BoundingSieve

/-- Selberg upper-bound sieve associated to the two linear forms $L_0(n) = n$ and
$L_1(n) = k n + r$, upper cutoff $y$, and sifting product `Nat.twoStepSiftingProd` $k$ $r$ $z$. -/
noncomputable def twoStep (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) : BoundingSieve :=
  Int.linearFormsBoundingSieve 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r))
    y (Nat.twoStepSiftingProd k r z) (Nat.squarefree_twoStepSiftingProd k r z)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_lt_of_dvd hp hpP)

/-- Definitional unfolding of `BoundingSieve.twoStep`. -/
lemma twoStep_def (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) :
    twoStep k r y z =
      Int.linearFormsBoundingSieve 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r))
        y (Nat.twoStepSiftingProd k r z) (Nat.squarefree_twoStepSiftingProd k r z)
        (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_pos_of_dvd hp hpP)
        (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_lt_of_dvd hp hpP) := rfl

/-- Sifting product of `BoundingSieve.twoStep`. -/
@[simp, grind =] lemma twoStep_prodPrimes (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) :
    (twoStep k r y z).prodPrimes = Nat.twoStepSiftingProd k r z := by
  rw [twoStep_def, Int.linearFormsBoundingSieve_prodPrimes]

/-- Total mass of `BoundingSieve.twoStep`. -/
@[simp, grind =] lemma twoStep_totalMass (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) :
    (twoStep k r y z).totalMass = max y 0 := by
  rw [twoStep_def, Int.linearFormsBoundingSieve_totalMass]

/-- Multiplicative local density of `BoundingSieve.twoStep`. -/
@[simp, grind =] lemma twoStep_nu (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) :
    (twoStep k r y z).nu =
      Int.linearFormNu 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r)) := by
  rw [twoStep_def, Int.linearFormsBoundingSieve_nu]

/-- Sifted sum of `BoundingSieve.twoStep`. -/
@[simp, grind =] lemma twoStep_siftedSum (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ) :
    (twoStep k r y z).siftedSum =
      (Int.linearFormsSiftedCount 2 (Fin.cons 1 (fun _ ↦ (k : ℤ))) (Fin.cons 0 (fun _ ↦ r))
        y (Nat.twoStepSiftingProd k r z) : ℝ) := by
  rw [twoStep_def, Int.linearFormsBoundingSieve_siftedSum]

/-- Explicit evaluation of the Selberg term $\prod_{p \mid l} \frac{2 / p}{1 - 2 / p}$ for every
divisor $l \mid P_{k, r}(z)$ in `BoundingSieve.twoStep`. -/
theorem twoStep_selbergTerms_eq (k : ℕ) (r : ℤ) (y : ℝ) (z : ℕ)
    {l : ℕ} (hl : l ∣ Nat.twoStepSiftingProd k r z) :
    (twoStep k r y z).selbergTerms l =
      ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
  have hl_sq : Squarefree l := (Nat.squarefree_twoStepSiftingProd k r z).squarefree_of_dvd hl
  have hl_prod : (∏ p ∈ l.primeFactors, p) = l := Nat.prod_primeFactors_of_squarefree hl_sq
  rw [BoundingSieve.selbergTerms_apply, Finset.prod_mul_distrib]
  have hnu_l : (twoStep k r y z).nu l = ∏ p ∈ l.primeFactors, (2 / (p : ℝ)) := by
    rw [twoStep_nu, Int.linearFormNu_apply, ite_eq_right_iff.mpr (hl_sq.ne_zero · |>.elim),
      Int.linearFormSolutionCount_two_eq_card_divisors hl_sq fun p hp ↦ by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hl
        exact ⟨Nat.not_dvd_left_of_prime_dvd_twoStepSiftingProd hp_pr hpP,
          Nat.not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd hp_pr hpP⟩]
    have hcard_eq : (l.divisors.card : ℝ) = ∏ _p ∈ l.primeFactors, (2 : ℝ) := by
      rw [Nat.card_divisors hl_sq.ne_zero, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have he1 : l.factorization p = 1 := le_antisymm (hl_sq.natFactorization_le_one p)
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hl_sq.ne_zero
          (Nat.dvd_of_mem_primeFactors hp))
      rw [he1]; norm_num
    rw [hcard_eq, show (l : ℝ) = ∏ p ∈ l.primeFactors, (p : ℝ) by
      simpa only [Nat.cast_prod] using (congrArg (Nat.cast : ℕ → ℝ) hl_prod).symm,
      ← Finset.prod_div_distrib]
  have hnu_p : (∏ p ∈ l.primeFactors, (1 - (twoStep k r y z).nu p)⁻¹) =
      ∏ p ∈ l.primeFactors, (1 - 2 / (p : ℝ))⁻¹ := Finset.prod_congr rfl fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hl
    rw [twoStep_nu, Int.linearFormNu_apply, ite_eq_right_iff.mpr (hp_pr.ne_zero · |>.elim),
      Int.linearFormSolutionCount_two_eq_two_of_prime hp_pr
        (Nat.not_dvd_left_of_prime_dvd_twoStepSiftingProd hp_pr hpP)
        (Nat.not_dvd_natAbs_of_prime_dvd_twoStepSiftingProd hp_pr hpP), Nat.cast_ofNat]
  rw [hnu_l, hnu_p]

private lemma prime_mem_of_dvd_prod_pow {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q ^ f q) : p ∈ S := by
  rcases (hp.prime.dvd_finsetProd_iff (fun q ↦ q ^ f q)).mp hdvd with ⟨q, hqS, hpq⟩
  exact (((hS q hqS).dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)).symm ▸ hqS

/-- Quadratic harmonic lower bound $(\log(\lfloor \sqrt{z} \rfloor_+ + 1))^2 \le
(2 k |r| / \varphi(2 k |r|))^2 S(z)$ for `BoundingSieve.twoStep` ($k \ge 1$, $r \ne 0$). -/
theorem log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_twoStep
    {k : ℕ} (hk : 1 ≤ k) {r : ℤ} (hr : r ≠ 0) (y : ℝ) (z : ℕ) :
    (Real.log ((⌊Real.sqrt z⌋₊ : ℝ) + 1)) ^ 2 ≤
      (((2 * k * r.natAbs : ℕ) : ℝ) / (2 * k * r.natAbs).totient) ^ 2 *
        (twoStep k r y z).selbergSum z := by
  let E₀ : ℕ := 2 * k * r.natAbs
  let P : ℕ := Nat.twoStepSiftingProd k r z
  have hP : Squarefree P := Nat.squarefree_twoStepSiftingProd k r z
  have hE₀_pos : 1 ≤ E₀ := Nat.mul_pos (Nat.mul_pos (by decide) hk) (Int.natAbs_pos.mpr hr)
  refine (Nat.log_sqrt_add_one_sq_le_sum_Icc_card_divisors_div z).trans ?_
  let L : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors \ E₀.primeFactors, p
  have hL_info : ∀ m ∈ Icc 1 z, L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) ∧
      ∃ u ∈ (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors),
      ∃ w ∈ (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ (L m).primeFactors),
        m = u * (L m * w) := fun m hm ↦ by
    rcases mem_Icc.mp hm with ⟨hm1, hmz⟩
    have hm_ne0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
    have hsubP : m.primeFactors \ E₀.primeFactors ⊆ P.primeFactors := fun p hp ↦ by
      rcases mem_sdiff.mp hp with ⟨hpm, hpE⟩
      have hp' := Nat.prime_of_mem_primeFactors hpm
      have hp_dvd : p ∣ P := by
        dsimp only [P]; rw [Nat.twoStepSiftingProd_def]
        exact Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp'.one_le,
          (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors hpm)).trans hmz⟩,
          hp', fun hd ↦ hpE (Nat.mem_primeFactors.mpr ⟨hp', hd, Nat.pos_iff_ne_zero.mp hE₀_pos⟩)⟩)
      exact Nat.mem_primeFactors.mpr ⟨hp', hp_dvd, hP.ne_zero⟩
    have hLm_dvd_m : L m ∣ m := (Finset.prod_dvd_prod_of_subset _ _ id Finset.sdiff_subset).trans
      (Nat.prod_primeFactors_dvd m)
    have hLm_mem : L m ∈ P.divisors.filter (fun l : ℕ ↦ l ≤ z) := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id hsubP).trans
        (Nat.prod_primeFactors_dvd P), hP.ne_zero⟩, (Nat.le_of_dvd hm1 hLm_dvd_m).trans hmz⟩
    have hm_fac : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
      Nat.prod_factorization_pow_eq_self hm_ne0
    let u : ℕ := ∏ p ∈ m.primeFactors ∩ E₀.primeFactors, p ^ m.factorization p
    let v : ℕ := ∏ p ∈ m.primeFactors \ E₀.primeFactors, p ^ m.factorization p
    have huv : u * v = m := by
      dsimp only [u, v]
      rw [mul_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter, hm_fac]
    have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at huv; omega
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at huv; omega
    have hLm_dvd_v : L m ∣ v :=
      Finset.prod_dvd_prod_of_dvd id (fun p ↦ p ^ m.factorization p) fun p hp ↦ by
        have hpm := (mem_sdiff.mp hp).1
        exact dvd_pow_self p (Nat.Prime.factorization_pos_of_dvd
          (Nat.prime_of_mem_primeFactors hpm) hm_ne0 (Nat.dvd_of_mem_primeFactors hpm)).ne'
    let w : ℕ := v / L m
    have hvw : L m * w = v := Nat.mul_div_cancel' hLm_dvd_v
    have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hvw; omega
    have hLm_pos : 1 ≤ L m := Nat.pos_of_dvd_of_pos hLm_dvd_v hv_pos
    have hv_le : v ≤ z := (Nat.le_mul_of_pos_left v hu_pos).trans (huv ▸ hmz)
    have hw_le : w ≤ z := (Nat.le_mul_of_pos_left w hLm_pos).trans (hvw ▸ hv_le)
    have hu_pf : u.primeFactors ⊆ E₀.primeFactors := fun p hp ↦ (mem_inter.mp
      (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1)
        m.factorization (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))).2
    have hw_pf : w.primeFactors ⊆ (L m).primeFactors := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, Finset.dvd_prod_of_mem id
        (prime_mem_of_dvd_prod_pow (fun _ hq ↦ Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1)
          m.factorization hp_pr
          ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.div_dvd_of_dvd hLm_dvd_v))),
        Nat.pos_iff_ne_zero.mp hLm_pos⟩
    exact ⟨hLm_mem, u, mem_filter.mpr ⟨mem_Icc.mpr ⟨hu_pos,
      (Nat.le_mul_of_pos_right u hv_pos).trans (huv ▸ hmz)⟩, hu_pf⟩,
      w, mem_filter.mpr ⟨mem_Icc.mpr ⟨hw_pos, hw_le⟩, hw_pf⟩, by rw [hvw, huv]⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm ↦ (hL_info m hm).1),
    BoundingSieve.selbergSum_def, twoStep_prodPrimes, Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_dvd_P : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
  let U_E := (Icc 1 z).filter (fun u : ℕ ↦ u.primeFactors ⊆ E₀.primeFactors)
  let W_l := (Icc 1 z).filter (fun w : ℕ ↦ w.primeFactors ⊆ l.primeFactors)
  have hsub_img : (Icc 1 z).filter (fun m ↦ L m = l) ⊆
      (U_E ×ˢ W_l).image (fun uw : ℕ × ℕ ↦ uw.1 * (l * uw.2)) := fun m hm ↦ by
    rcases mem_filter.mp hm with ⟨hmI, hLm_eq⟩
    rcases (hL_info m hmI).2 with ⟨u, hu, w, hw, hm_eq⟩
    rw [hLm_eq] at hw hm_eq; exact mem_image.mpr ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, hm_eq.symm⟩
  calc (∑ m ∈ (Icc 1 z).filter (fun m ↦ L m = l), (m.divisors.card : ℝ) / (m : ℝ))
      ≤ ∑ uw ∈ U_E ×ˢ W_l,
          (((uw.1 * (l * uw.2)).divisors.card : ℝ) / ((uw.1 * (l * uw.2) : ℕ) : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ by positivity).trans
          (Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity)
    _ ≤ ∑ uw ∈ U_E ×ˢ W_l, (((uw.1.divisors.card : ℝ) / uw.1) *
          (((l * uw.2).divisors.card : ℝ) / ((l * uw.2 : ℕ) : ℝ))) :=
        Finset.sum_le_sum fun ⟨u, w⟩ _ ↦ by
          have hcard : ((u * (l * w)).divisors.card : ℝ) ≤
              (u.divisors.card : ℝ) * (l * w).divisors.card := by
            exact_mod_cast Nat.card_divisors_mul_le u (l * w)
          rw [Nat.cast_mul, ← mul_div_mul_comm]
          exact div_le_div_of_nonneg_right hcard (by positivity)
    _ = (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) *
          (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) := by
        rw [Finset.sum_product]; simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * (twoStep k r y z).selbergTerms l := by
        have h1 : (∑ u ∈ U_E, (u.divisors.card : ℝ) / (u : ℝ)) ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
          (Nat.sum_divisors_card_div_primeFactors_subset_le
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) z).trans_eq
            (Nat.prod_primeFactors_inv_one_sub_inv_sq_eq_div_totient_sq hE₀_pos)
        have h2 : (∑ w ∈ W_l, ((l * w).divisors.card : ℝ) / ((l * w : ℕ) : ℝ)) ≤
            ∏ p ∈ l.primeFactors, ((2 / (p : ℝ)) * (1 - 2 / (p : ℝ))⁻¹) := by
          have hsub := Nat.sum_divisors_card_div_mul_primeFactors_subset_le (T := l.primeFactors)
            (fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp,
              Nat.three_le_of_prime_dvd_twoStepSiftingProd (Nat.prime_of_mem_primeFactors hp)
                ((Nat.dvd_of_mem_primeFactors hp).trans hl_dvd_P)⟩) z
          rwa [Nat.prod_primeFactors_of_squarefree (hP.squarefree_of_dvd hl_dvd_P)] at hsub
        rw [twoStep_selbergTerms_eq k r y z hl_dvd_P]
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

end BoundingSieve

namespace Nat

private lemma one_le_totient_ratio_sq {q : ℕ} (hq : 1 ≤ q) : 1 ≤ ((q : ℝ) / q.totient) ^ 2 :=
  one_le_pow₀ ((one_le_div (by exact_mod_cast Nat.totient_pos.mpr hq)).mpr
    (by exact_mod_cast Nat.totient_le q))

/-- Explicit unconditional Brun–Selberg two-step prime bound: for every $k \ge 1$, every nonzero
$r \in \mathbb{Z}$, and every real $y \ge 3$,
$\pi_{k, r}(y) \le 2^{16} \left(\frac{2 k |r|}{\varphi(2 k |r|)}\right)^2 \frac{y}{(\log y)^2}$. -/
theorem twoStepPrimeCount_le {k : ℕ} (hk : 1 ≤ k) {r : ℤ} (hr : r ≠ 0) {y : ℝ} (hy : 3 ≤ y) :
    (twoStepPrimeCount k r y : ℝ) ≤
      (2 : ℝ) ^ 16 * (((2 * k * r.natAbs : ℕ) : ℝ) / (2 * k * r.natAbs).totient) ^ 2 *
        (y / (Real.log y) ^ 2) := by
  have hy_pos : 0 < y := by linarith
  have hlog1 : 1 ≤ Real.log y :=
    (Real.le_log_iff_exp_le hy_pos).mpr (Real.exp_one_lt_three.le.trans hy)
  have hlog_pos : 0 < Real.log y := by linarith
  let E₀ : ℕ := 2 * k * r.natAbs
  have hphi_ge1 : 1 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    one_le_totient_ratio_sq (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Int.natAbs_pos.mpr hr))
  let R : ℝ := y ^ (1 / 4 : ℝ)
  have hR1 : 1 < R := Real.one_lt_rpow (by linarith) (by norm_num)
  let z : ℕ := ⌊R⌋₊
  have hz1 : 1 ≤ z := Nat.le_floor (by exact_mod_cast hR1.le)
  have hz_le_R : (z : ℝ) ≤ R := Nat.floor_le (by positivity)
  let z₀ : ℕ := ⌊Real.sqrt z⌋₊
  have hlog_z₀ : Real.log y / 8 ≤ Real.log ((z₀ : ℝ) + 1) := by
    have hm := _root_.mul_self_lt_mul_self (Real.sqrt_nonneg z) (Nat.lt_floor_add_one (Real.sqrt z))
    rw [Real.mul_self_sqrt (Nat.cast_nonneg z), ← sq] at hm
    have hz_lt_sq : z < (z₀ + 1) ^ 2 := by exact_mod_cast hm
    have hz1_le : (z : ℝ) + 1 ≤ ((z₀ : ℝ) + 1) ^ 2 := by exact_mod_cast hz_lt_sq
    have hlog_R := Real.log_lt_log (by positivity) ((Nat.lt_floor_add_one R).trans_le hz1_le)
    dsimp only [R] at hlog_R; rw [Real.log_rpow hy_pos, Real.log_pow, Nat.cast_ofNat] at hlog_R
    linarith only [hlog_R]
  let P : ℕ := twoStepSiftingProd k r z
  let a₂ : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (k : ℤ))
  let b₂ : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ r)
  let s := BoundingSieve.twoStep k r y z
  have hS_pos : 0 < s.selbergSum z := lt_of_lt_of_le zero_lt_one (s.one_le_selbergSum hz1)
  have hmain : y / s.selbergSum z ≤ 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    have h1 : (Real.log y) ^ 2 / 64 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z :=
      ((show (Real.log y) ^ 2 / 64 = (Real.log y / 8) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) hlog_z₀ 2)).trans
        (BoundingSieve.log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_twoStep hk hr y z)
    rw [div_le_iff₀ hS_pos]
    calc y = (64 * y / (Real.log y) ^ 2) * ((Real.log y) ^ 2 / 64) := by field_simp
      _ ≤ (64 * y / (Real.log y) ^ 2) * (((E₀ : ℝ) / E₀.totient) ^ 2 * s.selbergSum z) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 64 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) * s.selbergSum z := by ring
  have herr : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
      38400 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    have hz_sq_sqrt : (z : ℝ) ^ 2 ≤ Real.sqrt y :=
      (pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_R 2).trans_eq <| by
        dsimp only [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le, Real.sqrt_eq_rpow]
        norm_num
    have hz_sqrt : (z : ℝ) ≤ Real.sqrt y :=
      (le_self_pow₀ (by exact_mod_cast hz1 : (1 : ℝ) ≤ z) (by decide)).trans hz_sq_sqrt
    have hlog_2z : 1 + Real.log (2 * (z : ℝ)) ≤ 2 * Real.log y := by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : z ≠ 0))]
      have hlogz : Real.log z ≤ Real.log y / 4 :=
        (Real.log_le_log (by exact_mod_cast hz1) hz_le_R).trans_eq <| by
          dsimp only [R]; rw [Real.log_rpow hy_pos]; ring
      linarith [Real.log_two_lt_d9]
    have h1log_nn : 0 ≤ 1 + Real.log (2 * (z : ℝ)) := by
      linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * z) : (1 : ℝ) ≤ 2 * z)]
    have hpoly : 2 * (z : ℝ) + (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
        10 * Real.sqrt y * (Real.log y) ^ 3 := by
      have ht2 : (z : ℝ) ^ 2 * (1 + Real.log (2 * (z : ℝ))) ^ 3 ≤
          Real.sqrt y * (8 * (Real.log y) ^ 3) :=
        mul_le_mul hz_sq_sqrt ((pow_le_pow_left₀ h1log_nn hlog_2z 3).trans_eq (by ring))
          (pow_nonneg h1log_nn 3) (Real.sqrt_nonneg y)
      have ht1 : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * (Real.log y) ^ 3 :=
        (by linarith only [hz_sqrt] : 2 * (z : ℝ) ≤ 2 * Real.sqrt y * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by positivity))
      linarith only [ht1, ht2]
    have hexp5 : (Real.log y) ^ 5 ≤ 3840 * Real.sqrt y := by
      have h1 := Real.pow_div_factorial_le_exp (Real.log y / 2) (by positivity) 5
      rw [show Real.exp (Real.log y / 2) = Real.sqrt y by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]; congr 1; ring,
        div_pow, show (5 : ℕ).factorial = 120 by decide, Nat.cast_ofNat] at h1
      linarith [(div_le_iff₀ (by norm_num)).mp ((div_le_iff₀ (by norm_num)).mp h1)]
    have hy_bound : 10 * Real.sqrt y * (Real.log y) ^ 3 ≤ 38400 * (y / (Real.log y) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (pow_pos hlog_pos 2)]
      calc 10 * Real.sqrt y * (Real.log y) ^ 3 * (Real.log y) ^ 2
          = 10 * Real.sqrt y * (Real.log y) ^ 5 := by ring
        _ ≤ 10 * Real.sqrt y * (3840 * Real.sqrt y) :=
            mul_le_mul_of_nonneg_left hexp5 (by positivity)
        _ = 38400 * (Real.sqrt y * Real.sqrt y) := by ring
        _ = 38400 * y := by rw [Real.mul_self_sqrt hy_pos.le]
    exact (hpoly.trans hy_bound).trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_ge1 (by norm_num : (0 : ℝ) ≤ 38400))
        (by positivity : 0 ≤ y / (Real.log y) ^ 2))
  have hsift := Int.linearFormsSiftedCount_le_div_selbergSum_add 2 a₂ b₂ y P
    (squarefree_twoStepSiftingProd k r z)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_pos_of_dvd hp hpP)
    (fun _ hp hpP ↦ Int.linearFormSolutionCount_two_lt_of_dvd hp hpP) hz1
  rw [max_eq_left hy_pos.le, ← BoundingSieve.twoStep_def] at hsift
  have hred : (twoStepPrimeCount k r y : ℝ) ≤
      2 * (z : ℝ) + (Int.linearFormsSiftedCount 2 a₂ b₂ y P : ℝ) := by
    have ha_ne : ∀ i : Fin 2, a₂ i ≠ 0 := by
      dsimp only [a₂]; rw [Fin.forall_fin_two]
      exact ⟨one_ne_zero, Int.ofNat_ne_zero.mpr (by omega)⟩
    have hdvd_le : ∀ p : ℕ, p.Prime → p ∣ P → p ≤ z := fun p hp hpP ↦ by
      dsimp only [P] at hpP; rw [twoStepSiftingProd_def] at hpP
      rcases (hp.prime.dvd_finsetProd_iff id).mp hpP with ⟨q, hqS, hpq⟩
      exact (((mem_filter.mp hqS).2.1.dvd_iff_eq hp.ne_one).mp hpq).symm ▸
        (mem_Icc.mp (mem_filter.mp hqS).1).2
    exact_mod_cast (twoStepPrimeCount_le_linearFormsPrimeCount k r y).trans
      (Int.linearFormsPrimeCount_le_mul_add_siftedCount_of_dvd_le 2 ha_ne y hdvd_le)
  have hrem_sum := Int.sum_divisors_twoStepSiftingProd_lcm_le k r hz1
  have hcomb : (twoStepPrimeCount k r y : ℝ) ≤
      (64 + 38400) * ((E₀ : ℝ) / E₀.totient) ^ 2 * (y / (Real.log y) ^ 2) := by
    dsimp only [s] at hmain; linarith only [hred, hsift, hmain, hrem_sum, herr]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (64 + 38400 : ℝ) ≤ 2 ^ 16) (by positivity))
    (by positivity))

/-- Dyadic reciprocal-square bound $\sum_{j=0}^{J-1} (\log T + j \log 2)^{-2} \le 4 / \log T$
for $T \ge 3$. -/
theorem sum_range_one_div_log_add_mul_log_two_sq_le {T : ℝ} (hT : 3 ≤ T) (J : ℕ) :
    (∑ j ∈ range J, 1 / (Real.log T + (j : ℝ) * Real.log 2) ^ 2) ≤ 4 / Real.log T := by
  have hlogT1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hT)
  have hlogT_pos : 0 < Real.log T := by linarith
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  let u : ℕ → ℝ := fun j ↦ Real.log T + (j : ℝ) * Real.log 2
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j ↦ by dsimp only [u]; positivity
  have htele : ∀ K : ℕ, (∑ j ∈ range K, 1 / (u (j + 1)) ^ 2) ≤
      (1 / Real.log 2) * (1 / Real.log T - 1 / u K) := fun K ↦ by
    induction K with
    | zero => simp [u]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hum : 0 < u m := hu_pos m; have hum1 : 0 < u (m + 1) := hu_pos (m + 1)
      have hdiff : u (m + 1) - u m = Real.log 2 := by dsimp only [u]; push_cast; ring
      have hle_u : u m ≤ u (m + 1) := by linarith
      have hstep : 1 / (u (m + 1)) ^ 2 ≤ (1 / Real.log 2) * (1 / u m - 1 / u (m + 1)) := by
        rw [show (1 / Real.log 2) * (1 / u m - 1 / u (m + 1)) = 1 / (u m * u (m + 1)) by
          have := hlog2_pos.ne'; have := hum.ne'; have := hum1.ne'; field_simp; linarith [hdiff]]
        exact one_div_le_one_div_of_le (mul_pos hum hum1) (by nlinarith only [hum1, hle_u])
      linarith only [ih, hstep]
  rcases J with _ | m
  · rw [Finset.range_zero, Finset.sum_empty]; positivity
  · rw [Finset.sum_range_succ']
    have h0 : 1 / (u 0) ^ 2 ≤ 1 / Real.log T := by
      dsimp only [u]; simp only [Nat.cast_zero, zero_mul, add_zero]
      exact one_div_le_one_div_of_le hlogT_pos (le_self_pow₀ hlogT1 (by decide))
    have htail : (∑ j ∈ range m, 1 / (u (j + 1)) ^ 2) ≤ 2 / Real.log T :=
      (htele m).trans <| by
        have h1 : 1 / Real.log T - 1 / u m ≤ 1 / Real.log T :=
          sub_le_self _ (by have := hu_pos m; positivity)
        have h2 : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
        have hle_Tu : Real.log T ≤ u m := le_add_of_nonneg_right (by positivity)
        exact (mul_le_mul h2 h1 (sub_nonneg.mpr (one_div_le_one_div_of_le hlogT_pos hle_Tu))
          (by norm_num)).trans_eq (by ring)
    have hsum3 : 1 / Real.log T + 2 / Real.log T ≤ 4 / Real.log T := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hlogT_pos.le
    dsimp only [u] at h0 htail; linarith only [h0, htail, hsum3]

/-- Quantitative $O(1 / \log T)$ reciprocal tail bound for $(k, r)$-two-step primes over
$(\lfloor T \rfloor_+, \lfloor y \rfloor_+]$ when $k \ge 1$, $r \ne 0$, and $T \ge 3$. -/
theorem sum_Ioc_twoStepPrime_inv_le {k : ℕ} (hk : 1 ≤ k) {r : ℤ} (hr : r ≠ 0)
    {T : ℝ} (hT : 3 ≤ T) (y : ℝ) :
    (∑ p ∈ (Ioc ⌊T⌋₊ ⌊y⌋₊).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ 19 * (((2 * k * r.natAbs : ℕ) : ℝ) / (2 * k * r.natAbs).totient) ^ 2 /
        Real.log T := by
  let E₀ : ℕ := 2 * k * r.natAbs
  let T₀ : ℕ := ⌊T⌋₊
  let Y₀ : ℕ := ⌊y⌋₊
  have hT₀3 : 3 ≤ T₀ := Nat.le_floor hT
  have hT₀_pos : 1 ≤ T₀ := by omega
  have hlogT1 : 1 ≤ Real.log T :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hT)
  have hT_lt_2T0 : T < 2 * (T₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one T, (by exact_mod_cast hT₀3 : (3 : ℝ) ≤ T₀)]
  let J : ℕ := Nat.log 2 Y₀ + 1
  let D : ℕ → ℕ := fun j ↦ T₀ * 2 ^ j
  let E : ℕ → ℕ := fun j ↦ min Y₀ (T₀ * 2 ^ (j + 1))
  have hcover : (Ioc T₀ Y₀).filter (IsTwoStepPrime k r) ⊆
      (range J).biUnion (fun j ↦ (Ioc (D j) (E j)).filter (IsTwoStepPrime k r)) := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hI, h2p⟩
    rcases mem_Ioc.mp hI with ⟨hp1, hp2⟩
    let q : ℕ := (p - 1) / T₀
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hT₀_pos).mpr (by omega)
    let j : ℕ := Nat.log 2 q
    have hj_lt : j < J :=
      Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.div_le_self _ _).trans (by omega)))
    have hDj : D j < p := by
      have hm : T₀ * 2 ^ j ≤ p - 1 :=
        (Nat.mul_le_mul_left T₀ (Nat.pow_log_le_self 2 (by omega))).trans
          (Nat.mul_div_le (p - 1) T₀)
      dsimp only [D]; omega
    have hEj : p ≤ E j := le_min hp2 <| by
      have hdiv : T₀ * q + (p - 1) % T₀ = p - 1 := Nat.div_add_mod (p - 1) T₀
      have hmod : (p - 1) % T₀ < T₀ := Nat.mod_lt (p - 1) hT₀_pos
      have hm : T₀ * q + T₀ ≤ T₀ * 2 ^ (j + 1) := by
        simpa [mul_add] using Nat.mul_le_mul_left T₀ (Nat.lt_pow_succ_log_self (by decide) q)
      omega
    exact mem_biUnion.mpr ⟨j, mem_range.mpr hj_lt, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hDj, hEj⟩, h2p⟩⟩
  have hdisj_lt : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
      Disjoint ((Ioc (D j₁) (E j₁)).filter (IsTwoStepPrime k r))
        ((Ioc (D j₂) (E j₂)).filter (IsTwoStepPrime k r)) := fun {j₁ j₂} hlt ↦
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have hp_le : p ≤ T₀ * 2 ^ (j₁ + 1) :=
        (mem_Ioc.mp (mem_filter.mp h1).1).2.trans (min_le_right _ _)
      have hp_gt : T₀ * 2 ^ j₂ < p := (mem_Ioc.mp (mem_filter.mp h2).1).1
      have hpow : T₀ * 2 ^ (j₁ + 1) ≤ T₀ * 2 ^ j₂ :=
        Nat.mul_le_mul_left T₀ (Nat.pow_le_pow_right (by decide : 0 < 2) hlt)
      omega
  have hdisj : Set.PairwiseDisjoint (↑(range J))
      (fun j ↦ (Ioc (D j) (E j)).filter (IsTwoStepPrime k r)) := fun j₁ _ j₂ _ hne ↦
    (lt_trichotomy j₁ j₂).elim hdisj_lt fun h ↦ h.elim (fun he ↦ (hne he).elim)
      fun hgt ↦ (hdisj_lt hgt).symm
  let u : ℕ → ℝ := fun j ↦ Real.log T + (j : ℝ) * Real.log 2
  have hu_pos : ∀ j : ℕ, 0 < u j := fun j ↦ by
    dsimp only [u]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hshell : ∀ j : ℕ, (∑ p ∈ (Ioc (D j) (E j)).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ 17 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (1 / (u j) ^ 2) := fun j ↦ by
    have hDj_pos : (0 : ℝ) < D j := by
      dsimp only [D]; exact_mod_cast Nat.mul_pos hT₀_pos (by positivity)
    let Uj : ℕ := T₀ * 2 ^ (j + 1)
    have hUj3 : 3 ≤ (Uj : ℝ) := by
      exact_mod_cast le_trans hT₀3 (Nat.le_mul_of_pos_right _ (by positivity))
    have hUj_gt : T * (2 : ℝ) ^ j < Uj := by
      dsimp only [Uj]; push_cast
      exact (mul_lt_mul_of_pos_right hT_lt_2T0 (by positivity)).trans_eq (by ring)
    have hlog_Uj : u j ≤ Real.log Uj := by
      have h1 := Real.log_le_log (by positivity) hUj_gt.le
      rwa [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
    have hcard_le : (((Ioc (D j) (E j)).filter (IsTwoStepPrime k r)).card : ℝ) ≤
        (twoStepPrimeCount k r (Uj : ℝ) : ℝ) := by
      rw [twoStepPrimeCount_def, Nat.floor_natCast]
      exact_mod_cast Finset.card_le_card fun p hp ↦ by
        rcases mem_filter.mp hp with ⟨hI, h2p⟩
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hI).1; omega,
          (mem_Ioc.mp hI).2.trans (min_le_right _ _)⟩, h2p⟩
    calc (∑ p ∈ (Ioc (D j) (E j)).filter (IsTwoStepPrime k r), (1 / (p : ℝ)))
        ≤ (((Ioc (D j) (E j)).filter (IsTwoStepPrime k r)).card : ℝ) * (1 / (D j : ℝ)) :=
          (Finset.sum_le_sum fun p hp ↦ one_div_le_one_div_of_le hDj_pos
            (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)).trans_eq (by simp)
      _ ≤ ((2 : ℝ) ^ 16 * ((E₀ : ℝ) / E₀.totient) ^ 2 * ((Uj : ℝ) / (Real.log Uj) ^ 2)) *
            (1 / (D j : ℝ)) :=
          mul_le_mul_of_nonneg_right (hcard_le.trans (twoStepPrimeCount_le hk hr hUj3))
            (by positivity)
      _ = (2 : ℝ) ^ 17 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (1 / (Real.log Uj) ^ 2) := by
          rw [show (Uj : ℝ) = 2 * (D j : ℝ) by dsimp only [Uj, D]; push_cast; ring]; field_simp
      _ ≤ (2 : ℝ) ^ 17 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (1 / (u j) ^ 2) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos (hu_pos j) 2)
            (pow_le_pow_left₀ (hu_pos j).le hlog_Uj 2)) (by positivity)
  calc (∑ p ∈ (Ioc T₀ Y₀).filter (IsTwoStepPrime k r), (1 / (p : ℝ)))
      ≤ ∑ j ∈ range J, ∑ p ∈ (Ioc (D j) (E j)).filter (IsTwoStepPrime k r), (1 / (p : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans_eq
          (Finset.sum_biUnion hdisj)
    _ ≤ (2 : ℝ) ^ 17 * ((E₀ : ℝ) / E₀.totient) ^ 2 * ∑ j ∈ range J, (1 / (u j) ^ 2) :=
        (Finset.sum_le_sum fun j _ ↦ hshell j).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ 17 * ((E₀ : ℝ) / E₀.totient) ^ 2 * (4 / Real.log T) :=
        mul_le_mul_of_nonneg_left (sum_range_one_div_log_add_mul_log_two_sq_le hT J) (by positivity)
    _ = (2 : ℝ) ^ 19 * ((E₀ : ℝ) / E₀.totient) ^ 2 / Real.log T := by ring

/-- Uniform partial-sum bound for $(k, r)$-two-step prime reciprocals up to $y$ when $k \ge 1$ and
$r \ne 0$. -/
theorem sum_Ioc_zero_twoStepPrime_inv_le {k : ℕ} (hk : 1 ≤ k) {r : ℤ} (hr : r ≠ 0) (y : ℝ) :
    (∑ p ∈ (Ioc 0 ⌊y⌋₊).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) ≤
      ((2 : ℝ) ^ 19 + 1) * (((2 * k * r.natAbs : ℕ) : ℝ) / (2 * k * r.natAbs).totient) ^ 2 := by
  let E₀ : ℕ := 2 * k * r.natAbs
  have hphi_ge1 : 1 ≤ ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    one_le_totient_ratio_sq (Nat.mul_pos (Nat.mul_pos (by decide) hk) (Int.natAbs_pos.mpr hr))
  let y' : ℝ := max y 3
  have hfl3 : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  have hsub_y : (Ioc 0 ⌊y⌋₊).filter (IsTwoStepPrime k r) ⊆
      (Ioc 0 3).filter (IsTwoStepPrime k r) ∪
        (Ioc ⌊(3 : ℝ)⌋₊ ⌊y'⌋₊).filter (IsTwoStepPrime k r) := fun p hp ↦ by
    rcases mem_filter.mp hp with ⟨hI, h2p⟩
    rcases mem_Ioc.mp hI with ⟨hp0, hpy⟩
    by_cases hp3 : p ≤ 3
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp0, hp3⟩, h2p⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by rw [hfl3]; omega, hpy.trans (Nat.floor_mono (le_max_left y 3))⟩, h2p⟩))
  have hhead : (∑ p ∈ (Ioc 0 3).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) ≤ 1 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := {2, 3}) (fun p hp ↦ ?_)
      fun _ _ _ ↦ by positivity).trans (by norm_num)
    have hp2 := (mem_filter.mp hp).2.1.two_le; have hp3 := (mem_Ioc.mp (mem_filter.mp hp).1).2
    simp only [mem_insert, mem_singleton]; omega
  have htail : (∑ p ∈ (Ioc ⌊(3 : ℝ)⌋₊ ⌊y'⌋₊).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) ≤
      (2 : ℝ) ^ 19 * ((E₀ : ℝ) / E₀.totient) ^ 2 :=
    (sum_Ioc_twoStepPrime_inv_le hk hr le_rfl y').trans (_root_.div_le_self (by positivity)
      ((Real.le_log_iff_exp_le (by norm_num)).mpr Real.exp_one_lt_three.le))
  have hdisj : Disjoint ((Ioc 0 3).filter (IsTwoStepPrime k r))
      ((Ioc ⌊(3 : ℝ)⌋₊ ⌊y'⌋₊).filter (IsTwoStepPrime k r)) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (mem_Ioc.mp (mem_filter.mp h1).1).2
      have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
  calc (∑ p ∈ (Ioc 0 ⌊y⌋₊).filter (IsTwoStepPrime k r), (1 / (p : ℝ)))
      ≤ (∑ p ∈ (Ioc 0 3).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) +
          (∑ p ∈ (Ioc ⌊(3 : ℝ)⌋₊ ⌊y'⌋₊).filter (IsTwoStepPrime k r), (1 / (p : ℝ))) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_y fun _ _ _ ↦ by positivity).trans_eq
          (Finset.sum_union hdisj)
    _ ≤ 1 + (2 : ℝ) ^ 19 * ((E₀ : ℝ) / E₀.totient) ^ 2 := _root_.add_le_add hhead htail
    _ ≤ ((2 : ℝ) ^ 19 + 1) * ((E₀ : ℝ) / E₀.totient) ^ 2 := by linarith only [hphi_ge1]

/-- Brun's convergent series theorem for two-step primes: for every $k \ge 1$ and nonzero
$r \in \mathbb{Z}$, the reciprocal series over $(k, r)$-two-step primes is summable. -/
theorem summable_twoStepPrime_inv {k : ℕ} (hk : 1 ≤ k) {r : ℤ} (hr : r ≠ 0) :
    Summable (fun p : ℕ ↦ if IsTwoStepPrime k r p then 1 / (p : ℝ) else 0) := by
  refine summable_of_sum_le
    (c := ((2 : ℝ) ^ 19 + 1) * (((2 * k * r.natAbs : ℕ) : ℝ) / (2 * k * r.natAbs).totient) ^ 2)
    (fun p ↦ by split_ifs <;> positivity) fun s ↦ ?_
  let M : ℕ := s.sup id
  have hsub : s.filter (IsTwoStepPrime k r) ⊆ (Ioc 0 ⌊(M : ℝ)⌋₊).filter (IsTwoStepPrime k r) := by
    rw [Nat.floor_natCast]; intro p hp
    rcases mem_filter.mp hp with ⟨hps, h2p⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2p.1.pos, Finset.le_sup (f := id) hps⟩, h2p⟩
  rw [← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_Ioc_zero_twoStepPrime_inv_le hk hr (M : ℝ))

end Nat
