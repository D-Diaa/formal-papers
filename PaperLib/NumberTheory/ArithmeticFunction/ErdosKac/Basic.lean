module

public import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Foundations for Central Moments of Distinct Prime Factors

Provides the measure-theoretic, combinatorial, and Chinese Remainder foundations for the
Granville--Soundararajan moment method on $\omega(n) = \mathrm{cardDistinctFactors}(n)$:

1. **Uniform counting measure on $\{1, \dots, N\}$**: `PaperLib.Nat.posIcc`,
   `PaperLib.Nat.uniformIccMeasure`, probability measure instance, real mass formula, and
   Bochner integral identity.
2. **Prime-cutoff distinct prime factor counting and centered indicators**:
   `PaperLib.ArithmeticFunction.cardDistinctFactorsLE`, deterministic prime-tail bound for
   $\omega(n) - \omega_z(n)$ at cutoff $z = N^{1 / (3 k)}$, and
   `PaperLib.ArithmeticFunction.centeredPrimeIndicator`.
3. **Chinese Remainder residue-block expectation identity**: multiplicative expectation identity
   for periodic functions modulo distinct primes, `PaperLib.ArithmeticFunction.localPrimeMoment`,
   and block-averaging discrepancy bounds on $\{1, \dots, N\}$.
4. **Inductive pairing bounds**: double-factorial identities and upper/lower pairing bounds on
   `PaperLib.ArithmeticFunction.pairTuples`.

## Main definitions

- `PaperLib.Nat.posIcc`, `PaperLib.Nat.uniformIccMeasure`,
  `PaperLib.Nat.instIsProbabilityMeasureUniformIccMeasure`
- `PaperLib.ArithmeticFunction.cardDistinctFactorsLE`,
  `PaperLib.ArithmeticFunction.centeredPrimeIndicator`,
  `PaperLib.ArithmeticFunction.localPrimeMoment`
- `PaperLib.ArithmeticFunction.tupleMult`, `PaperLib.ArithmeticFunction.pairTuples`

## Main results

- `PaperLib.Nat.measureReal_uniformIccMeasure`, `PaperLib.Nat.integral_uniformIccMeasure`
- `PaperLib.ArithmeticFunction.cardDistinctFactorsLE_le_cardDistinctFactors`,
  `PaperLib.ArithmeticFunction.cardDistinctFactors_sub_cardDistinctFactorsLE_bounds`,
  `PaperLib.ArithmeticFunction.centeredPrimeIndicator_add_self`,
  `PaperLib.ArithmeticFunction.abs_centeredPrimeIndicator_le_one`,
  `PaperLib.ArithmeticFunction.cardDistinctFactorsLE_sub_sum_inv_eq`
- `PaperLib.ArithmeticFunction.sum_range_prod_periodic_eq`,
  `PaperLib.ArithmeticFunction.abs_localPrimeMoment_le_two_div`,
  `PaperLib.ArithmeticFunction.abs_avg_prod_centeredPrimeIndicator_sub_le`
- `PaperLib.ArithmeticFunction.doubleFactorial_two_mul_sub_one_eq_div`,
  `PaperLib.ArithmeticFunction.sum_pairTuples_prod_le`,
  `PaperLib.ArithmeticFunction.le_sum_pairTuples_prod`

## References

- A. Granville and K. Soundararajan, *Sieving and the Erdős--Kac theorem*, in Equidistribution
  in Number Theory, An Introduction, NATO Sci. Ser. II Math. Phys. Chem., vol. 237, Springer,
  2007, pp. 15--27.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Nat

/-! ### Part 1: Uniform counting measure on `{1, ..., N}` -/

namespace PaperLib.Nat

/-- Nonempty integer interval `{1, ..., max N 1}` supporting the uniform counting measure on
`{1, ..., N}` for positive `N` and `{1}` at `N = 0`. -/
@[expose] def posIcc (N : ℕ) : Finset ℕ := Finset.Icc 1 (max N 1)

/-- Definitional unfolding of `PaperLib.Nat.posIcc`. -/
lemma posIcc_def (N : ℕ) : posIcc N = Finset.Icc 1 (max N 1) := rfl

@[simp, grind =]
lemma mem_posIcc {N n : ℕ} : n ∈ posIcc N ↔ 1 ≤ n ∧ n ≤ max N 1 := by
  rw [posIcc_def, Finset.mem_Icc]

@[simp, grind =]
lemma posIcc_of_pos {N : ℕ} (hN : 1 ≤ N) : posIcc N = Finset.Icc 1 N := by
  rw [posIcc_def, max_eq_left hN]

@[simp]
lemma nonempty_posIcc (N : ℕ) : (posIcc N).Nonempty :=
  ⟨1, mem_posIcc.mpr ⟨le_rfl, le_max_right N 1⟩⟩

@[simp, grind =]
lemma card_posIcc (N : ℕ) : (posIcc N).card = max N 1 := by
  rw [posIcc_def, Nat.card_Icc, Nat.add_sub_cancel]

@[simp, grind =]
lemma posIcc_zero : posIcc 0 = {1} := by simp [posIcc_def]

/-- Uniform counting probability measure on `{1, ..., max N 1}` (agreeing with the uniform
measure on `{1, ..., N}` for all `1 ≤ N`). -/
noncomputable def uniformIccMeasure (N : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (posIcc N)

/-- Definitional unfolding of `PaperLib.Nat.uniformIccMeasure`. -/
lemma uniformIccMeasure_def (N : ℕ) :
    uniformIccMeasure N = Measure.uniformOfFinset (posIcc N) := by rfl

/-- Identification of `PaperLib.Nat.uniformIccMeasure` with `ProbabilityTheory.uniformOn`. -/
lemma uniformIccMeasure_eq_uniformOn (N : ℕ) :
    uniformIccMeasure N = uniformOn (posIcc N : Set ℕ) :=
  (Finset.uniformOn_coe_finset_eq_uniformOfFinset (posIcc N)).symm

/-- `PaperLib.Nat.uniformIccMeasure N` is a probability measure for every `N : ℕ`. -/
instance instIsProbabilityMeasureUniformIccMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformIccMeasure N) := by
  rw [uniformIccMeasure_eq_uniformOn]
  exact isProbabilityMeasure_uniformOn (posIcc N).finite_toSet (nonempty_posIcc N)

@[simp, grind =]
lemma measureReal_uniformIccMeasure_singleton {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (uniformIccMeasure N).real {n} = if n ∈ Finset.Icc 1 N then (N : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, uniformIccMeasure_def, Measure.uniformOfFinset_apply_singleton,
    posIcc_of_pos hN, Nat.card_Icc, Nat.add_sub_cancel]
  split_ifs <;> simp

/-- Real measure of a decidable subset under `PaperLib.Nat.uniformIccMeasure N` for `1 ≤ N`. -/
theorem measureReal_uniformIccMeasure {N : ℕ} (hN : 1 ≤ N) (S : Set ℕ)
    [DecidablePred (· ∈ S)] :
    (uniformIccMeasure N).real S = (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ) := by
  classical
  rw [measureReal_def, uniformIccMeasure_def, Measure.uniformOfFinset_apply, posIcc_of_pos hN,
    Nat.card_Icc, Nat.add_sub_cancel, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  congr

/-- Bochner integral against `PaperLib.Nat.uniformIccMeasure N` equals the normalized sum over
`1 ≤ n ≤ N` for all `1 ≤ N`. -/
theorem integral_uniformIccMeasure {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) :
    ∫ n, f n ∂(uniformIccMeasure N) = (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [uniformIccMeasure_eq_uniformOn, Finset.integral_uniformOn_finset, posIcc_of_pos hN,
    Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

/-- Concrete evaluation witness `PaperLib.Nat.posIcc 3 = {1, 2, 3}`. -/
theorem posIcc_three : posIcc 3 = {1, 2, 3} := by decide

end PaperLib.Nat

/-! ### Part 2: Prime-cutoff distinct prime factors and centered indicators -/

open ArithmeticFunction

namespace PaperLib.ArithmeticFunction

/-- Number of distinct prime factors `p ≤ z` dividing `n` (with `0 ↦ 0`). -/
noncomputable def cardDistinctFactorsLE (z : ℝ) : ArithmeticFunction ℕ :=
  cardDistinctFactorsIn {p : ℕ | (p : ℝ) ≤ z}

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.cardDistinctFactorsLE`. -/
lemma cardDistinctFactorsLE_def (z : ℝ) :
    cardDistinctFactorsLE z = cardDistinctFactorsIn {p : ℕ | (p : ℝ) ≤ z} := by rfl

@[simp, grind =]
lemma cardDistinctFactorsLE_apply (z : ℝ) (n : ℕ) :
    cardDistinctFactorsLE z n = (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card := by
  classical
  rw [cardDistinctFactorsLE_def, cardDistinctFactorsIn_eq_card_filter]
  congr 1

@[grind =]
lemma cardDistinctFactorsLE_zero (z : ℝ) : cardDistinctFactorsLE z 0 = 0 := by simp

@[grind =]
lemma cardDistinctFactorsLE_one (z : ℝ) : cardDistinctFactorsLE z 1 = 0 := by simp

/-- Upper bound `cardDistinctFactorsLE z n ≤ cardDistinctFactors n`. -/
theorem cardDistinctFactorsLE_le_cardDistinctFactors (z : ℝ) (n : ℕ) :
    cardDistinctFactorsLE z n ≤ cardDistinctFactors n :=
  cardDistinctFactorsIn_le_cardDistinctFactors _ n

/-- Deterministic prime-tail bound: for `1 ≤ n ≤ N`, `1 ≤ k`, and `z = N ^ (1 / (3 * k))`,
the number of distinct prime factors of `n` exceeding `z` lies in `[0, 3 * k]`. -/
theorem cardDistinctFactors_sub_cardDistinctFactorsLE_bounds {N n k : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hk : 1 ≤ k) :
    let z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
    0 ≤ (cardDistinctFactors n : ℝ) - (cardDistinctFactorsLE z n : ℝ) ∧
      (cardDistinctFactors n : ℝ) - (cardDistinctFactorsLE z n : ℝ) ≤ 3 * (k : ℝ) := by
  classical
  intro z
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr (cardDistinctFactorsLE_le_cardDistinctFactors z n)), ?_⟩
  rcases Nat.eq_or_lt_of_le (hn1.trans hnN) with hN1 | hN2
  · have hn_eq : n = 1 := by omega
    subst hn_eq; simp
  · have hkpos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    have hz1 : 1 < z := Real.one_lt_rpow (by exact_mod_cast hN2) (one_div_pos.mpr hkpos)
    let B : Finset ℕ := n.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ z)
    have hcard_split : cardDistinctFactors n = cardDistinctFactorsLE z n + B.card := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := n.primeFactors)
        (fun p : ℕ ↦ (p : ℝ) ≤ z)
      rw [cardDistinctFactors_eq_card_primeFactors, cardDistinctFactorsLE_apply, ← hsplit]
    have hB_le : B.card ≤ 3 * k := by
      by_contra hlt; push Not at hlt
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
      have hp₀_gt : z < (p₀ : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp₀).2
      have herase_le : z ^ (B.card - 1) ≤ ∏ p ∈ B.erase p₀, (p : ℝ) := by
        have h1 : ∏ _p ∈ B.erase p₀, z ≤ ∏ p ∈ B.erase p₀, (p : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
            (lt_of_not_ge (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2).le
        rwa [Finset.prod_const, Finset.card_erase_of_mem hp₀] at h1
      have hprod_lt : z ^ B.card < ∏ p ∈ B, (p : ℝ) := by
        have herase_pos : 0 < ∏ x ∈ B.erase p₀, (x : ℝ) :=
          lt_of_lt_of_le (by positivity) herase_le
        rw [← Finset.prod_erase_mul B (fun p ↦ (p : ℝ)) hp₀,
          show B.card = (B.card - 1) + 1 by omega, pow_succ]
        exact mul_lt_mul' herase_le hp₀_gt (by positivity) herase_pos
      have hprod_dvd : ∏ p ∈ B, p ∣ n :=
        (Finset.prod_dvd_prod_of_subset B n.primeFactors (fun p : ℕ ↦ p)
          (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      have hprod_le_N : ∏ p ∈ B, (p : ℝ) ≤ (N : ℝ) := by
        rw [← Nat.cast_prod]; exact_mod_cast (Nat.le_of_dvd hn1 hprod_dvd).trans hnN
      have hz_pow : z ^ (3 * k) = (N : ℝ) := by
        dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        rw [show (1 / (3 * (k : ℝ))) * ((3 * k : ℕ) : ℝ) = 1 by push_cast; field_simp]
        exact Real.rpow_one (N : ℝ)
      have hz_mono : z ^ (3 * k) ≤ z ^ B.card := pow_le_pow_right₀ hz1.le hlt.le
      linarith
    have hsub_eq : (cardDistinctFactors n : ℝ) - (cardDistinctFactorsLE z n : ℝ) =
        (B.card : ℝ) := by rw [hcard_split, Nat.cast_add, add_sub_cancel_left]
    rw [hsub_eq]; exact_mod_cast hB_le

/-- Centered divisibility indicator `1_{p ∣ n} - 1 / p` at prime `p` and integer `n`. -/
noncomputable def centeredPrimeIndicator (p n : ℕ) : ℝ :=
  if p ∣ n then 1 - (p : ℝ)⁻¹ else -(p : ℝ)⁻¹

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.centeredPrimeIndicator`. -/
lemma centeredPrimeIndicator_def (p n : ℕ) :
    centeredPrimeIndicator p n = if p ∣ n then 1 - (p : ℝ)⁻¹ else -(p : ℝ)⁻¹ := by rfl

@[simp, grind =]
lemma centeredPrimeIndicator_zero_right (p : ℕ) :
    centeredPrimeIndicator p 0 = 1 - (p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_def]

@[simp, grind =]
lemma centeredPrimeIndicator_one_right {p : ℕ} (hp : p ≠ 1) :
    centeredPrimeIndicator p 1 = -(p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_def, hp]

/-- Evaluation of `centeredPrimeIndicator p n` when `p ∣ n`. -/
lemma centeredPrimeIndicator_of_dvd {p n : ℕ} (h : p ∣ n) :
    centeredPrimeIndicator p n = 1 - (p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_def, h]

/-- Evaluation of `centeredPrimeIndicator p n` when `¬ p ∣ n`. -/
lemma centeredPrimeIndicator_of_not_dvd {p n : ℕ} (h : ¬ p ∣ n) :
    centeredPrimeIndicator p n = -(p : ℝ)⁻¹ := by simp [centeredPrimeIndicator_def, h]

/-- Decomposition `centeredPrimeIndicator p n = (if p ∣ n then 1 else 0) - p⁻¹`. -/
lemma centeredPrimeIndicator_eq_ite (p n : ℕ) :
    centeredPrimeIndicator p n = (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹ := by
  rw [centeredPrimeIndicator_def]; split_ifs <;> ring

/-- Periodicity `centeredPrimeIndicator p (n + p) = centeredPrimeIndicator p n`. -/
theorem centeredPrimeIndicator_add_self (p n : ℕ) :
    centeredPrimeIndicator p (n + p) = centeredPrimeIndicator p n := by
  simp [centeredPrimeIndicator_def, Nat.dvd_add_self_right]

/-- Uniform bound `|centeredPrimeIndicator p n| ≤ 1` for all `1 ≤ p` and `n : ℕ`. -/
theorem abs_centeredPrimeIndicator_le_one {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    |centeredPrimeIndicator p n| ≤ 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_nn : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  rw [centeredPrimeIndicator_def]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Centered identity `cardDistinctFactorsLE z n - ∑_{p ≤ z} 1/p = ∑_{p ≤ z} X_p(n)` for `1 ≤ n`
and `0 ≤ z`. -/
theorem cardDistinctFactorsLE_sub_sum_inv_eq {z : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    (cardDistinctFactorsLE z n : ℝ) - ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ =
      ∑ p ∈ Nat.primesLE ⌊z⌋₊, centeredPrimeIndicator p n := by
  classical
  have hn_ne : n ≠ 0 := by omega
  have hfilter : n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z) =
      (Nat.primesLE ⌊z⌋₊).filter (· ∣ n) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, hn_ne,
      not_false_eq_true, and_true, Nat.le_floor_iff hz]
    tauto
  rw [cardDistinctFactorsLE_apply]
  convert congrArg (fun S : Finset ℕ ↦ (S.card : ℝ) - ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹)
    hfilter using 2
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [centeredPrimeIndicator_eq_ite]; split_ifs <;> simp

/-- Concrete evaluation witness `cardDistinctFactorsLE 2 6 = 1`. -/
theorem cardDistinctFactorsLE_two_six : cardDistinctFactorsLE 2 6 = 1 := by
  classical
  rw [cardDistinctFactorsLE_apply]
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  have hfilt : (6 : ℕ).primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ 2) = {2} := by
    rw [hpf]; ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hp⟩
      · rfl
      · norm_num at hp
    · rintro rfl; exact ⟨Or.inl rfl, by norm_num⟩
  rw [hfilt, Finset.card_singleton]

/-! ### Part 3: Chinese Remainder residue-block expectation identity -/

private lemma periodic_add_mul {f : ℕ → ℝ} {q : ℕ} (hf : ∀ n, f (n + q) = f n) (n m : ℕ) :
    f (n + q * m) = f n := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, hf, ih]

private lemma periodic_mod {f : ℕ → ℝ} {q : ℕ} (hf : ∀ n, f (n + q) = f n) (n : ℕ) :
    f (n % q) = f n := by
  have h := periodic_add_mul hf (n % q) (n / q)
  rw [Nat.mod_add_div n q] at h
  exact h.symm

private lemma sum_range_bij_mod_shift {q : ℕ} (hq : 0 < q) (g : ℕ → ℕ)
    (hg_inj : ∀ r₁ ∈ Finset.range q, ∀ r₂ ∈ Finset.range q,
      g r₁ % q = g r₂ % q → r₁ = r₂) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range q, f (g r % q) = ∑ r ∈ Finset.range q, f r := by
  have hmap : Set.MapsTo (fun r ↦ g r % q) (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) :=
    fun r _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hsurj : Set.SurjOn (fun r ↦ g r % q) (Finset.range q : Set ℕ) (Finset.range q : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le _ hmap hg_inj le_rfl
  refine Finset.sum_bij (fun r _ ↦ g r % q) (fun r hr ↦ hmap hr) hg_inj ?_ fun _ _ ↦ rfl
  intro y hy; obtain ⟨r, hr, rfl⟩ := hsurj hy; exact ⟨r, hr, rfl⟩

private lemma mod_add_eq_mod_add_iff {q a r₁ r₂ : ℕ} (hr₁ : r₁ < q) (hr₂ : r₂ < q)
    (heq : (a + r₁) % q = (a + r₂) % q) : r₁ = r₂ := by
  rcases le_total r₁ r₂ with hle | hle
  · have hdvd : q ∣ (a + r₂) - (a + r₁) :=
      (Nat.modEq_iff_dvd' (Nat.add_le_add_left hle a)).mp heq
    have h0 : r₂ - r₁ = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((show (a + r₂) - (a + r₁) = r₂ - r₁ by omega) ▸ hdvd) (by omega)
    omega
  · have hdvd : q ∣ (a + r₁) - (a + r₂) :=
      (Nat.modEq_iff_dvd' (Nat.add_le_add_left hle a)).mp heq.symm
    have h0 : r₁ - r₂ = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((show (a + r₁) - (a + r₂) = r₁ - r₂ by omega) ▸ hdvd) (by omega)
    omega

private lemma sum_range_periodic_shift {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hf : ∀ n, f (n + q) = f n) (a : ℕ) :
    ∑ r ∈ Finset.range q, f (a + r) = ∑ r ∈ Finset.range q, f r := by
  have hmod : ∀ r, f (a + r) = f ((a + r) % q) := fun r ↦ (periodic_mod hf (a + r)).symm
  simp_rw [hmod]
  refine sum_range_bij_mod_shift hq (fun r ↦ a + r) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) f
  rw [Finset.mem_range] at hr₁ hr₂; exact mod_add_eq_mod_add_iff hr₁ hr₂ heq

private lemma sum_range_mul_shift {f : ℕ → ℝ} {q : ℕ} (hq : 0 < q)
    (hf : ∀ n, f (n + q) = f n) (m : ℕ) :
    ∑ n ∈ Finset.range (m * q), f n = (m : ℝ) * ∑ r ∈ Finset.range q, f r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, sum_range_periodic_shift hq hf (m * q),
      Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_range_mul_split {p Q : ℕ} (hQ : 0 < Q) (F : ℕ → ℝ) :
    ∑ n ∈ Finset.range (p * Q), F n =
      ∑ b ∈ Finset.range Q, ∑ a ∈ Finset.range p, F (Q * a + b) := by
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun (x : ℕ × ℕ) _ ↦ Q * x.2 + x.1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · rintro ⟨b, a⟩ hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    rw [Finset.mem_range, mul_comm p Q]
    calc Q * a + b < Q * a + Q := Nat.add_lt_add_left hx.1 (Q * a)
      _ = Q * (a + 1) := by ring
      _ ≤ Q * p := Nat.mul_le_mul_left Q hx.2
  · rintro ⟨b₁, a₁⟩ hx₁ ⟨b₂, a₂⟩ hx₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
    have ha : a₁ = a₂ := by
      simpa [Nat.mul_add_div hQ, Nat.div_eq_of_lt hx₁.1, Nat.div_eq_of_lt hx₂.1] using
        congrArg (· / Q) heq
    have hb : b₁ = b₂ := by
      simpa [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] using
        congrArg (· % Q) heq
    exact Prod.ext hb ha
  · intro n hn; rw [Finset.mem_range] at hn
    refine ⟨(n % Q, n / Q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hQ),
      Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hQ).mpr (mul_comm p Q ▸ hn))⟩,
      Nat.div_add_mod n Q⟩

/-- Chinese Remainder expectation identity: for any finite set `S` of primes and any family `g`
with `g q` periodic of period `q` for all `q ∈ S`, the sum of `∏ q ∈ S, g q n` over
`0 ≤ n < ∏ q ∈ S, q` factors as `∏ q ∈ S, ∑ r < q, g q r`. -/
theorem sum_range_prod_periodic_eq (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (g : ℕ → ℕ → ℝ) (hg : ∀ q ∈ S, ∀ n, g q (n + q) = g q n) :
    ∑ n ∈ Finset.range (∏ q ∈ S, q), ∏ q ∈ S, g q n =
      ∏ q ∈ S, ∑ r ∈ Finset.range q, g q r := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hg' : ∀ q ∈ S, ∀ n, g q (n + q) = g q n :=
      fun q hq ↦ hg q (Finset.mem_insert_of_mem hq)
    have hgp : ∀ n, g p (n + p) = g p n := hg p (Finset.mem_insert_self p S)
    set Q : ℕ := ∏ q ∈ S, q
    have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ (hS' q hq).pos
    have hcop : p.Coprime Q := Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h ↦ hpS (h ▸ hq))
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    simp_rw [Finset.prod_insert hpS]
    rw [sum_range_mul_split hQ_pos (fun n ↦ g p n * ∏ q ∈ S, g q n)]
    have hinner : ∀ b ∈ Finset.range Q,
        (∑ a ∈ Finset.range p, g p (Q * a + b) * ∏ q ∈ S, g q (Q * a + b)) =
          (∑ r ∈ Finset.range p, g p r) * ∏ q ∈ S, g q b := by
      intro b _
      have hprod_const : ∀ a : ℕ, ∏ q ∈ S, g q (Q * a + b) = ∏ q ∈ S, g q b := by
        intro a; refine Finset.prod_congr rfl fun q hq ↦ ?_
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x ↦ x) hq
        rw [show Q * a + b = b + q * (k * a) by dsimp [Q]; rw [hk]; ring]
        exact periodic_add_mul (hg' q hq) b (k * a)
      simp_rw [hprod_const, ← Finset.sum_mul]
      congr 1
      have hmod : ∀ a, g p (Q * a + b) = g p ((Q * a + b) % p) :=
        fun a ↦ (periodic_mod hgp (Q * a + b)).symm
      simp_rw [hmod]
      refine sum_range_bij_mod_shift hp.pos (fun a ↦ Q * a + b) (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_)
        (g p)
      rw [Finset.mem_range] at ha₁ ha₂
      rcases le_total a₁ a₂ with hle | hle
      · have hdvd1 : p ∣ (Q * a₂ + b) - (Q * a₁ + b) :=
          (Nat.modEq_iff_dvd' (Nat.add_le_add_right (Nat.mul_le_mul_left Q hle) b)).mp heq
        have hsub : (Q * a₂ + b) - (Q * a₁ + b) = Q * (a₂ - a₁) := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h0 : a₂ - a₁ = 0 := Nat.eq_zero_of_dvd_of_lt
          (hcop.dvd_of_dvd_mul_left (hsub ▸ hdvd1)) (Nat.lt_of_le_of_lt (Nat.sub_le a₂ a₁) ha₂)
        exact Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp h0)
      · have hdvd1 : p ∣ (Q * a₁ + b) - (Q * a₂ + b) :=
          (Nat.modEq_iff_dvd' (Nat.add_le_add_right (Nat.mul_le_mul_left Q hle) b)).mp heq.symm
        have hsub : (Q * a₁ + b) - (Q * a₂ + b) = Q * (a₁ - a₂) := by
          rw [Nat.mul_sub_left_distrib]; omega
        have h0 : a₁ - a₂ = 0 := Nat.eq_zero_of_dvd_of_lt
          (hcop.dvd_of_dvd_mul_left (hsub ▸ hdvd1)) (Nat.lt_of_le_of_lt (Nat.sub_le a₁ a₂) ha₁)
        exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hle
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih hS' hg']

/-- Local prime moment `(1/q) * (1 - 1/q)^k + (1 - 1/q) * (-1/q)^k` arising from the
distribution of `centeredPrimeIndicator q n ^ k` over residue classes modulo `q`. -/
noncomputable def localPrimeMoment (q k : ℕ) : ℝ :=
  (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ k + (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ k

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.localPrimeMoment`. -/
lemma localPrimeMoment_def (q k : ℕ) :
    localPrimeMoment q k =
      (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ k + (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ k := by rfl

@[simp, grind =]
lemma localPrimeMoment_zero (q : ℕ) : localPrimeMoment q 0 = 1 := by
  simp [localPrimeMoment_def]

@[simp, grind =]
lemma localPrimeMoment_one (q : ℕ) : localPrimeMoment q 1 = 0 := by
  rw [localPrimeMoment_def]; ring

@[simp, grind =]
lemma localPrimeMoment_two (q : ℕ) :
    localPrimeMoment q 2 = (q : ℝ)⁻¹ - (q : ℝ)⁻¹ ^ 2 := by
  rw [localPrimeMoment_def]; ring

/-- Uniform upper bound `|localPrimeMoment q k| ≤ 2 / q` for all `q : ℕ` and `1 ≤ k`. -/
theorem abs_localPrimeMoment_le_two_div {q k : ℕ} (hk : 1 ≤ k) :
    |localPrimeMoment q k| ≤ 2 * (q : ℝ)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rcases eq_zero_or_pos q with rfl | hq
  · simp [localPrimeMoment_def]
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hinv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv_le : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
    have h1_abs : |1 - (q : ℝ)⁻¹| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2_abs : |-(q : ℝ)⁻¹| ≤ 1 := by rw [abs_neg, abs_le]; constructor <;> linarith
    have hpow1 : |(1 - (q : ℝ)⁻¹) ^ (m + 1)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1_abs
    have hpow2 : |(1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ m| ≤ 1 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul h1_abs (pow_le_one₀ (abs_nonneg _) h2_abs)
        (by positivity) zero_le_one).trans_eq (mul_one 1)
    have hfac : localPrimeMoment q (m + 1) =
        (q : ℝ)⁻¹ * ((1 - (q : ℝ)⁻¹) ^ (m + 1) - (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ m) := by
      rw [localPrimeMoment_def]; ring
    rw [hfac, abs_mul, abs_of_nonneg hinv_nn]
    have htri : |(1 - (q : ℝ)⁻¹) ^ (m + 1) - (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ m| ≤ 2 := by
      calc |(1 - (q : ℝ)⁻¹) ^ (m + 1) - (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ m|
          ≤ |(1 - (q : ℝ)⁻¹) ^ (m + 1)| + |(1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ m| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hpow1 hpow2
        _ = 2 := by norm_num
    nlinarith

/-- Nonnegativity and `≤ 1 / 2` bound for `localPrimeMoment q 2` when `q` is prime. -/
lemma localPrimeMoment_two_bounds {q : ℕ} (hq : q.Prime) :
    0 ≤ localPrimeMoment q 2 ∧ localPrimeMoment q 2 ≤ 1 / 2 := by
  rw [localPrimeMoment_two]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hinv_nn : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  constructor <;> nlinarith

/-- Exact residue-class sum formula for `centeredPrimeIndicator q r ^ k` over `0 ≤ r < q`. -/
theorem sum_range_centeredPrimeIndicator_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    ∑ r ∈ Finset.range q, centeredPrimeIndicator q r ^ k = (q : ℝ) * localPrimeMoment q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [Finset.sum_range_succ', centeredPrimeIndicator_zero_right]
  have hpos : ∀ x ∈ Finset.range m, centeredPrimeIndicator m.succ (x + 1) = -(m.succ : ℝ)⁻¹ :=
    fun x hx ↦ centeredPrimeIndicator_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos x) (by rw [Finset.mem_range] at hx; omega))
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [hpos x hx]]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, localPrimeMoment_def]
  have hm_cast : (m : ℝ) = (m.succ : ℝ) - 1 := by rw [Nat.cast_succ]; ring
  have hq_ne : (m.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  rw [hm_cast]; field_simp; ring

private lemma abs_sum_Icc_sub_mul_avg_le {f : ℕ → ℝ} {Q : ℕ} (hQ : 0 < Q)
    (hf_per : ∀ n, f (n + Q) = f n) (hf_bd : ∀ n, |f n| ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - (Q : ℝ)⁻¹ * ∑ r ∈ Finset.range Q, f r| ≤
      2 * (Q : ℝ) / (N : ℝ) := by
  let m : ℕ := N / Q
  let r : ℕ := N % Q
  have hdiv_mod : m * Q + r = N := by dsimp [m, r]; rw [mul_comm, Nat.div_add_mod N Q]
  have hr_lt : r < Q := Nat.mod_lt N hQ
  have hIcc_eq : Finset.Icc 1 N = Finset.Ico 1 (m * Q + 1) ∪ Finset.Ico (m * Q + 1) (N + 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; rfl
  have hdisj : Disjoint (Finset.Ico 1 (m * Q + 1)) (Finset.Ico (m * Q + 1) (N + 1)) :=
    Finset.Ico_disjoint_Ico_consecutive 1 (m * Q + 1) (N + 1)
  have hblock : ∑ n ∈ Finset.Ico 1 (m * Q + 1), f n = (m : ℝ) * ∑ t ∈ Finset.range Q, f t := by
    have himg : Finset.Ico 1 (m * Q + 1) = (Finset.range (m * Q)).image (fun k ↦ 1 + k) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h ↦ ⟨n - 1, by omega, by omega⟩, by rintro ⟨k, hk, rfl⟩; omega⟩
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega),
      sum_range_mul_shift hQ (fun k ↦ by rw [← add_assoc 1 k Q]; exact hf_per (1 + k)) m,
      sum_range_periodic_shift hQ hf_per 1]
  have htail : |∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n| ≤ (r : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ hf_bd n).trans_eq ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]; congr 1; omega
  set μ : ℝ := (Q : ℝ)⁻¹ * ∑ t ∈ Finset.range Q, f t
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hμ_abs : |μ| ≤ 1 := by
    dsimp [μ]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hQ_pos.le)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ hf_bd t)) (inv_nonneg.mpr hQ_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hQ_pos.ne']
  have hN_eq : (N : ℝ) * μ = (m : ℝ) * ∑ t ∈ Finset.range Q, f t + (r : ℝ) * μ := by
    have hN_cast : (N : ℝ) = (m : ℝ) * (Q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_mod.symm
    have hQ_mul : (Q : ℝ) * μ = ∑ t ∈ Finset.range Q, f t := by
      dsimp [μ]; rw [← mul_assoc, mul_inv_cancel₀ hQ_pos.ne', one_mul]
    rw [hN_cast]; ring_nf; rw [← hQ_mul]; ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hscale : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f n - μ =
      (N : ℝ)⁻¹ * ((∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n) - (r : ℝ) * μ) := by
    have hsum_diff : (∑ n ∈ Finset.Icc 1 N, f n) - (N : ℝ) * μ =
        (∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n) - (r : ℝ) * μ := by
      rw [hIcc_eq, Finset.sum_union hdisj, hblock, hN_eq]; ring
    field_simp [hN_pos.ne']; linarith
  rw [hscale, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
  have hrmu : |(r : ℝ) * μ| ≤ (r : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg r) hμ_abs
  have hrQ : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr_lt.le
  have hnum_le : |(∑ n ∈ Finset.Ico (m * Q + 1) (N + 1), f n) - (r : ℝ) * μ| ≤ 2 * (Q : ℝ) :=
    (abs_sub _ _).trans ((add_le_add htail hrmu).trans (by linarith))
  exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)

/-- Block-averaging discrepancy bound: for any finite set `S` of primes, any exponent function
`α : ℕ → ℕ`, and any `1 ≤ N`, the average of `∏ q ∈ S, centeredPrimeIndicator q n ^ α q` over
`1 ≤ n ≤ N` approximates `∏ q ∈ S, localPrimeMoment q (α q)` within `2 * (∏ q ∈ S, q) / N`. -/
theorem abs_avg_prod_centeredPrimeIndicator_sub_localPrimeMoment_le
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (α : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ q ∈ S, centeredPrimeIndicator q n ^ α q -
      ∏ q ∈ S, localPrimeMoment q (α q)| ≤ 2 * ((∏ q ∈ S, q : ℕ) : ℝ) / (N : ℝ) := by
  let Q : ℕ := ∏ q ∈ S, q
  have hQ_pos : 0 < Q := Finset.prod_pos fun q hq ↦ (hS q hq).pos
  let f : ℕ → ℝ := fun n ↦ ∏ q ∈ S, centeredPrimeIndicator q n ^ α q
  have hf_per : ∀ n, f (n + Q) = f n := by
    intro n; refine Finset.prod_congr rfl fun q hq ↦ ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun x ↦ x) hq
    rw [show n + Q = n + q * k by dsimp [Q]; rw [hk]]
    rw [periodic_add_mul (centeredPrimeIndicator_add_self q) n k]
  have hf_bd : ∀ n, |f n| ≤ 1 := by
    intro n; dsimp [f]; rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_centeredPrimeIndicator_le_one (hS q hq).one_le n)
  have havg : (Q : ℝ)⁻¹ * ∑ r ∈ Finset.range Q, f r = ∏ q ∈ S, localPrimeMoment q (α q) := by
    have hcrt := sum_range_prod_periodic_eq S hS (fun q n ↦ centeredPrimeIndicator q n ^ α q)
      (fun q _ n ↦ by rw [centeredPrimeIndicator_add_self])
    change ∑ r ∈ Finset.range Q, f r = ∏ q ∈ S, ∑ r ∈ Finset.range q,
      centeredPrimeIndicator q r ^ α q at hcrt
    rw [hcrt]
    simp_rw [Finset.prod_congr rfl fun q hq ↦ sum_range_centeredPrimeIndicator_pow (hS q hq) (α q)]
    rw [Finset.prod_mul_distrib]
    have hQ_eq : (∏ q ∈ S, (q : ℝ)) = (Q : ℝ) := by push_cast [Q]; rfl
    have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    rw [hQ_eq, ← mul_assoc, inv_mul_cancel₀ hQ_ne, one_mul]
  simpa only [f, havg] using abs_sum_Icc_sub_mul_avg_le hQ_pos hf_per hf_bd hN

/-- Explicit expanded form of the block-averaging discrepancy bound on `{1, ..., N}`. -/
theorem abs_avg_prod_centeredPrimeIndicator_sub_le
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (α : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ q ∈ S, centeredPrimeIndicator q n ^ α q -
      ∏ q ∈ S, ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹) ^ α q +
        (1 - (q : ℝ)⁻¹) * (-(q : ℝ)⁻¹) ^ α q)| ≤
      2 * ((∏ q ∈ S, q : ℕ) : ℝ) / (N : ℝ) :=
  abs_avg_prod_centeredPrimeIndicator_sub_localPrimeMoment_le S hS α hN

/-- Concrete evaluation witness `localPrimeMoment 2 1 = 0`. -/
theorem localPrimeMoment_two_one : localPrimeMoment 2 1 = 0 :=
  localPrimeMoment_one 2

/-- Concrete evaluation witness `localPrimeMoment 2 2 = 1 / 4`. -/
theorem localPrimeMoment_two_two : localPrimeMoment 2 2 = 1 / 4 := by
  rw [localPrimeMoment_two]; norm_num

/-! ### Part 4A: Double factorial identities and inductive pairing bounds -/

private lemma two_mul_succ_factorial_eq (m : ℕ) :
    (2 * (m + 1))! = (2 * m + 1)‼ * (2 ^ (m + 1) * (m + 1)!) := by
  have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
  have h2 : (2 * (m + 1))‼ = 2 ^ (m + 1) * (m + 1)! := Nat.doubleFactorial_two_mul (m + 1)
  rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, h2] at h1
  rw [h1]; ring

/-- Double-factorial factorial identity `(2 * m - 1)‼ = (2 * m)! / (2 ^ m * m!)`. -/
theorem doubleFactorial_two_mul_sub_one_eq_div (m : ℕ) :
    (2 * m - 1 : ℕ)‼ = (2 * m)! / (2 ^ m * m !) := by
  rcases m with _ | m
  · simp
  · have hpos : 0 < 2 ^ (m + 1) * (m + 1)! := by positivity
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    exact (Nat.div_eq_of_eq_mul_left hpos (two_mul_succ_factorial_eq m)).symm

/-- Real cast of the double-factorial identity
`((2 * m - 1)‼ : ℝ) = ((2 * m)! : ℝ) / (2 ^ m * (m! : ℝ))`. -/
theorem doubleFactorial_two_mul_sub_one_cast (m : ℕ) :
    ((2 * m - 1 : ℕ)‼ : ℝ) = ((2 * m)! : ℝ) / ((2 : ℝ) ^ m * (m ! : ℝ)) := by
  have h : (2 * m)! = ((2 * m - 1 : ℕ)‼) * (2 ^ m * m !) := by
    rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; exact two_mul_succ_factorial_eq m
  have hpos : ((2 : ℝ) ^ m * (m ! : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff hpos]; exact_mod_cast h.symm

/-- Coordinate multiplicity `# {i | p i = q}` of value `q` in tuple `p : Fin k → ℕ`. -/
@[expose] def tupleMult {k : ℕ} (p : Fin k → ℕ) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ p i = q).card

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.tupleMult`. -/
lemma tupleMult_def {k : ℕ} (p : Fin k → ℕ) (q : ℕ) :
    tupleMult p q = (Finset.univ.filter fun i ↦ p i = q).card := rfl

private def insertNat {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  @Fin.insertNth n (fun _ ↦ ℕ) i a f

private def removeNat {n : ℕ} (i : Fin (n + 1)) (f : Fin (n + 1) → ℕ) : Fin n → ℕ :=
  @Fin.removeNth n (fun _ ↦ ℕ) i f

private lemma insertNat_apply_same {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ) :
    insertNat i a f i = a :=
  @Fin.insertNth_apply_same n (fun _ ↦ ℕ) i a f

private lemma insertNat_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ)
    (j : Fin n) : insertNat i a f (i.succAbove j) = f j :=
  @Fin.insertNth_apply_succAbove n (fun _ ↦ ℕ) i a f j

private lemma removeNat_insertNat {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ) :
    removeNat i (insertNat i a f) = f :=
  @Fin.removeNth_insertNth n (fun _ ↦ ℕ) i a f

private lemma insertNat_eq_iff {n : ℕ} {i : Fin (n + 1)} {a : ℕ} {f : Fin n → ℕ}
    {g : Fin (n + 1) → ℕ} : insertNat i a f = g ↔ a = g i ∧ f = removeNat i g :=
  @Fin.insertNth_eq_iff n (fun _ ↦ ℕ) i a f g

private lemma tupleMult_insertNat {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ) (r : ℕ) :
    tupleMult (insertNat i a f) r = (if a = r then 1 else 0) + tupleMult f r := by
  rw [tupleMult_def, tupleMult_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succAbove _ i, insertNat_apply_same]
  simp [insertNat_apply_succAbove]

private lemma image_insertNat {n : ℕ} (i : Fin (n + 1)) (a : ℕ) (f : Fin n → ℕ) :
    Finset.univ.image (insertNat i a f) = insert a (Finset.univ.image f) := by
  ext r
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩
    rcases eq_or_ne j i with hji | hne
    · exact Or.inl (hji ▸ insertNat_apply_same i a f)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      exact Or.inr ⟨k, (insertNat_apply_succAbove i a f k).symm⟩
  · rintro (har | ⟨k, hfk⟩)
    · exact ⟨i, har ▸ insertNat_apply_same i a f⟩
    · exact ⟨i.succAbove k, hfk ▸ insertNat_apply_succAbove i a f k⟩

/-- Equivalence between `tupleMult p q = 0` and `q ∉ Finset.univ.image p`. -/
lemma tupleMult_eq_zero_iff {k : ℕ} (p : Fin k → ℕ) (q : ℕ) :
    tupleMult p q = 0 ↔ q ∉ Finset.univ.image p := by
  simp [tupleMult_def, Finset.filter_eq_empty_iff]

/-- Sum of `tupleMult p q` over `q ∈ Finset.univ.image p` equals `k`. -/
lemma sum_tupleMult_eq {k : ℕ} (p : Fin k → ℕ) :
    ∑ q ∈ Finset.univ.image p, tupleMult p q = k := by
  simpa [tupleMult_def] using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k))) (t := Finset.univ.image p)
    (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i))).symm

/-- Grouping `∏ i : Fin k, f (p i)` by distinct values `q ∈ Finset.univ.image p`. -/
lemma prod_comp_tuple {k : ℕ} (p : Fin k → ℕ) (f : ℕ → ℝ) :
    ∏ i : Fin k, f (p i) = ∏ q ∈ Finset.univ.image p, f q ^ tupleMult p q := by
  rw [← Finset.prod_fiberwise_of_maps_to' (s := Finset.univ) (t := Finset.univ.image p)
    (fun i _ ↦ Finset.mem_image_of_mem p (Finset.mem_univ i)) f]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [Finset.prod_const, tupleMult_def]

/-- Finset of `2 * m`-tuples in `P` in which every distinct value appearing has multiplicity
exactly `2`. -/
@[expose] def pairTuples (P : Finset ℕ) (m : ℕ) : Finset (Fin (2 * m) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (2 * m) ↦ P).filter fun p ↦
    ∀ i : Fin (2 * m), (Finset.univ.filter fun j ↦ p j = p i).card = 2

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.pairTuples`. -/
lemma pairTuples_def (P : Finset ℕ) (m : ℕ) :
    pairTuples P m = (Fintype.piFinset fun _ : Fin (2 * m) ↦ P).filter fun p ↦
      ∀ i : Fin (2 * m), (Finset.univ.filter fun j ↦ p j = p i).card = 2 := rfl

@[simp, grind =]
lemma mem_pairTuples {P : Finset ℕ} {m : ℕ} {p : Fin (2 * m) → ℕ} :
    p ∈ pairTuples P m ↔
      (∀ i, p i ∈ P) ∧ ∀ q ∈ Finset.univ.image p, tupleMult p q = 2 := by
  rw [pairTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h i ↦ h (p i)
    (Finset.mem_image_of_mem p (Finset.mem_univ i))⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact h i

private lemma exists_unique_partner_of_mem_pairTuples {P : Finset ℕ} {m : ℕ}
    {p : Fin (2 * (m + 1)) → ℕ} (hp : p ∈ pairTuples P (m + 1)) :
    ∃ k : Fin (2 * m + 1),
      Finset.univ.filter (fun k' ↦ removeNat 0 p k' = p 0) = {k} := by
  rw [mem_pairTuples] at hp
  have hmult2 : tupleMult p (p 0) = 2 :=
    hp.2 (p 0) (Finset.mem_image_of_mem p (Finset.mem_univ 0))
  have hins : insertNat 0 (p 0) (removeNat 0 p) = p := insertNat_eq_iff.mpr ⟨rfl, rfl⟩
  have hmult_eq := tupleMult_insertNat 0 (p 0) (removeNat 0 p) (p 0)
  rw [hins] at hmult_eq
  simp only [↓reduceIte] at hmult_eq
  exact Finset.card_eq_one.mp (by change tupleMult (removeNat 0 p) (p 0) = 1; omega)

private noncomputable def pairPartnerIdx {P : Finset ℕ} {m : ℕ}
    (p : Fin (2 * (m + 1)) → ℕ) (hp : p ∈ pairTuples P (m + 1)) : Fin (2 * m + 1) :=
  Classical.choose (exists_unique_partner_of_mem_pairTuples hp)

private lemma pairPartnerIdx_spec {P : Finset ℕ} {m : ℕ}
    (p : Fin (2 * (m + 1)) → ℕ) (hp : p ∈ pairTuples P (m + 1)) :
    Finset.univ.filter (fun k' ↦ removeNat 0 p k' = p 0) = {pairPartnerIdx p hp} ∧
      removeNat 0 p (pairPartnerIdx p hp) = p 0 := by
  have hspec := Classical.choose_spec (exists_unique_partner_of_mem_pairTuples hp)
  have hmem : pairPartnerIdx p hp ∈ ({pairPartnerIdx p hp} : Finset (Fin (2 * m + 1))) :=
    Finset.mem_singleton_self _
  dsimp [pairPartnerIdx] at hmem ⊢
  rw [← hspec, Finset.mem_filter] at hmem
  exact ⟨hspec, hmem.2⟩

private lemma sum_pairTuples_succ (P : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) :
    ∑ p ∈ pairTuples P (m + 1), ∏ q ∈ Finset.univ.image p, w q =
      ((2 * m + 1 : ℕ) : ℝ) * ∑ q ∈ P, w q *
        ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r := by
  let T := P.sigma fun q ↦ (Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (P.erase q) m
  let toFun : ∀ p ∈ pairTuples P (m + 1),
      Σ q : ℕ, Fin (2 * m + 1) × (Fin (2 * m) → ℕ) :=
    fun p hp ↦ ⟨p 0, (pairPartnerIdx p hp, removeNat (pairPartnerIdx p hp) (removeNat 0 p))⟩
  let invFun : ∀ x ∈ T, Fin (2 * (m + 1)) → ℕ :=
    fun x _ ↦ insertNat 0 x.1 (insertNat x.2.1 x.1 x.2.2)
  have hto_mem : ∀ p hp, toFun p hp ∈ T := by
    intro p hp; have hp' := mem_pairTuples.mp hp
    obtain ⟨hk_spec, hk_eq⟩ := pairPartnerIdx_spec p hp
    let k := pairPartnerIdx p hp
    let p' := removeNat k (removeNat 0 p)
    have hins1 : insertNat k (p 0) p' = removeNat 0 p := insertNat_eq_iff.mpr ⟨hk_eq.symm, rfl⟩
    have hins0 : insertNat 0 (p 0) (removeNat 0 p) = p := insertNat_eq_iff.mpr ⟨rfl, rfl⟩
    have hp'0 : tupleMult p' (p 0) = 0 := by
      have h1 := tupleMult_insertNat k (p 0) p' (p 0)
      rw [hins1] at h1; simp only [↓reduceIte] at h1
      have h2 : tupleMult (removeNat 0 p) (p 0) = 1 := by
        rw [tupleMult_def, hk_spec, Finset.card_singleton]
      omega
    have hp0_notMem : p 0 ∉ Finset.univ.image p' := (tupleMult_eq_zero_iff p' (p 0)).mp hp'0
    refine Finset.mem_sigma.mpr ⟨hp'.1 0, Finset.mem_product.mpr ⟨Finset.mem_univ k,
      mem_pairTuples.mpr ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩⟩⟩
    · have hi_mem : p' i ∈ Finset.univ.image p' := Finset.mem_image_of_mem p' (Finset.mem_univ i)
      have hne : p' i ≠ p 0 := fun h ↦ hp0_notMem (h ▸ hi_mem)
      exact Finset.mem_erase.mpr ⟨hne, hp'.1 (Fin.succ (k.succAbove i))⟩
    · have hr_ne : r ≠ p 0 := fun h ↦ hp0_notMem (h ▸ hr)
      have hr_img : r ∈ Finset.univ.image p := by
        rw [← hins0, image_insertNat, ← hins1, image_insertNat]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
      have h1 := tupleMult_insertNat 0 (p 0) (removeNat 0 p) r
      have h2 := tupleMult_insertNat k (p 0) p' r
      rw [hins0, ite_eq_right hr_ne.symm] at h1
      rw [hins1, ite_eq_right hr_ne.symm] at h2
      simp only [zero_add] at h1 h2
      change tupleMult p' r = 2; rw [← h2, ← h1]; exact hp'.2 r hr_img
  have hinv_mem : ∀ x hx, invFun x hx ∈ pairTuples P (m + 1) := by
    rintro ⟨q, k, p'⟩ hx
    rw [Finset.mem_sigma, Finset.mem_product, mem_pairTuples] at hx
    rcases hx with ⟨hqP, _, hp'P, hp'mult⟩
    have hq_notMem : q ∉ Finset.univ.image p' := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_erase.mp (hp'P i)).1 hi
    have hp'q : tupleMult p' q = 0 := (tupleMult_eq_zero_iff p' q).mpr hq_notMem
    refine mem_pairTuples.mpr ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩
    · rcases eq_or_ne i 0 with rfl | hi0
      · dsimp [invFun]; rw [insertNat_apply_same]; exact hqP
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi0
        dsimp [invFun]; rw [← Fin.succAbove_zero_apply, insertNat_apply_succAbove]
        rcases eq_or_ne j k with rfl | hjk
        · rw [insertNat_apply_same]; exact hqP
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hjk
          rw [insertNat_apply_succAbove]; exact Finset.mem_of_mem_erase (hp'P l)
    · dsimp [invFun] at hr ⊢
      rw [tupleMult_insertNat, tupleMult_insertNat]
      rcases eq_or_ne r q with rfl | hrq
      · simp [hp'q]
      · rw [image_insertNat, image_insertNat] at hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact absurd rfl hrq
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact absurd rfl hrq
          · simp [hrq.symm, hp'mult r hr'']
  have hleft : ∀ p hp, invFun (toFun p hp) (hto_mem p hp) = p := by
    intro p hp; dsimp [invFun, toFun]
    have hins1 : insertNat (pairPartnerIdx p hp) (p 0)
        (removeNat (pairPartnerIdx p hp) (removeNat 0 p)) = removeNat 0 p :=
      insertNat_eq_iff.mpr ⟨(pairPartnerIdx_spec p hp).2.symm, rfl⟩
    rw [hins1]; exact insertNat_eq_iff.mpr ⟨rfl, rfl⟩
  have hright : ∀ x hx, toFun (invFun x hx) (hinv_mem x hx) = x := by
    rintro ⟨q, k, p'⟩ hx; dsimp [toFun, invFun]
    set p₀ := insertNat 0 q (insertNat k q p')
    have hp₀0 : p₀ 0 = q := insertNat_apply_same 0 q _
    have hrem0 : removeNat 0 p₀ = insertNat k q p' := removeNat_insertNat 0 q _
    have hk_eq : pairPartnerIdx p₀ (hinv_mem ⟨q, k, p'⟩ hx) = k := by
      have hspec := (pairPartnerIdx_spec p₀ (hinv_mem ⟨q, k, p'⟩ hx)).1
      have hk_in : k ∈ Finset.univ.filter (fun k' ↦ removeNat 0 p₀ k' = p₀ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, by rw [hrem0, hp₀0, insertNat_apply_same]⟩
      change Finset.univ.filter (fun k' ↦ removeNat 0 p₀ k' = p₀ 0) = _ at hspec
      rw [hspec, Finset.mem_singleton] at hk_in; exact hk_in.symm
    refine Sigma.ext hp₀0 (heq_of_eq (Prod.ext hk_eq ?_))
    rw [hk_eq, hrem0, removeNat_insertNat]
  have hval : ∀ p hp, ∏ r ∈ Finset.univ.image p, w r =
      w (toFun p hp).1 * ∏ r ∈ Finset.univ.image (toFun p hp).2.2, w r := by
    intro p hp; dsimp [toFun]
    obtain ⟨hk_spec, hk_eq⟩ := pairPartnerIdx_spec p hp
    let k := pairPartnerIdx p hp
    let p' := removeNat k (removeNat 0 p)
    have hins1 : insertNat k (p 0) p' = removeNat 0 p := insertNat_eq_iff.mpr ⟨hk_eq.symm, rfl⟩
    have hins0 : insertNat 0 (p 0) (removeNat 0 p) = p := insertNat_eq_iff.mpr ⟨rfl, rfl⟩
    have hp0_notMem : p 0 ∉ Finset.univ.image p' := by
      have h1 := tupleMult_insertNat k (p 0) p' (p 0)
      rw [hins1] at h1; simp only [↓reduceIte] at h1
      have h2 : tupleMult (removeNat 0 p) (p 0) = 1 := by
        rw [tupleMult_def, hk_spec, Finset.card_singleton]
      exact (tupleMult_eq_zero_iff p' (p 0)).mp (by omega)
    have himg_eq : Finset.univ.image p = insert (p 0) (Finset.univ.image p') := by
      nth_rw 1 [← hins0]; rw [image_insertNat, ← hins1, image_insertNat, Finset.insert_idem]
    rw [himg_eq, Finset.prod_insert hp0_notMem]
  have hbij : ∑ p ∈ pairTuples P (m + 1), ∏ r ∈ Finset.univ.image p, w r =
      ∑ x ∈ T, w x.1 * ∏ r ∈ Finset.univ.image x.2.2, w r :=
    Finset.sum_bij' toFun invFun hto_mem hinv_mem hleft hright hval
  rw [hbij]
  have hsig : ∑ x ∈ T, w x.1 * ∏ r ∈ Finset.univ.image x.2.2, w r =
      ∑ q ∈ P, ∑ x ∈ (Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (P.erase q) m,
        w q * ∏ r ∈ Finset.univ.image x.2, w r :=
    (Finset.sum_sigma' P
      (fun q ↦ (Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (P.erase q) m)
      (fun q x ↦ w q * ∏ r ∈ Finset.univ.image x.2, w r)).symm
  rw [hsig]
  have hsum_prod : ∀ q ∈ P,
      (∑ x ∈ (Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (P.erase q) m,
        w q * ∏ r ∈ Finset.univ.image x.2, w r) =
      ((2 * m + 1 : ℕ) : ℝ) * (w q *
        ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r) := fun q _ ↦ by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl hsum_prod, ← Finset.mul_sum]

private lemma doubleFactorial_two_mul_add_one_cast (m : ℕ) :
    ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1 + 1) - 1 = 2 * (m + 1) + 1 by omega,
      show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega,
      Nat.doubleFactorial_add_two, Nat.cast_mul]

private lemma pairTuples_zero_eq (P : Finset ℕ) :
    pairTuples P 0 = {fun i ↦ Fin.elim0 i} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨mem_pairTuples.mpr ⟨fun i ↦ Fin.elim0 i, fun q hq ↦ by simp at hq⟩,
    fun p _ ↦ funext fun i ↦ Fin.elim0 i⟩

/-- Upper pairing bound: for any `P : Finset ℕ` and non-negative weights `w : ℕ → ℝ`,
`∑ p ∈ pairTuples P m, ∏ q ∈ image p, w q ≤ (2 * m - 1)‼ * (∑ q ∈ P, w q) ^ m`. -/
theorem sum_pairTuples_prod_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ P, 0 ≤ w q) (m : ℕ) :
    ∑ p ∈ pairTuples P m, ∏ q ∈ Finset.univ.image p, w q ≤
      ((2 * m - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, w q) ^ m := by
  induction m generalizing P with
  | zero => rw [pairTuples_zero_eq]; simp
  | succ m ih =>
    rw [sum_pairTuples_succ]
    have hrec : ∑ q ∈ P, w q * ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r ≤
        (∑ q ∈ P, w q) * (((2 * m - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, w q) ^ m) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hw_erase : ∀ r ∈ P.erase q, 0 ≤ w r := fun r hr ↦ hw r (Finset.mem_of_mem_erase hr)
      have h1 := ih (P.erase q) hw_erase
      have hsum_le : ∑ r ∈ P.erase q, w r ≤ ∑ r ∈ P, w r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q P) fun r hr _ ↦ hw r hr
      have hpow_le : (∑ r ∈ P.erase q, w r) ^ m ≤ (∑ r ∈ P, w r) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg hw_erase) hsum_le m
      have h2 : ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r ≤
          ((2 * m - 1 : ℕ)‼ : ℝ) * (∑ r ∈ P, w r) ^ m :=
        h1.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_left h2 (hw q hq)
    calc ((2 * m + 1 : ℕ) : ℝ) *
          ∑ q ∈ P, w q * ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r
        ≤ ((2 * m + 1 : ℕ) : ℝ) *
          ((∑ q ∈ P, w q) * (((2 * m - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, w q) ^ m)) :=
          mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)
      _ = ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, w q) ^ (m + 1) := by
          rw [doubleFactorial_two_mul_add_one_cast, pow_succ]; ring

/-- Lower pairing bound: for `0 ≤ w q ≤ 1/2` on `P` and `m / 2 ≤ L := ∑ q ∈ P, w q`,
`(2 * m - 1)‼ * (L - m / 2) ^ m ≤ ∑ p ∈ pairTuples P m, ∏ q ∈ image p, w q`. -/
theorem le_sum_pairTuples_prod (P : Finset ℕ) (w : ℕ → ℝ)
    (hw0 : ∀ q ∈ P, 0 ≤ w q) (hw1 : ∀ q ∈ P, w q ≤ 1 / 2)
    (m : ℕ) (hm : (m : ℝ) / 2 ≤ ∑ q ∈ P, w q) :
    ((2 * m - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, w q - (m : ℝ) / 2) ^ m ≤
      ∑ p ∈ pairTuples P m, ∏ q ∈ Finset.univ.image p, w q := by
  induction m generalizing P with
  | zero => rw [pairTuples_zero_eq]; simp
  | succ m ih =>
    rw [sum_pairTuples_succ]
    set L : ℝ := ∑ q ∈ P, w q
    have hL_ge : ((m + 1 : ℕ) : ℝ) / 2 ≤ L := hm
    have hsub_nn : 0 ≤ L - ((m + 1 : ℕ) : ℝ) / 2 := sub_nonneg.mpr hL_ge
    have hrec : (∑ q ∈ P, w q) * (((2 * m - 1 : ℕ)‼ : ℝ) * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ m) ≤
        ∑ q ∈ P, w q * ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hw0' : ∀ r ∈ P.erase q, 0 ≤ w r := fun r hr ↦ hw0 r (Finset.mem_of_mem_erase hr)
      have hw1' : ∀ r ∈ P.erase q, w r ≤ 1 / 2 := fun r hr ↦ hw1 r (Finset.mem_of_mem_erase hr)
      have herase_eq : ∑ r ∈ P.erase q, w r = L - w q := Finset.sum_erase_eq_sub hq
      have h1_q := hw1 q hq
      have hm' : (m : ℝ) / 2 ≤ ∑ r ∈ P.erase q, w r := by
        rw [herase_eq]; push_cast at hL_ge; linarith
      have h1 := ih (P.erase q) hw0' hw1' hm'
      have hbase_le : L - ((m + 1 : ℕ) : ℝ) / 2 ≤ ∑ r ∈ P.erase q, w r - (m : ℝ) / 2 := by
        rw [herase_eq]; push_cast; linarith
      have h2 : ((2 * m - 1 : ℕ)‼ : ℝ) * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ m ≤
          ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsub_nn hbase_le m)
          (Nat.cast_nonneg _)).trans h1
      exact mul_le_mul_of_nonneg_left h2 (hw0 q hq)
    have hpos_half : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := by positivity
    have hL_mul : (L - ((m + 1 : ℕ) : ℝ) / 2) ^ (m + 1) ≤
        L * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ m := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hsub_nn m)
    calc ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ (m + 1)
        ≤ ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) * (L * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ m) :=
          mul_le_mul_of_nonneg_left hL_mul (Nat.cast_nonneg _)
      _ = ((2 * m + 1 : ℕ) : ℝ) *
            ((∑ q ∈ P, w q) * (((2 * m - 1 : ℕ)‼ : ℝ) * (L - ((m + 1 : ℕ) : ℝ) / 2) ^ m)) := by
          rw [doubleFactorial_two_mul_add_one_cast]; ring
      _ ≤ ((2 * m + 1 : ℕ) : ℝ) *
            ∑ q ∈ P, w q * ∑ p' ∈ pairTuples (P.erase q) m, ∏ r ∈ Finset.univ.image p', w r :=
          mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)

end PaperLib.ArithmeticFunction
