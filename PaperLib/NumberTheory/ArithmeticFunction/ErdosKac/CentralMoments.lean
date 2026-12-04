module

public import PaperLib.NumberTheory.ArithmeticFunction.ErdosKac.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat

/-!
# Central Moments of the Distinct Prime Factor Counting Function

Completes the Granville--Soundararajan moment method for the distinct prime factor counting
function $\omega(n) = \mathrm{cardDistinctFactors}(n)$ building on
`PaperLib.NumberTheory.ArithmeticFunction.ErdosKac.Basic`:

1. **Higher-multiplicity and odd-moment tuple bounds**:
   `PaperLib.ArithmeticFunction.highMultTuples`,
   `PaperLib.ArithmeticFunction.sum_highMultTuples_abs_prod_le`,
   `PaperLib.ArithmeticFunction.isBigO_highMultTuples_sum`, and
   `PaperLib.ArithmeticFunction.isBigO_oddTupleSum`.
2. **Granville--Soundararajan central moment asymptotics**: binomial tail comparison between
   $\omega(n) - \log \log N$ and truncated centered prime sums,
   `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_odd`, and
   `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_even` with concrete
   witnesses for $k = 0, 1, 2$.

## Main definitions

- `PaperLib.ArithmeticFunction.highMultTuples`

## Main results

- `PaperLib.ArithmeticFunction.sum_highMultTuples_abs_prod_le`,
  `PaperLib.ArithmeticFunction.isBigO_highMultTuples_sum`,
  `PaperLib.ArithmeticFunction.isBigO_oddTupleSum`
- `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_odd`,
  `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_even`
- `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_zero`,
  `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_one`,
  `PaperLib.ArithmeticFunction.isBigO_centralMoment_cardDistinctFactors_two`

## References

- A. Granville and K. Soundararajan, *Sieving and the Erdős--Kac theorem*, in Equidistribution
  in Number Theory, An Introduction, NATO Sci. Ser. II Math. Phys. Chem., vol. 237, Springer,
  2007, pp. 15--27.
-/

public section

open Filter Finset
open scoped Asymptotics Nat

open ArithmeticFunction

namespace PaperLib.ArithmeticFunction

/-! ### Higher-multiplicity and odd-moment tuple bounds -/

/-- Finset of `k`-tuples in `P` whose distinct values all occur at least twice and span at most
`r` distinct primes. -/
@[expose] def highMultTuples (P : Finset ℕ) (k r : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ P).filter fun p ↦
    (∀ i : Fin k, 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
      (Finset.univ.image p).card ≤ r

/-- Definitional unfolding of `PaperLib.ArithmeticFunction.highMultTuples`. -/
lemma highMultTuples_def (P : Finset ℕ) (k r : ℕ) :
    highMultTuples P k r = (Fintype.piFinset fun _ : Fin k ↦ P).filter fun p ↦
      (∀ i : Fin k, 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
        (Finset.univ.image p).card ≤ r := rfl

@[simp, grind =]
lemma mem_highMultTuples {P : Finset ℕ} {k r : ℕ} {p : Fin k → ℕ} :
    p ∈ highMultTuples P k r ↔
      (∀ i, p i ∈ P) ∧ (∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q) ∧
        (Finset.univ.image p).card ≤ r := by
  rw [highMultTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h q hq ↦ ?_, fun h i ↦
    h (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact h i

private lemma sum_powersetCard_prod_le (P : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ q ∈ P, 0 ≤ x q)
    (s : ℕ) : ∑ T ∈ P.powersetCard s, ∏ q ∈ T, x q ≤ (∑ q ∈ P, x q) ^ s := by
  induction P using Finset.induction generalizing s with
  | empty =>
    rcases s with _ | s
    · simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
        pow_zero, le_refl]
    · rw [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < s + 1)]
      simp only [Finset.sum_empty, zero_pow (Nat.succ_ne_zero s), le_refl]
  | @insert a P haP ih =>
    have hxP : ∀ q ∈ P, 0 ≤ x q := fun q hq ↦ hx q (Finset.mem_insert_of_mem hq)
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a P)
    have hSP : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hxP
    have hpoly : ∀ n : ℕ, (∑ q ∈ P, x q) ^ (n + 1) + x a * (∑ q ∈ P, x q) ^ n ≤
        (x a + ∑ q ∈ P, x q) ^ (n + 1) := by
      intro n; induction n with
      | zero => simp only [zero_add, pow_one, pow_zero, mul_one]; rw [add_comm]
      | succ n ihn =>
        have hmul : (x a + ∑ q ∈ P, x q) *
            ((∑ q ∈ P, x q) ^ (n + 1) + x a * (∑ q ∈ P, x q) ^ n) ≤
            (x a + ∑ q ∈ P, x q) ^ (n + 2) :=
          (mul_le_mul_of_nonneg_left ihn (add_nonneg hxa hSP)).trans_eq (by ring)
        have hnn : 0 ≤ x a * (∑ q ∈ P, x q) ^ (n + 1) + x a ^ 2 * (∑ q ∈ P, x q) ^ n :=
          add_nonneg (mul_nonneg hxa (pow_nonneg hSP _))
            (mul_nonneg (sq_nonneg _) (pow_nonneg hSP _))
        exact (le_add_of_nonneg_right hnn).trans
          ((by ring : (x a + ∑ q ∈ P, x q) *
            ((∑ q ∈ P, x q) ^ (n + 1) + x a * (∑ q ∈ P, x q) ^ n) =
            ((∑ q ∈ P, x q) ^ (n + 2) + x a * (∑ q ∈ P, x q) ^ (n + 1)) +
              (x a * (∑ q ∈ P, x q) ^ (n + 1) + x a ^ 2 * (∑ q ∈ P, x q) ^ n)) ▸ hmul)
    rw [Finset.sum_insert haP]
    rcases s with _ | s
    · simp
    · rw [Finset.powersetCard_succ_insert haP, Finset.sum_union]
      · have himg : ∑ T ∈ (P.powersetCard s).image (insert a), ∏ q ∈ T, x q =
            x a * ∑ T ∈ P.powersetCard s, ∏ q ∈ T, x q := by
          rw [Finset.sum_image (fun T₁ hT₁ T₂ hT₂ heq ↦
            (Finset.erase_insert fun h ↦ haP ((Finset.mem_powersetCard.mp hT₁).1 h)).symm.trans
              ((congrArg (·.erase a) heq).trans
                (Finset.erase_insert fun h ↦ haP ((Finset.mem_powersetCard.mp hT₂).1 h)))),
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun T hT ↦
            Finset.prod_insert fun hmem ↦ haP ((Finset.mem_powersetCard.mp hT).1 hmem)
        exact himg ▸ (add_le_add (ih hxP (s + 1))
          (mul_le_mul_of_nonneg_left (ih hxP s) hxa)).trans (hpoly s)
      · rw [Finset.disjoint_left]
        intro T hT1 hT2; rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
        exact haP ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a T'))

/-- Upper bound for tuples of multiplicity `≥ 2` supported on at most `r` distinct primes. -/
theorem sum_highMultTuples_abs_prod_le (P : Finset ℕ) (k r : ℕ)
    (hU : 1 ≤ ∑ q ∈ P, (q : ℝ)⁻¹) :
    ∑ p ∈ highMultTuples P k r,
        |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ k * 2 ^ r * (∑ q ∈ P, (q : ℝ)⁻¹) ^ r := by
  let F : (Fin k → ℕ) → Finset ℕ := fun p ↦ Finset.univ.image p
  let subPow := (Finset.range (r + 1)).biUnion P.powersetCard
  have hmaps : ∀ p ∈ highMultTuples P k r, F p ∈ subPow := by
    intro p hp; rw [mem_highMultTuples] at hp; rw [Finset.mem_biUnion]
    refine ⟨(F p).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hp.2.2),
      Finset.mem_powersetCard.mpr ⟨Finset.image_subset_iff.mpr fun i _ ↦ hp.1 i, rfl⟩⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ T ∈ subPow,
      (∑ p ∈ highMultTuples P k r with F p = T,
        |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)|) ≤
      (r : ℝ) ^ k * 2 ^ r * ∏ q ∈ T, (q : ℝ)⁻¹ := by
    intro T hT; rw [Finset.mem_biUnion] at hT; rcases hT with ⟨s, hs, hTs⟩
    rw [Finset.mem_range] at hs; rw [Finset.mem_powersetCard] at hTs
    have hpt : ∀ p ∈ (highMultTuples P k r).filter (fun p ↦ F p = T),
        |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
          2 ^ r * ∏ q ∈ T, (q : ℝ)⁻¹ := by
      intro p hp; rw [Finset.mem_filter, mem_highMultTuples] at hp
      rcases hp with ⟨⟨_, hmult, _⟩, hFT⟩
      have hFT' : Finset.univ.image p = T := hFT
      have hprod_le : |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
          ∏ q ∈ T, (2 * (q : ℝ)⁻¹) := by
        rw [Finset.abs_prod, hFT']
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun q hq ↦ ?_
        exact abs_localPrimeMoment_le_two_div (by have := hmult q (hFT' ▸ hq); omega)
      rw [Finset.prod_mul_distrib, Finset.prod_const, hTs.2] at hprod_le
      exact hprod_le.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    have hsub_pi : (highMultTuples P k r).filter (fun p ↦ F p = T) ⊆
        Fintype.piFinset (fun _ : Fin k ↦ T) := by
      intro p hp; rw [Finset.mem_filter] at hp; rw [Fintype.mem_piFinset]
      intro i; rw [← hp.2]; exact Finset.mem_image_of_mem p (Finset.mem_univ i)
    have hcard_le : (((highMultTuples P k r).filter (fun p ↦ F p = T)).card : ℝ) ≤ (r : ℝ) ^ k :=
      (by exact_mod_cast ((Finset.card_le_card hsub_pi).trans_eq
        (by rw [Fintype.card_piFinset_const, hTs.2])).trans (Nat.pow_le_pow_left (by omega) k))
    have hsum1 : (∑ p ∈ highMultTuples P k r with F p = T,
        |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)|) ≤
        (((highMultTuples P k r).filter (fun p ↦ F p = T)).card : ℝ) *
          (2 ^ r * ∏ q ∈ T, (q : ℝ)⁻¹) :=
      (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (hsum1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))).trans_eq (by ring)
  have houter1 : (∑ T ∈ subPow, ∑ p ∈ highMultTuples P k r with F p = T,
      |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)|) ≤
      (r : ℝ) ^ k * 2 ^ r *
        ∑ s ∈ Finset.range (r + 1), ∑ T ∈ P.powersetCard s, ∏ q ∈ T, (q : ℝ)⁻¹ := by
    refine (Finset.sum_le_sum hfiber).trans_eq ?_; rw [← Finset.mul_sum]; congr 1
    exact Finset.sum_biUnion fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun T h1 h2 ↦
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have houter2 : ∑ s ∈ Finset.range (r + 1), ∑ T ∈ P.powersetCard s, ∏ q ∈ T, (q : ℝ)⁻¹ ≤
      ((r + 1 : ℕ) : ℝ) * (∑ q ∈ P, (q : ℝ)⁻¹) ^ r := by
    refine (Finset.sum_le_sum fun s hs ↦
      (sum_powersetCard_prod_le P (fun q ↦ (q : ℝ)⁻¹) (fun _ _ ↦ by positivity) s).trans
        (pow_le_pow_right₀ hU (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact (houter1.trans (mul_le_mul_of_nonneg_left houter2 (by positivity))).trans_eq (by ring)

private lemma sum_piFinset_localPrimeMoment_bound (P : Finset ℕ) (k r : ℕ)
    (hU : 1 ≤ ∑ q ∈ P, (q : ℝ)⁻¹)
    (hr : ∀ p ∈ Fintype.piFinset (fun _ : Fin k ↦ P),
      (∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q) → (Finset.univ.image p).card ≤ r) :
    |∑ p ∈ Fintype.piFinset (fun _ : Fin k ↦ P),
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ k * 2 ^ r * (∑ q ∈ P, (q : ℝ)⁻¹) ^ r := by
  let S := Fintype.piFinset (fun _ : Fin k ↦ P)
  have hsub : highMultTuples P k r ⊆ S := Finset.filter_subset _ S
  have hzero : ∀ p ∈ S, p ∉ highMultTuples P k r →
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) = 0 := by
    intro p hp hnot; rw [mem_highMultTuples] at hnot; rw [Fintype.mem_piFinset] at hp
    have hnot2 : ¬ ∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q :=
      fun h2 ↦ hnot ⟨hp, h2, hr p (Fintype.mem_piFinset.mpr hp) h2⟩
    push Not at hnot2; rcases hnot2 with ⟨q, hq_img, hq_lt⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq_img
    have hpos : 0 < tupleMult p (p i) :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    exact Finset.prod_eq_zero hq_img
      (by rw [show tupleMult p (p i) = 1 by omega, localPrimeMoment_one])
  rw [← Finset.sum_subset hsub hzero]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_highMultTuples_abs_prod_le P k r hU)

private lemma card_image_le_of_mult_ge_two {k : ℕ} {p : Fin k → ℕ}
    (h2 : ∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q) :
    2 * (Finset.univ.image p).card ≤ k :=
  ((by simp [Finset.sum_const, mul_comm] :
    2 * (Finset.univ.image p).card = ∑ _q ∈ Finset.univ.image p, 2) ▸
      Finset.sum_le_sum h2).trans_eq (sum_tupleMult_eq p)

private lemma card_image_le_div_two_of_mult_ge_three {k : ℕ} {p : Fin k → ℕ}
    (h2 : ∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q)
    (h3 : ∃ q ∈ Finset.univ.image p, 3 ≤ tupleMult p q) :
    (Finset.univ.image p).card ≤ (k - 1) / 2 := by
  rcases h3 with ⟨q₀, hq₀, h3q₀⟩
  have herase := Finset.add_sum_erase (Finset.univ.image p) (fun q ↦ tupleMult p q) hq₀
  have hrest : 2 * ((Finset.univ.image p).erase q₀).card ≤
      ∑ q ∈ (Finset.univ.image p).erase q₀, tupleMult p q :=
    (by simp [Finset.sum_const, mul_comm] :
      2 * ((Finset.univ.image p).erase q₀).card = ∑ _q ∈ (Finset.univ.image p).erase q₀, 2) ▸
      Finset.sum_le_sum fun q hq ↦ h2 q (Finset.mem_of_mem_erase hq)
  have hcard_erase := Finset.card_erase_add_one hq₀
  have htot := sum_tupleMult_eq p
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)

private lemma tendsto_log_log_natCast :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma mertens_cutoff_bounds {B : ℝ}
    (hB : ∀ x : ℝ, 3 ≤ x → |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log x)| ≤ B)
    {N k : ℕ} (hk : 1 ≤ k) (hN3 : 3 ^ (3 * k) ≤ N)
    (hLL : B + Real.log (3 * (k : ℝ)) + 2 + (k : ℝ) + 1 ≤ Real.log (Real.log (N : ℝ)))
    (z : ℝ) (hz : z = (N : ℝ) ^ (1 / (3 * (k : ℝ)))) :
    (3 ≤ z ∧ 0 ≤ z) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧
      |∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ - Real.log (Real.log (N : ℝ))| ≤
        B + Real.log (3 * (k : ℝ)) ∧
      (1 ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ ∧
        ∑ p ∈ Nat.primesLE ⌊z⌋₊, (p : ℝ)⁻¹ ≤
          (1 + B + Real.log (3 * (k : ℝ))) * Real.log (Real.log (N : ℝ))) ∧
      |∑ p ∈ Nat.primesLE ⌊z⌋₊, localPrimeMoment p 2 - Real.log (Real.log (N : ℝ))| ≤
        B + Real.log (3 * (k : ℝ)) + 2 ∧
      (0 ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, localPrimeMoment p 2 ∧
        (k : ℝ) / 2 ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, localPrimeMoment p 2 ∧
        ∑ p ∈ Nat.primesLE ⌊z⌋₊, localPrimeMoment p 2 ≤
          (1 + B + Real.log (3 * (k : ℝ)) + 2) * Real.log (Real.log (N : ℝ))) := by
  subst hz
  set z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
  set P := Nat.primesLE ⌊z⌋₊
  set L₀ : ℝ := Real.log (Real.log (N : ℝ))
  set U : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
  set L : ℝ := ∑ p ∈ P, localPrimeMoment p 2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 3 le_rfl)
  have hk_pos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
  have hz3 : 3 ≤ z := by
    have h3_eq : (3 : ℝ) = ((3 : ℝ) ^ (3 * k)) ^ (1 / (3 * (k : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((3 * k : ℕ) : ℝ) * (1 / (3 * (k : ℝ))) = 1 by push_cast; field_simp, Real.rpow_one]
    exact h3_eq ▸ Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN3)
      (one_div_nonneg.mpr hk_pos.le)
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    lt_of_lt_of_le (by positivity) (by exact_mod_cast hN3 : (3 : ℝ) ^ (3 * k) ≤ (N : ℝ))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3)
    ((le_self_pow₀ (by norm_num) (by omega)).trans
      (by exact_mod_cast hN3 : (3 : ℝ) ^ (3 * k) ≤ (N : ℝ))))
  have hloglogz : Real.log (Real.log z) = L₀ - Real.log (3 * (k : ℝ)) := by
    have hlogz : Real.log z = (1 / (3 * (k : ℝ))) * Real.log (N : ℝ) := by
      dsimp [z]; rw [Real.log_rpow hN_pos]
    dsimp [L₀]
    rw [hlogz, one_div, Real.log_mul (inv_ne_zero hk_pos.ne') hlogN_pos.ne', Real.log_inv]; ring
  have hlog3k_nn : 0 ≤ Real.log (3 * (k : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * k))
  have hL₀1 : 1 ≤ L₀ := by linarith
  have hU_abs : |U - L₀| ≤ B + Real.log (3 * (k : ℝ)) := by
    rw [show U - L₀ = (U - Real.log (Real.log z)) - Real.log (3 * (k : ℝ)) by rw [hloglogz]; ring]
    exact (abs_sub _ _).trans (add_le_add (hB z hz3) (by rw [abs_of_nonneg hlog3k_nn]))
  have hU1 : 1 ≤ U := by have := (abs_sub_le_iff.mp hU_abs).2; linarith
  have hU_le : U ≤ (1 + B + Real.log (3 * (k : ℝ))) * L₀ := by
    have := (abs_sub_le_iff.mp hU_abs).1; nlinarith
  have hsq_nn : 0 ≤ ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hL_eq : L = U - ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
    dsimp [L, U]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [localPrimeMoment_two, inv_pow]
  have hL_abs : |L - L₀| ≤ B + Real.log (3 * (k : ℝ)) + 2 := by
    rw [show L - L₀ = (U - L₀) - ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ by rw [hL_eq]; ring]
    refine (abs_sub _ _).trans (add_le_add hU_abs ?_)
    rw [abs_of_nonneg hsq_nn]; exact sum_primesLE_inv_sq_le_two ⌊z⌋₊
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun p hp ↦
    (localPrimeMoment_two_bounds (Nat.mem_primesLE.mp hp).2).1
  have hL_ge : (k : ℝ) / 2 ≤ L := by have := (abs_sub_le_iff.mp hL_abs).2; linarith
  have hL_le : L ≤ (1 + B + Real.log (3 * (k : ℝ)) + 2) * L₀ := by
    have := (abs_sub_le_iff.mp hL_abs).1; nlinarith
  change (3 ≤ z ∧ 0 ≤ z) ∧ 1 ≤ L₀ ∧ |U - L₀| ≤ B + Real.log (3 * (k : ℝ)) ∧
    (1 ≤ U ∧ U ≤ (1 + B + Real.log (3 * (k : ℝ))) * L₀) ∧
    |L - L₀| ≤ B + Real.log (3 * (k : ℝ)) + 2 ∧
    (0 ≤ L ∧ (k : ℝ) / 2 ≤ L ∧ L ≤ (1 + B + Real.log (3 * (k : ℝ)) + 2) * L₀)
  exact ⟨⟨hz3, by linarith⟩, hL₀1, hU_abs, ⟨hU1, hU_le⟩, hL_abs, ⟨hL_nn, hL_ge, hL_le⟩⟩

/-- Higher-multiplicity tuple sum bound: for `1 ≤ k`, the sum of `|∏ q ∈ image p, M_q(α_q)|`
over `k`-tuples in `Nat.primesLE ⌊N^(1/(3k))⌋₊` with `∀ q, α_q ≥ 2` and `∃ q, α_q ≥ 3` is
`O((log (log N)) ^ ((k - 1) / 2))`. -/
theorem isBigO_highMultTuples_sum {k : ℕ} (hk : 1 ≤ k) :
    (fun N : ℕ ↦
      let z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
      let P := Nat.primesLE ⌊z⌋₊
      ∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ P).filter (fun p ↦
          (∀ i : Fin k, 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
          (∃ i : Fin k, 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)),
        |∏ q ∈ Finset.univ.image p,
          localPrimeMoment q (Finset.univ.filter fun i ↦ p i = q).card|) =O[atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ ((k - 1) / 2)) := by
  obtain ⟨B, _, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  let r : ℕ := (k - 1) / 2
  let C_U : ℝ := 1 + B + Real.log (3 * (k : ℝ))
  let C : ℝ := ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ k * 2 ^ r * C_U ^ r
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (3 ^ (3 * k)),
    tendsto_log_log_natCast.eventually_ge_atTop
      (B + Real.log (3 * (k : ℝ)) + 2 + (k : ℝ) + 1)] with N hN3 hLL
  dsimp only
  set z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
  set P := Nat.primesLE ⌊z⌋₊
  set L₀ : ℝ := Real.log (Real.log (N : ℝ))
  have hm := mertens_cutoff_bounds hB hk hN3 hLL z rfl
  have hsub : (Fintype.piFinset fun _ : Fin k ↦ P).filter (fun p ↦
      (∀ i : Fin k, 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
      (∃ i : Fin k, 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)) ⊆
      highMultTuples P k r := by
    intro p hp; rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
    have h2 : ∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q := fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp.2.1 i
    have h3 : ∃ q ∈ Finset.univ.image p, 3 ≤ tupleMult p q := by
      obtain ⟨i, hi⟩ := hp.2.2
      exact ⟨p i, Finset.mem_image_of_mem p (Finset.mem_univ i), hi⟩
    exact mem_highMultTuples.mpr ⟨hp.1, h2, card_image_le_div_two_of_mult_ge_three h2 h3⟩
  have hsum_le : (∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ P).filter (fun p ↦
        (∀ i : Fin k, 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
        (∃ i : Fin k, 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)),
      |∏ q ∈ Finset.univ.image p,
        localPrimeMoment q (Finset.univ.filter fun i ↦ p i = q).card|) ≤
      ∑ p ∈ highMultTuples P k r,
        |∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
  have hbd := sum_highMultTuples_abs_prod_le P k r hm.2.2.2.1.1
  have hU_pow : (∑ p ∈ P, (p : ℝ)⁻¹) ^ r ≤ (C_U * L₀) ^ r :=
    pow_le_pow_left₀ (by linarith [hm.2.2.2.1.1]) hm.2.2.2.1.2 r
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (by linarith [hm.2.1]) r)]
  refine ((hsum_le.trans hbd).trans (mul_le_mul_of_nonneg_left hU_pow (by positivity))).trans_eq ?_
  dsimp [C]; rw [mul_pow]; ring

/-- Odd-moment tuple sum bound: for odd `k`, the sum of `∏ q ∈ image p, M_q(α_q)` over all
`k`-tuples in `Nat.primesLE ⌊N^(1/(3k))⌋₊` is `O((log (log N)) ^ ((k - 1) / 2))`. -/
theorem isBigO_oddTupleSum {k : ℕ} (hk : Odd k) :
    (fun N : ℕ ↦
      let z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
      let P := Nat.primesLE ⌊z⌋₊
      ∑ p ∈ Fintype.piFinset fun _ : Fin k ↦ P,
        ∏ q ∈ Finset.univ.image p,
          localPrimeMoment q (Finset.univ.filter fun i ↦ p i = q).card) =O[atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ ((k - 1) / 2)) := by
  obtain ⟨m, rfl⟩ := hk
  have hk1 : 1 ≤ 2 * m + 1 := by omega
  obtain ⟨B, _, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  let r : ℕ := (2 * m + 1 - 1) / 2
  let C_U : ℝ := 1 + B + Real.log (3 * ((2 * m + 1 : ℕ) : ℝ))
  let C : ℝ := ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * m + 1) * 2 ^ r * C_U ^ r
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (3 ^ (3 * (2 * m + 1))),
    tendsto_log_log_natCast.eventually_ge_atTop
      (B + Real.log (3 * ((2 * m + 1 : ℕ) : ℝ)) + 2 + ((2 * m + 1 : ℕ) : ℝ) + 1)] with
    N hN3 hLL
  dsimp only
  set z : ℝ := (N : ℝ) ^ (1 / (3 * ((2 * m + 1 : ℕ) : ℝ)))
  set P := Nat.primesLE ⌊z⌋₊
  set L₀ : ℝ := Real.log (Real.log (N : ℝ))
  have hm := mertens_cutoff_bounds hB hk1 hN3 hLL z rfl
  have hbd := sum_piFinset_localPrimeMoment_bound P (2 * m + 1) r hm.2.2.2.1.1 fun p _ h2 ↦ by
    have hm_le := card_image_le_of_mult_ge_two h2
    have hr_eq : r = m := by dsimp [r]; omega
    omega
  have hU_pow : (∑ p ∈ P, (p : ℝ)⁻¹) ^ r ≤ (C_U * L₀) ^ r :=
    pow_le_pow_left₀ (by linarith [hm.2.2.2.1.1]) hm.2.2.2.1.2 r
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (by linarith [hm.2.1]) r)]
  refine (hbd.trans (mul_le_mul_of_nonneg_left hU_pow (by positivity))).trans_eq ?_
  dsimp [C]; rw [mul_pow]; ring

/-! ### Central moment asymptotics and concrete witnesses -/

private lemma card_primesLE_le_self (M : ℕ) : (Nat.primesLE M).card ≤ M := by
  have hsub : Nat.primesLE M ⊆ Finset.Icc 1 M := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le, (Nat.mem_primesLE.mp hp).1⟩
  exact (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])

private lemma avg_centeredPrimeSum_pow_sub_tupleSum_le {N k s : ℕ} (hk : 1 ≤ k) (hsk : s ≤ k)
    (hN3 : 3 ^ (3 * k) ≤ N) (hz1 : 1 ≤ (N : ℝ) ^ (1 / (3 * (k : ℝ)))) :
    let z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
    let P := Nat.primesLE ⌊z⌋₊
    |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ s -
      ∑ p ∈ Fintype.piFinset fun _ : Fin s ↦ P,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤ 2 := by
  intro z P
  have hz0 : 0 ≤ z := by linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ (by norm_num : 1 ≤ 3)).trans hN3
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hexp : ∀ n, (∑ p ∈ P, centeredPrimeIndicator p n) ^ s =
      ∑ p ∈ Fintype.piFinset fun _ : Fin s ↦ P,
        ∏ q ∈ Finset.univ.image p, centeredPrimeIndicator q n ^ tupleMult p q := by
    intro n; rw [Finset.sum_pow' P (fun p ↦ centeredPrimeIndicator p n) s]
    exact Finset.sum_congr rfl fun p _ ↦ prod_comp_tuple p (fun q ↦ centeredPrimeIndicator q n)
  simp_rw [hexp]
  rw [Finset.sum_comm (s := Finset.Icc 1 N), Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ p ∈ Fintype.piFinset (fun _ : Fin s ↦ P),
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          ∏ q ∈ Finset.univ.image p, centeredPrimeIndicator q n ^ tupleMult p q -
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
      2 * z ^ s / (N : ℝ) := by
    intro p hp; rw [Fintype.mem_piFinset] at hp
    have hS : ∀ q ∈ Finset.univ.image p, q.Prime := fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact (Nat.mem_primesLE.mp (hp i)).2
    have hcrt := abs_avg_prod_centeredPrimeIndicator_sub_localPrimeMoment_le
      (Finset.univ.image p) hS (tupleMult p) hN1
    have hQ_le : ((∏ q ∈ Finset.univ.image p, q : ℕ) : ℝ) ≤ z ^ s := by
      rw [Nat.cast_prod]
      have h1 : ∏ q ∈ Finset.univ.image p, (q : ℝ) ≤ ∏ _q ∈ Finset.univ.image p, z :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun q hq ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
          exact (Nat.cast_le.mpr (Nat.mem_primesLE.mp (hp i)).1).trans (Nat.floor_le hz0))
      rw [Finset.prod_const] at h1
      exact h1.trans (pow_le_pow_right₀ hz1 ((Finset.card_image_le (f := p)).trans_eq (by simp)))
    exact hcrt.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hQ_le (by norm_num))
      hN_pos.le)
  have hcardP : (P.card : ℝ) ≤ z :=
    (Nat.cast_le.mpr (card_primesLE_le_self ⌊z⌋₊)).trans (Nat.floor_le hz0)
  have hz_pow : z ^ (2 * s) ≤ (N : ℝ) := by
    have h1 : z ^ (2 * s) ≤ z ^ (3 * k) := pow_le_pow_right₀ hz1 (by omega)
    have h2 : z ^ (3 * k) = (N : ℝ) := by
      dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      rw [show (1 / (3 * (k : ℝ))) * ((3 * k : ℕ) : ℝ) = 1 by push_cast; field_simp]
      exact Real.rpow_one (N : ℝ)
    linarith
  have hpi : ((Fintype.piFinset fun _ : Fin s ↦ P).card : ℝ) ≤ z ^ s := by
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcardP s
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hle1 : ((Fintype.piFinset fun _ : Fin s ↦ P).card : ℝ) * (2 * z ^ s / (N : ℝ)) ≤
      2 * z ^ (2 * s) / (N : ℝ) :=
    (mul_le_mul_of_nonneg_right hpi (by positivity)).trans_eq
      (by rw [show 2 * s = s + s by omega, pow_add]; ring)
  exact hle1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz_pow (by norm_num))
    hN_pos.le).trans_eq (by field_simp [hN_pos.ne']))

private lemma sum_piFinset_even_split (P : Finset ℕ) (r : ℕ) :
    ∑ p ∈ Fintype.piFinset fun _ : Fin (2 * r) ↦ P,
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) =
    (∑ p ∈ pairTuples P r, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2) +
      ∑ p ∈ (Fintype.piFinset fun _ : Fin (2 * r) ↦ P).filter (fun p ↦
          (∀ i : Fin (2 * r), 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
          (∃ i : Fin (2 * r), 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)),
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) := by
  let S_all := Fintype.piFinset (fun _ : Fin (2 * r) ↦ P)
  let S_hi := S_all.filter fun p ↦
    (∀ i : Fin (2 * r), 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
    (∃ i : Fin (2 * r), 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)
  have hsub : pairTuples P r ⊆ S_all := Finset.filter_subset _ S_all
  have hsplit := (Finset.sum_sdiff
    (f := fun p : Fin (2 * r) → ℕ ↦ ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q))
    hsub).symm
  have hpair_eq : ∑ p ∈ pairTuples P r,
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) =
      ∑ p ∈ pairTuples P r, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2 :=
    Finset.sum_congr rfl fun p hp ↦ Finset.prod_congr rfl fun q hq ↦ by
      rw [(mem_pairTuples.mp hp).2 q hq]
  have hsub_hi : S_hi ⊆ S_all \ pairTuples P r := by
    intro p hp; rw [Finset.mem_filter] at hp
    refine Finset.mem_sdiff.mpr ⟨hp.1, fun hpair ↦ ?_⟩
    rcases hp.2.2 with ⟨i, hi3⟩
    have hi2 := (mem_pairTuples.mp hpair).2 (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))
    change 3 ≤ tupleMult p (p i) at hi3; omega
  have hhi_eq : ∑ p ∈ S_all \ pairTuples P r,
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) =
      ∑ p ∈ S_hi, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) := by
    refine (Finset.sum_subset hsub_hi fun p hp hnot ↦ ?_).symm
    rw [Finset.mem_sdiff, Fintype.mem_piFinset, mem_pairTuples] at hp
    rw [Finset.mem_filter] at hnot
    have hnot2 : ¬ ∀ i : Fin (2 * r), 2 ≤ tupleMult p (p i) := by
      intro h2
      by_cases h3 : ∃ i : Fin (2 * r), 3 ≤ tupleMult p (p i)
      · exact hnot ⟨Fintype.mem_piFinset.mpr hp.1, h2, h3⟩
      · push Not at h3; refine hp.2 ⟨hp.1, fun q hq ↦ ?_⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; have := h2 i; have := h3 i; omega
    push Not at hnot2; rcases hnot2 with ⟨i, hi_lt⟩
    have hpos : 0 < tupleMult p (p i) :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem p (Finset.mem_univ i))
      (by rw [show tupleMult p (p i) = 1 by omega, localPrimeMoment_one])
  change ∑ p ∈ S_all, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q) =
    (∑ p ∈ pairTuples P r, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2) +
      ∑ p ∈ S_hi, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)
  rw [hsplit, hpair_eq, hhi_eq, add_comm]

private lemma abs_tupleSum_even_le (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (r : ℕ)
    (hU : 1 ≤ ∑ q ∈ P, (q : ℝ)⁻¹) :
    |∑ p ∈ Fintype.piFinset fun _ : Fin (2 * r) ↦ P,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
      ((2 * r - 1 : ℕ)‼ : ℝ) * (∑ q ∈ P, localPrimeMoment q 2) ^ r +
        (((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * (∑ q ∈ P, (q : ℝ)⁻¹) ^ r) := by
  rw [sum_piFinset_even_split]
  have hpair_le := sum_pairTuples_prod_le P (fun q ↦ localPrimeMoment q 2)
    (fun q hq ↦ (localPrimeMoment_two_bounds (hP q hq)).1) r
  have hpair_nn : 0 ≤ ∑ p ∈ pairTuples P r, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2 :=
    Finset.sum_nonneg fun p hp ↦ Finset.prod_nonneg fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (localPrimeMoment_two_bounds (hP (p i) ((mem_pairTuples.mp hp).1 i))).1
  have hsub_hi : (Fintype.piFinset fun _ : Fin (2 * r) ↦ P).filter (fun p ↦
      (∀ i : Fin (2 * r), 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
      (∃ i : Fin (2 * r), 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)) ⊆
      highMultTuples P (2 * r) r := by
    intro p hp; rw [Finset.mem_filter, Fintype.mem_piFinset] at hp
    have h2 : ∀ q ∈ Finset.univ.image p, 2 ≤ tupleMult p q := fun q hq ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hp.2.1 i
    exact mem_highMultTuples.mpr ⟨hp.1, h2, by have := card_image_le_of_mult_ge_two h2; omega⟩
  have hrem_le : |∑ p ∈ (Fintype.piFinset fun _ : Fin (2 * r) ↦ P).filter (fun p ↦
        (∀ i : Fin (2 * r), 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
        (∃ i : Fin (2 * r), 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)),
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * (∑ q ∈ P, (q : ℝ)⁻¹) ^ r :=
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ ↦ abs_nonneg _)).trans
      (sum_highMultTuples_abs_prod_le P (2 * r) r hU)
  exact (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hpair_nn).trans_le hpair_le) hrem_le)

private lemma log_log_rpow_div_sqrt_ge {N k : ℕ} (hk : 1 ≤ k)
    (hLL : 1 ≤ Real.log (Real.log (N : ℝ))) :
    let L₀ := Real.log (Real.log (N : ℝ))
    let g := L₀ ^ ((k : ℝ) / 2) * (1 / Real.sqrt L₀)
    1 ≤ g ∧ (∀ j : ℕ, j < k → L₀ ^ ((j : ℝ) / 2) ≤ g) ∧
      L₀ ^ ((k - 1) / 2) ≤ g := by
  intro L₀ g
  have hL₀_pos : 0 < L₀ := by linarith
  have hg_eq : g = L₀ ^ (((k : ℝ) - 1) / 2) := by
    dsimp [g]; rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hL₀_pos.le, ← Real.rpow_add hL₀_pos]
    congr 1; ring
  rw [hg_eq]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨Real.one_le_rpow hLL (by linarith), fun j hj ↦
    Real.rpow_le_rpow_of_exponent_le hLL (by
      have : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k - 1)
      rw [Nat.cast_sub hk, Nat.cast_one] at this; linarith), ?_⟩
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hLL ?_
  have h2 : (2 : ℝ) * (((k - 1) / 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (k - 1) 2
  rw [Nat.cast_sub hk, Nat.cast_one] at h2; linarith

private lemma exists_binomial_tail_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C_bin : ℝ, 0 ≤ C_bin ∧ ∀ᶠ N : ℕ in atTop,
      let z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
      let P := Nat.primesLE ⌊z⌋₊
      let L₀ : ℝ := Real.log (Real.log (N : ℝ))
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ k -
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ k| ≤
      C_bin * (L₀ ^ ((k : ℝ) / 2) * (1 / Real.sqrt L₀)) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  have hlog3k_nn : 0 ≤ Real.log (3 * (k : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * k))
  let C_U : ℝ := 1 + B + Real.log (3 * (k : ℝ))
  let C_L : ℝ := 1 + B + Real.log (3 * (k : ℝ)) + 2
  let C_even : ℕ → ℝ := fun r ↦
    2 + ((2 * r - 1 : ℕ)‼ : ℝ) * C_L ^ r +
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * C_U ^ r
  have hC_even_nn : ∀ r, 0 ≤ C_even r := fun r ↦ by dsimp [C_even]; positivity
  let D : ℕ → ℝ := fun j ↦
    if Even j then C_even (j / 2) else Real.sqrt (C_even (j / 2) * C_even (j / 2 + 1))
  have hD_nn : ∀ j, 0 ≤ D j := fun j ↦ by
    dsimp [D]; split_ifs <;> [exact hC_even_nn _; exact Real.sqrt_nonneg _]
  let C₁ : ℝ := 3 * (k : ℝ) + (B + Real.log (3 * (k : ℝ)))
  have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let C_bin : ℝ := ∑ j ∈ Finset.range k, (k.choose j : ℝ) * C₁ ^ (k - j) * D j
  refine ⟨C_bin, Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hC1_nn _)) (hD_nn j), ?_⟩
  filter_upwards [eventually_ge_atTop (3 ^ (3 * k)),
    tendsto_log_log_natCast.eventually_ge_atTop
      (B + Real.log (3 * (k : ℝ)) + 2 + (k : ℝ) + 1)] with N hN3 hLL
  intro z P L₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr ((one_le_pow₀ (by norm_num : 1 ≤ 3)).trans hN3)
  have hm := mertens_cutoff_bounds hB hk hN3 hLL z rfl
  set U : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹
  set L : ℝ := ∑ p ∈ P, localPrimeMoment p 2
  have hP_prime : ∀ q ∈ P, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp hq).2
  have heven_mom : ∀ r : ℕ, 2 * r ≤ k →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r) ≤
        C_even r * L₀ ^ r := by
    intro r hrk
    have hcrt := avg_centeredPrimeSum_pow_sub_tupleSum_le hk hrk hN3 (by linarith [hm.1.1])
    change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r) -
      ∑ p ∈ Fintype.piFinset fun _ : Fin (2 * r) ↦ P,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤ 2 at hcrt
    have htri := (abs_sub_le_iff.mp hcrt).1
    have htup := abs_tupleSum_even_le P hP_prime r hm.2.2.2.1.1
    have hL_nn : 0 ≤ L := hm.2.2.2.2.2.1
    have hU_nn : 0 ≤ U := by linarith [hm.2.2.2.1.1]
    have hL₀_pow1 : 1 ≤ L₀ ^ r := one_le_pow₀ hm.2.1
    have hL_pow : L ^ r ≤ (C_L * L₀) ^ r := pow_le_pow_left₀ hL_nn hm.2.2.2.2.2.2.2 r
    have hU_pow : U ^ r ≤ (C_U * L₀) ^ r := pow_le_pow_left₀ hU_nn hm.2.2.2.1.2 r
    have hle1 : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r) ≤
        2 + (((2 * r - 1 : ℕ)‼ : ℝ) * L ^ r +
          (((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * U ^ r)) := by
      linarith [le_abs_self (∑ p ∈ Fintype.piFinset fun _ : Fin (2 * r) ↦ P,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q))]
    have hle2 : 2 + (((2 * r - 1 : ℕ)‼ : ℝ) * L ^ r +
          (((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * U ^ r)) ≤
        2 * L₀ ^ r + (((2 * r - 1 : ℕ)‼ : ℝ) * (C_L * L₀) ^ r +
          (((r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (2 * r) * 2 ^ r * (C_U * L₀) ^ r)) :=
      add_le_add (by linarith [hL₀_pow1]) (add_le_add
        (mul_le_mul_of_nonneg_left hL_pow (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hU_pow (by positivity)))
    refine (hle1.trans hle2).trans_eq ?_
    dsimp [C_even]; rw [mul_pow, mul_pow]; ring
  have hj_mom : ∀ j : ℕ, j < k →
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, |∑ p ∈ P, centeredPrimeIndicator p n| ^ j ≤
        D j * L₀ ^ ((j : ℝ) / 2) := by
    intro j hjk
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hD : D (r + r) = C_even r := by
        dsimp [D]; rw [ite_eq_left ⟨r, rfl⟩, show (r + r) / 2 = r by omega]
      have hpow_eq : ∀ n, |∑ p ∈ P, centeredPrimeIndicator p n| ^ (r + r) =
          (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r) := fun n ↦ by
        rw [show r + r = 2 * r by omega, pow_mul, sq_abs, ← pow_mul]
      rw [hD]; simp_rw [hpow_eq]
      rw [show ((r + r : ℕ) : ℝ) / 2 = (r : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact heven_mom r (by omega)
    · have hD : D (2 * r + 1) = Real.sqrt (C_even r * C_even (r + 1)) := by
        dsimp [D]
        rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨r, rfl⟩), show (2 * r + 1) / 2 = r by omega]
      rw [hD]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
        (fun n ↦ |∑ p ∈ P, centeredPrimeIndicator p n| ^ r)
        (fun n ↦ |∑ p ∈ P, centeredPrimeIndicator p n| ^ (r + 1))
      have hprod_eq : ∀ n, |∑ p ∈ P, centeredPrimeIndicator p n| ^ r *
          |∑ p ∈ P, centeredPrimeIndicator p n| ^ (r + 1) =
          |∑ p ∈ P, centeredPrimeIndicator p n| ^ (2 * r + 1) := fun n ↦ by
        rw [← pow_add]; congr 1; omega
      have hsq1 : ∀ n, (|∑ p ∈ P, centeredPrimeIndicator p n| ^ r) ^ 2 =
          (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r) := fun n ↦ by
        rw [← pow_mul, mul_comm r 2, pow_mul, sq_abs, ← pow_mul]
      have hsq2 : ∀ n, (|∑ p ∈ P, centeredPrimeIndicator p n| ^ (r + 1)) ^ 2 =
          (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * (r + 1)) := fun n ↦ by
        rw [← pow_mul, mul_comm (r + 1) 2, pow_mul, sq_abs, ← pow_mul]
      simp_rw [hprod_eq, hsq1, hsq2] at hcs
      have h1 := heven_mom r (by omega)
      have h2 := heven_mom (r + 1) (by omega)
      have hc12 : 0 ≤ C_even r * C_even (r + 1) := mul_nonneg (hC_even_nn r) (hC_even_nn (r + 1))
      have hL₀_nn : 0 ≤ L₀ := by linarith [hm.2.1]
      have hr1_nn : 0 ≤ C_even r * L₀ ^ r := mul_nonneg (hC_even_nn r) (pow_nonneg hL₀_nn r)
      have hr2_lhs_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * (r + 1)) :=
        mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg ⟨r + 1, by ring⟩ _)
      have hcs_scaled : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          |∑ p ∈ P, centeredPrimeIndicator p n| ^ (2 * r + 1)) ^ 2 ≤
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * r)) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * (r + 1))) := by
        have h := mul_le_mul_of_nonneg_left hcs (sq_nonneg (N : ℝ)⁻¹)
        convert h using 1 <;> ring
      have hsq_avg : ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          |∑ p ∈ P, centeredPrimeIndicator p n| ^ (2 * r + 1)) ^ 2 ≤
          (C_even r * C_even (r + 1)) * L₀ ^ (2 * r + 1) :=
        (hcs_scaled.trans (mul_le_mul h1 h2 hr2_lhs_nn hr1_nn)).trans_eq
          (by rw [show 2 * r + 1 = r + (r + 1) by omega, pow_add]; ring)
      have hsqrt_le := Real.le_sqrt_of_sq_le hsq_avg
      rw [Real.sqrt_mul hc12] at hsqrt_le
      have hsqrt_L : Real.sqrt (L₀ ^ (2 * r + 1)) = L₀ ^ (((2 * r + 1 : ℕ) : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL₀_nn]; congr 1; ring
      rwa [hsqrt_L] at hsqrt_le
  have hE_bd : ∀ n ∈ Finset.Icc 1 N,
      |(cardDistinctFactors n : ℝ) - L₀ - ∑ p ∈ P, centeredPrimeIndicator p n| ≤ C₁ := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have htail := cardDistinctFactors_sub_cardDistinctFactorsLE_bounds hn.1 hn.2 hk
    have hcent := cardDistinctFactorsLE_sub_sum_inv_eq hm.1.2 hn.1
    rw [show (cardDistinctFactors n : ℝ) - L₀ - ∑ p ∈ P, centeredPrimeIndicator p n =
      ((cardDistinctFactors n : ℝ) - (cardDistinctFactorsLE z n : ℝ)) + (U - L₀) by
        dsimp [P, U]; linarith]
    refine (abs_add_le _ _).trans (add_le_add ?_ hm.2.2.1)
    rw [abs_of_nonneg htail.1]; exact htail.2
  have hbin_pt : ∀ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - L₀) ^ k - (∑ p ∈ P, centeredPrimeIndicator p n) ^ k =
      ∑ j ∈ Finset.range k, (k.choose j : ℝ) * (∑ p ∈ P, centeredPrimeIndicator p n) ^ j *
        ((cardDistinctFactors n : ℝ) - L₀ - ∑ p ∈ P, centeredPrimeIndicator p n) ^ (k - j) := by
    intro n _; set S_n := ∑ p ∈ P, centeredPrimeIndicator p n
    rw [show (cardDistinctFactors n : ℝ) - L₀ = S_n + ((cardDistinctFactors n : ℝ) - L₀ - S_n) by
      ring, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff_eq : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ k -
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ k =
      ∑ j ∈ Finset.range k, (k.choose j : ℝ) *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ j *
          ((cardDistinctFactors n : ℝ) - L₀ -
            ∑ p ∈ P, centeredPrimeIndicator p n) ^ (k - j)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hbin_pt,
      Finset.sum_comm (s := Finset.Icc 1 N), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hg_props := log_log_rpow_div_sqrt_ge hk hm.2.1
  rw [hdiff_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun j ↦ (k.choose j : ℝ) * C₁ ^ (k - j) *
      (D j * (L₀ ^ ((k : ℝ) / 2) * (1 / Real.sqrt L₀)))) fun j hj ↦ ?_).trans_eq ?_)
  · rw [Finset.mem_range] at hj
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    have hsum_abs : |∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ j *
        ((cardDistinctFactors n : ℝ) - L₀ -
          ∑ p ∈ P, centeredPrimeIndicator p n) ^ (k - j)| ≤
        C₁ ^ (k - j) * ∑ n ∈ Finset.Icc 1 N, |∑ p ∈ P, centeredPrimeIndicator p n| ^ j := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      rw [abs_mul, abs_pow, abs_pow, mul_comm (C₁ ^ (k - j))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hE_bd n hn) (k - j)) (pow_nonneg (abs_nonneg _) j)
    have hchoose_nn : (0 : ℝ) ≤ (k.choose j : ℝ) := Nat.cast_nonneg _
    have hterm1 : (k.choose j : ℝ) * ((N : ℝ)⁻¹ *
        |∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ j *
          ((cardDistinctFactors n : ℝ) - L₀ -
            ∑ p ∈ P, centeredPrimeIndicator p n) ^ (k - j)|) ≤
        (k.choose j : ℝ) * C₁ ^ (k - j) *
          ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, |∑ p ∈ P, centeredPrimeIndicator p n| ^ j) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_abs (inv_nonneg.mpr hN_pos.le))
        hchoose_nn).trans_eq (by ring)
    exact hterm1.trans
      (mul_le_mul_of_nonneg_left
        ((hj_mom j hj).trans (mul_le_mul_of_nonneg_left (hg_props.2.1 j hj) (hD_nn j)))
        (mul_nonneg hchoose_nn (pow_nonneg hC1_nn _)))
  · dsimp [C_bin]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Granville--Soundararajan Odd Central Moment Asymptotic**: for every odd `k : ℕ`,
`N⁻¹ ∑_{n ≤ N} (ω(n) - log (log N))^k = O((log (log N)) ^ (k / 2) / sqrt (log (log N)))`. -/
theorem isBigO_centralMoment_cardDistinctFactors_odd {k : ℕ} (hk : Odd k) :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ k) =O[atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) / 2) *
        (1 / Real.sqrt (Real.log (Real.log (N : ℝ))))) := by
  have hk1 : 1 ≤ k := hk.pos
  obtain ⟨C_bin, _, hbin⟩ := exists_binomial_tail_bound k hk1
  obtain ⟨C_odd, hC_odd_ev⟩ := (isBigO_oddTupleSum hk).bound
  obtain ⟨B, _, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
  let C_odd' := max C_odd 0
  refine Asymptotics.IsBigO.of_bound (C_bin + 2 + C_odd') ?_
  filter_upwards [hbin, hC_odd_ev, eventually_ge_atTop (3 ^ (3 * k)),
    tendsto_log_log_natCast.eventually_ge_atTop
      (B + Real.log (3 * (k : ℝ)) + 2 + (k : ℝ) + 1)] with N hbinN hoddN hN3 hLL
  dsimp only at hbinN hoddN ⊢
  set L₀ : ℝ := Real.log (Real.log (N : ℝ))
  set z : ℝ := (N : ℝ) ^ (1 / (3 * (k : ℝ)))
  set P := Nat.primesLE ⌊z⌋₊
  set g : ℝ := L₀ ^ ((k : ℝ) / 2) * (1 / Real.sqrt L₀)
  have hm := mertens_cutoff_bounds hB hk1 hN3 hLL z rfl
  have hg := log_log_rpow_div_sqrt_ge hk1 hm.2.1
  have hcrt := avg_centeredPrimeSum_pow_sub_tupleSum_le hk1 le_rfl hN3 (by linarith [hm.1.1])
  change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ k -
    ∑ p ∈ Fintype.piFinset fun _ : Fin k ↦ P,
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤ 2 at hcrt
  have hodd_abs : |∑ p ∈ Fintype.piFinset fun _ : Fin k ↦ P,
      ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤ C_odd' * g := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (by linarith [hm.2.1]) _)] at hoddN
    exact (hoddN.trans (mul_le_mul_of_nonneg_right (le_max_left C_odd 0)
      (pow_nonneg (by linarith [hm.2.1]) _))).trans
      (mul_le_mul_of_nonneg_left hg.2.2 (le_max_right C_odd 0))
  have hg_nn : 0 ≤ g :=
    mul_nonneg (Real.rpow_nonneg (by linarith [hm.2.1]) _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hg_nn]
  set A := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ k
  set B_sum := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ k
  set T_sum := ∑ p ∈ Fintype.piFinset fun _ : Fin k ↦ P,
    ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)
  have htri1 := abs_add_le (A - B_sum) B_sum
  have htri2 := abs_add_le (B_sum - T_sum) T_sum
  rw [sub_add_cancel] at htri1 htri2
  have h2g : (2 : ℝ) ≤ 2 * g := by linarith [hg.1]
  linarith

/-- **Granville--Soundararajan Even Central Moment Asymptotic**: for every even `k : ℕ`,
`N⁻¹ ∑_{n ≤ N} (ω(n) - log (log N))^k - (k! / (2^(k/2) * (k/2)!)) * (log (log N))^(k/2) =
O((log (log N)) ^ (k / 2) / sqrt (log (log N)))`. -/
theorem isBigO_centralMoment_cardDistinctFactors_even {k : ℕ} (hk : Even k) :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ k -
      ((k.factorial : ℝ) / ((2 : ℝ) ^ (k / 2) * ((k / 2).factorial : ℝ))) *
        (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) / 2)) =O[atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ ((k : ℝ) / 2) *
        (1 / Real.sqrt (Real.log (Real.log (N : ℝ))))) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsum : (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.zero_div, mul_one,
      CharP.cast_eq_zero, zero_div, Real.rpow_zero]
    rw [hsum]; simp
  · obtain ⟨m0, rfl⟩ := hk
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m0 ≠ 0)
    rw [show m0 + m0 = 2 * (m + 1) by omega]
    set M : ℕ := m + 1
    have hk1 : 1 ≤ 2 * M := by omega
    obtain ⟨C_bin, _, hbin⟩ := exists_binomial_tail_bound (2 * M) hk1
    obtain ⟨C_hi, hC_hi_ev⟩ := (isBigO_highMultTuples_sum hk1).bound
    obtain ⟨B, _, hB⟩ := exists_abs_sum_primesLE_inv_sub_log_log_le
    have hlog3k_nn : 0 ≤ Real.log (3 * ((2 * M : ℕ) : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 3 * (2 * M)))
    let C_hi' := max C_hi 0
    let C_Ldiff : ℝ := B + Real.log (3 * ((2 * M : ℕ) : ℝ)) + 2
    let C_L : ℝ := 1 + B + Real.log (3 * ((2 * M : ℕ) : ℝ)) + 2
    let df : ℝ := ((2 * M - 1 : ℕ)‼ : ℝ)
    let C_pair : ℝ := df * (((M : ℝ) / 2) * (M : ℝ) * C_L ^ m)
    let C_mert : ℝ := df * (C_Ldiff * (M : ℝ) * C_L ^ m)
    have hdf_nn : 0 ≤ df := Nat.cast_nonneg _
    refine Asymptotics.IsBigO.of_bound (C_bin + 2 + C_hi' + C_pair + C_mert) ?_
    filter_upwards [hbin, hC_hi_ev, eventually_ge_atTop (3 ^ (3 * (2 * M))),
      tendsto_log_log_natCast.eventually_ge_atTop
        (B + Real.log (3 * ((2 * M : ℕ) : ℝ)) + 2 + ((2 * M : ℕ) : ℝ) + 1)] with
      N hbinN hhiN hN3 hLL
    dsimp only at hbinN hhiN ⊢
    set L₀ : ℝ := Real.log (Real.log (N : ℝ))
    set z : ℝ := (N : ℝ) ^ (1 / (3 * ((2 * M : ℕ) : ℝ))); set P := Nat.primesLE ⌊z⌋₊
    set L : ℝ := ∑ p ∈ P, localPrimeMoment p 2
    set g : ℝ := L₀ ^ (((2 * M : ℕ) : ℝ) / 2) * (1 / Real.sqrt L₀)
    have hm := mertens_cutoff_bounds hB hk1 hN3 hLL z rfl
    have hP_prime : ∀ q ∈ P, q.Prime := fun q hq ↦ (Nat.mem_primesLE.mp hq).2
    have hL_nn : 0 ≤ L := hm.2.2.2.2.2.1; have hL_le : L ≤ C_L * L₀ := hm.2.2.2.2.2.2.2
    have hL_abs : |L - L₀| ≤ C_Ldiff := hm.2.2.2.2.1
    have hL_ge : (M : ℝ) / 2 ≤ L := by
      have hcast : ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) := by push_cast; ring
      linarith [hm.2.2.2.2.2.2.1]
    have hg := log_log_rpow_div_sqrt_ge hk1 hm.2.1
    have hcrt := avg_centeredPrimeSum_pow_sub_tupleSum_le hk1 le_rfl hN3 (by linarith [hm.1.1])
    change |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * M) -
      ∑ p ∈ Fintype.piFinset fun _ : Fin (2 * M) ↦ P,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤ 2 at hcrt
    have hsplit := sum_piFinset_even_split P M
    let S_all := Fintype.piFinset (fun _ : Fin (2 * M) ↦ P)
    let S_hi := S_all.filter fun p ↦
      (∀ i : Fin (2 * M), 2 ≤ (Finset.univ.filter fun j ↦ p j = p i).card) ∧
      (∃ i : Fin (2 * M), 3 ≤ (Finset.univ.filter fun j ↦ p j = p i).card)
    have hhi_abs : |∑ p ∈ S_hi, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)| ≤
        C_hi' * g := by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (by linarith [hm.2.1]) _)] at hhiN
      exact ((Finset.abs_sum_le_sum_abs _ _).trans hhiN).trans
        ((mul_le_mul_of_nonneg_right (le_max_left C_hi 0)
          (pow_nonneg (by linarith [hm.2.1]) _)).trans
          (mul_le_mul_of_nonneg_left hg.2.2 (le_max_right C_hi 0)))
    have hpair_hi := sum_pairTuples_prod_le P (fun q ↦ localPrimeMoment q 2)
      (fun q hq ↦ (localPrimeMoment_two_bounds (hP_prime q hq)).1) M
    have hpair_lo := le_sum_pairTuples_prod P (fun q ↦ localPrimeMoment q 2)
      (fun q hq ↦ (localPrimeMoment_two_bounds (hP_prime q hq)).1)
      (fun q hq ↦ (localPrimeMoment_two_bounds (hP_prime q hq)).2) M hL_ge
    have hr_eq : (2 * M - 1) / 2 = m := by omega
    have hLm_g : L₀ ^ m ≤ g := hr_eq ▸ hg.2.2
    have hm_eq : M - 1 = m := by omega
    have hpair_diff : |∑ p ∈ pairTuples P M,
        ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2 - df * L ^ M| ≤ C_pair * g := by
      have hsub_nn : 0 ≤ L - (M : ℝ) / 2 := sub_nonneg.mpr hL_ge
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) / 2 := by positivity
      have hpow_le : (L - (M : ℝ) / 2) ^ M ≤ L ^ M := pow_le_pow_left₀ hsub_nn (by linarith) M
      have habs1 : |∑ p ∈ pairTuples P M, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2 -
          df * L ^ M| ≤ df * (L ^ M - (L - (M : ℝ) / 2) ^ M) :=
        abs_le.mpr ⟨by linarith [hpair_lo],
          by linarith [hpair_hi, mul_nonneg hdf_nn (sub_nonneg.mpr hpow_le)]⟩
      have hpow_diff : L ^ M - (L - (M : ℝ) / 2) ^ M ≤ ((M : ℝ) / 2) * (M : ℝ) * L ^ m := by
        have hp := abs_pow_sub_pow_le (a := L) (b := L - (M : ℝ) / 2) (n := M)
        rw [abs_of_nonneg (sub_nonneg.mpr hpow_le),
          show L - (L - (M : ℝ) / 2) = (M : ℝ) / 2 by ring,
          abs_of_nonneg hM_nn, abs_of_nonneg hL_nn, abs_of_nonneg hsub_nn,
          max_eq_left (by linarith), hm_eq] at hp
        simpa only using hp
      have h1 : df * (L ^ M - (L - (M : ℝ) / 2) ^ M) ≤
          df * (((M : ℝ) / 2) * (M : ℝ) * (C_L * L₀) ^ m) :=
        mul_le_mul_of_nonneg_left (hpow_diff.trans (by gcongr)) hdf_nn
      exact (habs1.trans h1).trans ((by dsimp [C_pair]; rw [mul_pow]; ring :
        df * (((M : ℝ) / 2) * (M : ℝ) * (C_L * L₀) ^ m) = C_pair * L₀ ^ m) ▸
          mul_le_mul_of_nonneg_left hLm_g (by dsimp [C_pair]; positivity))
    have hmert_diff : |df * L ^ M - df * L₀ ^ M| ≤ C_mert * g := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hdf_nn]
      have hp := abs_pow_sub_pow_le (a := L) (b := L₀) (n := M)
      have hmax : max |L| |L₀| ≤ C_L * L₀ := by
        rw [abs_of_nonneg hL_nn, abs_of_nonneg (by linarith [hm.2.1])]
        exact max_le hL_le (by dsimp [C_L]; nlinarith [hm.2.1])
      rw [hm_eq] at hp
      have hmax_nn : 0 ≤ max |L| |L₀| := le_max_of_le_left (abs_nonneg L)
      have hp_bound : |L - L₀| * (M : ℝ) * max |L| |L₀| ^ m ≤
          C_Ldiff * (M : ℝ) * (C_L * L₀) ^ m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL_abs (Nat.cast_nonneg M))
          (pow_le_pow_left₀ hmax_nn hmax m) (pow_nonneg hmax_nn m) (by positivity)
      have hp2 := mul_le_mul_of_nonneg_left (hp.trans hp_bound) hdf_nn
      exact hp2.trans ((by dsimp [C_mert]; rw [mul_pow]; ring :
        df * (C_Ldiff * (M : ℝ) * (C_L * L₀) ^ m) = C_mert * L₀ ^ m) ▸
          mul_le_mul_of_nonneg_left hLm_g (by dsimp [C_mert]; positivity))
    have hmain_eq : (((2 * M).factorial : ℝ) /
        ((2 : ℝ) ^ (2 * M / 2) * ((2 * M / 2).factorial : ℝ))) *
        L₀ ^ (((2 * M : ℕ) : ℝ) / 2) = df * L₀ ^ M := by
      rw [show 2 * M / 2 = M by omega, show ((2 * M : ℕ) : ℝ) / 2 = (M : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      dsimp [df]; rw [doubleFactorial_two_mul_sub_one_cast M]
    have hg_nn : 0 ≤ g :=
      mul_nonneg (Real.rpow_nonneg (by linarith [hm.2.1]) _)
        (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    rw [hmain_eq, Real.norm_eq_abs, Real.norm_of_nonneg hg_nn]
    set A := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ((cardDistinctFactors n : ℝ) - L₀) ^ (2 * M)
    set B_sum := (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ P, centeredPrimeIndicator p n) ^ (2 * M)
    set T_sum := ∑ p ∈ S_all, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)
    set P_sum := ∑ p ∈ pairTuples P M, ∏ q ∈ Finset.univ.image p, localPrimeMoment q 2
    set H_sum := ∑ p ∈ S_hi, ∏ q ∈ Finset.univ.image p, localPrimeMoment q (tupleMult p q)
    have ha1 := abs_add_le (A - B_sum) (B_sum - T_sum)
    have ha2 := abs_add_le (A - T_sum) (T_sum - df * L₀ ^ M)
    have ha3 := abs_add_le ((P_sum - df * L ^ M) + (df * L ^ M - df * L₀ ^ M)) H_sum
    have ha4 := abs_add_le (P_sum - df * L ^ M) (df * L ^ M - df * L₀ ^ M)
    rw [show (A - B_sum) + (B_sum - T_sum) = A - T_sum by ring] at ha1
    rw [show (A - T_sum) + (T_sum - df * L₀ ^ M) = A - df * L₀ ^ M by ring] at ha2
    rw [show ((P_sum - df * L ^ M) + (df * L ^ M - df * L₀ ^ M)) + H_sum =
      (P_sum + H_sum) - df * L₀ ^ M by ring, ← hsplit] at ha3
    have h2g : (2 : ℝ) ≤ 2 * g := by linarith [hg.1]
    linarith

/-- Non-vacuity witness at `k = 0`: the zeroth central moment of `cardDistinctFactors` matches
`1` identically for all `N ≥ 1`. -/
theorem isBigO_centralMoment_cardDistinctFactors_zero :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ 0 -
      (((0 : ℕ).factorial : ℝ) / ((2 : ℝ) ^ (0 / 2) * (((0 / 2 : ℕ)).factorial : ℝ))) *
        (Real.log (Real.log (N : ℝ))) ^ ((0 : ℝ) / 2)) =O[atTop]
      (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ ((0 : ℝ) / 2) *
        (1 / Real.sqrt (Real.log (Real.log (N : ℝ))))) := by
  convert isBigO_centralMoment_cardDistinctFactors_even ⟨0, rfl⟩ <;> simp

/-- Non-vacuity witness at `k = 1`: the first central moment of `cardDistinctFactors` around
`log (log N)` is `O(1)`. -/
theorem isBigO_centralMoment_cardDistinctFactors_one :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ)))) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  have h_eq : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ)))) =
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ 1) := by ext N; simp
  have h_rhs : (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ (((1 : ℕ) : ℝ) / 2) *
      (1 / Real.sqrt (Real.log (Real.log (N : ℝ))))) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [tendsto_log_log_natCast.eventually_ge_atTop 1] with N hLL
    have hne : (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by linarith) _).ne'
    rw [show (Real.log (Real.log (N : ℝ))) ^ (((1 : ℕ) : ℝ) / 2) *
      (1 / Real.sqrt (Real.log (Real.log (N : ℝ)))) = 1 by
        rw [Nat.cast_one, Real.sqrt_eq_rpow]; field_simp, norm_one, mul_one]
  rw [h_eq]; exact (isBigO_centralMoment_cardDistinctFactors_odd odd_one).trans h_rhs

/-- Non-vacuity witness at `k = 2`: the second central moment (variance) of `cardDistinctFactors`
around `log (log N)` satisfies `N⁻¹ ∑_{n ≤ N} (ω(n) - log (log N))^2 - log (log N) =
O(sqrt (log (log N)))`. -/
theorem isBigO_centralMoment_cardDistinctFactors_two :
    (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ 2 -
      Real.log (Real.log (N : ℝ))) =O[atTop]
      (fun N : ℕ ↦ Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
  have h_eq : (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ 2 -
      Real.log (Real.log (N : ℝ))) =ᶠ[atTop]
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((cardDistinctFactors n : ℝ) - Real.log (Real.log (N : ℝ))) ^ 2 -
        (((2 : ℕ).factorial : ℝ) / ((2 : ℝ) ^ (2 / 2) * (((2 / 2 : ℕ)).factorial : ℝ))) *
          (Real.log (Real.log (N : ℝ))) ^ (((2 : ℕ) : ℝ) / 2)) := by
    filter_upwards [tendsto_log_log_natCast.eventually_ge_atTop 1] with N _
    norm_num
  have h_rhs : (fun N : ℕ ↦ (Real.log (Real.log (N : ℝ))) ^ (((2 : ℕ) : ℝ) / 2) *
      (1 / Real.sqrt (Real.log (Real.log (N : ℝ))))) =ᶠ[atTop]
      (fun N : ℕ ↦ Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
    filter_upwards [tendsto_log_log_natCast.eventually_ge_atTop 1] with N _
    rw [show (Real.log (Real.log (N : ℝ))) ^ (((2 : ℕ) : ℝ) / 2) =
      Real.log (Real.log (N : ℝ)) by norm_num, mul_one_div, Real.div_sqrt]
  exact (isBigO_centralMoment_cardDistinctFactors_even even_two).congr' h_eq.symm h_rhs

end PaperLib.ArithmeticFunction
