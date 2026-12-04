module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Prime Cycles in Random Permutations and Dixon's Prime-Cycle Estimate

This module develops the cycle-type recognition predicates, exact first and second cycle-count
moments, and quantitative second-moment prime-cycle probability estimates underlying Dixon's
theorem on random generation of finite symmetric and alternating groups, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `PaperLib.Equiv.Perm.IsUniquePrimeCycle` and `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle`:
  permutations having a unique cycle of length `q` with all remaining cycle lengths coprime to
  `q`, versus permutations having a unique cycle of length divisible by `q`; conjugacy invariance,
  equivalence for primes `q` with `Fintype.card α < 2 * q`, explicit power extraction producing
  a `q`-cycle, and the degree-`14` cyclic-rotation sharpness counterexample showing that
  `IsUniquePrimeDivCycle 7` does not suffice to extract a `7`-cycle in
  `Subgroup.zpowers (finRotate 14)`;
* exact first and second factorial moments of cycle-length counts `σ.cycleType.count ℓ` over
  `Equiv.Perm (Fin n)` and quantitative upper and lower bounds on the uniform probability of
  `IsUniquePrimeCycle q`;
* the logarithmic prime window `PaperLib.Equiv.Perm.primeCycleWindow n` (`(Real.log n) ^ 2 ≤ q`
  and `q + 3 ≤ n`), the window predicates `PaperLib.Equiv.Perm.HasWindowPrimeCycle` and
  `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle`, and Dixon's quantitative estimate showing that for
  all sufficiently large `n`, a uniformly random permutation in `Equiv.Perm (Fin n)` satisfies
  `HasWindowPrimeCycle n` with probability at least `1 - 4 / (3 * Real.log (Real.log n))`.

## Main definitions

- `PaperLib.Equiv.Perm.IsUniquePrimeCycle`: unique `q`-cycle with all other cycle lengths coprime
  to `q`.
- `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle`: unique cycle length divisible by `q`.
- `PaperLib.Equiv.Perm.primeCycleWindow`: primes `q` satisfying `(Real.log n) ^ 2 ≤ q` and
  `q + 3 ≤ n`.
- `PaperLib.Equiv.Perm.HasWindowPrimeCycle`, `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle`:
  existence of a prime `q ∈ primeCycleWindow n` witnessing `IsUniquePrimeCycle q` or
  `IsUniquePrimeDivCycle q`.

## Main results

- `PaperLib.Equiv.Perm.IsUniquePrimeCycle.conj`, `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle.conj`,
  `PaperLib.Equiv.Perm.IsUniquePrimeCycle.isUniquePrimeDivCycle`,
  `PaperLib.Equiv.Perm.isUniquePrimeCycle_iff_count_eq_one_and_forall_count_mul_eq_zero`,
  `PaperLib.Equiv.Perm.isUniquePrimeCycle_iff_count_eq_one_of_card_lt`,
  `PaperLib.Equiv.Perm.isUniquePrimeCycle_iff_isUniquePrimeDivCycle_of_card_lt`
- `PaperLib.Equiv.Perm.IsUniquePrimeCycle.isCycle_pow_prod_erase_and_card_support`,
  `PaperLib.Equiv.Perm.IsUniquePrimeCycle.exists_pow_isCycle_card_support`,
  `PaperLib.Equiv.Perm.not_exists_pow_isCycle_card_support_seven_finRotate14`
- `PaperLib.Equiv.Perm.sum_cycleType_count`, `PaperLib.Equiv.Perm.sum_cycleType_count_mul_le`,
  `PaperLib.Equiv.Perm.sum_cycleType_count_mul_sub_one_le`,
  `PaperLib.Equiv.Perm.card_filter_isUniquePrimeCycle_div_factorial_le`,
  `PaperLib.Equiv.Perm.le_card_filter_isUniquePrimeCycle_div_factorial`,
  `PaperLib.Equiv.Perm.le_card_filter_isUniquePrimeCycle_div_factorial_log`
- `PaperLib.Equiv.Perm.HasWindowPrimeCycle.conj`,
  `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle.conj`,
  `PaperLib.Equiv.Perm.eventually_hasWindowPrimeCycle_prob_ge`,
  `PaperLib.Equiv.Perm.eventually_hasWindowPrimeDivCycle_prob_ge`,
  `PaperLib.Equiv.Perm.tendsto_hasWindowPrimeCycle_prob`,
  `PaperLib.Equiv.Perm.tendsto_hasWindowPrimeDivCycle_prob`

## References

- J. D. Dixon, *The probability of generating the symmetric group*, Math. Z. 110 (1969),
  199-205, doi:10.1007/bf01110210.
- L. Babai, *The probability of generating the symmetric group*, J. Combin. Theory Ser. A 52
  (1989), 148-153, doi:10.1016/0097-3165(89)90068-x.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Springer, 1996,
  doi:10.1007/978-1-4612-0731-3.
- H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, ISBN 978-0-12-749650-4.

## Tags

permutation group, symmetric group, cycle type, prime cycle, Dixon's theorem, second moment
-/

public section

open Filter Finset Equiv.Perm
open Equiv (Perm)
open scoped Nat

namespace PaperLib.Equiv.Perm

/-! ### Unique Prime Cycles, Divisibility Cycles, and Power Extraction -/

section UniquePrimeCycle

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation `σ : Equiv.Perm α` has a *unique coprime `q`-cycle* if `σ.cycleType` contains `q`
with multiplicity `1` and every other cycle length in `σ.cycleType` is coprime to `q`. -/
def IsUniquePrimeCycle (q : ℕ) (σ : Equiv.Perm α) : Prop :=
  σ.cycleType.count q = 1 ∧ ∀ c ∈ σ.cycleType, c ≠ q → Nat.Coprime c q

/-- Defining equivalence for `PaperLib.Equiv.Perm.IsUniquePrimeCycle`. -/
theorem isUniquePrimeCycle_def (q : ℕ) (σ : Equiv.Perm α) :
    IsUniquePrimeCycle q σ ↔
      σ.cycleType.count q = 1 ∧ ∀ c ∈ σ.cycleType, c ≠ q → Nat.Coprime c q :=
  Iff.rfl

/-- Decidability of `PaperLib.Equiv.Perm.IsUniquePrimeCycle q` on a finite decidable type. -/
instance instDecidablePredIsUniquePrimeCycle (q : ℕ) :
    DecidablePred (IsUniquePrimeCycle q (α := α)) :=
  fun σ ↦ decidable_of_iff' _ (isUniquePrimeCycle_def q σ)

/-- `PaperLib.Equiv.Perm.IsUniquePrimeCycle` is invariant under conjugation. -/
theorem IsUniquePrimeCycle.conj {q : ℕ} {σ τ : Equiv.Perm α} (hσ : IsUniquePrimeCycle q σ) :
    IsUniquePrimeCycle q (τ * σ * τ⁻¹) := by
  rwa [isUniquePrimeCycle_def, cycleType_conj]

/-- Conjugating a permutation preserves `PaperLib.Equiv.Perm.IsUniquePrimeCycle`. -/
@[simp, grind =]
theorem isUniquePrimeCycle_conj_iff (q : ℕ) (σ τ : Equiv.Perm α) :
    IsUniquePrimeCycle q (τ * σ * τ⁻¹) ↔ IsUniquePrimeCycle q σ :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (τ := τ⁻¹), fun h ↦ h.conj⟩

/-- Conjugacy-relation transfer for `PaperLib.Equiv.Perm.IsUniquePrimeCycle`. -/
theorem IsUniquePrimeCycle.of_isConj {q : ℕ} {σ ρ : Equiv.Perm α}
    (hσ : IsUniquePrimeCycle q σ) (hconj : IsConj σ ρ) : IsUniquePrimeCycle q ρ := by
  obtain ⟨τ, rfl⟩ := isConj_iff.mp hconj
  exact hσ.conj

/-- A permutation `σ : Equiv.Perm α` has a *unique `q`-divisible cycle* if exactly one part of
`σ.cycleType` (counted with multiplicity) is divisible by `q`. -/
def IsUniquePrimeDivCycle (q : ℕ) (σ : Equiv.Perm α) : Prop :=
  (σ.cycleType.filter (q ∣ ·)).card = 1

/-- Defining equivalence for `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle`. -/
theorem isUniquePrimeDivCycle_def (q : ℕ) (σ : Equiv.Perm α) :
    IsUniquePrimeDivCycle q σ ↔ (σ.cycleType.filter (q ∣ ·)).card = 1 :=
  Iff.rfl

/-- Decidability of `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle q` on a finite decidable
type. -/
instance instDecidablePredIsUniquePrimeDivCycle (q : ℕ) :
    DecidablePred (IsUniquePrimeDivCycle q (α := α)) :=
  fun σ ↦ decidable_of_iff' _ (isUniquePrimeDivCycle_def q σ)

/-- `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle` is invariant under conjugation. -/
theorem IsUniquePrimeDivCycle.conj {q : ℕ} {σ τ : Equiv.Perm α}
    (hσ : IsUniquePrimeDivCycle q σ) : IsUniquePrimeDivCycle q (τ * σ * τ⁻¹) := by
  rwa [isUniquePrimeDivCycle_def, cycleType_conj]

/-- Conjugating a permutation preserves `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle`. -/
@[simp, grind =]
theorem isUniquePrimeDivCycle_conj_iff (q : ℕ) (σ τ : Equiv.Perm α) :
    IsUniquePrimeDivCycle q (τ * σ * τ⁻¹) ↔ IsUniquePrimeDivCycle q σ :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (τ := τ⁻¹), fun h ↦ h.conj⟩

/-- Conjugacy-relation transfer for `PaperLib.Equiv.Perm.IsUniquePrimeDivCycle`. -/
theorem IsUniquePrimeDivCycle.of_isConj {q : ℕ} {σ ρ : Equiv.Perm α}
    (hσ : IsUniquePrimeDivCycle q σ) (hconj : IsConj σ ρ) : IsUniquePrimeDivCycle q ρ := by
  obtain ⟨τ, rfl⟩ := isConj_iff.mp hconj
  exact hσ.conj

/-- For a prime `q`, `IsUniquePrimeCycle q σ` implies `IsUniquePrimeDivCycle q σ`: no cycle length
other than `q` can be divisible by `q`. -/
theorem IsUniquePrimeCycle.isUniquePrimeDivCycle {q : ℕ} (hq : q.Prime) {σ : Equiv.Perm α}
    (hσ : IsUniquePrimeCycle q σ) : IsUniquePrimeDivCycle q σ := by
  rw [isUniquePrimeDivCycle_def]
  have hfilter : σ.cycleType.filter (q ∣ ·) = σ.cycleType.filter (q = ·) := by
    refine Multiset.filter_congr fun c hc ↦ ⟨fun hdvd ↦ ?_, fun hqc ↦ hqc ▸ dvd_refl q⟩
    by_contra hne
    exact (hq.dvd_iff_not_coprime.mp hdvd) (hσ.2 c hc (Ne.symm hne)).symm
  rw [hfilter, ← Multiset.count_eq_card_filter_eq]
  exact hσ.1

/-- When `q` is prime and `Fintype.card α < 2 * q`, `IsUniquePrimeCycle q σ` and
`IsUniquePrimeDivCycle q σ` are equivalent because no cycle length can be a proper multiple of
`q`. -/
theorem isUniquePrimeCycle_iff_isUniquePrimeDivCycle_of_card_lt {q : ℕ} (hq : q.Prime)
    (hlt : Fintype.card α < 2 * q) {σ : Equiv.Perm α} :
    IsUniquePrimeCycle q σ ↔ IsUniquePrimeDivCycle q σ := by
  refine ⟨fun h ↦ h.isUniquePrimeDivCycle hq, fun h ↦ ?_⟩
  rw [isUniquePrimeDivCycle_def] at h
  have hfilter : σ.cycleType.filter (q ∣ ·) = σ.cycleType.filter (q = ·) := by
    refine Multiset.filter_congr fun c hc ↦ ⟨fun hdvd ↦ ?_, fun hqc ↦ hqc ▸ dvd_refl q⟩
    obtain ⟨k, rfl⟩ := hdvd
    have hc2 : 2 ≤ q * k := two_le_of_mem_cycleType hc
    have hcle : q * k ≤ Fintype.card α := (Multiset.le_sum_of_mem hc).trans σ.sum_cycleType_le
    have hk1 : k = 1 := by nlinarith [hq.two_le]
    rw [hk1, mul_one]
  rw [hfilter, ← Multiset.count_eq_card_filter_eq] at h
  refine ⟨h, fun c hc hne ↦ (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ hne ?_).symm⟩
  obtain ⟨k, rfl⟩ := hdvd
  have hc2 : 2 ≤ q * k := two_le_of_mem_cycleType hc
  have hcle : q * k ≤ Fintype.card α := (Multiset.le_sum_of_mem hc).trans σ.sum_cycleType_le
  have hk1 : k = 1 := by nlinarith [hq.two_le]
  rw [hk1, mul_one]

/-- Cycle-count criterion for `IsUniquePrimeCycle`: for a prime `q`, `IsUniquePrimeCycle q σ` holds
if and only if `σ.cycleType.count q = 1` and `σ.cycleType.count (m * q) = 0` for every integer
`m` with `2 ≤ m ≤ Fintype.card α / q`. -/
theorem isUniquePrimeCycle_iff_count_eq_one_and_forall_count_mul_eq_zero {q : ℕ} (hq : q.Prime)
    {σ : Equiv.Perm α} :
    IsUniquePrimeCycle q σ ↔
      σ.cycleType.count q = 1 ∧
        ∀ m ∈ Finset.Icc 2 (Fintype.card α / q), σ.cycleType.count (m * q) = 0 := by
  refine ⟨fun ⟨hcnt, hcop⟩ ↦ ⟨hcnt, fun m hm ↦ Multiset.count_eq_zero.mpr fun hmem ↦ ?_⟩,
    fun ⟨hcnt, hzero⟩ ↦ ⟨hcnt, fun c hc hne ↦ (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm⟩⟩
  · have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hne : m * q ≠ q := by nlinarith [hq.pos]
    exact (hq.dvd_iff_not_coprime.mp (dvd_mul_left q m)) (hcop (m * q) hmem hne).symm
  · obtain ⟨m, rfl⟩ := hdvd
    have hc2 : 2 ≤ q * m := two_le_of_mem_cycleType hc
    have hcle : q * m ≤ Fintype.card α := (Multiset.le_sum_of_mem hc).trans σ.sum_cycleType_le
    have hm2 : 2 ≤ m := by
      by_contra hlt
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> [omega; exact hne (mul_one q)]
    have hm_le : m ≤ Fintype.card α / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
    exact Multiset.count_eq_zero.mp (hzero m (Finset.mem_Icc.mpr ⟨hm2, hm_le⟩)) (mul_comm q m ▸ hc)

/-- When `q` is prime and `Fintype.card α < 2 * q`, `IsUniquePrimeCycle q σ` holds if and only if
`σ.cycleType.count q = 1`. -/
theorem isUniquePrimeCycle_iff_count_eq_one_of_card_lt {q : ℕ} (hq : q.Prime)
    (hlt : Fintype.card α < 2 * q) {σ : Equiv.Perm α} :
    IsUniquePrimeCycle q σ ↔ σ.cycleType.count q = 1 := by
  rw [isUniquePrimeCycle_iff_count_eq_one_and_forall_count_mul_eq_zero hq]
  have hdiv_lt : Fintype.card α / q < 2 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by linarith)
  exact and_iff_left fun m hm ↦ by have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm; omega

/-- If `σ` satisfies `IsUniquePrimeCycle q σ` for a prime `q`, then raising `σ` to the product
`(σ.cycleType.erase q).prod` of its remaining cycle lengths yields a `q`-cycle, and that exponent
is coprime to `q`. -/
theorem IsUniquePrimeCycle.isCycle_pow_prod_erase_and_card_support {q : ℕ} (hq : q.Prime)
    {σ : Equiv.Perm α} (hσ : IsUniquePrimeCycle q σ) :
    (σ ^ (σ.cycleType.erase q).prod).IsCycle ∧
      (σ ^ (σ.cycleType.erase q).prod).support.card = q ∧
      Nat.Coprime (σ.cycleType.erase q).prod q := by
  have hmem : q ∈ σ.cycleType := Multiset.count_pos.mp (hσ.1 ▸ zero_lt_one)
  obtain ⟨c, τ, hστ, hdisj, hc, hcard⟩ := mem_cycleType_iff.mp hmem
  have hct : σ.cycleType = {q} + τ.cycleType := by
    rw [hστ, hdisj.cycleType_mul, hc.cycleType, hcard]
  have herase : σ.cycleType.erase q = τ.cycleType := by
    rw [hct]
    simp
  have hqτ : q ∉ τ.cycleType := by
    rw [← Multiset.count_eq_zero]
    have hcnt : 1 + τ.cycleType.count q = 1 := by simpa [hct] using hσ.1
    omega
  have hcopτ : ∀ d ∈ τ.cycleType, Nat.Coprime d q := by
    intro d hd
    have hdσ : d ∈ σ.cycleType := by
      rw [hct, Multiset.mem_add]
      exact Or.inr hd
    exact hσ.2 d hdσ fun hdq ↦ hqτ (hdq ▸ hd)
  have hcop : Nat.Coprime τ.cycleType.prod q :=
    Multiset.prod_induction (Nat.Coprime · q) τ.cycleType
      (fun _ _ ha hb ↦ ha.mul_left hb) (Nat.coprime_one_left q) hcopτ
  have hτpow : τ ^ τ.cycleType.prod = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType]
    exact Multiset.lcm_dvd.mpr fun _ hd ↦ Multiset.dvd_prod hd
  have hcord : orderOf c = q := hc.orderOf.trans hcard
  have hcop_ord : Nat.Coprime τ.cycleType.prod (orderOf c) := hcord ▸ hcop
  have hcsupp : (c ^ τ.cycleType.prod).support.card = q := by
    rw [support_pow_coprime hcop_ord, hcard]
  have hcpow_ord : orderOf (c ^ τ.cycleType.prod) = q := by
    rw [orderOf_pow, hcord, hcop.symm.gcd_eq_one, Nat.div_one]
  have hccyc : (c ^ τ.cycleType.prod).IsCycle :=
    isCycle_of_prime_order (hcpow_ord.symm ▸ hq)
      (by rw [hcsupp, hcpow_ord]; exact lt_two_mul_self hq.pos)
  rw [herase, hστ, hdisj.commute.mul_pow, hτpow, mul_one]
  exact ⟨hccyc, hcsupp, hcop⟩

/-- If `σ` satisfies `IsUniquePrimeCycle q σ` for a prime `q`, then some natural power of `σ` is a
single cycle moving `q` points. -/
theorem IsUniquePrimeCycle.exists_pow_isCycle_card_support {q : ℕ} (hq : q.Prime)
    {σ : Equiv.Perm α} (hσ : IsUniquePrimeCycle q σ) :
    ∃ m : ℕ, (σ ^ m).IsCycle ∧ (σ ^ m).support.card = q := by
  have h := hσ.isCycle_pow_prod_erase_and_card_support hq
  exact ⟨(σ.cycleType.erase q).prod, h.1, h.2.1⟩

end UniquePrimeCycle

section FinRotate14Counterexample

private lemma log_fourteen_sq_le_seven : Real.log 14 ^ 2 ≤ 7 := by
  have hsum : (155255 / 100000 : ℝ) ≤ Real.exp (11 / 25) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 11 / 25) 5
    norm_num [Finset.sum_range_succ] at h
    linarith [h]
  have hexp : (14 : ℝ) ≤ Real.exp (66 / 25) := by
    calc (14 : ℝ)
        ≤ (155255 / 100000 : ℝ) ^ 6 := by norm_num
      _ ≤ Real.exp (11 / 25) ^ 6 := pow_le_pow_left₀ (by positivity) hsum 6
      _ = Real.exp (6 * (11 / 25)) := (Real.exp_nat_mul (11 / 25) 6).symm
      _ = Real.exp (66 / 25) := by norm_num
  have hlog_le : Real.log 14 ≤ 66 / 25 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp
  have hlog_nn : 0 ≤ Real.log 14 := Real.log_nonneg (by norm_num)
  calc Real.log 14 ^ 2
      ≤ (66 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
    _ ≤ 7 := by norm_num

/-- Sharpness witness for `IsUniquePrimeDivCycle` versus `IsUniquePrimeCycle`: at degree `n = 14`
and prime `q = 7`, the window bounds `(Real.log 14) ^ 2 ≤ 7` and `7 + 3 ≤ 14` hold and the full
cycle `finRotate 14 : Equiv.Perm (Fin 14)` satisfies `IsUniquePrimeDivCycle 7 (finRotate 14)`, yet
no element of `Subgroup.zpowers (finRotate 14)` is a `7`-cycle. -/
theorem not_exists_pow_isCycle_card_support_seven_finRotate14 :
    Nat.Prime 7 ∧ (Real.log 14) ^ 2 ≤ 7 ∧ 7 + 3 ≤ 14 ∧
      IsUniquePrimeDivCycle 7 (finRotate 14) ∧
      ∀ g ∈ Subgroup.zpowers (finRotate 14), ¬ (g.IsCycle ∧ g.support.card = 7) := by
  refine ⟨by decide, log_fourteen_sq_le_seven, by omega, ?_, ?_⟩
  · rw [isUniquePrimeDivCycle_def, isCycle_finRotate.cycleType, support_finRotate]
    decide
  · intro g hg ⟨hg_cyc, hg_card⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hf : (finRotate 14).IsCycle := isCycle_finRotate
    have hford : orderOf (finRotate 14) = 14 := by
      rw [hf.orderOf, support_finRotate, Finset.card_univ, Fintype.card_fin]
    let k : ℕ := (z % (14 : ℤ)).toNat
    have hz_eq : (finRotate 14) ^ z = (finRotate 14) ^ k := by
      rw [← zpow_mod_orderOf, hford, Nat.cast_ofNat]
      have hmod_nn : 0 ≤ z % 14 := Int.emod_nonneg z (by omega)
      rw [← Int.toNat_of_nonneg hmod_nn, zpow_natCast]
    rw [hz_eq] at hg_cyc hg_card
    by_cases hdvd : orderOf (finRotate 14) ∣ k
    · exact hg_cyc.ne_one (orderOf_dvd_iff_pow_eq_one.mp hdvd)
    · have hsupp : ((finRotate 14) ^ k).support = (finRotate 14).support :=
        hf.support_pow_eq_iff.mpr hdvd
      rw [hsupp, support_finRotate, Finset.card_univ, Fintype.card_fin] at hg_card
      omega

end FinRotate14Counterexample

/-! ### Exact Cycle-Count First and Second Moments -/

section CycleMoments

private lemma card_filter_eq_on_support {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    #({σ : Equiv.Perm α | ∀ a ∈ π.support, σ a = π a} : Finset (Equiv.Perm α)) =
      (Fintype.card α - #π.support)! := by
  let p : α → Prop := fun a ↦ a ∉ π.support
  have heq : Fintype.card {σ : Equiv.Perm α // ∀ a ∈ π.support, σ a = π a} =
      Fintype.card {ρ : Equiv.Perm α // ∀ a, ¬ p a → ρ a = a} := by
    refine Fintype.card_congr
      { toFun := fun σ ↦ ⟨π⁻¹ * σ.1, fun a ha ↦ by
          have ha' : a ∈ π.support := Decidable.of_not_not ha
          simp [Perm.mul_apply, σ.2 a ha']⟩
        invFun := fun ρ ↦ ⟨π * ρ.1, fun a ha ↦ by
          have ha' : ¬ p a := not_not_intro ha
          simp [Perm.mul_apply, ρ.2 a ha']⟩
        left_inv := fun σ ↦ Subtype.ext (mul_inv_cancel_left π σ.1)
        right_inv := fun ρ ↦ Subtype.ext (inv_mul_cancel_left π ρ.1) }
  have hsub : Fintype.card (Equiv.Perm (Subtype p)) = (Fintype.card α - #π.support)! := by
    rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [← Fintype.card_coe,
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter_univ _),
    heq, ← Fintype.card_congr (Perm.subtypeEquivSubtypePerm p), hsub]

private lemma cycleType_eq_singleton_iff_isCycle_and_card {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} {ℓ : ℕ} :
    c.cycleType = {ℓ} ↔ c.IsCycle ∧ #c.support = ℓ := by
  refine ⟨fun h ↦ ⟨card_cycleType_eq_one.mp (by rw [h, Multiset.card_singleton]), ?_⟩,
    fun ⟨hc, hcard⟩ ↦ hc.cycleType.trans (hcard ▸ rfl)⟩
  rw [← sum_cycleType, h, Multiset.sum_singleton]

private lemma count_cycleType_eq_card_filter_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (ℓ : ℕ) :
    σ.cycleType.count ℓ =
      #({c : Equiv.Perm α | c.cycleType = {ℓ} ∧ c ∈ σ.cycleFactorsFinset} :
        Finset (Equiv.Perm α)) := by
  have hcnt : σ.cycleType.count ℓ =
      #(σ.cycleFactorsFinset.filter fun c ↦ #c.support = ℓ) := by
    rw [cycleType_def, Multiset.count_eq_card_filter_eq, Finset.card_def, Finset.filter_val,
      Multiset.filter_map, Multiset.card_map]
    exact congr_arg Multiset.card
      (Multiset.filter_congr fun c _ ↦ by simp [Function.comp_apply, eq_comm])
  rw [hcnt]
  refine congr_arg Finset.card (Finset.ext fun c ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    cycleType_eq_singleton_iff_isCycle_and_card]
  exact ⟨fun ⟨hc, hcard⟩ ↦ ⟨⟨(mem_cycleFactorsFinset_iff.mp hc).1, hcard⟩, hc⟩,
    fun ⟨⟨_, hcard⟩, hc⟩ ↦ ⟨hc, hcard⟩⟩

private lemma card_filter_mem_cycleFactorsFinset {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} {ℓ : ℕ} (hc : c.cycleType = {ℓ}) :
    #({σ : Equiv.Perm α | c ∈ σ.cycleFactorsFinset} : Finset (Equiv.Perm α)) =
      (Fintype.card α - ℓ)! := by
  obtain ⟨hcyc, hcard⟩ := cycleType_eq_singleton_iff_isCycle_and_card.mp hc
  have hfilt : ({σ : Equiv.Perm α | c ∈ σ.cycleFactorsFinset} : Finset (Equiv.Perm α)) =
      ({σ : Equiv.Perm α | ∀ a ∈ c.support, σ a = c a} : Finset (Equiv.Perm α)) := by
    ext σ
    simp [mem_cycleFactorsFinset_iff, hcyc, eq_comm]
  rw [hfilt, card_filter_eq_on_support, hcard]

private lemma card_filter_mem_cycleFactorsFinset_pair {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} [Decidable (Disjoint c₁ c₂)]
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hne : c₁ ≠ c₂) :
    #({σ : Equiv.Perm α | c₁ ∈ σ.cycleFactorsFinset ∧ c₂ ∈ σ.cycleFactorsFinset} :
        Finset (Equiv.Perm α)) =
      if Disjoint c₁ c₂ then (Fintype.card α - (#c₁.support + #c₂.support))! else 0 := by
  split_ifs with hd
  · have hfilt : ({σ : Equiv.Perm α | c₁ ∈ σ.cycleFactorsFinset ∧ c₂ ∈ σ.cycleFactorsFinset} :
        Finset (Equiv.Perm α)) =
        ({σ : Equiv.Perm α | ∀ a ∈ (c₁ * c₂).support, σ a = (c₁ * c₂) a} :
          Finset (Equiv.Perm α)) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cycleFactorsFinset_iff,
        hc₁, hc₂, hd.support_mul, Finset.mem_union]
      refine ⟨fun ⟨h₁, h₂⟩ a ha ↦ ?_, fun h ↦ ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩⟩
      · rcases ha with ha | ha
        · have hc₂a : c₂ a = a := (hd a).resolve_left (mem_support.mp ha)
          rw [Perm.mul_apply, hc₂a, (h₁ a ha).symm]
        · have hc₂a_mem : c₂ a ∈ c₂.support := apply_mem_support.mpr ha
          have hc₁_fix : c₁ (c₂ a) = c₂ a :=
            notMem_support.mp (Finset.disjoint_right.mp hd.disjoint_support hc₂a_mem)
          rw [Perm.mul_apply, hc₁_fix, (h₂ a ha).symm]
      · have hc₂a : c₂ a = a := (hd a).resolve_left (mem_support.mp ha)
        simpa [Perm.mul_apply, hc₂a] using (h a (Or.inl ha)).symm
      · have hc₂a_mem : c₂ a ∈ c₂.support := apply_mem_support.mpr ha
        have hc₁_fix : c₁ (c₂ a) = c₂ a :=
          notMem_support.mp (Finset.disjoint_right.mp hd.disjoint_support hc₂a_mem)
        simpa [Perm.mul_apply, hc₁_fix] using (h a (Or.inr ha)).symm
    rw [hfilt, card_filter_eq_on_support, hd.card_support_mul]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ ⟨h₁, h₂⟩
    exact hd (σ.cycleFactorsFinset_pairwise_disjoint h₁ h₂ hne)

private lemma cycleFactorsFinset_mul_of_isCycle_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hd : Disjoint c₁ c₂) :
    (c₁ * c₂).cycleFactorsFinset = {c₁, c₂} := by
  rw [hd.cycleFactorsFinset_mul_eq_union, hc₁.cycleFactorsFinset_eq_singleton,
    hc₂.cycleFactorsFinset_eq_singleton]
  ext x
  simp

/-- **First moment of cycle counts**: for `2 ≤ ℓ ≤ n`, the sum of `σ.cycleType.count ℓ` over all
permutations `σ : Equiv.Perm (Fin n)` equals `n! / ℓ`. -/
theorem sum_cycleType_count (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∑ σ : Equiv.Perm (Fin n), (σ.cycleType.count ℓ : ℝ) = (Nat.factorial n : ℝ) / (ℓ : ℝ) := by
  let C : Finset (Equiv.Perm (Fin n)) := {c : Equiv.Perm (Fin n) | c.cycleType = {ℓ}}
  have hsum_nat : ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ = #C * (n - ℓ)! := by
    calc ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ
        = ∑ σ : Equiv.Perm (Fin n),
            ∑ c ∈ C, (if c ∈ σ.cycleFactorsFinset then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [count_cycleType_eq_card_filter_singleton, Finset.card_filter]
          simp only [C, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          split_ifs <;> simp_all
      _ = ∑ c ∈ C, ∑ σ : Equiv.Perm (Fin n), (if c ∈ σ.cycleFactorsFinset then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ _c ∈ C, (n - ℓ)! := by
          refine Finset.sum_congr rfl fun _c hc ↦ ?_
          rw [← Finset.card_filter, card_filter_mem_cycleFactorsFinset (Finset.mem_filter.mp hc).2,
            Fintype.card_fin]
      _ = #C * (n - ℓ)! := by simp
  have hmul : (#C * (n - ℓ)!) * ℓ = n ! := by
    have hcard := card_of_cycleType_mul_eq (Fin n) {ℓ}
    simp only [Fintype.card_fin, Multiset.sum_singleton, Multiset.prod_singleton,
      Multiset.toFinset_singleton, Finset.prod_singleton, Multiset.count_singleton_self,
      Nat.factorial_one, mul_one, Multiset.mem_singleton, forall_eq, hℓ, hℓn, and_self,
       ↓reduceIte] at hcard
    simpa only [C, mul_assoc] using hcard
  have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
  rw [eq_div_iff hℓ0, ← Nat.cast_sum, hsum_nat]
  exact_mod_cast hmul

/-- **Mixed second moment of cycle counts**: for distinct cycle lengths `ℓ₁ ≠ ℓ₂` with `2 ≤ ℓ₁`
and `2 ≤ ℓ₂`, the sum of `(σ.cycleType.count ℓ₁) * (σ.cycleType.count ℓ₂)` over
`Equiv.Perm (Fin n)` is at most `n! / (ℓ₁ * ℓ₂)`. -/
theorem sum_cycleType_count_mul_le (n ℓ₁ ℓ₂ : ℕ) (h₁ : 2 ≤ ℓ₁) (h₂ : 2 ≤ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    ∑ σ : Equiv.Perm (Fin n), (σ.cycleType.count ℓ₁ : ℝ) * (σ.cycleType.count ℓ₂ : ℝ) ≤
      (Nat.factorial n : ℝ) / ((ℓ₁ : ℝ) * (ℓ₂ : ℝ)) := by
  classical
  let C₁ : Finset (Equiv.Perm (Fin n)) := {c : Equiv.Perm (Fin n) | c.cycleType = {ℓ₁}}
  let C₂ : Finset (Equiv.Perm (Fin n)) := {c : Equiv.Perm (Fin n) | c.cycleType = {ℓ₂}}
  let D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    (C₁ ×ˢ C₂).filter fun p ↦ Disjoint p.1 p.2
  have hsum_nat :
      ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ₁ * σ.cycleType.count ℓ₂ =
        #D * (n - (ℓ₁ + ℓ₂))! := by
    calc ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ₁ * σ.cycleType.count ℓ₂
        = ∑ σ : Equiv.Perm (Fin n),
            ∑ p ∈ C₁ ×ˢ C₂,
              (if p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [count_cycleType_eq_card_filter_singleton σ ℓ₁,
            count_cycleType_eq_card_filter_singleton σ ℓ₂, ← Finset.card_product]
          have hprod :
              ({c : Equiv.Perm (Fin n) | c.cycleType = {ℓ₁} ∧ c ∈ σ.cycleFactorsFinset} :
                  Finset (Equiv.Perm (Fin n))) ×ˢ
                ({c : Equiv.Perm (Fin n) | c.cycleType = {ℓ₂} ∧ c ∈ σ.cycleFactorsFinset} :
                  Finset (Equiv.Perm (Fin n))) =
              (C₁ ×ˢ C₂).filter
                (fun p ↦ p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset) := by
            ext ⟨a, b⟩
            simp [C₁, C₂, and_assoc, and_left_comm]
          rw [hprod, Finset.card_filter]
      _ = ∑ p ∈ C₁ ×ˢ C₂,
            #({σ : Equiv.Perm (Fin n) |
              p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset} :
              Finset (Equiv.Perm (Fin n))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ p ∈ C₁ ×ˢ C₂,
            if Disjoint p.1 p.2 then (n - (ℓ₁ + ℓ₂))! else 0 := by
          refine Finset.sum_congr rfl fun ⟨c₁, c₂⟩ hp ↦ ?_
          obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hp
          obtain ⟨hcyc₁, hcard₁⟩ :=
            cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁).2
          obtain ⟨hcyc₂, hcard₂⟩ :=
            cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂).2
          have hcne : c₁ ≠ c₂ := fun h ↦ hne (hcard₁ ▸ h ▸ hcard₂)
          rw [card_filter_mem_cycleFactorsFinset_pair hcyc₁ hcyc₂ hcne, Fintype.card_fin,
            hcard₁, hcard₂]
      _ = #D * (n - (ℓ₁ + ℓ₂))! := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  let M : Finset (Equiv.Perm (Fin n)) := {g : Equiv.Perm (Fin n) | g.cycleType = {ℓ₁, ℓ₂}}
  have hD_le : #D ≤ #M := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1 * p.2) (fun ⟨c₁, c₂⟩ hp ↦ ?_)
      (fun ⟨c₁, c₂⟩ hp ⟨c₁', c₂'⟩ hp' hmul ↦ ?_)
    · obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_coe.mpr ?_
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hd.cycleType_mul,
        (Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2]
      rfl
    · dsimp only at hmul
      obtain ⟨hprod, hd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hprod
      obtain ⟨hprod', hd'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
      obtain ⟨hc₁', hc₂'⟩ := Finset.mem_product.mp hprod'
      obtain ⟨hcyc₁, hcard₁⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁).2
      obtain ⟨hcyc₂, -⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂).2
      obtain ⟨hcyc₁', hcard₁'⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁').2
      obtain ⟨hcyc₂', _⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂').2
      have hset : ({c₁, c₂} : Finset (Equiv.Perm (Fin n))) = {c₁', c₂'} := by
        rw [← cycleFactorsFinset_mul_of_isCycle_disjoint hcyc₁ hcyc₂ hd, hmul,
          cycleFactorsFinset_mul_of_isCycle_disjoint hcyc₁' hcyc₂' hd']
      have hc₁_mem : c₁ ∈ ({c₁', c₂'} : Finset (Equiv.Perm (Fin n))) :=
        hset ▸ Finset.mem_insert_self c₁ {c₂}
      rcases Finset.mem_insert.mp hc₁_mem with rfl | hc₁_eq
      · exact Prod.ext rfl (mul_left_cancel hmul)
      · rw [Finset.mem_singleton] at hc₁_eq
        exfalso
        have hcard₂' : #c₂'.support = ℓ₂ :=
          (cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂').2).2
        exact hne (hcard₁ ▸ hc₁_eq ▸ hcard₂')
  have hM_mul : (#M * (n - (ℓ₁ + ℓ₂))!) * (ℓ₁ * ℓ₂) ≤ n ! := by
    have hcard := card_of_cycleType_mul_eq (Fin n) {ℓ₁, ℓ₂}
    have hprod_one : ∏ x ∈ ({ℓ₁, ℓ₂} : Multiset ℕ).toFinset,
        (({ℓ₁, ℓ₂} : Multiset ℕ).count x)! = 1 := by
      refine Finset.prod_eq_one fun x hx ↦ ?_
      rw [Multiset.mem_toFinset] at hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hne]
      · simp [Multiset.count_cons_of_ne hne.symm]
    rw [Fintype.card_fin, hprod_one, mul_one] at hcard
    have hsum_m : ({ℓ₁, ℓ₂} : Multiset ℕ).sum = ℓ₁ + ℓ₂ := by simp
    have hprod_m : ({ℓ₁, ℓ₂} : Multiset ℕ).prod = ℓ₁ * ℓ₂ := by simp
    rw [hsum_m, hprod_m] at hcard
    have hle : #M * ((n - (ℓ₁ + ℓ₂))! * (ℓ₁ * ℓ₂)) ≤ n ! := by
      simpa only [M] using hcard.le.trans (by split_ifs <;> omega)
    linarith [hle]
  have hnat_le :
      (∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ₁ * σ.cycleType.count ℓ₂) * (ℓ₁ * ℓ₂) ≤
        n ! := by
    rw [hsum_nat]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD_le)).trans hM_mul
  have hpos : (0 : ℝ) < (ℓ₁ : ℝ) * (ℓ₂ : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  calc (∑ σ : Equiv.Perm (Fin n), (σ.cycleType.count ℓ₁ : ℝ) * (σ.cycleType.count ℓ₂ : ℝ)) *
          ((ℓ₁ : ℝ) * (ℓ₂ : ℝ))
      = (((∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ₁ * σ.cycleType.count ℓ₂) *
          (ℓ₁ * ℓ₂) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (n ! : ℝ) := by exact_mod_cast hnat_le

/-- **Second factorial moment of cycle counts**: for `2 ≤ ℓ`, the sum of
`(σ.cycleType.count ℓ) * (σ.cycleType.count ℓ - 1)` over `Equiv.Perm (Fin n)` is at most
`n! / ℓ^2`. -/
theorem sum_cycleType_count_mul_sub_one_le (n ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∑ σ : Equiv.Perm (Fin n),
      (σ.cycleType.count ℓ : ℝ) * ((σ.cycleType.count ℓ : ℝ) - 1) ≤
      (Nat.factorial n : ℝ) / ((ℓ : ℝ) ^ 2) := by
  classical
  let C : Finset (Equiv.Perm (Fin n)) := {c : Equiv.Perm (Fin n) | c.cycleType = {ℓ}}
  let D : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    C.offDiag.filter fun p ↦ Disjoint p.1 p.2
  have hsum_nat :
      ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ * (σ.cycleType.count ℓ - 1) =
        #D * (n - (ℓ + ℓ))! := by
    calc ∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ * (σ.cycleType.count ℓ - 1)
        = ∑ σ : Equiv.Perm (Fin n),
            ∑ p ∈ C.offDiag,
              (if p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset then 1 else 0) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [count_cycleType_eq_card_filter_singleton σ ℓ, Nat.mul_sub_one,
            ← Finset.offDiag_card]
          have hoff :
              ({c : Equiv.Perm (Fin n) | c.cycleType = {ℓ} ∧ c ∈ σ.cycleFactorsFinset} :
                  Finset (Equiv.Perm (Fin n))).offDiag =
              C.offDiag.filter
                (fun p ↦ p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset) := by
            ext ⟨a, b⟩
            simp only [C, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
            tauto
          rw [hoff, Finset.card_filter]
      _ = ∑ p ∈ C.offDiag,
            #({σ : Equiv.Perm (Fin n) |
              p.1 ∈ σ.cycleFactorsFinset ∧ p.2 ∈ σ.cycleFactorsFinset} :
              Finset (Equiv.Perm (Fin n))) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ p ∈ C.offDiag, if Disjoint p.1 p.2 then (n - (ℓ + ℓ))! else 0 := by
          refine Finset.sum_congr rfl fun ⟨c₁, c₂⟩ hp ↦ ?_
          obtain ⟨hc₁, hc₂, hcne⟩ := Finset.mem_offDiag.mp hp
          obtain ⟨hcyc₁, hcard₁⟩ :=
            cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁).2
          obtain ⟨hcyc₂, hcard₂⟩ :=
            cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂).2
          rw [card_filter_mem_cycleFactorsFinset_pair hcyc₁ hcyc₂ hcne, Fintype.card_fin,
            hcard₁, hcard₂]
      _ = #D * (n - (ℓ + ℓ))! := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  let M : Finset (Equiv.Perm (Fin n)) := {g : Equiv.Perm (Fin n) | g.cycleType = {ℓ, ℓ}}
  have himg_sub : D.image (fun p ↦ p.1 * p.2) ⊆ M := by
    intro g hg
    obtain ⟨⟨c₁, c₂⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hoff, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hc₁, hc₂, _⟩ := Finset.mem_offDiag.mp hoff
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, hd.cycleType_mul,
      (Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2]
    rfl
  have hD_le : #D ≤ 2 * #M := by
    refine (Finset.card_le_mul_card_image D 2 fun g hg ↦ ?_).trans
      (Nat.mul_le_mul_left 2 (Finset.card_le_card himg_sub))
    obtain ⟨⟨c₁, c₂⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hoff, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hc₁, hc₂, _⟩ := Finset.mem_offDiag.mp hoff
    obtain ⟨hcyc₁, _⟩ :=
      cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁).2
    obtain ⟨hcyc₂, _⟩ :=
      cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂).2
    have hsub : ({p ∈ D | p.1 * p.2 = c₁ * c₂} :
        Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))) ⊆ {(c₁, c₂), (c₂, c₁)} := by
      intro ⟨c₁', c₂'⟩ hq
      obtain ⟨hqD, hmul⟩ := Finset.mem_filter.mp hq
      obtain ⟨hoff', hd'⟩ := Finset.mem_filter.mp hqD
      obtain ⟨hc₁', hc₂', _⟩ := Finset.mem_offDiag.mp hoff'
      obtain ⟨hcyc₁', _⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₁').2
      obtain ⟨hcyc₂', _⟩ :=
        cycleType_eq_singleton_iff_isCycle_and_card.mp (Finset.mem_filter.mp hc₂').2
      have hset : ({c₁', c₂'} : Finset (Equiv.Perm (Fin n))) = {c₁, c₂} := by
        rw [← cycleFactorsFinset_mul_of_isCycle_disjoint hcyc₁' hcyc₂' hd', hmul,
          cycleFactorsFinset_mul_of_isCycle_disjoint hcyc₁ hcyc₂ hd]
      have hc₁'_mem : c₁' ∈ ({c₁, c₂} : Finset (Equiv.Perm (Fin n))) :=
        hset ▸ Finset.mem_insert_self c₁' {c₂'}
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁'_mem ⊢
      rcases hc₁'_mem with rfl | rfl
      · exact Or.inl (Prod.ext rfl (mul_left_cancel hmul))
      · refine Or.inr (Prod.ext rfl ?_)
        exact mul_left_cancel (hmul.trans hd.commute.eq)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hM_mul : (2 * #M) * (n - (ℓ + ℓ))! * ℓ ^ 2 ≤ n ! := by
    have hcard := card_of_cycleType_mul_eq (Fin n) {ℓ, ℓ}
    have htoFin : ({ℓ, ℓ} : Multiset ℕ).toFinset = {ℓ} := by ext x; simp
    have hcnt : ({ℓ, ℓ} : Multiset ℕ).count ℓ = 2 := by simp
    rw [Fintype.card_fin, htoFin, Finset.prod_singleton, hcnt] at hcard
    have h2fac : (2 : ℕ)! = 2 := rfl
    have hsum_m : ({ℓ, ℓ} : Multiset ℕ).sum = ℓ + ℓ := by simp
    have hprod_m : ({ℓ, ℓ} : Multiset ℕ).prod = ℓ ^ 2 := by simp [sq]
    rw [h2fac, hsum_m, hprod_m] at hcard
    have hle : #M * ((n - (ℓ + ℓ))! * ℓ ^ 2 * 2) ≤ n ! := by
      simpa only [M] using hcard.le.trans (by split_ifs <;> omega)
    linarith [show (2 * #M) * (n - (ℓ + ℓ))! * ℓ ^ 2 = #M * ((n - (ℓ + ℓ))! * ℓ ^ 2 * 2) by ring]
  have hnat_le :
      (∑ σ : Equiv.Perm (Fin n), σ.cycleType.count ℓ * (σ.cycleType.count ℓ - 1)) * ℓ ^ 2 ≤
        n ! := by
    rw [hsum_nat]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hD_le)).trans hM_mul
  have hcast_term (σ : Equiv.Perm (Fin n)) :
      (σ.cycleType.count ℓ : ℝ) * ((σ.cycleType.count ℓ : ℝ) - 1) =
        ((σ.cycleType.count ℓ * (σ.cycleType.count ℓ - 1) : ℕ) : ℝ) := by
    rcases σ.cycleType.count ℓ with _ | k
    · simp
    · push_cast
      ring
  have hpos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by
    have : 0 < ℓ := by omega
    positivity
  rw [le_div_iff₀ hpos]
  calc (∑ σ : Equiv.Perm (Fin n),
          (σ.cycleType.count ℓ : ℝ) * ((σ.cycleType.count ℓ : ℝ) - 1)) * (ℓ : ℝ) ^ 2
      = (((∑ σ : Equiv.Perm (Fin n),
          σ.cycleType.count ℓ * (σ.cycleType.count ℓ - 1)) * ℓ ^ 2 : ℕ) : ℝ) := by
        simp_rw [hcast_term]
        push_cast
        rfl
    _ ≤ (n ! : ℝ) := by exact_mod_cast hnat_le

end CycleMoments

/-! ### Single-Prime Unique-Cycle Probability Bounds -/

section SinglePrimeBounds

private lemma sum_Icc_one_div_le_one_add_log :
    ∀ N : ℕ, 1 ≤ N → ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  refine Nat.le_induction (by simp) fun N hN ih ↦ ?_
  rw [Finset.sum_Icc_succ_top (Nat.le_add_right_of_le hN)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hstep : 1 / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hN_pos hN1_pos)
    rw [Real.log_div hN_pos.ne' hN1_pos.ne', div_sub_one hN1_pos.ne'] at hlog
    have hneg : ((N : ℝ) - ((N : ℝ) + 1)) / ((N : ℝ) + 1) = -(1 / ((N : ℝ) + 1)) := by ring
    linarith
  linarith

private lemma indicator_isUniquePrimeCycle_ge {n q : ℕ} (hq : q.Prime) (σ : Equiv.Perm (Fin n)) :
    (σ.cycleType.count q : ℝ) -
      (σ.cycleType.count q : ℝ) * ((σ.cycleType.count q : ℝ) - 1) -
      (∑ m ∈ Finset.Icc 2 (n / q),
        (σ.cycleType.count q : ℝ) * (σ.cycleType.count (m * q) : ℝ)) ≤
      if IsUniquePrimeCycle q σ then (1 : ℝ) else 0 := by
  set k : ℕ := σ.cycleType.count q
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 2 (n / q),
      (k : ℝ) * (σ.cycleType.count (m * q) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hite_nn : (0 : ℝ) ≤ if IsUniquePrimeCycle q σ then 1 else 0 := by
    split_ifs <;> positivity
  rcases eq_or_ne k 0 with hk0 | hk_ne0
  · rw [hk0] at hsum_nn ⊢
    simp only [CharP.cast_eq_zero, zero_mul, sub_zero] at hsum_nn ⊢
    linarith
  rcases eq_or_ne k 1 with hk1 | hk_ne1
  · split_ifs with huniq
    · rw [hk1] at hsum_nn ⊢
      norm_num at hsum_nn ⊢
      linarith
    · rw [isUniquePrimeCycle_def] at huniq
      push Not at huniq
      obtain ⟨c, hc_mem, hc_ne, hnot_cop⟩ := huniq hk1
      have hdvd : q ∣ c := hq.dvd_iff_not_coprime.mpr fun hcop ↦ hnot_cop hcop.symm
      obtain ⟨m, rfl⟩ := hdvd
      have hc2 : 2 ≤ q * m := two_le_of_mem_cycleType hc_mem
      have hcle : q * m ≤ n := by
        simpa [Fintype.card_fin] using (Multiset.le_sum_of_mem hc_mem).trans σ.sum_cycleType_le
      have hm2 : 2 ≤ m := by
        by_contra hm_lt
        have hm_cases : m = 0 ∨ m = 1 := by omega
        rcases hm_cases with rfl | rfl
        · omega
        · exact hc_ne (mul_one q)
      have hm_le : m ≤ n / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by linarith)
      have hm_mem : m ∈ Finset.Icc 2 (n / q) := Finset.mem_Icc.mpr ⟨hm2, hm_le⟩
      have hcnt_pos : 1 ≤ σ.cycleType.count (m * q) :=
        Multiset.count_pos.mpr (mul_comm q m ▸ hc_mem)
      have hterm : (1 : ℝ) ≤ (k : ℝ) * (σ.cycleType.count (m * q) : ℝ) := by
        rw [hk1, Nat.cast_one, one_mul]
        exact_mod_cast hcnt_pos
      have hsum_ge : (1 : ℝ) ≤ ∑ m' ∈ Finset.Icc 2 (n / q),
          (k : ℝ) * (σ.cycleType.count (m' * q) : ℝ) :=
        hterm.trans (Finset.single_le_sum
          (f := fun m' : ℕ ↦ (k : ℝ) * (σ.cycleType.count (m' * q) : ℝ))
          (fun _ _ ↦ by positivity) hm_mem)
      rw [hk1] at hsum_ge ⊢
      norm_num at hsum_ge ⊢
      linarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    have hquad : (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) ≤ 0 := by nlinarith
    linarith

/-- For a prime `q ≤ n`, the proportion of permutations in `Equiv.Perm (Fin n)` satisfying
`IsUniquePrimeCycle q` is at most `1 / q`. -/
theorem card_filter_isUniquePrimeCycle_div_factorial_le {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) /
      (Nat.factorial n : ℝ) ≤ 1 / (q : ℝ) := by
  have hn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hcard_le : ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) ≤
      ∑ σ : Equiv.Perm (Fin n), (σ.cycleType.count q : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    split_ifs with hσ
    · simp [hσ.1]
    · positivity
  rw [sum_cycleType_count n q hq.two_le hqn] at hcard_le
  refine (div_le_div_of_nonneg_right hcard_le hn_pos.le).trans_eq ?_
  have hne : (Nat.factorial n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp

/-- For a prime `q ≤ n`, the proportion of permutations in `Equiv.Perm (Fin n)` satisfying
`IsUniquePrimeCycle q` is at least
`1 / q - (1 + ∑ m ∈ Finset.Icc 2 (n / q), 1 / m) / q^2`. -/
theorem le_card_filter_isUniquePrimeCycle_div_factorial {n q : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    1 / (q : ℝ) - (1 + ∑ m ∈ Finset.Icc 2 (n / q), (1 / (m : ℝ))) / ((q : ℝ) ^ 2) ≤
      ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) /
        (Nat.factorial n : ℝ) := by
  let N : ℕ := n / q
  have hn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hsum_ind :
      (∑ σ : Equiv.Perm (Fin n), (σ.cycleType.count q : ℝ)) -
        (∑ σ : Equiv.Perm (Fin n),
          (σ.cycleType.count q : ℝ) * ((σ.cycleType.count q : ℝ) - 1)) -
        (∑ m ∈ Finset.Icc 2 N,
          ∑ σ : Equiv.Perm (Fin n),
            (σ.cycleType.count q : ℝ) * (σ.cycleType.count (m * q) : ℝ)) ≤
        ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_comm (s := Finset.Icc 2 N),
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_le_sum fun σ _ ↦ indicator_isUniquePrimeCycle_ge hq σ
  have hmix :
      (∑ m ∈ Finset.Icc 2 N,
        ∑ σ : Equiv.Perm (Fin n),
          (σ.cycleType.count q : ℝ) * (σ.cycleType.count (m * q) : ℝ)) ≤
        ((Nat.factorial n : ℝ) / (q : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmq2 : 2 ≤ m * q := by nlinarith [hq.two_le]
    have hne : q ≠ m * q := by nlinarith [hq.pos]
    refine (sum_cycleType_count_mul_le n q (m * q) hq.two_le hmq2 hne).trans_eq ?_
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    push_cast
    field_simp
  have h1 := sum_cycleType_count n q hq.two_le hqn
  have h2 := sum_cycleType_count_mul_sub_one_le n q hq.two_le
  rw [le_div_iff₀ hn_pos]
  have hrew :
      (1 / (q : ℝ) - (1 + ∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ))) / ((q : ℝ) ^ 2)) *
          (Nat.factorial n : ℝ) =
        (Nat.factorial n : ℝ) / (q : ℝ) - (Nat.factorial n : ℝ) / (q : ℝ) ^ 2 -
          ((Nat.factorial n : ℝ) / (q : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ)) := by
    ring
  change (1 / (q : ℝ) - (1 + ∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ))) / ((q : ℝ) ^ 2)) *
      (Nat.factorial n : ℝ) ≤ _
  linarith

/-- For a prime `q ≤ n`, the proportion of permutations in `Equiv.Perm (Fin n)` satisfying
`IsUniquePrimeCycle q` is at least `1 / q - (1 + Real.log n) / q^2`. -/
theorem le_card_filter_isUniquePrimeCycle_div_factorial_log {n q : ℕ}
    (hq : q.Prime) (hqn : q ≤ n) :
    1 / (q : ℝ) - (1 + Real.log (n : ℝ)) / ((q : ℝ) ^ 2) ≤
      ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) /
        (Nat.factorial n : ℝ) := by
  let N : ℕ := n / q
  have hN1 : 1 ≤ N := Nat.div_pos hqn hq.pos
  have hN_le : N ≤ n := Nat.div_le_self n q
  have hharm :
      1 + (∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
    have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1_sum : 1 + (∑ m ∈ Finset.Icc 2 N, (1 / (m : ℝ))) =
        ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) := by
      rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    rw [h1_sum]
    refine (sum_Icc_one_div_le_one_add_log N hN1).trans ?_
    gcongr
  refine le_trans ?_ (le_card_filter_isUniquePrimeCycle_div_factorial hq hqn)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hharm (sq_nonneg _)) _

end SinglePrimeBounds

/-! ### Prime Cycle Window and Dixon's Prime-Cycle Theorem -/

section PrimeCycleWindow

/-- The logarithmic prime window `{q : q.Prime ∧ (Real.log n)^2 ≤ q ∧ q + 3 ≤ n}` used in Dixon's
random generation theorem. -/
noncomputable def primeCycleWindow (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter
    fun q ↦ q.Prime ∧ Real.log (n : ℝ) ^ 2 ≤ (q : ℝ) ∧ q + 3 ≤ n

/-- Defining equation for `PaperLib.Equiv.Perm.primeCycleWindow` via membership. -/
@[simp, grind =]
theorem mem_primeCycleWindow {n q : ℕ} :
    q ∈ primeCycleWindow n ↔
      q.Prime ∧ Real.log (n : ℝ) ^ 2 ≤ (q : ℝ) ∧ q + 3 ≤ n := by
  classical
  change q ∈ (Finset.range n).filter
      (fun q : ℕ ↦ q.Prime ∧ Real.log (n : ℝ) ^ 2 ≤ (q : ℝ) ∧ q + 3 ≤ n) ↔ _
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

private lemma primeCycleWindow_subset_primesLE (n : ℕ) :
    primeCycleWindow n ⊆ Nat.primesLE (n - 3) := by
  intro q hq
  rw [mem_primeCycleWindow] at hq
  rw [Nat.mem_primesLE]
  exact ⟨by omega, hq.1⟩

/-- Concrete non-vacuity check: `7 ∈ primeCycleWindow 14`. -/
theorem seven_mem_primeCycleWindow_fourteen : 7 ∈ primeCycleWindow 14 := by
  rw [mem_primeCycleWindow]
  exact ⟨by decide, by simpa using log_fourteen_sq_le_seven, by omega⟩

/-- A permutation `σ : Equiv.Perm (Fin n)` has a *window prime cycle* if it satisfies
`IsUniquePrimeCycle q σ` for at least one prime `q ∈ primeCycleWindow n`. -/
def HasWindowPrimeCycle (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ q ∈ primeCycleWindow n, IsUniquePrimeCycle q σ

/-- Defining equivalence for `PaperLib.Equiv.Perm.HasWindowPrimeCycle`. -/
theorem hasWindowPrimeCycle_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    HasWindowPrimeCycle n σ ↔ ∃ q ∈ primeCycleWindow n, IsUniquePrimeCycle q σ :=
  Iff.rfl

/-- `PaperLib.Equiv.Perm.HasWindowPrimeCycle` is invariant under conjugation. -/
theorem HasWindowPrimeCycle.conj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : HasWindowPrimeCycle n σ) : HasWindowPrimeCycle n (τ * σ * τ⁻¹) := by
  obtain ⟨q, hq, huniq⟩ := hσ
  exact ⟨q, hq, huniq.conj⟩

/-- Conjugating a permutation preserves `PaperLib.Equiv.Perm.HasWindowPrimeCycle`. -/
@[simp, grind =]
theorem hasWindowPrimeCycle_conj_iff (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    HasWindowPrimeCycle n (τ * σ * τ⁻¹) ↔ HasWindowPrimeCycle n σ :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (τ := τ⁻¹), fun h ↦ h.conj⟩

/-- A permutation `σ : Equiv.Perm (Fin n)` has a *window prime-divisible cycle* if it satisfies
`IsUniquePrimeDivCycle q σ` for at least one prime `q ∈ primeCycleWindow n`. -/
def HasWindowPrimeDivCycle (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ q ∈ primeCycleWindow n, IsUniquePrimeDivCycle q σ

/-- Defining equivalence for `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle`. -/
theorem hasWindowPrimeDivCycle_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    HasWindowPrimeDivCycle n σ ↔ ∃ q ∈ primeCycleWindow n, IsUniquePrimeDivCycle q σ :=
  Iff.rfl

/-- `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle` is invariant under conjugation. -/
theorem HasWindowPrimeDivCycle.conj {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : HasWindowPrimeDivCycle n σ) : HasWindowPrimeDivCycle n (τ * σ * τ⁻¹) := by
  obtain ⟨q, hq, hdiv⟩ := hσ
  exact ⟨q, hq, hdiv.conj⟩

/-- Conjugating a permutation preserves `PaperLib.Equiv.Perm.HasWindowPrimeDivCycle`. -/
@[simp, grind =]
theorem hasWindowPrimeDivCycle_conj_iff (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    HasWindowPrimeDivCycle n (τ * σ * τ⁻¹) ↔ HasWindowPrimeDivCycle n σ :=
  ⟨fun h ↦ by simpa [mul_assoc] using h.conj (τ := τ⁻¹), fun h ↦ h.conj⟩

/-- `HasWindowPrimeCycle n σ` implies `HasWindowPrimeDivCycle n σ`. -/
theorem HasWindowPrimeCycle.hasWindowPrimeDivCycle {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : HasWindowPrimeCycle n σ) : HasWindowPrimeDivCycle n σ := by
  obtain ⟨q, hq, huniq⟩ := hσ
  exact ⟨q, hq, huniq.isUniquePrimeDivCycle (mem_primeCycleWindow.mp hq).1⟩

private noncomputable def windowReciprocalSum (n : ℕ) : ℝ :=
  ∑ q ∈ primeCycleWindow n, (1 / (q : ℝ))

private noncomputable def windowUniqueProbSum (n : ℕ) : ℝ :=
  ∑ q ∈ primeCycleWindow n,
    ((Finset.univ.filter (IsUniquePrimeCycle q (α := Fin n))).card : ℝ) / (Nat.factorial n : ℝ)

private lemma windowUniqueProbSum_le_windowReciprocalSum (n : ℕ) :
    windowUniqueProbSum n ≤ windowReciprocalSum n :=
  Finset.sum_le_sum fun q hq ↦ by
    obtain ⟨hq_prime, -, hq3⟩ := mem_primeCycleWindow.mp hq
    exact card_filter_isUniquePrimeCycle_div_factorial_le hq_prime (by omega)

private lemma paley_zygmund_hasWindowPrimeCycle (n : ℕ) :
    windowUniqueProbSum n ^ 2 ≤
      (windowUniqueProbSum n + windowReciprocalSum n ^ 2) *
        ((Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } : ℝ) /
          (Nat.factorial n : ℝ)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Z : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    ∑ q ∈ primeCycleWindow n, if IsUniquePrimeCycle q σ then (1 : ℝ) else 0
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (HasWindowPrimeCycle n)
  have hZ_sum : ∑ σ : Equiv.Perm (Fin n), Z σ = (Nat.factorial n : ℝ) * windowUniqueProbSum n := by
    simp only [Z, windowUniqueProbSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hn_ne : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    field_simp
  have hZ_support : ∑ σ : Equiv.Perm (Fin n), Z σ = ∑ σ ∈ H, Z σ * 1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with hσ
    · simp
    · simp only [Z]
      refine Finset.sum_eq_zero fun q hq ↦ ite_eq_right fun huniq ↦ hσ ⟨q, hq, huniq⟩
  have hcs : (∑ σ : Equiv.Perm (Fin n), Z σ) ^ 2 ≤
      (∑ σ : Equiv.Perm (Fin n), Z σ ^ 2) * (H.card : ℝ) := by
    rw [hZ_support]
    calc (∑ σ ∈ H, Z σ * 1) ^ 2
        ≤ (∑ σ ∈ H, Z σ ^ 2) * (∑ _σ ∈ H, (1 : ℝ) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq H Z 1
      _ ≤ (∑ σ : Equiv.Perm (Fin n), Z σ ^ 2) * (H.card : ℝ) := by
          have hcard1 : (∑ _σ ∈ H, (1 : ℝ) ^ 2) = (H.card : ℝ) := by simp
          rw [hcard1]
          exact mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              sq_nonneg _)
            (Nat.cast_nonneg _)
  have hZ_sq_le : ∑ σ : Equiv.Perm (Fin n), Z σ ^ 2 ≤
      (Nat.factorial n : ℝ) * (windowUniqueProbSum n + windowReciprocalSum n ^ 2) := by
    have hexp (σ : Equiv.Perm (Fin n)) :
        Z σ ^ 2 = Z σ +
          ∑ q₁ ∈ primeCycleWindow n, ∑ q₂ ∈ (primeCycleWindow n).erase q₁,
            (if IsUniquePrimeCycle q₁ σ then (1 : ℝ) else 0) *
              (if IsUniquePrimeCycle q₂ σ then (1 : ℝ) else 0) := by
      classical
      simp only [Z, sq, Finset.sum_mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
      rw [← Finset.add_sum_erase _ _ hq₁]
      congr 1
      split_ifs <;> ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, hZ_sum, mul_add]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_comm]
    calc (∑ q₁ ∈ primeCycleWindow n, ∑ σ : Equiv.Perm (Fin n),
            ∑ q₂ ∈ (primeCycleWindow n).erase q₁,
              (if IsUniquePrimeCycle q₁ σ then (1 : ℝ) else 0) *
                (if IsUniquePrimeCycle q₂ σ then (1 : ℝ) else 0))
        = ∑ q₁ ∈ primeCycleWindow n, ∑ q₂ ∈ (primeCycleWindow n).erase q₁,
            ∑ σ : Equiv.Perm (Fin n),
              (if IsUniquePrimeCycle q₁ σ then (1 : ℝ) else 0) *
                (if IsUniquePrimeCycle q₂ σ then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ ≤ ∑ q₁ ∈ primeCycleWindow n, ∑ q₂ ∈ (primeCycleWindow n).erase q₁,
            (Nat.factorial n : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
          refine Finset.sum_le_sum fun q₁ hq₁ ↦ Finset.sum_le_sum fun q₂ hq₂ ↦ ?_
          have hne : q₂ ≠ q₁ := (Finset.mem_erase.mp hq₂).1
          have hq₁_p : q₁.Prime := (mem_primeCycleWindow.mp hq₁).1
          have hq₂_p : q₂.Prime := (mem_primeCycleWindow.mp (Finset.mem_of_mem_erase hq₂)).1
          refine (Finset.sum_le_sum fun σ _ ↦ ?_).trans
            (sum_cycleType_count_mul_le n q₁ q₂ hq₁_p.two_le hq₂_p.two_le hne.symm)
          refine mul_le_mul ?_ ?_ (by split_ifs <;> positivity) (Nat.cast_nonneg _)
          · split_ifs with h₁ <;> [simp [h₁.1]; positivity]
          · split_ifs with h₂ <;> [simp [h₂.1]; positivity]
      _ ≤ ∑ q₁ ∈ primeCycleWindow n, ∑ q₂ ∈ primeCycleWindow n,
            (Nat.factorial n : ℝ) * ((1 / (q₁ : ℝ)) * (1 / (q₂ : ℝ))) := by
          refine Finset.sum_le_sum fun q₁ _ ↦ ?_
          refine (Finset.sum_le_sum fun q₂ _ ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q₁ _)
              fun _ _ _ ↦ by positivity)
          ring_nf
          exact le_rfl
      _ = (Nat.factorial n : ℝ) * windowReciprocalSum n ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, ← sq, windowReciprocalSum]
  have hn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hmul_le : ((Nat.factorial n : ℝ) * windowUniqueProbSum n) ^ 2 ≤
      ((Nat.factorial n : ℝ) * (windowUniqueProbSum n + windowReciprocalSum n ^ 2)) *
        (H.card : ℝ) :=
    (hZ_sum ▸ hcs).trans (mul_le_mul_of_nonneg_right hZ_sq_le (Nat.cast_nonneg _))
  have hdiv : windowUniqueProbSum n ^ 2 * (Nat.factorial n : ℝ) ^ 2 ≤
      (windowUniqueProbSum n + windowReciprocalSum n ^ 2) *
        (((H.card : ℝ) / (Nat.factorial n : ℝ)) * (Nat.factorial n : ℝ) ^ 2) := by
    have hn_ne : (Nat.factorial n : ℝ) ≠ 0 := hn_pos.ne'
    calc windowUniqueProbSum n ^ 2 * (Nat.factorial n : ℝ) ^ 2
        = ((Nat.factorial n : ℝ) * windowUniqueProbSum n) ^ 2 := by ring
      _ ≤ ((Nat.factorial n : ℝ) * (windowUniqueProbSum n + windowReciprocalSum n ^ 2)) *
            (H.card : ℝ) := hmul_le
      _ = (windowUniqueProbSum n + windowReciprocalSum n ^ 2) *
            (((H.card : ℝ) / (Nat.factorial n : ℝ)) * (Nat.factorial n : ℝ) ^ 2) := by
          field_simp
  nlinarith [sq_pos_of_pos hn_pos]

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
  refine squeeze_zero' ?_ ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop Real.tendsto_sqrt_atTop)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    exact div_nonneg (Real.log_nonneg hy) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsq : 0 < √y := Real.sqrt_pos.mpr hy
    have hlog : Real.log y ≤ 2 * √y := by
      have h1 := Real.log_le_sub_one_of_pos hsq
      rw [Real.log_sqrt hy.le] at h1
      linarith
    calc Real.log y / y
        ≤ (2 * √y) / y := div_le_div_of_nonneg_right hlog hy.le
      _ = 2 / √y := by
          have hsq2 : √y * √y = y := Real.mul_self_sqrt hy.le
          have hne : √y ≠ 0 := hsq.ne'
          field_simp
          linarith

private lemma tendsto_log_log_sub_three_div_log_log :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) - 3)) / Real.log (Real.log (n : ℝ)))
      atTop (nhds 1) := by
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hf_lo : Tendsto (fun n : ℕ ↦ 1 - Real.log 2 / Real.log (Real.log (n : ℝ)))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hloglog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 6,
      hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hll_pos
    have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - 3 := by linarith
    have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log ((n : ℝ) - 3) := by
      have hlog6 : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
        calc 2 * Real.log 2
            = Real.log ((2 : ℝ) ^ 2) := (Real.log_pow 2 2).symm
          _ = Real.log 4 := by norm_num
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)
      have hdiv := Real.log_le_log (by linarith) hhalf
      rw [Real.log_div (by linarith) two_ne_zero] at hdiv
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hll_le : Real.log (Real.log (n : ℝ)) - Real.log 2 ≤
        Real.log (Real.log ((n : ℝ) - 3)) := by
      calc Real.log (Real.log (n : ℝ)) - Real.log 2
          = Real.log (Real.log (n : ℝ) / 2) := (Real.log_div hlog_pos.ne' two_ne_zero).symm
        _ ≤ Real.log (Real.log ((n : ℝ) - 3)) := Real.log_le_log (half_pos hlog_pos) hlog_half
    calc 1 - Real.log 2 / Real.log (Real.log (n : ℝ))
        = (Real.log (Real.log (n : ℝ)) - Real.log 2) / Real.log (Real.log (n : ℝ)) := by
          rw [sub_div, div_self hll_pos.ne']
      _ ≤ Real.log (Real.log ((n : ℝ) - 3)) / Real.log (Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_right hll_le hll_pos.le
  · filter_upwards [eventually_ge_atTop 6,
      hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hll_pos
    have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : Real.log (Real.log ((n : ℝ) - 3)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by linarith))
    exact (div_le_one hll_pos).mpr hle

private lemma tendsto_windowReciprocalSum_div_log_log :
    Tendsto (fun n : ℕ ↦ windowReciprocalSum n / Real.log (Real.log (n : ℝ)))
      atTop (nhds 1) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hsub3 : Tendsto (fun n : ℕ ↦ (n : ℝ) - 3) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-3 : ℝ) tendsto_natCast_atTop_atTop).congr
      fun n ↦ (sub_eq_add_neg (n : ℝ) 3).symm
  have hlog_sub3 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) - 3)) atTop atTop :=
    Real.tendsto_log_atTop.comp hsub3
  have hlo : Tendsto (fun n : ℕ ↦
      (Real.log (Real.log ((n : ℝ) - 3)) - 15 / Real.log ((n : ℝ) - 3) -
        Real.log (2 * Real.log (Real.log (n : ℝ))) -
        15 / (2 * Real.log (Real.log (n : ℝ)))) /
        Real.log (Real.log (n : ℝ))) atTop (nhds 1) := by
    have h2 : Tendsto (fun n : ℕ ↦
        (15 / Real.log ((n : ℝ) - 3)) / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
      ((tendsto_const_nhds (x := (15 : ℝ))).div_atTop hlog_sub3).div_atTop hloglog_atTop
    have h3 : Tendsto (fun n : ℕ ↦
        Real.log (2 * Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
        atTop (nhds 0) := by
      have h3a : Tendsto (fun n : ℕ ↦
          Real.log 2 / Real.log (Real.log (n : ℝ)) +
            Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
          atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop hloglog_atTop).add
          (tendsto_log_div_self_atTop.comp hloglog_atTop)
      refine h3a.congr' ?_
      filter_upwards [hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hll_pos
      rw [Real.log_mul two_ne_zero hll_pos.ne', add_div]
    have h4 : Tendsto (fun n : ℕ ↦
        (15 / (2 * Real.log (Real.log (n : ℝ)))) / Real.log (Real.log (n : ℝ)))
        atTop (nhds 0) :=
      ((tendsto_const_nhds (x := (15 : ℝ))).div_atTop
        (hloglog_atTop.const_mul_atTop two_pos)).div_atTop hloglog_atTop
    have hcomb := ((tendsto_log_log_sub_three_div_log_log.sub h2).sub h3).sub h4
    simpa [sub_div] using hcomb
  have hhi : Tendsto (fun n : ℕ ↦
      (Real.log (Real.log (n : ℝ)) + |EulerProduct.meisselMertensConstant| +
        15 / Real.log ((n : ℝ) - 3)) / Real.log (Real.log (n : ℝ))) atTop (nhds 1) := by
    have hB : Tendsto (fun n : ℕ ↦
        |EulerProduct.meisselMertensConstant| / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
      (tendsto_const_nhds (x := |EulerProduct.meisselMertensConstant|)).div_atTop hloglog_atTop
    have h15 : Tendsto (fun n : ℕ ↦
        (15 / Real.log ((n : ℝ) - 3)) / Real.log (Real.log (n : ℝ))) atTop (nhds 0) :=
      ((tendsto_const_nhds (x := (15 : ℝ))).div_atTop hlog_sub3).div_atTop hloglog_atTop
    have h1 : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (n : ℝ)) / Real.log (Real.log (n : ℝ))) atTop (nhds 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hll_pos
        exact (div_self hll_pos.ne').symm)
    simpa [add_div] using (h1.add hB).add h15
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 6,
      hlog_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
      hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hlog2 hll_pos
    have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn3_eq : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hfloor_n3 : ⌊(n : ℝ) - 3⌋₊ = n - 3 := by
      rw [← hn3_eq, Nat.floor_natCast]
    have hpart : EulerProduct.mertensSecondSum ((n : ℝ) - 3) -
        EulerProduct.mertensSecondSum (Real.log (n : ℝ) ^ 2) ≤ windowReciprocalSum n := by
      rw [EulerProduct.mertensSecondSum_eq, EulerProduct.mertensSecondSum_eq, hfloor_n3]
      have hunion : Nat.primesLE (n - 3) ⊆
          primeCycleWindow n ∪ Nat.primesLE ⌊Real.log (n : ℝ) ^ 2⌋₊ := by
        intro q hq
        obtain ⟨hq_le, hq_p⟩ := Nat.mem_primesLE.mp hq
        rw [Finset.mem_union, mem_primeCycleWindow, Nat.mem_primesLE]
        by_cases hwin : Real.log (n : ℝ) ^ 2 ≤ (q : ℝ)
        · exact Or.inl ⟨hq_p, hwin, by omega⟩
        · push Not at hwin
          exact Or.inr ⟨Nat.le_floor hwin.le, hq_p⟩
      have hsub_sum : ∑ p ∈ Nat.primesLE (n - 3), (1 / (p : ℝ)) ≤
          ∑ p ∈ primeCycleWindow n ∪ Nat.primesLE ⌊Real.log (n : ℝ) ^ 2⌋₊, (1 / (p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ ↦ by positivity
      have hinter_nn : 0 ≤ ∑ p ∈ primeCycleWindow n ∩ Nat.primesLE ⌊Real.log (n : ℝ) ^ 2⌋₊,
          (1 / (p : ℝ)) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have hunion_eq := Finset.sum_union_inter (s₁ := primeCycleWindow n)
        (s₂ := Nat.primesLE ⌊Real.log (n : ℝ) ^ 2⌋₊) (f := fun p : ℕ ↦ 1 / (p : ℝ))
      rw [windowReciprocalSum]
      linarith
    have hm1 := abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (x := (n : ℝ) - 3) (by linarith))
    have hlogsq2 : (2 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    have hm2 := abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (x := Real.log (n : ℝ) ^ 2) hlogsq2)
    have hlog_sq_eq : Real.log (Real.log (n : ℝ) ^ 2) = 2 * Real.log (Real.log (n : ℝ)) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    rw [hlog_sq_eq] at hm2
    exact div_le_div_of_nonneg_right (by linarith [hm1.1, hm2.2, hpart]) hll_pos.le
  · filter_upwards [eventually_ge_atTop 6,
      hloglog_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hll_pos
    have hn_cast : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn3_eq : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have hfloor_n3 : ⌊(n : ℝ) - 3⌋₊ = n - 3 := by
      rw [← hn3_eq, Nat.floor_natCast]
    have hle_mert : windowReciprocalSum n ≤ EulerProduct.mertensSecondSum ((n : ℝ) - 3) := by
      rw [EulerProduct.mertensSecondSum_eq, hfloor_n3]
      exact Finset.sum_le_sum_of_subset_of_nonneg (primeCycleWindow_subset_primesLE n)
        fun _ _ _ ↦ by positivity
    have hm1 := (abs_le.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (x := (n : ℝ) - 3) (by linarith))).2
    have hll_mono : Real.log (Real.log ((n : ℝ) - 3)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by linarith))
    have hB_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
      le_abs_self _
    exact div_le_div_of_nonneg_right (by linarith) hll_pos.le

private lemma tendsto_windowReciprocalSum_sub_windowUniqueProbSum :
    Tendsto (fun n : ℕ ↦ windowReciprocalSum n - windowUniqueProbSum n) atTop (nhds 0) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ sub_nonneg.mpr (windowUniqueProbSum_le_windowReciprocalSum n))
    ?_ ((tendsto_const_nhds (x := 16 * Real.log 4)).div_atTop hlog_atTop)
  filter_upwards [hlog_atTop.eventually (eventually_ge_atTop (Real.exp 1))] with n hlog_ge
  have hexp2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  set x : ℝ := Real.log (n : ℝ) ^ 2 / 2
  have hx_gt : Real.exp 1 < x := by
    simp only [x]
    nlinarith
  have hlogx_gt : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hx_gt
  have hdiff_le : windowReciprocalSum n - windowUniqueProbSum n ≤
      (1 + Real.log (n : ℝ)) * ∑ q ∈ primeCycleWindow n, (1 / (q : ℝ) ^ 2) := by
    rw [windowReciprocalSum, windowUniqueProbSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    obtain ⟨hq_p, -, hq3⟩ := mem_primeCycleWindow.mp hq
    have hlb := le_card_filter_isUniquePrimeCycle_div_factorial_log (n := n) hq_p (by omega)
    have hrw : (1 + Real.log (n : ℝ)) * (1 / (q : ℝ) ^ 2) =
        (1 + Real.log (n : ℝ)) / (q : ℝ) ^ 2 := by ring
    linarith
  have hsq_sum_le : ∑ q ∈ primeCycleWindow n, (1 / (q : ℝ) ^ 2) ≤
      4 * Real.log 4 / (x * Real.log x) := by
    calc ∑ q ∈ primeCycleWindow n, (1 / (q : ℝ) ^ 2)
        = ∑ q ∈ primeCycleWindow n,
            (if q.Prime ∧ x < (q : ℝ) then 1 / (q : ℝ) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨hq_p, hq_lo, -⟩ := mem_primeCycleWindow.mp hq
          have hxq : x < (q : ℝ) := by
            simp only [x]
            nlinarith
          rw [ite_eq_left ⟨hq_p, hxq⟩]
      _ ≤ ∑' p : ℕ, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ 2 else 0 :=
          (EulerProduct.summable_prime_gt_one_div_sq x).sum_le_tsum (primeCycleWindow n)
            fun _ _ ↦ by split_ifs <;> positivity
      _ ≤ 4 * Real.log 4 / (x * Real.log x) := EulerProduct.tsum_prime_gt_one_div_sq_le hx_gt
  have htail_le : 4 * Real.log 4 / (x * Real.log x) ≤ 8 * Real.log 4 / Real.log (n : ℝ) ^ 2 := by
    calc 4 * Real.log 4 / (x * Real.log x)
        ≤ 4 * Real.log 4 / (x * 1) := by gcongr
      _ = 8 * Real.log 4 / Real.log (n : ℝ) ^ 2 := by
          simp only [x]
          have hne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
          field_simp
          ring
  have h1log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  calc windowReciprocalSum n - windowUniqueProbSum n
      ≤ (1 + Real.log (n : ℝ)) * (8 * Real.log 4 / Real.log (n : ℝ) ^ 2) :=
        hdiff_le.trans (mul_le_mul_of_nonneg_left (hsq_sum_le.trans htail_le) (by linarith))
    _ ≤ (2 * Real.log (n : ℝ)) * (8 * Real.log 4 / Real.log (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right h1log (by positivity)
    _ = 16 * Real.log 4 / Real.log (n : ℝ) := by
        have hne : Real.log (n : ℝ) ≠ 0 := hlog_pos.ne'
        field_simp
        ring

/-- **Dixon's prime-cycle probability estimate**: for all sufficiently large `n`, the uniform
probability that `σ ∈ Equiv.Perm (Fin n)` satisfies `HasWindowPrimeCycle n σ` is at least
`1 - 4 / (3 * Real.log (Real.log n))`. -/
theorem eventually_hasWindowPrimeCycle_prob_ge :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - 4 / (3 * Real.log (Real.log (n : ℝ))) ≤
        (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } : ℝ) /
          (Nat.factorial n : ℝ) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ))
  have hL_atTop : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hS_div : Tendsto (fun n : ℕ ↦ windowReciprocalSum n / L n) atTop (nhds 1) :=
    tendsto_windowReciprocalSum_div_log_log
  have hε : Tendsto (fun n : ℕ ↦ windowReciprocalSum n - windowUniqueProbSum n) atTop (nhds 0) :=
    tendsto_windowReciprocalSum_sub_windowUniqueProbSum
  have hμ_div : Tendsto (fun n : ℕ ↦ windowUniqueProbSum n / L n) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦
        windowReciprocalSum n / L n - (windowReciprocalSum n - windowUniqueProbSum n) / L n)
        atTop (nhds 1) := by
      simpa using hS_div.sub (hε.div_atTop hL_atTop)
    refine hsub.congr fun n ↦ ?_
    ring
  have hnum : Tendsto (fun n : ℕ ↦
      windowUniqueProbSum n / L n +
        (windowReciprocalSum n - windowUniqueProbSum n) *
          (windowReciprocalSum n / L n + windowUniqueProbSum n / L n))
      atTop (nhds 1) := by
    simpa using hμ_div.add (hε.mul (hS_div.add hμ_div))
  have hden : Tendsto (fun n : ℕ ↦
      (windowUniqueProbSum n / L n) * (L n)⁻¹ + (windowReciprocalSum n / L n) ^ 2)
      atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (windowUniqueProbSum n / L n) * (L n)⁻¹)
        atTop (nhds 0) := by
      simpa using hμ_div.mul hL_atTop.inv_tendsto_atTop
    simpa using h0.add (hS_div.pow 2)
  have hratio : Tendsto (fun n : ℕ ↦
      (windowUniqueProbSum n / L n +
        (windowReciprocalSum n - windowUniqueProbSum n) *
          (windowReciprocalSum n / L n + windowUniqueProbSum n / L n)) /
      ((windowUniqueProbSum n / L n) * (L n)⁻¹ + (windowReciprocalSum n / L n) ^ 2))
      atTop (nhds 1) := by
    have hdiv := hnum.div hden one_ne_zero
    rwa [div_one] at hdiv
  have hev_lt : ∀ᶠ n : ℕ in atTop,
      (windowUniqueProbSum n / L n +
        (windowReciprocalSum n - windowUniqueProbSum n) *
          (windowReciprocalSum n / L n + windowUniqueProbSum n / L n)) /
      ((windowUniqueProbSum n / L n) * (L n)⁻¹ + (windowReciprocalSum n / L n) ^ 2) <
        4 / 3 :=
    hratio.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 4 / 3))
  filter_upwards [hev_lt, hL_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
    hμ_div.eventually (eventually_gt_nhds zero_lt_one)] with n hlt hL_pos hμL_pos
  have hμ_pos : 0 < windowUniqueProbSum n := by
    have := mul_pos hμL_pos hL_pos
    rwa [div_mul_cancel₀ _ hL_pos.ne'] at this
  have hden_pos : 0 < windowUniqueProbSum n + windowReciprocalSum n ^ 2 := by positivity
  have hpz := paley_zygmund_hasWindowPrimeCycle n
  have hp_ge : windowUniqueProbSum n ^ 2 /
      (windowUniqueProbSum n + windowReciprocalSum n ^ 2) ≤
      (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } : ℝ) /
        (Nat.factorial n : ℝ) :=
    (div_le_iff₀ hden_pos).mpr (by linarith)
  have halg :
      (windowUniqueProbSum n + windowReciprocalSum n ^ 2 - windowUniqueProbSum n ^ 2) /
        (windowUniqueProbSum n + windowReciprocalSum n ^ 2) * L n =
      (windowUniqueProbSum n / L n +
        (windowReciprocalSum n - windowUniqueProbSum n) *
          (windowReciprocalSum n / L n + windowUniqueProbSum n / L n)) /
      ((windowUniqueProbSum n / L n) * (L n)⁻¹ + (windowReciprocalSum n / L n) ^ 2) := by
    have hL_ne : L n ≠ 0 := hL_pos.ne'
    have hden_ne : windowUniqueProbSum n + windowReciprocalSum n ^ 2 ≠ 0 := hden_pos.ne'
    have hden2_eq :
        (windowUniqueProbSum n / L n) * (L n)⁻¹ + (windowReciprocalSum n / L n) ^ 2 =
          (windowUniqueProbSum n + windowReciprocalSum n ^ 2) / L n ^ 2 := by
      field_simp
    rw [hden2_eq]
    field_simp
    ring
  have herr_le :
      (windowUniqueProbSum n + windowReciprocalSum n ^ 2 - windowUniqueProbSum n ^ 2) /
        (windowUniqueProbSum n + windowReciprocalSum n ^ 2) ≤ 4 / (3 * L n) := by
    have h1 : (windowUniqueProbSum n + windowReciprocalSum n ^ 2 - windowUniqueProbSum n ^ 2) /
        (windowUniqueProbSum n + windowReciprocalSum n ^ 2) * L n ≤ 4 / 3 := by
      linarith [halg, hlt]
    rw [show (4 : ℝ) / (3 * L n) = (4 / 3) / L n by ring, le_div_iff₀ hL_pos]
    exact h1
  have h1sub :
      1 - (windowUniqueProbSum n + windowReciprocalSum n ^ 2 - windowUniqueProbSum n ^ 2) /
        (windowUniqueProbSum n + windowReciprocalSum n ^ 2) =
      windowUniqueProbSum n ^ 2 / (windowUniqueProbSum n + windowReciprocalSum n ^ 2) := by
    have hden_ne : windowUniqueProbSum n + windowReciprocalSum n ^ 2 ≠ 0 := hden_pos.ne'
    field_simp
    ring
  linarith

/-- For all sufficiently large `n`, the uniform probability that `σ ∈ Equiv.Perm (Fin n)` satisfies
`HasWindowPrimeDivCycle n σ` is at least `1 - 4 / (3 * Real.log (Real.log n))`. -/
theorem eventually_hasWindowPrimeDivCycle_prob_ge :
    ∀ᶠ n : ℕ in Filter.atTop,
      1 - 4 / (3 * Real.log (Real.log (n : ℝ))) ≤
        (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeDivCycle n σ } : ℝ) /
          (Nat.factorial n : ℝ) := by
  classical
  filter_upwards [eventually_hasWindowPrimeCycle_prob_ge] with n hn
  refine hn.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast Finset.card_le_card fun σ hσ ↦ by
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨hσ.1, hσ.2.hasWindowPrimeDivCycle⟩

/-- As `n → ∞`, the uniform probability that `σ ∈ Equiv.Perm (Fin n)` satisfies
`HasWindowPrimeCycle n σ` converges to `1`. -/
theorem tendsto_hasWindowPrimeCycle_prob :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } : ℝ) /
          (Nat.factorial n : ℝ))
      Filter.atTop (nhds 1) := by
  have hL_atTop : Tendsto (fun n : ℕ ↦ 3 * Real.log (Real.log (n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop three_pos
  have hlo : Tendsto (fun n : ℕ ↦ 1 - 4 / (3 * Real.log (Real.log (n : ℝ)))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hL_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    eventually_hasWindowPrimeCycle_prob_ge (Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hn_pos]
  have hcard : Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeCycle n σ } ≤
      Nat.factorial n := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (Finset.univ.filter (HasWindowPrimeCycle n)).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
      _ = Nat.factorial n := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard

/-- As `n → ∞`, the uniform probability that `σ ∈ Equiv.Perm (Fin n)` satisfies
`HasWindowPrimeDivCycle n σ` converges to `1`. -/
theorem tendsto_hasWindowPrimeDivCycle_prob :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeDivCycle n σ } : ℝ) /
          (Nat.factorial n : ℝ))
      Filter.atTop (nhds 1) := by
  have hL_atTop : Tendsto (fun n : ℕ ↦ 3 * Real.log (Real.log (n : ℝ))) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop three_pos
  have hlo : Tendsto (fun n : ℕ ↦ 1 - 4 / (3 * Real.log (Real.log (n : ℝ)))) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hL_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    eventually_hasWindowPrimeDivCycle_prob_ge (Eventually.of_forall fun n ↦ ?_)
  have hn_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_one hn_pos]
  have hcard : Nat.card { σ : Equiv.Perm (Fin n) // HasWindowPrimeDivCycle n σ } ≤
      Nat.factorial n := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (Finset.univ.filter (HasWindowPrimeDivCycle n)).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_filter_le _ _
      _ = Nat.factorial n := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard

end PrimeCycleWindow

end PaperLib.Equiv.Perm
