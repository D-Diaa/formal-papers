module

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree

import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Power-Free Integers and M\"obius Detection

This module extends the $k$th-power-free predicates `PaperLib.Nat.IsPowerFree` (from
`PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic`) and `PaperLib.Int.IsPowerFree`
(from `PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree`) with closure, divisor, $p$-adic
valuation, bridging, and decidability APIs, and proves M\"obius-function detection
$\sum_{d^k \mid n} \mu(d) = \mathbf{1}_{\mathrm{IsPowerFree}\ k\ n}$.

## Main declarations

- `PaperLib.Nat.IsPowerFree.of_dvd`, `PaperLib.Nat.IsPowerFree.mul_of_coprime`,
  `PaperLib.Nat.isPowerFree_iff_forall_pow_dvd`, `PaperLib.Nat.isPowerFree_iff_padicValNat_lt`,
  `PaperLib.Nat.instDecidableIsPowerFree`: divisor, valuation, and scoped decidability
  (`PaperLib.Nat.Powerfree`) API for `PaperLib.Nat.IsPowerFree`
- `PaperLib.Int.isPowerFree_iff`, `PaperLib.Int.instDecidableIsPowerFree`: bridge between
  `PaperLib.Int.IsPowerFree` and `PaperLib.Nat.IsPowerFree`, with scoped decidability
  (`PaperLib.Int.Powerfree`)
- `PaperLib.Nat.powerfreeIndicator`, `PaperLib.Nat.powerfreeIndicator_zero_right`,
  `PaperLib.Nat.powerfreeIndicator_one_right`, `PaperLib.Nat.powerfreeIndicator_eq_ite`: M\"obius
  detection $\sum_{d^k \mid n} \mu(d) = \mathbf{1}_{\mathrm{IsPowerFree}\ k\ n}$
-/

public section

namespace PaperLib

open Finset

namespace Nat

section PowerFree

/-- Zero is not $k$th-power-free for any $k$. -/
theorem isPowerFree_zero_right (k : ℕ) : ¬IsPowerFree k 0 :=
  fun h ↦ h.1 rfl

/-- Any $k$th-power-free natural number is nonzero. -/
theorem IsPowerFree.ne_zero {k n : ℕ} (h : IsPowerFree k n) : n ≠ 0 :=
  h.1

/-- A divisor of a $k$th-power-free natural number is $k$th-power-free. -/
theorem IsPowerFree.of_dvd {k m n : ℕ} (hn : IsPowerFree k n) (hmn : m ∣ n) :
    IsPowerFree k m :=
  ⟨fun hm0 ↦ hn.1 (zero_dvd_iff.mp (hm0 ▸ hmn)), fun p hp hpk ↦ hn.2 p hp (dvd_trans hpk hmn)⟩

/-- A product of coprime $k$th-power-free natural numbers is $k$th-power-free. -/
theorem IsPowerFree.mul_of_coprime {k m n : ℕ} (hm : IsPowerFree k m) (hn : IsPowerFree k n)
    (hcop : m.Coprime n) : IsPowerFree k (m * n) := by
  refine ⟨mul_ne_zero hm.1 hn.1, fun p hp hdvd ↦ ?_⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact isPowerFree_zero_left m hm
  rcases hp.dvd_mul.mp (_root_.Nat.dvd_of_pow_dvd hk1 hdvd) with hpm | hpn
  · have hcop' : (p ^ k).Coprime n := (hcop.coprime_dvd_left hpm).pow_left k
    exact hm.2 p hp (hcop'.dvd_of_dvd_mul_right hdvd)
  · have hcop' : (p ^ k).Coprime m := (hcop.symm.coprime_dvd_left hpn).pow_left k
    exact hn.2 p hp (hcop'.dvd_of_dvd_mul_left hdvd)

/-- Characterization of $k$th-power-freeness by arbitrary $k$th-power divisors. -/
theorem isPowerFree_iff_forall_pow_dvd {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    IsPowerFree k n ↔ ∀ d : ℕ, d ^ k ∣ n → d = 1 := by
  refine ⟨fun h d hdvd ↦ ?_, fun h ↦ ⟨hn.ne', fun p hp hdvd ↦ hp.ne_one (h p hdvd)⟩⟩
  by_contra hd1
  rcases eq_or_ne d 0 with rfl | _
  · rw [zero_pow (by omega)] at hdvd
    exact hn.ne' (zero_dvd_iff.mp hdvd)
  have hp : d.minFac.Prime := Nat.minFac_prime hd1
  exact h.2 d.minFac hp (dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd d) k) hdvd)

/-- Characterization of $k$th-power-freeness by $p$-adic valuations. -/
theorem isPowerFree_iff_padicValNat_lt {k n : ℕ} (hn : n ≠ 0) :
    IsPowerFree k n ↔ ∀ p : ℕ, p.Prime → padicValNat p n < k := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ⟨hn, fun p hp hdvd ↦ ?_⟩⟩
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.padicValNat_def]
    by_contra hge
    push Not at hge
    exact h.2 p hp (dvd_trans (pow_dvd_pow p hge) (pow_multiplicity_dvd p n))
  · have : Fact p.Prime := ⟨hp⟩
    have hle : k ≤ multiplicity p n := (multiplicity_dvd_iff_le (ha := hn)).mp hdvd
    have hlt := h p hp
    rw [Nat.padicValNat_def] at hlt
    omega

/-- Decidability of `Nat.IsPowerFree k n` (scoped in `Nat.Powerfree`). -/
@[expose, instance_reducible]
def instDecidableIsPowerFree (k n : ℕ) : Decidable (IsPowerFree k n) :=
  if hn : n = 0 then
    isFalse (hn ▸ isPowerFree_zero_right k)
  else if hk : k = 0 then
    isFalse (hk ▸ isPowerFree_zero_left n)
  else
    decidable_of_iff (∀ d ∈ Icc 2 n, ¬d ^ k ∣ n)
      ⟨fun h ↦ ⟨hn, fun p hp hdvd ↦ h p (mem_Icc.mpr ⟨hp.two_le,
          Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
            (dvd_trans (dvd_pow_self p hk) hdvd)⟩) hdvd⟩,
       fun h p hp hdvd ↦ by
         have hlt : 1 < p := (mem_Icc.mp hp).1
         have hmin : p.minFac.Prime := Nat.minFac_prime (by omega)
         exact h.2 p.minFac hmin
           (dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd p) k) hdvd)⟩

scoped[PaperLib.Nat.Powerfree] attribute [instance] PaperLib.Nat.instDecidableIsPowerFree

end PowerFree

end Nat

namespace Int

/-- Characterization of `PaperLib.Int.IsPowerFree` in terms of `PaperLib.Nat.IsPowerFree`. -/
theorem isPowerFree_iff {k : ℕ} {z : ℤ} :
    PaperLib.Int.IsPowerFree k z ↔ PaperLib.Nat.IsPowerFree k z.natAbs := by
  refine ⟨fun hz ↦ ⟨Int.natAbs_ne_zero.mpr (PaperLib.Int.IsPowerFree.ne_zero hz),
      fun p hp hdvd ↦ ?_⟩,
    fun ⟨_, hz⟩ ↦ (PaperLib.Int.isPowerFree_def k z).mpr fun p hp hdvd ↦ ?_⟩
  · apply (PaperLib.Int.isPowerFree_def k z).mp hz p hp
    rw [← Nat.cast_pow, Int.natCast_dvd]
    exact hdvd
  · apply hz p hp
    rwa [← Nat.cast_pow, Int.natCast_dvd] at hdvd

/-- Decidability of `PaperLib.Int.IsPowerFree k z` (scoped in `PaperLib.Int.Powerfree`). -/
@[expose, instance_reducible]
def instDecidableIsPowerFree (k : ℕ) (z : ℤ) : Decidable (PaperLib.Int.IsPowerFree k z) :=
  let _ := PaperLib.Nat.instDecidableIsPowerFree k z.natAbs
  decidable_of_iff (PaperLib.Nat.IsPowerFree k z.natAbs) isPowerFree_iff.symm

scoped[PaperLib.Int.Powerfree] attribute [instance] PaperLib.Int.instDecidableIsPowerFree

end Int

namespace Nat

section Indicator

open _root_.ArithmeticFunction
open scoped PaperLib.Nat.Powerfree

/-- The M\"obius $k$th-power-free indicator $\sum_{1 \le d \le n,\ d^k \mid n} \mu(d)$. -/
def powerfreeIndicator (k n : ℕ) : ℤ :=
  ∑ d ∈ (Icc 1 n).filter (fun d ↦ d ^ k ∣ n), moebius d

/-- Definitional unfolding of `Nat.powerfreeIndicator`. -/
theorem powerfreeIndicator_def (k n : ℕ) :
    powerfreeIndicator k n = ∑ d ∈ (Icc 1 n).filter (fun d ↦ d ^ k ∣ n), moebius d := by
  rfl

/-- For every $k$, `Nat.powerfreeIndicator k 0 = 0`. -/
@[simp]
theorem powerfreeIndicator_zero_right (k : ℕ) : powerfreeIndicator k 0 = 0 := by
  simp [powerfreeIndicator_def]

/-- For every $k$, `Nat.powerfreeIndicator k 1 = 1`. -/
@[simp]
theorem powerfreeIndicator_one_right (k : ℕ) : powerfreeIndicator k 1 = 1 := by
  rw [powerfreeIndicator_def]
  have h : (Icc 1 1).filter (fun d ↦ d ^ k ∣ 1) = {1} := by
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton, Nat.dvd_one, pow_eq_one_iff]
    exact ⟨fun ⟨⟨_h1, _h2⟩, _⟩ ↦ by omega, fun hd ↦ ⟨⟨by omega, by omega⟩, Or.inl hd⟩⟩
  rw [h, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ x ∈ s, f x) b = ∑ x ∈ s, f x b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ => simp [Finset.sum_insert ha]

/-- For $k \ge 1$ and $n \ge 1$, `Nat.powerfreeIndicator k n` equals $1$ if `Nat.IsPowerFree k n`
and $0$ otherwise. -/
theorem powerfreeIndicator_eq_ite {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) :
    powerfreeIndicator k n = if IsPowerFree k n then 1 else 0 := by
  let m : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / k)
  have hm_pos : 0 < m :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hfm_eq : ∀ p : ℕ, m.factorization p = n.factorization p / k := by
    intro p
    dsimp only [m]
    rw [Nat.factorization_prod fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
      finsupp_sum_apply]
    by_cases hpn : p ∈ n.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      rw [Finset.sum_eq_single p]
      · simp [Nat.factorization_pow, hp.factorization_self]
      · intro q hq hqp
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        simp [Nat.factorization_pow, hq'.factorization, hqp]
      · intro hnot; exact absurd hpn hnot
    · have hfp0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ hpn (Nat.support_factorization n ▸ hmem)
      rw [hfp0, Nat.zero_div]
      exact Finset.sum_eq_zero fun q hq ↦ by
        have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
        simp [Nat.factorization_pow, hq'.factorization,
          (show q ≠ p from fun hqp ↦ hpn (hqp ▸ hq))]
  have hdvd_iff : ∀ d : ℕ, d ∈ (Icc 1 n).filter (fun d ↦ d ^ k ∣ n) ↔ d ∈ m.divisors := by
    intro d
    rw [mem_filter, mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨_hd1, _⟩, hdk⟩ ↦ ⟨?_, hm_pos.ne'⟩, fun ⟨hdm, _⟩ ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [← Nat.factorization_le_iff_dvd (by omega) hm_pos.ne']
      intro p
      rw [hfm_eq p, Nat.le_div_iff_mul_le hk, mul_comm]
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero k (by omega)) hn.ne').mpr hdk p
      simpa [Nat.factorization_pow] using hle
    · exact Nat.pos_of_dvd_of_pos hdm hm_pos
    · have hmd : m ∣ n := by
        rw [← Nat.factorization_le_iff_dvd hm_pos.ne' hn.ne']
        intro p
        rw [hfm_eq p]
        exact Nat.div_le_self _ k
      exact Nat.le_of_dvd hn (dvd_trans hdm hmd)
    · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hd_pos.ne') hn.ne']
      intro p
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hle_m := (Nat.factorization_le_iff_dvd hd_pos.ne' hm_pos.ne').mpr hdm p
      rw [hfm_eq p, Nat.le_div_iff_mul_le hk] at hle_m
      exact hle_m
  rw [powerfreeIndicator, Finset.sum_congr (Finset.ext hdvd_iff) fun _ _ ↦ rfl]
  have hsum : ∑ d ∈ m.divisors, moebius d = if m = 1 then 1 else 0 := by
    have h1 := ArithmeticFunction.ext_iff.mp moebius_mul_coe_zeta m
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    have h2 : ∑ x ∈ m.divisorsAntidiagonal, (moebius x.1 : ℤ) * (zeta x.2 : ℤ) =
        ∑ d ∈ m.divisors, moebius d := by
      rw [Nat.sum_divisorsAntidiagonal (fun x y ↦ (moebius x : ℤ) * (zeta y : ℤ))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hquot_ne : m / d ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne',
          Nat.le_of_dvd hm_pos (Nat.mem_divisors.mp hd).1⟩
      simp [ArithmeticFunction.zeta_apply, hquot_ne]
    exact h2.symm.trans h1
  rw [hsum]
  have hm1 : m = 1 ↔ IsPowerFree k n := by
    rw [isPowerFree_iff_forall_pow_dvd hk hn]
    refine ⟨fun hm_eq d hdk ↦ ?_, fun h_all ↦ ?_⟩
    · have hdm : d ∣ m := by
        by_cases hd0 : d = 0
        · subst hd0; rw [zero_pow (by omega)] at hdk; omega
        · exact (Nat.mem_divisors.mp ((hdvd_iff d).mp
            (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0,
              Nat.le_of_dvd hn (dvd_trans (dvd_pow_self d (by omega)) hdk)⟩, hdk⟩))).1
      rw [hm_eq] at hdm
      exact Nat.eq_one_of_dvd_one hdm
    · apply h_all m
      exact (mem_filter.mp ((hdvd_iff m).mpr (Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩))).2
  by_cases hp : IsPowerFree k n
  · rw [ite_eq_left (hm1.mpr hp), ite_eq_left hp]
  · have hm_ne : m ≠ 1 := fun h ↦ hp (hm1.mp h)
    rw [ite_eq_right hm_ne, ite_eq_right hp]

end Indicator

end Nat

end PaperLib
