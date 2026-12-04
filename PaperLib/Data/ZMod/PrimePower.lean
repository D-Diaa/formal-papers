module

public import PaperLib.Data.ZMod.PierpontPrime
public import PaperLib.Data.ZMod.PowerSumBounds

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.PrincipalUnits

/-!
# Vanishing Power Sums Modulo Prime Powers and Pierpont Prime-Power Classification

This module establishes odd prime-power order invariance for the minimal positive vanishing
power-sum length $m(q, p^k)$ (`ZMod.minPowerZeroSumLen`), proves exact prime-power evaluations
$m(q, p^k) = \gcd(p^k, q - 1) = p^k / \mathrm{ord}_{p^k}(q)$ when $q \equiv 1 \pmod p$ for odd
primes $p$, gives the complete dyadic evaluation of $m(q, 2^k)$ for all odd $q$ across both
congruence classes modulo $4$ together with divisibility $m(q, 2^k) \mid 2^k$, and proves the
order-divisible-by-$3$ evaluation $m(q, p^k) = 3$ and the complete three-branch prime-power
classification for odd Pierpont primes $p = 1 + 2^a 3^b$ (`Nat.IsPierpontPrime`).

## Main declarations

- `ZMod.minPowerZeroSumLen_prime_pow_eq_of_orderOf_eq`: odd prime-power order invariance
  $m(q, p^k) = m(q', p^k)$ when $\mathrm{ord}_{p^k}(q) = \mathrm{ord}_{p^k}(q')$.
- `ZMod.gcd_prime_pow_sub_one_eq_div_orderOf`, `ZMod.minPowerZeroSumLen_prime_pow_of_modEq_one`,
  `ZMod.minPowerZeroSumLen_prime_pow_eq_div_orderOf_of_modEq_one`: exact evaluation of $m(q, p^k)$
  as $\gcd(p^k, q - 1)$ and $p^k / \mathrm{ord}_{p^k}(q)$ for odd primes $p$ when
  $q \equiv 1 \pmod p$.
- `ZMod.gcd_two_pow_sub_one_eq_div_orderOf`, `ZMod.minPowerZeroSumLen_two_pow_of_modEq_one`,
  `ZMod.minPowerZeroSumLen_two_pow_eq_div_orderOf_of_modEq_one`,
  `ZMod.minPowerZeroSumLen_two_of_odd`, `ZMod.hasPowerZeroSum_two_pow_four_of_modEq_three`,
  `ZMod.minPowerZeroSumLen_two_pow_of_modEq_three`, `ZMod.minPowerZeroSumLen_two_pow_dvd`:
  complete dyadic evaluation of $m(q, 2^k)$ for odd $q$ and divisibility $m(q, 2^k) \mid 2^k$.
- `ZMod.minPowerZeroSumLen_prime_pow_eq_three`,
  `ZMod.minPowerZeroSumLen_prime_pow_eq_three_of_orderOf_prime_pow`,
  `ZMod.minPowerZeroSumLen_prime_pow_eq_three_of_three_lt`,
  `ZMod.minPowerZeroSumLen_pierpont_prime_pow`,
  `ZMod.minPowerZeroSumLen_pierpont_prime_pow_eq_div_orderOf`,
  `ZMod.minPowerZeroSumLen_pierpont_prime_pow_mem_pair`: evaluation $m(q, p^k) = 3$ when
  $2 \nmid \mathrm{ord}_p(q)$ and $3 \mid \mathrm{ord}_p(q)$, and complete prime-power
  classification for odd Pierpont primes.
- `ZMod.minPowerZeroSumLen_eight_fortyNine`, `ZMod.minPowerZeroSumLen_three_fortyNine`,
  `ZMod.minPowerZeroSumLen_two_fortyNine`: concrete Pierpont prime-power witnesses on the
  nontrivial residue ring $\mathbb{Z}/49\mathbb{Z}$ ($p = 7$, $k = 2$) realizing all three
  classification branches.
-/

@[expose] public section

namespace ZMod

section PrimePowerOrderInvariance

/-- Odd prime-power order invariance: when $p \ne 2$ is prime, $p \nmid q$, $p \nmid q'$, and
$\mathrm{ord}_{p^k}(q) = \mathrm{ord}_{p^k}(q')$, we have $m(q, p^k) = m(q', p^k)$. -/
theorem minPowerZeroSumLen_prime_pow_eq_of_orderOf_eq {q q' p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hqp : ¬ p ∣ q) (hq'p : ¬ p ∣ q')
    (hord : orderOf (q : ZMod (p ^ k)) = orderOf (q' : ZMod (p ^ k))) :
    minPowerZeroSumLen q (p ^ k) = minPowerZeroSumLen q' (p ^ k) := by
  have : IsCyclic (ZMod (p ^ k))ˣ := isCyclic_units_of_prime_pow p hp hp2 k
  exact minPowerZeroSumLen_eq_of_orderOf_eq_of_isCyclic (pow_pos hp.pos k)
    ((hp.coprime_iff_not_dvd.mpr hqp).symm.pow_right k)
    ((hp.coprime_iff_not_dvd.mpr hq'p).symm.pow_right k) hord

end PrimePowerOrderInvariance

section CongruenceSubgroupLifting

private lemma coprime_prime_pow_of_gcd_eq {p v k q : ℕ} (hp : p.Prime) (hv1 : 1 ≤ v)
    (hq1 : 1 ≤ q) (hgcd : (p ^ k).gcd (q - 1) = p ^ v) :
    q.Coprime (p ^ k) := by
  refine (hp.coprime_iff_not_dvd.mpr fun hpq ↦ ?_).symm.pow_right k
  have hp_dvd_q1 : p ∣ q - 1 :=
    dvd_trans (dvd_pow_self p (by omega)) (hgcd ▸ Nat.gcd_dvd_right (p ^ k) (q - 1))
  exact hp.not_dvd_one (by simpa [show q - (q - 1) = 1 by omega] using Nat.dvd_sub hpq hp_dvd_q1)

private lemma orderOf_eq_prime_pow_sub_of_gcd_eq {p v k q : ℕ} (hp : p.Prime)
    (_hv1 : 1 ≤ v) (hv2 : v + 2 ≤ p * v) (hvk : v ≤ k) (hq1 : 1 ≤ q)
    (hgcd : (p ^ k).gcd (q - 1) = p ^ v) :
    orderOf (q : ZMod (p ^ k)) = p ^ (k - v) := by
  rcases eq_or_lt_of_le hvk with rfl | hv_lt_k
  · rw [Nat.sub_self, pow_zero]
    have hz : ((q - 1 : ℕ) : ZMod (p ^ v)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hgcd ▸ Nat.gcd_dvd_right (p ^ v) (q - 1))
    rw [Nat.cast_sub hq1, Nat.cast_one] at hz
    exact orderOf_eq_one_iff.mpr (sub_eq_zero.mp hz)
  · rcases (hgcd ▸ Nat.gcd_dvd_right (p ^ k) (q - 1) : p ^ v ∣ q - 1) with ⟨c₀, hc₀⟩
    have hpc₀ : ¬ (p : ℤ) ∣ (c₀ : ℤ) := by
      intro hdvd
      rcases Int.natCast_dvd_natCast.mp hdvd with ⟨m, rfl⟩
      have hdiv_gcd : p ^ (v + 1) ∣ p ^ v := hgcd ▸
        Nat.dvd_gcd (pow_dvd_pow p (by omega)) ⟨m, by rw [hc₀, pow_succ]; ring⟩
      exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self v)).not_ge
        (Nat.le_of_dvd (pow_pos hp.pos v) hdiv_gcd)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hvk
    have hord := ZMod.orderOf_one_add_mul_prime_pow hp v hv2 (c₀ : ℤ) hpc₀ n
    have hq_eq : (1 + (p : ZMod (p ^ (n + v))) ^ v * (c₀ : ℤ)) = (q : ZMod (p ^ (n + v))) := by
      have hq_nat : q = 1 + p ^ v * c₀ := by omega
      conv_rhs => rw [hq_nat]
      push_cast
      rfl
    rw [hq_eq] at hord
    rwa [Nat.add_sub_cancel_right]

private lemma exists_pow_eq_of_modEq_one_prime_pow {p v k q : ℕ} (hp : p.Prime)
    (hv1 : 1 ≤ v) (hv2 : v + 2 ≤ p * v) (hvk : v ≤ k) (hq1 : 1 ≤ q)
    (hgcd : (p ^ k).gcd (q - 1) = p ^ v)
    {x : ZMod (p ^ k)} (hx_unit : IsUnit x)
    (hx_mod : ZMod.castHom (pow_dvd_pow p hvk) (ZMod (p ^ v)) x = 1) :
    ∃ a : ℕ, (q : ZMod (p ^ k)) ^ a = x := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hqe : q.Coprime (p ^ k) := coprime_prime_pow_of_gcd_eq hp hv1 hq1 hgcd
  let uq := unitOfCoprime q hqe
  rcases eq_or_lt_of_le hvk with rfl | hv_lt_k
  · exact ⟨0, by simp [show x = 1 by simpa using hx_mod]⟩
  · have hord_uq : orderOf uq = p ^ (k - v) := by
      rw [orderOf_unitOfCoprime hqe]
      exact orderOf_eq_prime_pow_sub_of_gcd_eq hp hv1 hv2 hvk hq1 hgcd
    have hdvd : p ^ v ∣ p ^ k := pow_dvd_pow p hvk
    let K : Subgroup (ZMod (p ^ k))ˣ := (ZMod.unitsMap hdvd).ker
    have huq_mem : uq ∈ K := by
      rw [MonoidHom.mem_ker]
      ext
      simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, uq, coe_unitOfCoprime,
        Units.val_one, map_natCast]
      have hmod1 : q ≡ 1 [MOD p ^ v] := by
        rw [Nat.modEq_iff_dvd,
          show ((1 : ℕ) : ℤ) - (q : ℤ) = -((q - 1 : ℕ) : ℤ) by omega, dvd_neg]
        exact Int.natCast_dvd_natCast.mpr (hgcd ▸ Nat.gcd_dvd_right (p ^ k) (q - 1))
      simpa using (ZMod.natCast_eq_natCast_iff q 1 (p ^ v)).mpr hmod1
    have hmul_ker := card_ker_unitsMap_mul_totient hdvd
    rw [Nat.totient_prime_pow hp hv1, Nat.totient_prime_pow hp (by omega),
      show p ^ (k - 1) * (p - 1) = p ^ (k - v) * (p ^ (v - 1) * (p - 1)) by
        rw [show k - 1 = (k - v) + (v - 1) by omega, pow_add, mul_assoc]] at hmul_ker
    have hcard_K : Nat.card K = p ^ (k - v) :=
      Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hmul_ker
    have hH_eq_K : Subgroup.zpowers uq = K :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr huq_mem)
        (by rw [Nat.card_zpowers, hord_uq, hcard_K])
    rcases hx_unit with ⟨ux, rfl⟩
    have hux_K : ux ∈ K := by
      rw [MonoidHom.mem_ker]
      ext
      simpa [ZMod.unitsMap_def] using hx_mod
    rw [← hH_eq_K, ← mem_powers_iff_mem_zpowers] at hux_K
    rcases hux_K with ⟨a, rfl⟩
    exact ⟨a, by simp [uq, Units.val_pow_eq_pow_val]⟩

end CongruenceSubgroupLifting

section PrimePowerModEqOne

private lemma hasPowerZeroSum_gcd_of_prime_pow {p v k q : ℕ} (hp : p.Prime)
    (hv1 : 1 ≤ v) (hv2 : v + 2 ≤ p * v) (hvk : v ≤ k) (hq1 : 1 ≤ q)
    (hgcd : (p ^ k).gcd (q - 1) = p ^ v) :
    HasPowerZeroSum (p ^ k) q (p ^ v) := by
  rcases eq_or_lt_of_le hvk with rfl | hv_lt_k
  · exact hasPowerZeroSum_self (p ^ v) q
  · have : Fact p.Prime := ⟨hp⟩
    set x : ZMod (p ^ k) := 1 - ((p ^ v : ℕ) : ZMod (p ^ k))
    have hx_unit : IsUnit x := by
      rw [isUnit_prime_pow_iff_castHom_ne_zero p k (by omega)]
      simp only [x, map_sub, map_one, map_natCast,
        (ZMod.natCast_eq_zero_iff (p ^ v) p).mpr (dvd_pow_self p (by omega)), sub_zero]
      exact one_ne_zero
    have hx_mod : ZMod.castHom (pow_dvd_pow p hvk) (ZMod (p ^ v)) x = 1 := by
      simp only [x, map_sub, map_one, map_natCast, ZMod.natCast_self, sub_zero]
    rcases exists_pow_eq_of_modEq_one_prime_pow hp hv1 hv2 hvk hq1 hgcd hx_unit hx_mod with
      ⟨a, ha⟩
    have hpv_pos : 1 ≤ p ^ v := pow_pos hp.pos v
    let t := p ^ v - 1
    have ht_eq : 1 + t = p ^ v := by omega
    refine ht_eq ▸ hasPowerZeroSum_iff.mpr
      ⟨Fin.addCases (fun _ : Fin 1 ↦ a) (fun _ : Fin t ↦ 0), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, pow_zero, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_one, one_mul, ha, x]
    rw [show (t : ZMod (p ^ k)) = ((p ^ v : ℕ) : ZMod (p ^ k)) - 1 by
      rw [Nat.cast_sub hpv_pos, Nat.cast_one]]
    ring

private lemma exists_gcd_prime_pow_of_modEq_one {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hq1 : 1 ≤ q) (hqp1 : q ≡ 1 [MOD p]) :
    ∃ v ≤ k, 1 ≤ v ∧ v + 2 ≤ p * v ∧ (p ^ k).gcd (q - 1) = p ^ v := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ k) (q - 1)) with ⟨v, hvk, hgcd⟩
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · exfalso
      rw [Nat.modEq_iff_dvd, show ((1 : ℕ) : ℤ) - (q : ℤ) = -((q - 1 : ℕ) : ℤ) by omega,
        dvd_neg] at hqp1
      have hp_dvd_1 : p ∣ 1 := by
        simpa [hgcd] using Nat.dvd_gcd (dvd_pow_self p hk.ne') (Int.natCast_dvd_natCast.mp hqp1)
      exact hp.not_dvd_one hp_dvd_1
    · exact hpos
  exact ⟨v, hvk, hv1, by nlinarith, hgcd⟩

/-- For any odd prime $p$, $0 < k$, and $1 \le q$ with $q \equiv 1 \pmod p$,
$\gcd(p^k, q - 1) = p^k / \mathrm{ord}_{p^k}(q)$. -/
theorem gcd_prime_pow_sub_one_eq_div_orderOf {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hq1 : 1 ≤ q) (hqp1 : q ≡ 1 [MOD p]) :
    (p ^ k).gcd (q - 1) = p ^ k / orderOf (q : ZMod (p ^ k)) := by
  obtain ⟨v, hvk, hv1, hv2, hgcd⟩ := exists_gcd_prime_pow_of_modEq_one hp hp2 hk hq1 hqp1
  rw [orderOf_eq_prime_pow_sub_of_gcd_eq hp hv1 hv2 hvk hq1 hgcd, hgcd,
    Nat.pow_div (by omega) hp.pos, show k - (k - v) = v by omega]

/-- Exact evaluation of $m(q, p^k)$ when $q \equiv 1 \pmod p$ for an odd prime $p$: for any prime
$p \ne 2$, $0 < k$, and $1 \le q$ with $q \equiv 1 \pmod p$, we have
$m(q, p^k) = \gcd(p^k, q - 1)$. -/
theorem minPowerZeroSumLen_prime_pow_of_modEq_one {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hq1 : 1 ≤ q) (hqp1 : q ≡ 1 [MOD p]) :
    minPowerZeroSumLen q (p ^ k) = (p ^ k).gcd (q - 1) := by
  obtain ⟨v, hvk, hv1, hv2, hgcd⟩ := exists_gcd_prime_pow_of_modEq_one hp hp2 hk hq1 hqp1
  refine le_antisymm ?_ (gcd_sub_one_le_minPowerZeroSumLen (pow_pos hp.pos k) hq1)
  rw [hgcd]
  exact minPowerZeroSumLen_le_of_hasPowerZeroSum (pow_pos hp.pos v)
    (hasPowerZeroSum_gcd_of_prime_pow hp hv1 hv2 hvk hq1 hgcd)

/-- Quotient-by-order evaluation of $m(q, p^k)$ when $q \equiv 1 \pmod p$ for an odd prime $p$:
for any prime $p \ne 2$, $0 < k$, and $1 \le q$ with $q \equiv 1 \pmod p$, we have
$m(q, p^k) = p^k / \mathrm{ord}_{p^k}(q)$. -/
theorem minPowerZeroSumLen_prime_pow_eq_div_orderOf_of_modEq_one {q p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hq1 : 1 ≤ q) (hqp1 : q ≡ 1 [MOD p]) :
    minPowerZeroSumLen q (p ^ k) = p ^ k / orderOf (q : ZMod (p ^ k)) :=
  (minPowerZeroSumLen_prime_pow_of_modEq_one hp hp2 hk hq1 hqp1).trans
    (gcd_prime_pow_sub_one_eq_div_orderOf hp hp2 hk hq1 hqp1)

end PrimePowerModEqOne

section DyadicModEqOne

private lemma gcd_two_sub_one_of_modEq_one {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q ≡ 1 [MOD 4]) :
    Nat.gcd 2 (q - 1) = 2 := by
  have h2_dvd : 2 ∣ q - 1 := by
    have hmod : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    omega
  exact Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd dvd_rfl h2_dvd)

private lemma exists_gcd_two_pow_of_modEq_one {q k : ℕ} (hk2 : 2 ≤ k) (hq1 : 1 ≤ q)
    (hq4 : q ≡ 1 [MOD 4]) :
    ∃ v ≤ k, 2 ≤ v ∧ (2 ^ k).gcd (q - 1) = 2 ^ v := by
  have h4_dvd_q1 : 2 ^ 2 ∣ q - 1 := by
    have hmod : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    omega
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ k) (q - 1)) with
    ⟨v, hvk, hgcd⟩
  exact ⟨v, hvk, (Nat.pow_dvd_pow_iff_le_right (by decide)).mp
    (hgcd ▸ Nat.dvd_gcd (pow_dvd_pow 2 hk2) h4_dvd_q1), hgcd⟩

/-- For $0 < k$ and $1 \le q$ with $q \equiv 1 \pmod 4$,
$\gcd(2^k, q - 1) = 2^k / \mathrm{ord}_{2^k}(q)$. -/
theorem gcd_two_pow_sub_one_eq_div_orderOf {q k : ℕ} (hk : 0 < k) (hq1 : 1 ≤ q)
    (hq4 : q ≡ 1 [MOD 4]) :
    (2 ^ k).gcd (q - 1) = 2 ^ k / orderOf (q : ZMod (2 ^ k)) := by
  rcases eq_or_ne k 1 with rfl | hk1
  · have hodd : Odd q := by
      have hmod : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
      exact Nat.odd_iff.mpr (by omega)
    rw [pow_one, gcd_two_sub_one_of_modEq_one hq1 hq4,
      orderOf_eq_one_iff.mpr hodd.natCast_zmod_two, Nat.div_one]
  · obtain ⟨v, hvk, hv2, hgcd⟩ := exists_gcd_two_pow_of_modEq_one (k := k) (by omega) hq1 hq4
    rw [orderOf_eq_prime_pow_sub_of_gcd_eq Nat.prime_two (v := v) (by omega) (by omega) hvk hq1
      hgcd, hgcd, Nat.pow_div (by omega) (by decide), show k - (k - v) = v by omega]

/-- Exact evaluation of $m(q, 2^k)$ when $q \equiv 1 \pmod 4$: for $0 < k$ and $1 \le q$ with
$q \equiv 1 \pmod 4$, we have $m(q, 2^k) = \gcd(2^k, q - 1)$. -/
theorem minPowerZeroSumLen_two_pow_of_modEq_one {q k : ℕ} (hk : 0 < k) (hq1 : 1 ≤ q)
    (hq4 : q ≡ 1 [MOD 4]) :
    minPowerZeroSumLen q (2 ^ k) = (2 ^ k).gcd (q - 1) := by
  rcases eq_or_ne k 1 with rfl | hk1
  · have hg2 := gcd_two_sub_one_of_modEq_one hq1 hq4
    rw [pow_one, hg2]
    refine le_antisymm (minPowerZeroSumLen_le_self (by decide)) ?_
    calc 2 = Nat.gcd 2 (q - 1) := hg2.symm
      _ ≤ minPowerZeroSumLen q 2 := gcd_sub_one_le_minPowerZeroSumLen (by decide) hq1
  · obtain ⟨v, hvk, hv2, hgcd⟩ := exists_gcd_two_pow_of_modEq_one (k := k) (by omega) hq1 hq4
    refine le_antisymm ?_ (gcd_sub_one_le_minPowerZeroSumLen (pow_pos (by decide) k) hq1)
    rw [hgcd]
    exact minPowerZeroSumLen_le_of_hasPowerZeroSum (pow_pos (by decide) v)
      (hasPowerZeroSum_gcd_of_prime_pow Nat.prime_two (v := v) (by omega) (by omega) hvk hq1 hgcd)

/-- Quotient-by-order evaluation of $m(q, 2^k)$ when $q \equiv 1 \pmod 4$: for $0 < k$ and
$1 \le q$ with $q \equiv 1 \pmod 4$, we have $m(q, 2^k) = 2^k / \mathrm{ord}_{2^k}(q)$. -/
theorem minPowerZeroSumLen_two_pow_eq_div_orderOf_of_modEq_one {q k : ℕ} (hk : 0 < k)
    (hq1 : 1 ≤ q) (hq4 : q ≡ 1 [MOD 4]) :
    minPowerZeroSumLen q (2 ^ k) = 2 ^ k / orderOf (q : ZMod (2 ^ k)) :=
  (minPowerZeroSumLen_two_pow_of_modEq_one hk hq1 hq4).trans
    (gcd_two_pow_sub_one_eq_div_orderOf hk hq1 hq4)

/-- At modulus $e = 2$, every odd $q \in \mathbb{N}$ satisfies $m(q, 2) = 2$. -/
theorem minPowerZeroSumLen_two_of_odd {q : ℕ} (hq : Odd q) :
    minPowerZeroSumLen q 2 = 2 :=
  (minPowerZeroSumLen_eq_self_iff (by decide) (Nat.coprime_two_right.mpr hq)).mpr
    hq.natCast_zmod_two

end DyadicModEqOne

section DyadicModEqThree

private lemma odd_and_three_le_of_modEq_three_four {q : ℕ} (hq4 : q ≡ 3 [MOD 4]) :
    Odd q ∧ 3 ≤ q ∧ 1 ≤ q ^ 2 := by
  have hmod : q % 4 = 3 := by simpa [Nat.ModEq] using hq4
  have hq3 : 3 ≤ q := by omega
  exact ⟨Nat.odd_iff.mpr (by omega), hq3, by nlinarith⟩

private lemma exists_gcd_sq_sub_one_two_pow {q k : ℕ} (hk2 : 2 ≤ k) (hq4 : q ≡ 3 [MOD 4]) :
    ∃ w ≤ k, 2 ≤ w ∧ (2 ^ k).gcd (q ^ 2 - 1) = 2 ^ w ∧ 2 ^ w ∣ 2 * (q + 1) := by
  have hmod : q % 4 = 3 := by simpa [Nat.ModEq] using hq4
  obtain ⟨hodd, _, hq2_ge1⟩ := odd_and_three_le_of_modEq_three_four hq4
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ k) (q ^ 2 - 1)) with
    ⟨w, hwk, hgcd_q2⟩
  have hw_ge2 : 2 ≤ w := by
    have h8_dvd : 8 ∣ q ^ 2 - 1 := by
      rcases hodd with ⟨m, rfl⟩
      rw [show (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) by
        zify [show 1 ≤ (2 * m + 1) ^ 2 by nlinarith]; ring]
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by decide)).mp
      (hgcd_q2 ▸ Nat.dvd_gcd (pow_dvd_pow 2 hk2) (dvd_trans (by decide : 4 ∣ 8) h8_dvd))
  have h2w_dvd_2q1 : 2 ^ w ∣ 2 * (q + 1) := by
    have hq2_fac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq2_ge1, show 1 ≤ q by omega]; ring
    obtain ⟨m, hm_odd, hq1_m⟩ : ∃ m : ℕ, Odd m ∧ q - 1 = 2 * m :=
      ⟨(q - 1) / 2, Nat.odd_iff.mpr (by omega), by omega⟩
    refine ((Nat.coprime_two_right.mpr hm_odd).pow_right w).symm.dvd_of_dvd_mul_left ?_
    rw [show m * (2 * (q + 1)) = q ^ 2 - 1 by rw [hq2_fac, hq1_m]; ring]
    exact hgcd_q2 ▸ Nat.gcd_dvd_right (2 ^ k) (q ^ 2 - 1)
  exact ⟨w, hwk, hw_ge2, hgcd_q2, h2w_dvd_2q1⟩

/-- Every $q \in \mathbb{N}$ with $q \equiv 3 \pmod 4$ admits a vanishing power sum of length $4$
modulo $2^k$ for $2 \le k$. -/
theorem hasPowerZeroSum_two_pow_four_of_modEq_three {q k : ℕ} (hk2 : 2 ≤ k)
    (hq4 : q ≡ 3 [MOD 4]) :
    HasPowerZeroSum (2 ^ k) q 4 := by
  have he : 0 < 2 ^ k := pow_pos (by decide) k
  have : NeZero (2 ^ k) := ⟨he.ne'⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hodd, _, hq2_ge1⟩ := odd_and_three_le_of_modEq_three_four hq4
  have hqe : q.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr hodd).pow_right k
  obtain ⟨w, hwk, hw_ge2, hgcd_q2, h2w_dvd_2q1⟩ := exists_gcd_sq_sub_one_two_pow hk2 hq4
  let uq := unitOfCoprime q hqe
  let uinv : ZMod (2 ^ k) := ((uq⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k))
  set z : ZMod (2 ^ k) := 1 - 2 * uinv * ((q : ZMod (2 ^ k)) + 1)
  have hz_unit : IsUnit z := by
    rw [isUnit_prime_pow_iff_castHom_ne_zero 2 k (by omega)]
    have hψ2 : ZMod.castHom (dvd_pow_self 2 (show k ≠ 0 by omega)) (ZMod 2) 2 = 0 := by
      rw [map_ofNat]
      exact ZMod.natCast_self 2
    simp only [z, map_sub, map_one, map_mul, hψ2, zero_mul, sub_zero]
    exact one_ne_zero
  have hz_mod : ZMod.castHom (pow_dvd_pow 2 hwk) (ZMod (2 ^ w)) z = 1 := by
    simp only [z, map_sub, map_one, map_mul, map_ofNat, map_add, map_natCast]
    have h2q1_zero : ((2 * (q + 1) : ℕ) : ZMod (2 ^ w)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h2w_dvd_2q1
    push_cast at h2q1_zero
    let cinv := ZMod.castHom (pow_dvd_pow 2 hwk) (ZMod (2 ^ w)) uinv
    rw [show (2 : ZMod (2 ^ w)) * cinv * ((q : ZMod (2 ^ w)) + 1) =
        cinv * (2 * ((q : ZMod (2 ^ w)) + 1)) by ring, h2q1_zero, mul_zero, sub_zero]
  rcases exists_pow_eq_of_modEq_one_prime_pow Nat.prime_two (by omega) (by omega) hwk
    hq2_ge1 hgcd_q2 hz_unit hz_mod with ⟨b, hb⟩
  have hzb : (q : ZMod (2 ^ k)) ^ (2 * b) = z := by simpa [pow_mul] using hb
  rw [hasPowerZeroSum_iff]
  refine ⟨![0, 0, 1, 2 * b + 1], ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, pow_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, pow_one]
  rw [pow_succ, hzb]
  have huq_mul : uinv * (q : ZMod (2 ^ k)) = 1 := by
    have := Units.inv_mul uq
    exact_mod_cast this
  dsimp only [z]
  calc (1 : ZMod (2 ^ k)) + 1 + (q : ZMod (2 ^ k)) +
        (1 - 2 * uinv * ((q : ZMod (2 ^ k)) + 1)) * (q : ZMod (2 ^ k))
      = 2 + 2 * (q : ZMod (2 ^ k)) -
          2 * (uinv * (q : ZMod (2 ^ k))) * ((q : ZMod (2 ^ k)) + 1) := by ring
    _ = 0 := by rw [huq_mul]; ring

/-- Exact evaluation of $m(q, 2^k)$ for $2 \le k$ and $q \equiv 3 \pmod 4$: $m(q, 2^k) = 2$ if
$(q : \mathbb{Z}/2^k\mathbb{Z}) = -1$, and $m(q, 2^k) = 4$ otherwise. -/
theorem minPowerZeroSumLen_two_pow_of_modEq_three {q k : ℕ} (hk2 : 2 ≤ k)
    (hq4 : q ≡ 3 [MOD 4]) :
    minPowerZeroSumLen q (2 ^ k) = if (q : ZMod (2 ^ k)) = -1 then 2 else 4 := by
  have he : 0 < 2 ^ k := pow_pos (by decide) k
  have he4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  obtain ⟨hodd, hq3, hq2_ge1⟩ := odd_and_three_le_of_modEq_three_four hq4
  have hqe : q.Coprime (2 ^ k) := (Nat.coprime_two_right.mpr hodd).pow_right k
  split_ifs with hneg1
  · exact minPowerZeroSumLen_eq_two_of_modEq_neg_one (by omega) hneg1
  · have h2_dvd_m : 2 ∣ minPowerZeroSumLen q (2 ^ k) :=
      dvd_minPowerZeroSumLen_of_modEq_one he (dvd_pow_self 2 (by omega)) (Nat.odd_iff.mp hodd)
    obtain ⟨w, hwk, _, hgcd_q2, _⟩ := exists_gcd_sq_sub_one_two_pow hk2 hq4
    have hle4 : minPowerZeroSumLen q (2 ^ k) ≤ 4 :=
      minPowerZeroSumLen_le_of_hasPowerZeroSum (by decide)
        (hasPowerZeroSum_two_pow_four_of_modEq_three hk2 hq4)
    have hne2 : minPowerZeroSumLen q (2 ^ k) ≠ 2 := by
      intro hm2
      rw [minPowerZeroSumLen_eq_two_iff he hqe] at hm2
      rcases hm2 with h2k | ⟨_, hpow_neg1⟩
      · omega
      · set s := orderOf (q : ZMod (2 ^ k)) / 2
        rcases Nat.even_or_odd s with ⟨b, hb⟩ | ⟨b, hb⟩
        · have hmod4 : ZMod.castHom (show 4 ∣ 2 ^ k from pow_dvd_pow 2 hk2) (ZMod 4)
              ((q : ZMod (2 ^ k)) ^ s) = -1 := by
            rw [hpow_neg1, map_neg, map_one]
          rw [hb, ← two_mul, pow_mul, map_pow, map_pow, map_natCast] at hmod4
          have hq4_sq : (q : ZMod 4) ^ 2 = 1 := by
            rw [(ZMod.natCast_eq_natCast_iff q 3 4).mpr hq4]
            decide
          rw [hq4_sq, one_pow] at hmod4
          exact (by decide : (1 : ZMod 4) ≠ -1) hmod4
        · have hq2_mod_2w : (q : ZMod (2 ^ w)) ^ 2 = 1 := by
            have hz0 : ((q ^ 2 - 1 : ℕ) : ZMod (2 ^ w)) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr (hgcd_q2 ▸ Nat.gcd_dvd_right _ _)
            rw [Nat.cast_sub hq2_ge1, Nat.cast_pow, Nat.cast_one] at hz0
            exact sub_eq_zero.mp hz0
          rcases eq_or_lt_of_le hwk with rfl | hw_lt_k
          · rw [hb, pow_add, pow_mul, hq2_mod_2w, one_pow, one_mul, pow_one] at hpow_neg1
            exact hneg1 hpow_neg1
          · have hmod_2w : ZMod.castHom (pow_dvd_pow 2 hwk) (ZMod (2 ^ w))
                ((q : ZMod (2 ^ k)) ^ s) = -1 := by
              rw [hpow_neg1, map_neg, map_one]
            rw [hb, pow_add, pow_mul, map_mul, map_pow, map_pow, map_natCast, hq2_mod_2w,
              one_pow, one_mul, pow_one, map_natCast] at hmod_2w
            have hdvd_2w_q1 : 2 ^ w ∣ q + 1 := by
              have hz0 : ((q + 1 : ℕ) : ZMod (2 ^ w)) = 0 := by
                push_cast
                rw [hmod_2w, neg_add_cancel]
              exact (ZMod.natCast_eq_zero_iff _ _).mp hz0
            have h2w1_dvd_q2 : 2 ^ (w + 1) ∣ q ^ 2 - 1 := by
              rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by zify [hq2_ge1, show 1 ≤ q by omega]; ring,
                pow_succ']
              have h2_q1 : 2 ∣ q - 1 := by
                have hmod : q % 4 = 3 := by simpa [Nat.ModEq] using hq4
                omega
              exact mul_dvd_mul h2_q1 hdvd_2w_q1
            have h2w1_dvd_2w : 2 ^ (w + 1) ∣ 2 ^ w :=
              hgcd_q2 ▸ Nat.dvd_gcd (pow_dvd_pow 2 (by omega)) h2w1_dvd_q2
            exact (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self w)).not_ge
              (Nat.le_of_dvd (pow_pos (by decide) w) h2w1_dvd_2w)
    have hpos : 0 < minPowerZeroSumLen q (2 ^ k) := minPowerZeroSumLen_pos he
    rcases h2_dvd_m with ⟨m, hm⟩
    omega

/-- For every $0 < k$ and odd $q \in \mathbb{N}$, $m(q, 2^k)$ divides $2^k$. -/
theorem minPowerZeroSumLen_two_pow_dvd {q k : ℕ} (hk : 0 < k) (hq : Odd q) :
    minPowerZeroSumLen q (2 ^ k) ∣ 2 ^ k := by
  have hq1 : 1 ≤ q := by rcases hq with ⟨m, rfl⟩; omega
  have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by rcases hq with ⟨m, rfl⟩; omega
  rcases hmod4 with hm1 | hm3
  · rw [minPowerZeroSumLen_two_pow_of_modEq_one hk hq1 (by simpa [Nat.ModEq] using hm1)]
    exact Nat.gcd_dvd_left _ _
  · rcases eq_or_ne k 1 with rfl | hk1
    · rw [pow_one, minPowerZeroSumLen_two_of_odd hq]
    · have hk2 : 2 ≤ k := by omega
      rw [minPowerZeroSumLen_two_pow_of_modEq_three hk2 (by simpa [Nat.ModEq] using hm3)]
      split_ifs
      · exact dvd_pow_self 2 hk.ne'
      · exact pow_dvd_pow 2 hk2

end DyadicModEqThree

section PierpontPrimePower

/-- Exact evaluation $m(q, p^k) = 3$ when $p \ne 2$ is prime, $0 < k$, $p \nmid q$,
$2 \nmid \mathrm{ord}_p(q)$, and $3 \mid \mathrm{ord}_p(q)$. -/
theorem minPowerZeroSumLen_prime_pow_eq_three {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hqp : ¬ p ∣ q) (h2 : ¬ 2 ∣ orderOf (q : ZMod p))
    (h3 : 3 ∣ orderOf (q : ZMod p)) :
    minPowerZeroSumLen q (p ^ k) = 3 := by
  have he : 0 < p ^ k := pow_pos hp.pos k
  have hqe : q.Coprime (p ^ k) := (hp.coprime_iff_not_dvd.mpr hqp).symm.pow_right k
  have hle3 : minPowerZeroSumLen q (p ^ k) ≤ 3 :=
    minPowerZeroSumLen_prime_pow_le_of_prime_dvd_orderOf_prime hp hk hqp Nat.prime_three h3
  have hge1 : 1 ≤ minPowerZeroSumLen q (p ^ k) := one_le_minPowerZeroSumLen he
  have hne1 : minPowerZeroSumLen q (p ^ k) ≠ 1 := fun hm1 ↦ by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow hk.ne' p)
    have := (minPowerZeroSumLen_eq_one_iff he hqe).mp hm1
    omega
  have hne2 : minPowerZeroSumLen q (p ^ k) ≠ 2 := fun hm2 ↦
    h2 ((two_dvd_orderOf_prime_pow_iff hp hp2 hk hqp).mp
      ((minPowerZeroSumLen_prime_pow_eq_two_iff hp hp2 hk hqp).mp hm2))
  omega

/-- Exact evaluation $m(q, p^k) = 3$ in terms of $\mathrm{ord}_{p^k}(q)$: if $p \ne 2$ is prime,
$0 < k$, $p \nmid q$, $q \not\equiv 1 \pmod p$, $2 \nmid \mathrm{ord}_{p^k}(q)$, and
$3 \mid \mathrm{ord}_{p^k}(q)$, then $m(q, p^k) = 3$. -/
theorem minPowerZeroSumLen_prime_pow_eq_three_of_orderOf_prime_pow {q p k : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hqp : ¬ p ∣ q) (hq1 : ¬ q ≡ 1 [MOD p])
    (h2 : ¬ 2 ∣ orderOf (q : ZMod (p ^ k))) (h3 : 3 ∣ orderOf (q : ZMod (p ^ k))) :
    minPowerZeroSumLen q (p ^ k) = 3 := by
  have h2d : ¬ 2 ∣ orderOf (q : ZMod p) := by
    rwa [← two_dvd_orderOf_prime_pow_iff hp hp2 hk hqp]
  have h3d : 3 ∣ orderOf (q : ZMod p) := by
    have hn_dvd : orderOf (q : ZMod (p ^ k)) ∣ orderOf (q : ZMod p) * p ^ (k - 1) :=
      orderOf_prime_pow_dvd_orderOf_prime_mul_pow hp hk hqp
    rcases Nat.prime_three.dvd_mul.mp (dvd_trans h3 hn_dvd) with h3_ord | h3_pk
    · exact h3_ord
    · exfalso
      have hp_eq3 : p = 3 :=
        (((Nat.dvd_prime hp).mp (Nat.prime_three.dvd_of_dvd_pow h3_pk)).resolve_left
          (by decide)).symm
      subst hp_eq3
      have hcop : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr hqp).symm
      have hd_dvd : orderOf (q : ZMod 3) ∣ 2 := by
        simpa [Nat.totient_prime Nat.prime_three] using
          orderOf_natCast_dvd_totient (by decide) hcop
      have hd_pos : 0 < orderOf (q : ZMod 3) := orderOf_natCast_pos (by decide) hcop
      have hd_le2 : orderOf (q : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hd_dvd
      have hd_eq1 : orderOf (q : ZMod 3) = 1 := by
        rcases eq_or_ne (orderOf (q : ZMod 3)) 2 with h_eq2 | h_ne2
        · exact False.elim (h2d (h_eq2 ▸ dvd_rfl))
        · omega
      exact hq1 ((ZMod.natCast_eq_natCast_iff q 1 3).mp (orderOf_eq_one_iff.mp hd_eq1))
  exact minPowerZeroSumLen_prime_pow_eq_three hp hp2 hk hqp h2d h3d

/-- If $p > 3$ is prime, $0 < k$, $p \nmid q$, and the least prime factor of
$\mathrm{ord}_{p^k}(q)$ equals $3$, then $m(q, p^k) = 3$. -/
theorem minPowerZeroSumLen_prime_pow_eq_three_of_three_lt {q p k : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hk : 0 < k) (hqp : ¬ p ∣ q)
    (hmin : (orderOf (q : ZMod (p ^ k))).minFac = 3) :
    minPowerZeroSumLen q (p ^ k) = 3 := by
  set n := orderOf (q : ZMod (p ^ k))
  have h3n : 3 ∣ n := hmin ▸ Nat.minFac_dvd n
  have h2n : ¬ 2 ∣ n := by
    intro h2
    have hle2 : n.minFac ≤ 2 := Nat.minFac_le_of_dvd (by decide) h2
    omega
  have hq1 : ¬ q ≡ 1 [MOD p] := fun hmod1 ↦ by
    have hd1 : orderOf (q : ZMod p) = 1 :=
      orderOf_eq_one_iff.mpr (by simpa using (ZMod.natCast_eq_natCast_iff q 1 p).mpr hmod1)
    have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (dvd_trans h3n
      (by simpa [hd1] using orderOf_prime_pow_dvd_orderOf_prime_mul_pow hp hk hqp))
    rcases (Nat.dvd_prime hp).mp h3p with h1 | heq <;> omega
  exact minPowerZeroSumLen_prime_pow_eq_three_of_orderOf_prime_pow hp (by omega) hk hqp hq1
    h2n h3n

/-- Complete prime-power classification of $m(q, p^k)$ for odd Pierpont primes $p$: for any
Pierpont prime $p \ne 2$, $0 < k$, and $1 \le q$ with $p \nmid q$, $m(q, p^k) = \gcd(p^k, q - 1)$
if $q \equiv 1 \pmod p$, $m(q, p^k) = 2$ if $2 \mid \mathrm{ord}_p(q)$, and $m(q, p^k) = 3$
otherwise ($q \not\equiv 1 \pmod p$ and $2 \nmid \mathrm{ord}_p(q)$). -/
theorem minPowerZeroSumLen_pierpont_prime_pow {q p k : ℕ} (hp : p.IsPierpontPrime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hq1 : 1 ≤ q) (hqp : ¬ p ∣ q) :
    minPowerZeroSumLen q (p ^ k) =
      if q ≡ 1 [MOD p] then (p ^ k).gcd (q - 1)
      else if 2 ∣ orderOf (q : ZMod p) then 2 else 3 := by
  have hp_prime : p.Prime := hp.prime
  split_ifs with hmod1 h2d
  · exact minPowerZeroSumLen_prime_pow_of_modEq_one hp_prime hp2 hk hq1 hmod1
  · rw [minPowerZeroSumLen_prime_pow_eq_two_iff hp_prime hp2 hk hqp,
      two_dvd_orderOf_prime_pow_iff hp_prime hp2 hk hqp]
    exact h2d
  · refine minPowerZeroSumLen_prime_pow_eq_three hp_prime hp2 hk hqp h2d ?_
    set d := orderOf (q : ZMod p)
    have hd_ne1 : d ≠ 1 := fun hd1 ↦
      hmod1 ((ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using orderOf_eq_one_iff.mp hd1))
    have hr_prime : d.minFac.Prime := Nat.minFac_prime hd_ne1
    have hr_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have h23 := (Nat.isPierpontPrime_iff_prime_and_forall_prime_dvd_sub_one.mp hp).2
      d.minFac hr_prime (dvd_trans hr_dvd_d (orderOf_prime_dvd_sub_one hp_prime hqp))
    rcases h23 with hr2 | hr3
    · exact False.elim (h2d (hr2 ▸ hr_dvd_d))
    · exact hr3 ▸ hr_dvd_d

/-- Quotient-by-order form of the Pierpont prime-power classification: for any Pierpont prime
$p \ne 2$, $0 < k$, and $1 \le q$ with $p \nmid q$, $m(q, p^k) = p^k / \mathrm{ord}_{p^k}(q)$ if
$q \equiv 1 \pmod p$, $m(q, p^k) = 2$ if $2 \mid \mathrm{ord}_p(q)$, and $m(q, p^k) = 3$
otherwise. -/
theorem minPowerZeroSumLen_pierpont_prime_pow_eq_div_orderOf {q p k : ℕ}
    (hp : p.IsPierpontPrime) (hp2 : p ≠ 2) (hk : 0 < k) (hq1 : 1 ≤ q) (hqp : ¬ p ∣ q) :
    minPowerZeroSumLen q (p ^ k) =
      if q ≡ 1 [MOD p] then p ^ k / orderOf (q : ZMod (p ^ k))
      else if 2 ∣ orderOf (q : ZMod p) then 2 else 3 := by
  rw [minPowerZeroSumLen_pierpont_prime_pow hp hp2 hk hq1 hqp]
  split_ifs with hmod1
  · exact gcd_prime_pow_sub_one_eq_div_orderOf hp.prime hp2 hk hq1 hmod1
  all_goals rfl

/-- For any Pierpont prime $p \ne 2$, $0 < k$, and $q \in \mathbb{N}$ with $p \nmid q$ and
$q \not\equiv 1 \pmod p$, we have $m(q, p^k) \in \{2, 3\}$. -/
theorem minPowerZeroSumLen_pierpont_prime_pow_mem_pair {q p k : ℕ} (hp : p.IsPierpontPrime)
    (hp2 : p ≠ 2) (hk : 0 < k) (hqp : ¬ p ∣ q) (hq1 : ¬ q ≡ 1 [MOD p]) :
    minPowerZeroSumLen q (p ^ k) = 2 ∨ minPowerZeroSumLen q (p ^ k) = 3 := by
  have hq_ge1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ hqp (h0 ▸ dvd_zero p)
  rw [minPowerZeroSumLen_pierpont_prime_pow hp hp2 hk hq_ge1 hqp]
  simp only [hq1, ↓reduceIte]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

end PierpontPrimePower

section ConcreteWitnesses

/-- Concrete Pierpont prime-power witness on the nontrivial residue ring $\mathbb{Z}/49\mathbb{Z}$
($p = 7$, $k = 2$) realizing the $q \equiv 1 \pmod p$ branch: $8 \equiv 1 \pmod 7$ and
$m(8, 49) = \gcd(49, 7) = 7$. -/
theorem minPowerZeroSumLen_eight_fortyNine : minPowerZeroSumLen 8 49 = 7 :=
  minPowerZeroSumLen_prime_pow_of_modEq_one (q := 8) (p := 7) (k := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete Pierpont prime-power witness on the nontrivial residue ring $\mathbb{Z}/49\mathbb{Z}$
($p = 7$, $k = 2$) realizing the $2 \mid \mathrm{ord}_p(q)$ branch: $\mathrm{ord}_7(3) = 6$ is even
and $m(3, 49) = 2$. -/
theorem minPowerZeroSumLen_three_fortyNine : minPowerZeroSumLen 3 49 = 2 := by
  have h2 : 2 ∣ orderOf (3 : ZMod 7) := by
    have hdvd : orderOf (3 : ZMod 7) ∣ 6 := orderOf_dvd_of_pow_eq_one (by decide)
    have hnd3 : ¬ orderOf (3 : ZMod 7) ∣ 3 := by rw [orderOf_dvd_iff_pow_eq_one]; decide
    have hpos : 0 < orderOf (3 : ZMod 7) := orderOf_natCast_pos (by decide) (by decide)
    have hle6 : orderOf (3 : ZMod 7) ≤ 6 := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf (3 : ZMod 7) <;> simp_all
  simpa [show ¬ (3 ≡ 1 [MOD 7]) by decide, h2] using
    minPowerZeroSumLen_pierpont_prime_pow (q := 3) (p := 7) (k := 2)
      Nat.isPierpontPrime_seven (by decide) (by decide) (by decide) (by decide)

/-- Concrete Pierpont prime-power witness on the nontrivial residue ring $\mathbb{Z}/49\mathbb{Z}$
($p = 7$, $k = 2$) realizing the $3 \mid \mathrm{ord}_p(q)$, $2 \nmid \mathrm{ord}_p(q)$ branch:
$\mathrm{ord}_7(2) = 3$ and $m(2, 49) = 3$. -/
theorem minPowerZeroSumLen_two_fortyNine : minPowerZeroSumLen 2 49 = 3 := by
  have hord3 : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime (by decide) (by decide)
  simpa [show ¬ (2 ≡ 1 [MOD 7]) by decide, hord3] using
    minPowerZeroSumLen_pierpont_prime_pow (q := 2) (p := 7) (k := 2)
      Nat.isPierpontPrime_seven (by decide) (by decide) (by decide) (by decide)

end ConcreteWitnesses

end ZMod
