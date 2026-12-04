module

public import PaperLib.Data.ZMod.PowerSum

import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.OrderOf
import TauCeti.Data.ZMod.PrincipalUnits

/-!
# Cyclotomic-Unit Power-Sum Bounds, Prime-Power Order Divisibility, and Pierpont Primes

This module develops the cyclotomic-unit upper bound for minimal vanishing power-sum lengths
$m(q, e)$ (`ZMod.minPowerZeroSumLen`), the multiplicative-order divisibility relations between
$\mathrm{ord}_{p^k}(q)$ and $\mathrm{ord}_p(q)$ modulo prime powers $p^k$, the least-prime-factor
equality $\mathrm{minFac}(\mathrm{ord}_{p^k}(q)) = \mathrm{minFac}(\mathrm{ord}_p(q))$ and upper
bound $m(q, p^k) \le \mathrm{minFac}(\mathrm{ord}_{p^k}(q))$, the parity equivalence
$2 \mid \mathrm{ord}_{p^k}(q) \iff 2 \mid \mathrm{ord}_p(q)$ for odd primes $p$, and the
arithmetic and prime-factor characterization of Pierpont primes $p = 1 + 2^a 3^b$
(`Nat.IsPierpontPrime`).

## Main declarations

- `ZMod.hasPowerZeroSum_of_dvd_orderOf_of_isUnit`,
  `ZMod.minPowerZeroSumLen_le_of_dvd_orderOf_of_isUnit`: cyclotomic-unit vanishing power sum and
  upper bound $m(q, e) \le r$ when $r \mid \mathrm{ord}_e(q)$ and
  $(q : \mathbb{Z}/e\mathbb{Z})^{\mathrm{ord}_e(q)/r} - 1$ is a unit in $\mathbb{Z}/e\mathbb{Z}$.
- `ZMod.orderOf_prime_dvd_sub_one`, `ZMod.orderOf_prime_dvd_orderOf_prime_pow`,
  `ZMod.orderOf_prime_pow_dvd_orderOf_prime_mul_pow`,
  `ZMod.isUnit_pow_orderOf_div_sub_one_of_prime_dvd`,
  `ZMod.minPowerZeroSumLen_prime_pow_le_of_prime_dvd_orderOf_prime`: prime-power multiplicative
  order divisibilities, cyclotomic-unit criterion, and prime-divisor upper bound $m(q, p^k) \le r$.
- `ZMod.minFac_orderOf_prime_lt`, `ZMod.minFac_orderOf_prime_pow_eq`,
  `ZMod.minPowerZeroSumLen_prime_pow_le_minFac`, `ZMod.two_dvd_orderOf_prime_pow_iff`:
  least-prime-factor bound and invariance across prime powers, least-prime-factor upper bound on
  $m(q, p^k)$, and order parity invariance for odd prime powers.
- `Nat.IsPierpontPrime`, `Nat.isPierpontPrime_iff_prime_and_forall_prime_dvd_sub_one`: Pierpont
  primes $p = 1 + 2^a 3^b$, prime-divisor characterization of $p - 1$, and small examples.
-/

public section

section CyclotomicUnitBound

namespace ZMod

/-- Cyclotomic-unit vanishing power sum: for $q, e, r \in \mathbb{N}$, if $r \mid \mathrm{ord}_e(q)$
and $(q : \mathbb{Z}/e\mathbb{Z})^{\mathrm{ord}_e(q) / r} - 1$ is a unit in
$\mathbb{Z}/e\mathbb{Z}$, then $q$ admits a vanishing power sum of length $r$ modulo $e$. -/
theorem hasPowerZeroSum_of_dvd_orderOf_of_isUnit {q e r : ℕ}
    (hr : r ∣ orderOf (q : ZMod e))
    (hu : IsUnit ((q : ZMod e) ^ (orderOf (q : ZMod e) / r) - 1)) :
    HasPowerZeroSum e q r := by
  set y := (q : ZMod e) ^ (orderOf (q : ZMod e) / r)
  have hyr : y ^ r = 1 := by
    dsimp only [y]
    rw [← pow_mul, Nat.div_mul_cancel hr, pow_orderOf_eq_one]
  have hgeom : (∑ j ∈ Finset.range r, y ^ j) * (y - 1) = 0 := by
    rw [geom_sum_mul, hyr, sub_self]
  have hsum0 : ∑ j ∈ Finset.range r, y ^ j = 0 := hu.mul_left_eq_zero.mp hgeom
  rw [hasPowerZeroSum_iff]
  refine ⟨fun j ↦ (orderOf (q : ZMod e) / r) * (j : ℕ), ?_⟩
  rw [← Fin.sum_univ_eq_sum_range] at hsum0
  simpa [y, pow_mul] using hsum0

/-- Cyclotomic-unit upper bound: for $q, e, r \in \mathbb{N}$ with $0 < r$, if
$r \mid \mathrm{ord}_e(q)$ and $(q : \mathbb{Z}/e\mathbb{Z})^{\mathrm{ord}_e(q) / r} - 1$ is a unit
in $\mathbb{Z}/e\mathbb{Z}$, then $m(q, e) \le r$. -/
theorem minPowerZeroSumLen_le_of_dvd_orderOf_of_isUnit {q e r : ℕ} (hr_pos : 0 < r)
    (hr : r ∣ orderOf (q : ZMod e))
    (hu : IsUnit ((q : ZMod e) ^ (orderOf (q : ZMod e) / r) - 1)) :
    minPowerZeroSumLen q e ≤ r :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum hr_pos
    (hasPowerZeroSum_of_dvd_orderOf_of_isUnit hr hu)

/-- For a prime $p$ and $q \in \mathbb{N}$ with $p \nmid q$, the multiplicative order
$\mathrm{ord}_p(q)$ divides $p - 1$. -/
theorem orderOf_prime_dvd_sub_one {q p : ℕ} (hp : p.Prime) (hqp : ¬ p ∣ q) :
    orderOf (q : ZMod p) ∣ p - 1 := by
  simpa [Nat.totient_prime hp] using
    orderOf_natCast_dvd_totient hp.pos (hp.coprime_iff_not_dvd.mpr hqp).symm

/-- For all $q, p, k \in \mathbb{N}$ with $0 < k$, the multiplicative order $\mathrm{ord}_p(q)$
divides $\mathrm{ord}_{p^k}(q)$. -/
theorem orderOf_prime_dvd_orderOf_prime_pow {q p k : ℕ} (hk : 0 < k) :
    orderOf (q : ZMod p) ∣ orderOf (q : ZMod (p ^ k)) :=
  orderOf_natCast_dvd_orderOf_natCast (dvd_pow_self p hk.ne') q

/-- For a prime $p$, $0 < k$, and $q \in \mathbb{N}$ with $p \nmid q$, the multiplicative order
$\mathrm{ord}_{p^k}(q)$ divides $\mathrm{ord}_p(q) \cdot p^{k - 1}$. -/
theorem orderOf_prime_pow_dvd_orderOf_prime_mul_pow {q p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hqp : ¬ p ∣ q) :
    orderOf (q : ZMod (p ^ k)) ∣ orderOf (q : ZMod p) * p ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hcop : q.Coprime (p ^ (m + 1)) :=
    (hp.coprime_iff_not_dvd.mpr hqp).symm.pow_right (m + 1)
  have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p m.succ_ne_zero
  let u : (ZMod (p ^ (m + 1)))ˣ := unitOfCoprime q hcop
  set d := orderOf (q : ZMod p)
  have hud_mem : u ^ d ∈ (unitsMap hdvd).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    ext
    simp [u, unitsMap_def, d, pow_orderOf_eq_one]
  have hpow : (⟨u ^ d, hud_mem⟩ : (unitsMap hdvd).ker) ^ (p ^ m) = 1 := by
    rw [← card_ker_unitsMap_prime_pow hp m hdvd]
    exact pow_card_eq_one'
  have hu_pow : u ^ (d * p ^ m) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val hpow
  rw [← orderOf_unitOfCoprime hcop, Nat.succ_sub_one]
  exact orderOf_dvd_of_pow_eq_one hu_pow

/-- Cyclotomic-unit criterion modulo prime powers: if $p$ is prime, $0 < k$, $p \nmid q$, and $r$
is a prime dividing $\mathrm{ord}_p(q)$, then
$(q : \mathbb{Z}/p^k\mathbb{Z})^{\mathrm{ord}_{p^k}(q) / r} - 1$ is a unit in
$\mathbb{Z}/p^k\mathbb{Z}$. -/
theorem isUnit_pow_orderOf_div_sub_one_of_prime_dvd {q p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hqp : ¬ p ∣ q) (hr : r.Prime) (hrd : r ∣ orderOf (q : ZMod p)) :
    IsUnit ((q : ZMod (p ^ k)) ^ (orderOf (q : ZMod (p ^ k)) / r) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  set d := orderOf (q : ZMod p)
  set n := orderOf (q : ZMod (p ^ k))
  have hd_pos : 0 < d := orderOf_natCast_pos hp.pos (hp.coprime_iff_not_dvd.mpr hqp).symm
  have hd_dvd_n : d ∣ n := orderOf_prime_dvd_orderOf_prime_pow hk
  rcases hd_dvd_n with ⟨m, hm⟩
  have hm_dvd_pk : m ∣ p ^ (k - 1) :=
    (Nat.mul_dvd_mul_iff_left hd_pos).mp
      (hm ▸ orderOf_prime_pow_dvd_orderOf_prime_mul_pow hp hk hqp)
  rcases (Nat.dvd_prime_pow hp).mp hm_dvd_pk with ⟨s, _, rfl⟩
  have hn_div_r : n / r = p ^ s * (d / r) := by
    rw [hm, mul_comm d (p ^ s), Nat.mul_div_assoc _ hrd]
  rw [isUnit_prime_pow_iff_castHom_ne_zero p k hk, map_sub, map_pow, map_natCast, map_one,
    sub_ne_zero, hn_div_r, pow_mul, ZMod.pow_card_pow]
  intro h1
  have hd_dvd : d ∣ d / r := orderOf_dvd_of_pow_eq_one h1
  have hdr_pos : 0 < d / r := Nat.div_pos (Nat.le_of_dvd hd_pos hrd) hr.pos
  exact (Nat.div_lt_self hd_pos hr.one_lt).not_ge (Nat.le_of_dvd hdr_pos hd_dvd)

/-- Prime-divisor upper bound modulo prime powers: if $p$ is prime, $0 < k$, $p \nmid q$, and $r$
is a prime dividing $\mathrm{ord}_p(q)$, then $m(q, p^k) \le r$. -/
theorem minPowerZeroSumLen_prime_pow_le_of_prime_dvd_orderOf_prime {q p k r : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hqp : ¬ p ∣ q) (hr : r.Prime) (hrd : r ∣ orderOf (q : ZMod p)) :
    minPowerZeroSumLen q (p ^ k) ≤ r :=
  minPowerZeroSumLen_le_of_dvd_orderOf_of_isUnit hr.pos
    (dvd_trans hrd (orderOf_prime_dvd_orderOf_prime_pow hk))
    (isUnit_pow_orderOf_div_sub_one_of_prime_dvd hp hk hqp hr hrd)

end ZMod

end CyclotomicUnitBound

section PrimePowerMinFacAndParity

namespace ZMod

private lemma orderOf_prime_ne_one_of_not_modEq_one {q p : ℕ} (hq1 : ¬ q ≡ 1 [MOD p]) :
    orderOf (q : ZMod p) ≠ 1 := fun hd1 ↦
  hq1 ((ZMod.natCast_eq_natCast_iff q 1 p).mp (by simpa using orderOf_eq_one_iff.mp hd1))

/-- Strict upper bound $\mathrm{minFac}(\mathrm{ord}_p(q)) < p$ for any prime $p$ and
$q \in \mathbb{N}$ with $p \nmid q$. -/
theorem minFac_orderOf_prime_lt {q p : ℕ} (hp : p.Prime) (hqp : ¬ p ∣ q) :
    (orderOf (q : ZMod p)).minFac < p := by
  set d := orderOf (q : ZMod p)
  have hd_pos : 0 < d := orderOf_natCast_pos hp.pos (hp.coprime_iff_not_dvd.mpr hqp).symm
  have hd_lt_p : d < p :=
    lt_of_le_of_lt
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (orderOf_prime_dvd_sub_one hp hqp))
      (Nat.sub_lt hp.pos Nat.zero_lt_one)
  exact lt_of_le_of_lt (Nat.minFac_le hd_pos) hd_lt_p

/-- Equality of least prime factors
$\mathrm{minFac}(\mathrm{ord}_{p^k}(q)) = \mathrm{minFac}(\mathrm{ord}_p(q))$ when $p$ is prime,
$0 < k$, $p \nmid q$, and $q \not\equiv 1 \pmod p$. -/
theorem minFac_orderOf_prime_pow_eq {q p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hqp : ¬ p ∣ q)
    (hq1 : ¬ q ≡ 1 [MOD p]) :
    (orderOf (q : ZMod (p ^ k))).minFac = (orderOf (q : ZMod p)).minFac := by
  set d := orderOf (q : ZMod p)
  set n := orderOf (q : ZMod (p ^ k))
  have hd_ne1 : d ≠ 1 := orderOf_prime_ne_one_of_not_modEq_one hq1
  have hmin_d_prime : d.minFac.Prime := Nat.minFac_prime hd_ne1
  have hmin_d_lt_p : d.minFac < p := minFac_orderOf_prime_lt hp hqp
  have hd_dvd_n : d ∣ n := orderOf_prime_dvd_orderOf_prime_pow hk
  have hn_ne1 : n ≠ 1 := fun hn1 ↦ hd_ne1 (Nat.dvd_one.mp (hn1 ▸ hd_dvd_n))
  have hmin_n_prime : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hle1 : n.minFac ≤ d.minFac :=
    Nat.minFac_le_of_dvd hmin_d_prime.two_le (dvd_trans (Nat.minFac_dvd d) hd_dvd_n)
  have hn_dvd : n ∣ d * p ^ (k - 1) := orderOf_prime_pow_dvd_orderOf_prime_mul_pow hp hk hqp
  have hmin_n_dvd_prod : n.minFac ∣ d * p ^ (k - 1) := dvd_trans (Nat.minFac_dvd n) hn_dvd
  have hmin_n_lt_p : n.minFac < p := lt_of_le_of_lt hle1 hmin_d_lt_p
  have hmin_n_ndvd_p : ¬ n.minFac ∣ p ^ (k - 1) := by
    intro hdvd_pk
    rcases (Nat.dvd_prime hp).mp (hmin_n_prime.dvd_of_dvd_pow hdvd_pk) with h1 | heq
    · exact hmin_n_prime.ne_one h1
    · omega
  have hmin_n_dvd_d : n.minFac ∣ d :=
    (hmin_n_prime.dvd_mul.mp hmin_n_dvd_prod).resolve_right hmin_n_ndvd_p
  exact le_antisymm hle1 (Nat.minFac_le_of_dvd hmin_n_prime.two_le hmin_n_dvd_d)

/-- Least-prime-factor upper bound modulo prime powers: when $p$ is prime, $0 < k$, $p \nmid q$,
and $q \not\equiv 1 \pmod p$, we have $m(q, p^k) \le \mathrm{minFac}(\mathrm{ord}_{p^k}(q))$. -/
theorem minPowerZeroSumLen_prime_pow_le_minFac {q p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hqp : ¬ p ∣ q) (hq1 : ¬ q ≡ 1 [MOD p]) :
    minPowerZeroSumLen q (p ^ k) ≤ (orderOf (q : ZMod (p ^ k))).minFac := by
  rw [minFac_orderOf_prime_pow_eq hp hk hqp hq1]
  exact minPowerZeroSumLen_prime_pow_le_of_prime_dvd_orderOf_prime hp hk hqp
    (Nat.minFac_prime (orderOf_prime_ne_one_of_not_modEq_one hq1)) (Nat.minFac_dvd _)

/-- Parity equivalence of multiplicative orders modulo $p^k$ and $p$ for an odd prime $p$: when
$p \ne 2$ is prime, $0 < k$, and $p \nmid q$, we have
$2 \mid \mathrm{ord}_{p^k}(q) \iff 2 \mid \mathrm{ord}_p(q)$. -/
theorem two_dvd_orderOf_prime_pow_iff {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (hqp : ¬ p ∣ q) :
    2 ∣ orderOf (q : ZMod (p ^ k)) ↔ 2 ∣ orderOf (q : ZMod p) := by
  refine ⟨fun h2n ↦ ?_, fun h2d ↦ dvd_trans h2d (orderOf_prime_dvd_orderOf_prime_pow hk)⟩
  have h2_prod : 2 ∣ orderOf (q : ZMod p) * p ^ (k - 1) :=
    dvd_trans h2n (orderOf_prime_pow_dvd_orderOf_prime_mul_pow hp hk hqp)
  have h2_ndvd_pk : ¬ 2 ∣ p ^ (k - 1) := by
    intro h2pk
    rcases (Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2pk) with h1 | heq
    · omega
    · exact hp2 heq.symm
  exact (Nat.prime_two.dvd_mul.mp h2_prod).resolve_right h2_ndvd_pk

end ZMod

end PrimePowerMinFacAndParity

section PierpontPrime

namespace Nat

/-- A natural number $p$ is a *Pierpont prime* (`Nat.IsPierpontPrime`) if $p$ is prime and
$p = 1 + 2^a 3^b$ for some $a, b \in \mathbb{N}$. -/
@[expose]
def IsPierpontPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ a b : ℕ, p = 1 + 2 ^ a * 3 ^ b

/-- Definitional equality unfolding `Nat.IsPierpontPrime`. -/
theorem isPierpontPrime_def (p : ℕ) :
    IsPierpontPrime p = (p.Prime ∧ ∃ a b : ℕ, p = 1 + 2 ^ a * 3 ^ b) :=
  rfl

/-- Defining equivalence for `Nat.IsPierpontPrime`. -/
theorem isPierpontPrime_iff {p : ℕ} :
    IsPierpontPrime p ↔ p.Prime ∧ ∃ a b : ℕ, p = 1 + 2 ^ a * 3 ^ b :=
  Iff.rfl

/-- Every Pierpont prime is prime. -/
theorem IsPierpontPrime.prime {p : ℕ} (hp : IsPierpontPrime p) : p.Prime :=
  hp.1

/-- Prime-factor characterization of Pierpont primes: $p$ is a Pierpont prime if and only if $p$
is prime and every prime dividing $p - 1$ equals $2$ or $3$. -/
theorem isPierpontPrime_iff_prime_and_forall_prime_dvd_sub_one {p : ℕ} :
    IsPierpontPrime p ↔ p.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ p - 1 → r = 2 ∨ r = 3 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, a, b, rfl⟩
    refine ⟨hp, fun r hr hrd ↦ ?_⟩
    rw [Nat.add_sub_cancel_left] at hrd
    rcases hr.dvd_mul.mp hrd with h2 | h3
    · exact Or.inl
        (((Nat.dvd_prime Nat.prime_two).mp (hr.dvd_of_dvd_pow h2)).resolve_left hr.ne_one)
    · exact Or.inr
        (((Nat.dvd_prime Nat.prime_three).mp (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one)
  · rintro ⟨hp, hfac⟩
    refine ⟨hp, ?_⟩
    suffices ∀ m : ℕ, 0 < m → (∀ r : ℕ, r.Prime → r ∣ m → r = 2 ∨ r = 3) →
        ∃ a b : ℕ, m = 2 ^ a * 3 ^ b by
      rcases this (p - 1) (Nat.sub_pos_of_lt hp.one_lt) hfac with ⟨a, b, hab⟩
      have hp_pos : 1 ≤ p := hp.pos
      exact ⟨a, b, by omega⟩
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_pos hm_fac
      rcases eq_or_ne m 1 with rfl | hm1
      · exact ⟨0, 0, by simp⟩
      · have hr_prime : m.minFac.Prime := Nat.minFac_prime hm1
        have hr_dvd : m.minFac ∣ m := Nat.minFac_dvd m
        have h23 := hm_fac m.minFac hr_prime hr_dvd
        rcases hr_dvd with ⟨m', hm'⟩
        have hm'_pos : 0 < m' :=
          Nat.pos_of_ne_zero fun h0 ↦ hm_pos.ne' (by simpa [h0] using hm')
        have hm'_lt : m' < m := by
          have hr_gt1 : 1 < m.minFac := hr_prime.one_lt
          nlinarith
        have hfac' : ∀ r, r.Prime → r ∣ m' → r = 2 ∨ r = 3 :=
          fun r hr hrd ↦ hm_fac r hr (hm' ▸ dvd_mul_of_dvd_right hrd m.minFac)
        rcases ih m' hm'_lt hm'_pos hfac' with ⟨a, b, rfl⟩
        rcases h23 with h2 | h3
        · exact ⟨a + 1, b, by rw [hm', h2, pow_succ']; ring⟩
        · exact ⟨a, b + 1, by rw [hm', h3, pow_succ']; ring⟩

/-- The prime $2 = 1 + 2^0 \cdot 3^0$ is a Pierpont prime. -/
theorem isPierpontPrime_two : IsPierpontPrime 2 :=
  ⟨Nat.prime_two, 0, 0, by decide⟩

/-- The prime $3 = 1 + 2^1 \cdot 3^0$ is a Pierpont prime. -/
theorem isPierpontPrime_three : IsPierpontPrime 3 :=
  ⟨Nat.prime_three, 1, 0, by decide⟩

/-- The prime $5 = 1 + 2^2 \cdot 3^0$ is a Pierpont prime. -/
theorem isPierpontPrime_five : IsPierpontPrime 5 :=
  ⟨by decide, 2, 0, by decide⟩

/-- The prime $7 = 1 + 2^1 \cdot 3^1$ is a Pierpont prime. -/
theorem isPierpontPrime_seven : IsPierpontPrime 7 :=
  ⟨by decide, 1, 1, by decide⟩

/-- The prime $13 = 1 + 2^2 \cdot 3^1$ is a Pierpont prime. -/
theorem isPierpontPrime_thirteen : IsPierpontPrime 13 :=
  ⟨by decide, 2, 1, by decide⟩

/-- The prime $17 = 1 + 2^4 \cdot 3^0$ is a Pierpont prime. -/
theorem isPierpontPrime_seventeen : IsPierpontPrime 17 :=
  ⟨by decide, 4, 0, by decide⟩

/-- The prime $19 = 1 + 2^1 \cdot 3^2$ is a Pierpont prime. -/
theorem isPierpontPrime_nineteen : IsPierpontPrime 19 :=
  ⟨by decide, 1, 2, by decide⟩

/-- The prime $11$ is not a Pierpont prime. -/
theorem not_isPierpontPrime_eleven : ¬ IsPierpontPrime 11 := by
  rw [isPierpontPrime_iff_prime_and_forall_prime_dvd_sub_one]
  rintro ⟨_, h⟩
  have h5 := h 5 (by decide) (by decide)
  omega

/-- The composite integer $9 = 1 + 2^3 \cdot 3^0$ is not a Pierpont prime. -/
theorem not_isPierpontPrime_nine : ¬ IsPierpontPrime 9 :=
  fun h ↦ (by decide : ¬ Nat.Prime 9) h.prime

/-- Existence of a Pierpont prime. -/
theorem exists_isPierpontPrime : ∃ p : ℕ, IsPierpontPrime p :=
  ⟨7, isPierpontPrime_seven⟩

/-- Existence of a prime that is not a Pierpont prime. -/
theorem exists_not_isPierpontPrime : ∃ p : ℕ, p.Prime ∧ ¬ IsPierpontPrime p :=
  ⟨11, by decide, not_isPierpontPrime_eleven⟩

end Nat

end PierpontPrime
