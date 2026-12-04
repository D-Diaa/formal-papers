module

public import PaperLib.Data.ZMod.PowerSum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-!
# Vanishing Power Sums Modulo Integers: Invariance, Extremal Values, and Order-Two Moduli

This module establishes invariance, monotonicity, and submultiplicativity properties of
`ZMod.HasPowerZeroSum` and `ZMod.minPowerZeroSumLen`, characterizes the extremal vanishing
power-sum lengths $m(q, e) \in \{1, 2, e\}$, proves divisibility by $\gcd(e, q - 1)$ together
with the geometric-sum upper bound $m(q, e) \le \mathrm{ord}_e(q) \gcd(e, q - 1)$, and establishes
the complete order-two dichotomy $m(q, e) \in \{\gcd(e, q - 1), 2 \gcd(e, q - 1)\}$ with concrete
witnesses for both branches when $\mathrm{ord}_e(q) = 2$.

## Main declarations

- `ZMod.minPowerZeroSumLen_eq_of_modEq`, `ZMod.minPowerZeroSumLen_mod_left`,
  `ZMod.minPowerZeroSumLen_eq_of_zpowers_eq`,
  `ZMod.zpowers_unitOfCoprime_eq_of_orderOf_eq_of_isCyclic`,
  `ZMod.minPowerZeroSumLen_le_pow`, `ZMod.minPowerZeroSumLen_pow_eq_of_coprime`,
  `ZMod.minPowerZeroSumLen_le_of_dvd`, `ZMod.minPowerZeroSumLen_mul_le`: congruence invariance,
  cyclic-subgroup invariance, power and divisor monotonicities, and submultiplicativity across
  products of moduli.
- `ZMod.minPowerZeroSumLen_eq_one_iff`, `ZMod.minPowerZeroSumLen_one_right`,
  `ZMod.minPowerZeroSumLen_one_left`, `ZMod.minPowerZeroSumLen_eq_self_iff`,
  `ZMod.minPowerZeroSumLen_eq_two_iff`, `ZMod.minPowerZeroSumLen_prime_pow_eq_two_iff`:
  characterization of extremal lengths $m(q, e) \in \{1, 2, e\}$.
- `ZMod.gcd_sub_one_dvd_minPowerZeroSumLen`, `ZMod.gcd_sub_one_le_minPowerZeroSumLen`,
  `ZMod.minPowerZeroSumLen_le_orderOf_mul_gcd_sub_one`,
  `ZMod.minPowerZeroSumLen_eq_or_two_mul_of_orderOf_eq_two`,
  `ZMod.minPowerZeroSumLen_eq_gcd_iff_of_orderOf_eq_two`,
  `ZMod.minPowerZeroSumLen_eq_two_mul_gcd_iff_of_orderOf_eq_two`: divisibility by
  $\gcd(e, q - 1)$, geometric-sum upper bound, and order-two dichotomy criteria.
- `ZMod.minPowerZeroSumLen_four_fifteen`, `ZMod.minPowerZeroSumLen_eight_nine`,
  `ZMod.minPowerZeroSumLen_seven_twelve`, `ZMod.minPowerZeroSumLen_seven_eight`,
  `ZMod.minPowerZeroSumLen_three_eight`: concrete witnesses realizing both branches of the
  order-two dichotomy and dyadic parity cases.
-/

@[expose] public section

namespace ZMod

section Invariance

/-- Residue congruence invariance of `ZMod.HasPowerZeroSum`: if $q \equiv q' \pmod e$, then $q$
and $q'$ admit vanishing power sums of the same lengths modulo $e$. -/
theorem hasPowerZeroSum_congr {e q q' t : ℕ} (hqq' : q ≡ q' [MOD e]) :
    HasPowerZeroSum e q t ↔ HasPowerZeroSum e q' t := by
  have hcast : (q : ZMod e) = (q' : ZMod e) := (ZMod.natCast_eq_natCast_iff q q' e).mpr hqq'
  simp [hasPowerZeroSum_iff, hcast]

/-- Residue congruence invariance of `ZMod.minPowerZeroSumLen`: if $q \equiv q' \pmod e$, then
$m(q, e) = m(q', e)$. -/
theorem minPowerZeroSumLen_eq_of_modEq {q q' e : ℕ} (hqq' : q ≡ q' [MOD e]) :
    minPowerZeroSumLen q e = minPowerZeroSumLen q' e := by
  simp only [minPowerZeroSumLen_def, hasPowerZeroSum_congr hqq']

/-- Reduction invariance $m(q \bmod e, e) = m(q, e)$. -/
@[simp, grind =]
theorem minPowerZeroSumLen_mod_left (q e : ℕ) :
    minPowerZeroSumLen (q % e) e = minPowerZeroSumLen q e :=
  minPowerZeroSumLen_eq_of_modEq (Nat.mod_modEq q e)

/-- Cyclic-subgroup monotonicity: if $e > 0$, $\gcd(q, e) = \gcd(q', e) = 1$, and
$u_{q', e} \in \langle u_{q, e} \rangle$ in $(\mathbb{Z}/e\mathbb{Z})^\times$, then
$m(q, e) \le m(q', e)$. -/
theorem minPowerZeroSumLen_le_of_mem_zpowers {q q' e : ℕ} (he : 0 < e) (hqe : q.Coprime e)
    (hq'e : q'.Coprime e)
    (hmem : unitOfCoprime q' hq'e ∈ Subgroup.zpowers (unitOfCoprime q hqe)) :
    minPowerZeroSumLen q e ≤ minPowerZeroSumLen q' e := by
  have hle : Subgroup.zpowers (unitOfCoprime q' hq'e) ≤
      Subgroup.zpowers (unitOfCoprime q hqe) :=
    Subgroup.zpowers_le.mpr hmem
  have ht : 0 < minPowerZeroSumLen q' e := minPowerZeroSumLen_pos he
  have hsum' : HasPowerZeroSum e q' (minPowerZeroSumLen q' e) :=
    hasPowerZeroSum_minPowerZeroSumLen he
  rcases (hasPowerZeroSum_iff_exists_zpowers he hq'e).mp hsum' with ⟨g, hg⟩
  refine minPowerZeroSumLen_le_of_hasPowerZeroSum ht
    ((hasPowerZeroSum_iff_exists_zpowers he hqe).mpr ⟨fun i ↦ ⟨(g i).1, hle (g i).2⟩, hg⟩)

/-- Cyclic-subgroup invariance: if $e > 0$, $\gcd(q, e) = \gcd(q', e) = 1$, and
$\langle u_{q, e} \rangle = \langle u_{q', e} \rangle$ in $(\mathbb{Z}/e\mathbb{Z})^\times$,
then $m(q, e) = m(q', e)$. -/
theorem minPowerZeroSumLen_eq_of_zpowers_eq {q q' e : ℕ} (he : 0 < e) (hqe : q.Coprime e)
    (hq'e : q'.Coprime e)
    (heq : Subgroup.zpowers (unitOfCoprime q hqe) = Subgroup.zpowers (unitOfCoprime q' hq'e)) :
    minPowerZeroSumLen q e = minPowerZeroSumLen q' e :=
  le_antisymm
    (minPowerZeroSumLen_le_of_mem_zpowers he hqe hq'e (heq ▸ Subgroup.mem_zpowers _))
    (minPowerZeroSumLen_le_of_mem_zpowers he hq'e hqe (heq.symm ▸ Subgroup.mem_zpowers _))

/-- Equality of generated unit subgroups under equal multiplicative orders: when $e > 0$,
$(\mathbb{Z}/e\mathbb{Z})^\times$ is cyclic, $\gcd(q, e) = \gcd(q', e) = 1$, and
$\mathrm{ord}_e(q) = \mathrm{ord}_e(q')$, the cyclic subgroups generated by $u_{q, e}$ and
$u_{q', e}$ in $(\mathbb{Z}/e\mathbb{Z})^\times$ coincide. -/
theorem zpowers_unitOfCoprime_eq_of_orderOf_eq_of_isCyclic {q q' e : ℕ} (he : 0 < e)
    [IsCyclic (ZMod e)ˣ] (hqe : q.Coprime e) (hq'e : q'.Coprime e)
    (hord : orderOf (q : ZMod e) = orderOf (q' : ZMod e)) :
    Subgroup.zpowers (unitOfCoprime q hqe) = Subgroup.zpowers (unitOfCoprime q' hq'e) := by
  have : NeZero e := ⟨he.ne'⟩
  rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
    orderOf_unitOfCoprime, orderOf_unitOfCoprime, hord]

/-- Order invariance under a cyclic unit group: when $e > 0$,
$(\mathbb{Z}/e\mathbb{Z})^\times$ is cyclic, $\gcd(q, e) = \gcd(q', e) = 1$, and
$\mathrm{ord}_e(q) = \mathrm{ord}_e(q')$, we have $m(q, e) = m(q', e)$. -/
theorem minPowerZeroSumLen_eq_of_orderOf_eq_of_isCyclic {q q' e : ℕ} (he : 0 < e)
    [IsCyclic (ZMod e)ˣ] (hqe : q.Coprime e) (hq'e : q'.Coprime e)
    (hord : orderOf (q : ZMod e) = orderOf (q' : ZMod e)) :
    minPowerZeroSumLen q e = minPowerZeroSumLen q' e :=
  minPowerZeroSumLen_eq_of_zpowers_eq he hqe hq'e
    (zpowers_unitOfCoprime_eq_of_orderOf_eq_of_isCyclic he hqe hq'e hord)

/-- Every vanishing power sum of length $t$ for $q^i$ modulo $e$ is also a vanishing power sum of
length $t$ for $q$ modulo $e$. -/
theorem hasPowerZeroSum_of_pow {e q i t : ℕ} (h : HasPowerZeroSum e (q ^ i) t) :
    HasPowerZeroSum e q t := by
  rcases hasPowerZeroSum_iff.mp h with ⟨a, ha⟩
  refine hasPowerZeroSum_iff.mpr ⟨fun r ↦ i * a r, ?_⟩
  simpa [pow_mul] using ha

/-- Power monotonicity: $m(q, e) \le m(q^i, e)$ for every $e > 0$ and $i \in \mathbb{N}$. -/
theorem minPowerZeroSumLen_le_pow {q e : ℕ} (he : 0 < e) (i : ℕ) :
    minPowerZeroSumLen q e ≤ minPowerZeroSumLen (q ^ i) e :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum (minPowerZeroSumLen_pos he)
    (hasPowerZeroSum_of_pow (hasPowerZeroSum_minPowerZeroSumLen he))

/-- Coprime-exponent invariance: if $e > 0$, $\gcd(q, e) = 1$, and
$\gcd(i, \mathrm{ord}_e(q)) = 1$, then $m(q^i, e) = m(q, e)$. -/
theorem minPowerZeroSumLen_pow_eq_of_coprime {q e i : ℕ} (he : 0 < e) (hqe : q.Coprime e)
    (hi : i.Coprime (orderOf (q : ZMod e))) :
    minPowerZeroSumLen (q ^ i) e = minPowerZeroSumLen q e := by
  refine le_antisymm ?_ (minPowerZeroSumLen_le_pow he i)
  have hqie : (q ^ i).Coprime e := hqe.pow_left i
  apply minPowerZeroSumLen_le_of_mem_zpowers he hqie hqe
  let u := unitOfCoprime q hqe
  have hu_pow : unitOfCoprime (q ^ i) hqie = u ^ i := by
    ext
    simp [u]
  rw [hu_pow]
  have : NeZero e := ⟨he.ne'⟩
  have hord_u : i.Coprime (orderOf u) := by
    simpa [u, orderOf_unitOfCoprime] using hi
  rcases eq_or_ne (orderOf u) 1 with h1 | hne1
  · have hu1 : unitOfCoprime q hqe = 1 := orderOf_eq_one_iff.mp h1
    rw [hu1]
    exact Subgroup.one_mem (Subgroup.zpowers (u ^ i))
  · have hlt1 : 1 < orderOf u := lt_of_le_of_ne (orderOf_pos u) hne1.symm
    have hmul : (i * (i⁻¹ : ZMod (orderOf u)).val) % orderOf u = 1 := by
      have : Fact (1 < orderOf u) := ⟨hlt1⟩
      rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.mul_val_inv hord_u, ZMod.val_one]
    have hpow1 : (u ^ i) ^ (i⁻¹ : ZMod (orderOf u)).val = unitOfCoprime q hqe := by
      rw [← pow_mul, ← pow_mod_orderOf, hmul, pow_one]
    rw [← hpow1]
    exact Subgroup.npow_mem_zpowers (u ^ i) _

/-- Divisor projection for `ZMod.HasPowerZeroSum`: if $e \mid e'$ and $q$ admits a vanishing
power sum of length $t$ modulo $e'$, then $q$ admits a vanishing power sum of length $t$ modulo
$e$. -/
theorem hasPowerZeroSum_of_dvd {e e' q t : ℕ} (hdvd : e ∣ e') (h : HasPowerZeroSum e' q t) :
    HasPowerZeroSum e q t := by
  rcases hasPowerZeroSum_iff_dvd_sum.mp h with ⟨a, ha⟩
  exact hasPowerZeroSum_iff_dvd_sum.mpr ⟨a, dvd_trans hdvd ha⟩

/-- Divisor monotonicity: if $e' > 0$ and $e \mid e'$, then $m(q, e) \le m(q, e')$. -/
theorem minPowerZeroSumLen_le_of_dvd {q e e' : ℕ} (he' : 0 < e') (hdvd : e ∣ e') :
    minPowerZeroSumLen q e ≤ minPowerZeroSumLen q e' :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum (minPowerZeroSumLen_pos he')
    (hasPowerZeroSum_of_dvd hdvd (hasPowerZeroSum_minPowerZeroSumLen he'))

/-- Prime-power monotonicity: if $p > 0$ and $j \le k$, then $m(q, p^j) \le m(q, p^k)$. -/
theorem minPowerZeroSumLen_prime_pow_mono {q p j k : ℕ} (hp : 0 < p) (hjk : j ≤ k) :
    minPowerZeroSumLen q (p ^ j) ≤ minPowerZeroSumLen q (p ^ k) :=
  minPowerZeroSumLen_le_of_dvd (pow_pos hp k) (pow_dvd_pow p hjk)

/-- Product of vanishing power sums across moduli: if $q$ admits a vanishing power sum of length
$t_1$ modulo $e_1$ and of length $t_2$ modulo $e_2$, then $q$ admits a vanishing power sum of
length $t_1 t_2$ modulo $e_1 e_2$. -/
theorem hasPowerZeroSum_mul {e₁ e₂ q t₁ t₂ : ℕ} (h₁ : HasPowerZeroSum e₁ q t₁)
    (h₂ : HasPowerZeroSum e₂ q t₂) :
    HasPowerZeroSum (e₁ * e₂) q (t₁ * t₂) := by
  rcases hasPowerZeroSum_iff_dvd_sum.mp h₁ with ⟨a₁, ha₁⟩
  rcases hasPowerZeroSum_iff_dvd_sum.mp h₂ with ⟨a₂, ha₂⟩
  refine hasPowerZeroSum_iff_dvd_sum.mpr
    ⟨fun p ↦ a₁ (finProdFinEquiv.symm p).1 + a₂ (finProdFinEquiv.symm p).2, ?_⟩
  have hprod : (∑ p : Fin (t₁ * t₂), q ^ (a₁ (finProdFinEquiv.symm p).1 +
        a₂ (finProdFinEquiv.symm p).2)) =
      (∑ u : Fin t₁, q ^ a₁ u) * (∑ v : Fin t₂, q ^ a₂ v) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, pow_add, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  rw [hprod]
  exact mul_dvd_mul ha₁ ha₂

/-- Submultiplicativity across products of moduli: for $e_1 > 0$ and $e_2 > 0$,
$m(q, e_1 e_2) \le m(q, e_1) m(q, e_2)$. -/
theorem minPowerZeroSumLen_mul_le {q e₁ e₂ : ℕ} (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    minPowerZeroSumLen q (e₁ * e₂) ≤ minPowerZeroSumLen q e₁ * minPowerZeroSumLen q e₂ :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum
    (Nat.mul_pos (minPowerZeroSumLen_pos he₁) (minPowerZeroSumLen_pos he₂))
    (hasPowerZeroSum_mul (hasPowerZeroSum_minPowerZeroSumLen he₁)
      (hasPowerZeroSum_minPowerZeroSumLen he₂))

/-- Prime-power submultiplicativity: for $p > 0$ and $j, k \in \mathbb{N}$,
$m(q, p^{j + k}) \le m(q, p^j) m(q, p^k)$. -/
theorem minPowerZeroSumLen_prime_pow_add_le {q p j k : ℕ} (hp : 0 < p) :
    minPowerZeroSumLen q (p ^ (j + k)) ≤
      minPowerZeroSumLen q (p ^ j) * minPowerZeroSumLen q (p ^ k) := by
  rw [pow_add]
  exact minPowerZeroSumLen_mul_le (pow_pos hp j) (pow_pos hp k)

end Invariance

section ExtremalValuesOneAndSelf

/-- Characterization of $m(q, e) = 1$: when $e > 0$ and $\gcd(q, e) = 1$, $m(q, e) = 1$ if and
only if $e = 1$. -/
theorem minPowerZeroSumLen_eq_one_iff {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e = 1 ↔ e = 1 := by
  constructor
  · intro hm
    have hsum : HasPowerZeroSum e q 1 := hm ▸ hasPowerZeroSum_minPowerZeroSumLen he
    rcases hasPowerZeroSum_iff.mp hsum with ⟨a, ha⟩
    rw [Fin.sum_univ_one] at ha
    have hunit : IsUnit ((q : ZMod e) ^ a 0) :=
      IsUnit.pow _ ((ZMod.isUnit_iff_coprime q e).mpr hqe)
    by_contra he1
    have hlt1 : 1 < e := lt_of_le_of_ne he (Ne.symm he1)
    have : Fact (1 < e) := ⟨hlt1⟩
    exact hunit.ne_zero ha
  · rintro rfl
    exact le_antisymm (minPowerZeroSumLen_le_self Nat.zero_lt_one)
      (one_le_minPowerZeroSumLen Nat.zero_lt_one)

/-- At modulus $e = 1$, $m(q, 1) = 1$ for every $q \in \mathbb{N}$. -/
@[simp, grind =]
theorem minPowerZeroSumLen_one_right (q : ℕ) : minPowerZeroSumLen q 1 = 1 :=
  le_antisymm (minPowerZeroSumLen_le_self Nat.zero_lt_one)
    (one_le_minPowerZeroSumLen Nat.zero_lt_one)

/-- At base $q = 1$, $m(1, e) = e$ for every $e > 0$. -/
@[simp]
theorem minPowerZeroSumLen_one_left {e : ℕ} (he : 0 < e) : minPowerZeroSumLen 1 e = e := by
  rw [minPowerZeroSumLen_eq_iff he]
  refine ⟨he, hasPowerZeroSum_self e 1, fun s hs hlt hsum ↦ ?_⟩
  rcases hasPowerZeroSum_iff.mp hsum with ⟨a, ha⟩
  simp only [Nat.cast_one, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    ZMod.natCast_eq_zero_iff] at ha
  exact hlt.not_ge (Nat.le_of_dvd hs ha)

/-- Characterization of $m(q, e) = e$ in $\mathbb{Z}/e\mathbb{Z}$: when $e > 0$ and
$\gcd(q, e) = 1$, $m(q, e) = e$ if and only if $(q : \mathbb{Z}/e\mathbb{Z}) = 1$. -/
theorem minPowerZeroSumLen_eq_self_iff {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e = e ↔ (q : ZMod e) = 1 := by
  constructor
  · intro hm
    by_contra hne1
    have he1 : e ≠ 1 := by
      rintro rfl
      exact hne1 (Subsingleton.elim _ _)
    have hlt1 : 1 < e := lt_of_le_of_ne he he1.symm
    have : NeZero e := ⟨he.ne'⟩
    have : Fact (1 < e) := ⟨hlt1⟩
    set r := (q : ZMod e).val
    have hr_lt : r < e := ZMod.val_lt (q : ZMod e)
    have hr_ne0 : r ≠ 0 := by
      intro hr0
      have hq0 : (q : ZMod e) = 0 := (ZMod.val_eq_zero (q : ZMod e)).mp hr0
      exact ((ZMod.isUnit_iff_coprime q e).mpr hqe).ne_zero hq0
    have hr_ne1 : r ≠ 1 := by
      intro hr1
      exact hne1 ((ZMod.val_eq_one hlt1 (q : ZMod e)).mp hr1)
    have hr_ge2 : 2 ≤ r := by omega
    let t := 1 + (e - r)
    have ht_pos : 0 < t := by omega
    have ht_lt : t < e := by omega
    have hsum : HasPowerZeroSum e q t := by
      refine hasPowerZeroSum_iff.mpr
        ⟨Fin.addCases (fun _ : Fin 1 ↦ 1) (fun _ : Fin (e - r) ↦ 0), ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, pow_one, Fin.addCases_right, pow_zero, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_one, one_mul]
      have hr_cast : (q : ZMod e) = (r : ZMod e) := (ZMod.natCast_zmod_val (q : ZMod e)).symm
      rw [hr_cast, ← Nat.cast_add, Nat.add_sub_of_le hr_lt.le, ZMod.natCast_self]
    exact ht_lt.not_ge (hm ▸ minPowerZeroSumLen_le_of_hasPowerZeroSum ht_pos hsum)
  · intro hq1
    have hmod : q ≡ 1 [MOD e] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
      exact hq1
    rw [minPowerZeroSumLen_eq_of_modEq hmod, minPowerZeroSumLen_one_left he]

/-- Modular congruence characterization of $m(q, e) = e$: when $e > 0$ and $\gcd(q, e) = 1$,
$m(q, e) = e \iff q \equiv 1 \pmod e$. -/
theorem minPowerZeroSumLen_eq_self_iff_modEq_one {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e = e ↔ q ≡ 1 [MOD e] := by
  rw [minPowerZeroSumLen_eq_self_iff he hqe, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- Multiplicative-order characterization of $m(q, e) = e$: when $e > 0$ and $\gcd(q, e) = 1$,
$m(q, e) = e \iff \mathrm{ord}_e(q) = 1$. -/
theorem minPowerZeroSumLen_eq_self_iff_orderOf_eq_one {q e : ℕ} (he : 0 < e)
    (hqe : q.Coprime e) :
    minPowerZeroSumLen q e = e ↔ orderOf (q : ZMod e) = 1 := by
  rw [minPowerZeroSumLen_eq_self_iff he hqe, orderOf_eq_one_iff]

end ExtremalValuesOneAndSelf

section LengthTwoCharacterization

private lemma minPowerZeroSumLen_eq_two_of_hasPowerZeroSum {q e : ℕ} (he : 0 < e) (he1 : e ≠ 1)
    (hqe : q.Coprime e) (hsum2 : HasPowerZeroSum e q 2) :
    minPowerZeroSumLen q e = 2 := by
  have hle2 : minPowerZeroSumLen q e ≤ 2 :=
    minPowerZeroSumLen_le_of_hasPowerZeroSum (by decide) hsum2
  have hge1 : 1 ≤ minPowerZeroSumLen q e := one_le_minPowerZeroSumLen he
  have hne1 : minPowerZeroSumLen q e ≠ 1 :=
    (minPowerZeroSumLen_eq_one_iff he hqe).not.mpr he1
  omega

/-- When $e \ge 3$ and $(q : \mathbb{Z}/e\mathbb{Z}) = -1$, we have $m(q, e) = 2$. -/
theorem minPowerZeroSumLen_eq_two_of_modEq_neg_one {q e : ℕ} (he3 : 3 ≤ e)
    (hq : (q : ZMod e) = -1) :
    minPowerZeroSumLen q e = 2 := by
  have hunit : IsUnit (q : ZMod e) := hq ▸ isUnit_one.neg
  exact minPowerZeroSumLen_eq_two_of_hasPowerZeroSum (by omega) (by omega)
    ((ZMod.isUnit_iff_coprime q e).mp hunit)
    (hasPowerZeroSum_iff.mpr ⟨![0, 1], by simp [Fin.sum_univ_two, hq]⟩)

/-- Exact characterization of $m(q, e) = 2$: when $e > 0$ and $\gcd(q, e) = 1$, we have
$m(q, e) = 2$ if and only if either $e = 2$, or $\mathrm{ord}_e(q)$ is even and
$(q : \mathbb{Z}/e\mathbb{Z})^{\mathrm{ord}_e(q) / 2} = -1$. -/
theorem minPowerZeroSumLen_eq_two_iff {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e = 2 ↔
      e = 2 ∨
        (Even (orderOf (q : ZMod e)) ∧ (q : ZMod e) ^ (orderOf (q : ZMod e) / 2) = -1) := by
  rcases eq_or_ne e 2 with rfl | he2
  · simp only [true_or, iff_true]
    rw [minPowerZeroSumLen_eq_self_iff (by decide) hqe]
    have hodd : Odd q := Nat.coprime_two_right.mp hqe
    exact hodd.natCast_zmod_two
  rcases eq_or_ne e 1 with rfl | he1
  · simp [minPowerZeroSumLen_one_right, show orderOf (q : ZMod 1) = 1 from
      orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)]
  have he3 : 3 ≤ e := by omega
  have : Fact (2 < e) := ⟨by omega⟩
  set n := orderOf (q : ZMod e)
  have hn : 0 < n := orderOf_natCast_pos he hqe
  simp only [he2, false_or]
  constructor
  · intro hm
    have hsum2 : HasPowerZeroSum e q 2 := hm ▸ hasPowerZeroSum_minPowerZeroSumLen he
    rcases (hasPowerZeroSum_iff_exists_lt_orderOf_zero_first he hqe (by decide)).mp hsum2 with
      ⟨a, hlt, ha0, ha⟩
    have ha0' : a 0 = 0 := ha0
    rw [Fin.sum_univ_two, ha0', pow_zero] at ha
    set s := a 1
    have hs_lt : s < n := hlt 1
    have hpow_s : (q : ZMod e) ^ s = -1 := eq_neg_of_add_eq_zero_right ha
    have hpow_2s : (q : ZMod e) ^ (2 * s) = 1 := by
      rw [mul_comm, pow_mul, hpow_s, neg_one_sq]
    have hdvd_2s : n ∣ 2 * s := orderOf_dvd_iff_pow_eq_one.mpr hpow_2s
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      rw [hs0, pow_zero] at hpow_s
      exact ZMod.neg_one_ne_one hpow_s.symm
    rcases hdvd_2s with ⟨c, hc⟩
    have hc_eq1 : c = 1 := by
      have hc_lt2 : c < 2 := by
        by_contra! hc2
        have : 2 * n ≤ n * c := by nlinarith
        omega
      have hc_pos : 0 < c := by
        by_contra! hc0
        have hc0' : c = 0 := by omega
        rw [hc0', mul_zero] at hc
        omega
      omega
    rw [hc_eq1, mul_one] at hc
    refine ⟨⟨s, by omega⟩, ?_⟩
    have hdiv : n / 2 = s := by omega
    rw [hdiv, hpow_s]
  · rintro ⟨_, hhalf⟩
    exact minPowerZeroSumLen_eq_two_of_hasPowerZeroSum he he1 hqe
      (hasPowerZeroSum_iff.mpr ⟨![0, n / 2], by simp [Fin.sum_univ_two, hhalf]⟩)

/-- Odd prime-power characterization of $m(q, p^k) = 2$: for an odd prime $p$, $k \ge 1$, and
$p \nmid q$, we have $m(q, p^k) = 2$ if and only if $2 \mid \mathrm{ord}_{p^k}(q)$. -/
theorem minPowerZeroSumLen_prime_pow_eq_two_iff {q p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 0 < k) (hqp : ¬ p ∣ q) :
    minPowerZeroSumLen q (p ^ k) = 2 ↔ 2 ∣ orderOf (q : ZMod (p ^ k)) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have he : 0 < p ^ k := pow_pos hp.pos k
  have hge3 : 3 ≤ p ^ k := le_trans hp3 (Nat.le_self_pow hk.ne' p)
  have hqe : q.Coprime (p ^ k) := (hp.coprime_iff_not_dvd.mpr hqp).symm.pow_right k
  have hne2 : p ^ k ≠ 2 := by omega
  rw [minPowerZeroSumLen_eq_two_iff he hqe]
  simp only [hne2, false_or, even_iff_two_dvd]
  refine ⟨fun h ↦ h.1, fun hdvd ↦ ⟨hdvd, ?_⟩⟩
  set n := orderOf (q : ZMod (p ^ k))
  have hn_pos : 0 < n := orderOf_natCast_pos he hqe
  set x := (q : ZMod (p ^ k)) ^ (n / 2)
  have hx_sq : x ^ 2 = 1 := by
    dsimp [x]
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hx_ne1 : x ≠ 1 := by
    intro hx1
    have hdvd_half : n ∣ n / 2 := orderOf_dvd_iff_pow_eq_one.mpr hx1
    have hlt_half : n / 2 < n := Nat.div_lt_self hn_pos (by decide)
    have hpos_half : 0 < n / 2 := by
      rcases hdvd with ⟨m, hm⟩
      have hm_pos : 0 < m := by omega
      omega
    exact hlt_half.not_ge (Nat.le_of_dvd hpos_half hdvd_half)
  have : NeZero (p ^ k) := ⟨he.ne'⟩
  have : Fact (1 < p ^ k) := ⟨by omega⟩
  set r := x.val
  have hr_lt : r < p ^ k := ZMod.val_lt x
  have hr_cast : (r : ZMod (p ^ k)) = x := ZMod.natCast_zmod_val x
  have hr_ge2 : 2 ≤ r := by
    rcases r with _ | _ | r
    · rw [← hr_cast, Nat.cast_zero, zero_pow (by decide)] at hx_sq
      exact (zero_ne_one hx_sq).elim
    · exact (hx_ne1 (by simpa using hr_cast.symm)).elim
    · omega
  have hdvd_prod : p ^ k ∣ (r - 1) * (r + 1) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, hr_cast,
      Nat.cast_one]
    calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx_sq, sub_self]
  by_cases hp_add : p ∣ r + 1
  · have hp_not_sub : ¬ p ∣ r - 1 := fun hp_sub ↦ by
      have hp2_dvd : p ∣ 2 := by
        simpa [show (r + 1) - (r - 1) = 2 by omega] using Nat.dvd_sub hp_add hp_sub
      have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp2_dvd
      omega
    have hdvd_add : p ^ k ∣ r + 1 :=
      ((hp.coprime_iff_not_dvd.mpr hp_not_sub).pow_left k).dvd_of_dvd_mul_left hdvd_prod
    rcases hdvd_add with ⟨c, hc⟩
    have hc1 : c = 1 := by nlinarith
    have heq : r + 1 = p ^ k := by rw [hc, hc1, mul_one]
    exact eq_neg_of_add_eq_zero_left
      (by rw [← hr_cast, ← Nat.cast_one, ← Nat.cast_add, heq, ZMod.natCast_self])
  · have hdvd_sub : p ^ k ∣ r - 1 :=
      ((hp.coprime_iff_not_dvd.mpr hp_add).pow_left k).dvd_of_dvd_mul_right hdvd_prod
    exact absurd (Nat.le_of_dvd (by omega) hdvd_sub) (by omega)

end LengthTwoCharacterization

section GcdBounds

/-- Divisor-of-$(q - 1)$ divisibility for vanishing power sums: if $d \mid e$ and
$q \equiv 1 \pmod d$, then every vanishing power-sum length $t$ for $q$ modulo $e$ satisfies
$d \mid t$. -/
theorem dvd_of_hasPowerZeroSum_of_modEq_one {e d q t : ℕ} (hd : d ∣ e) (hqd : q ≡ 1 [MOD d])
    (h : HasPowerZeroSum e q t) :
    d ∣ t := by
  have hd_sum : HasPowerZeroSum d q t := hasPowerZeroSum_of_dvd hd h
  have h1_sum : HasPowerZeroSum d 1 t := (hasPowerZeroSum_congr hqd).mp hd_sum
  rcases hasPowerZeroSum_iff.mp h1_sum with ⟨a, ha⟩
  simpa [ZMod.natCast_eq_zero_iff] using ha

/-- Divisor-of-$(q - 1)$ divisibility for $m(q, e)$: if $e > 0$, $d \mid e$, and
$q \equiv 1 \pmod d$, then $d \mid m(q, e)$. -/
theorem dvd_minPowerZeroSumLen_of_modEq_one {q e d : ℕ} (he : 0 < e) (hd : d ∣ e)
    (hqd : q ≡ 1 [MOD d]) :
    d ∣ minPowerZeroSumLen q e :=
  dvd_of_hasPowerZeroSum_of_modEq_one hd hqd (hasPowerZeroSum_minPowerZeroSumLen he)

/-- For $e > 0$ and $q \ge 1$, $\gcd(e, q - 1)$ divides $m(q, e)$. -/
theorem gcd_sub_one_dvd_minPowerZeroSumLen {q e : ℕ} (he : 0 < e) (hq : 1 ≤ q) :
    e.gcd (q - 1) ∣ minPowerZeroSumLen q e := by
  refine dvd_minPowerZeroSumLen_of_modEq_one he (Nat.gcd_dvd_left e (q - 1)) ?_
  rw [Nat.modEq_iff_dvd]
  have hsub : ((1 : ℕ) : ℤ) - (q : ℤ) = -((q - 1 : ℕ) : ℤ) := by omega
  rw [hsub, dvd_neg]
  exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right e (q - 1))

/-- Lower bound $\gcd(e, q - 1) \le m(q, e)$ for $e > 0$ and $q \ge 1$. -/
theorem gcd_sub_one_le_minPowerZeroSumLen {q e : ℕ} (he : 0 < e) (hq : 1 ≤ q) :
    e.gcd (q - 1) ≤ minPowerZeroSumLen q e :=
  Nat.le_of_dvd (minPowerZeroSumLen_pos he) (gcd_sub_one_dvd_minPowerZeroSumLen he hq)

/-- Geometric-sum construction: for $e > 0$, $q \ge 1$, and $\gcd(q, e) = 1$, $q$ admits a
vanishing power sum of length $\mathrm{ord}_e(q) \gcd(e, q - 1)$ modulo $e$. -/
theorem hasPowerZeroSum_orderOf_mul_gcd_sub_one {q e : ℕ} (he : 0 < e) (hq : 1 ≤ q)
    (hqe : q.Coprime e) :
    HasPowerZeroSum e q (orderOf (q : ZMod e) * e.gcd (q - 1)) := by
  set n := orderOf (q : ZMod e)
  set e₁ := e.gcd (q - 1)
  have hn : 0 < n := orderOf_natCast_pos he hqe
  have he₁_pos : 0 < e₁ := Nat.gcd_pos_of_pos_left _ he
  have hpow1 : (q : ZMod e) ^ n = 1 := pow_orderOf_eq_one (q : ZMod e)
  have hgeom_nat : (∑ j ∈ Finset.range n, q ^ j) * (q - 1) = q ^ n - 1 := by
    have hgeom_int : (∑ j ∈ Finset.range n, (q : ℤ) ^ j) * ((q : ℤ) - 1) = (q : ℤ) ^ n - 1 :=
      geom_sum_mul (q : ℤ) n
    have hqn_ge1 : 1 ≤ q ^ n := Nat.one_le_pow n q hq
    zify [hq, hqn_ge1]
    exact hgeom_int
  have hdvd_qn : e ∣ q ^ n - 1 := by
    have hqn_ge1 : 1 ≤ q ^ n := Nat.one_le_pow n q hq
    have hz : ((q ^ n - 1 : ℕ) : ZMod e) = 0 := by
      rw [Nat.cast_sub hqn_ge1, Nat.cast_pow, hpow1, Nat.cast_one, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [← hgeom_nat] at hdvd_qn
  set x₀ := e / e₁
  set y₀ := (q - 1) / e₁
  have he_eq : e = x₀ * e₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_left e (q - 1))).symm
  have hq1_eq : q - 1 = y₀ * e₁ := (Nat.div_mul_cancel (Nat.gcd_dvd_right e (q - 1))).symm
  have hcop : x₀.Coprime y₀ := Nat.coprime_div_gcd_div_gcd he₁_pos
  have hdvd_mul : x₀ ∣ y₀ * ∑ j ∈ Finset.range n, q ^ j := by
    have hdvd' : x₀ * e₁ ∣ (y₀ * ∑ j ∈ Finset.range n, q ^ j) * e₁ := by
      have hrew : (∑ j ∈ Finset.range n, q ^ j) * (q - 1) =
          (y₀ * ∑ j ∈ Finset.range n, q ^ j) * e₁ := by
        rw [hq1_eq]
        ring
      rwa [← he_eq, ← hrew]
    exact (Nat.mul_dvd_mul_iff_right he₁_pos).mp hdvd'
  have hdvd_geom : x₀ ∣ ∑ j ∈ Finset.range n, q ^ j := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hdvd_e : e ∣ e₁ * ∑ j ∈ Finset.range n, q ^ j := by
    rw [he_eq, mul_comm x₀ e₁]
    exact mul_dvd_mul_left e₁ hdvd_geom
  refine hasPowerZeroSum_iff_dvd_sum.mpr
    ⟨fun p ↦ ((finProdFinEquiv.symm p).1 : ℕ), ?_⟩
  have hsum_eq : (∑ p : Fin (n * e₁), q ^ ((finProdFinEquiv.symm p).1 : ℕ)) =
      e₁ * ∑ j ∈ Finset.range n, q ^ j := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  rw [hsum_eq]
  exact hdvd_e

/-- Geometric-sum upper bound: for $e > 0$, $q \ge 1$, and $\gcd(q, e) = 1$,
$m(q, e) \le \mathrm{ord}_e(q) \gcd(e, q - 1)$. -/
theorem minPowerZeroSumLen_le_orderOf_mul_gcd_sub_one {q e : ℕ} (he : 0 < e) (hq : 1 ≤ q)
    (hqe : q.Coprime e) :
    minPowerZeroSumLen q e ≤ orderOf (q : ZMod e) * e.gcd (q - 1) :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum
    (Nat.mul_pos (orderOf_natCast_pos he hqe) (Nat.gcd_pos_of_pos_left _ he))
    (hasPowerZeroSum_orderOf_mul_gcd_sub_one he hq hqe)

end GcdBounds

section OrderTwoDichotomy

/-- If $\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, then $e \ge 3$. -/
theorem three_le_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    3 ≤ e := by
  by_contra! hlt3
  interval_cases e
  · have hsq : ((q : ZMod 0) ^ 2) = 1 := hord ▸ pow_orderOf_eq_one (q : ZMod 0)
    have hsq_int : (q : ℤ) ^ 2 = 1 := hsq
    have hq1 : q = 1 := by nlinarith
    subst hq1
    simp at hord
  · have : orderOf (q : ZMod 1) = 1 := orderOf_eq_one_iff.mpr (Subsingleton.elim _ _)
    omega
  · have hodd : Odd q := Nat.coprime_two_right.mp hqe
    have hq1_mod2 : (q : ZMod 2) = 1 := hodd.natCast_zmod_two
    rw [hq1_mod2, orderOf_one] at hord
    omega

/-- If $\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, then $q \ge 2$. -/
theorem two_le_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    2 ≤ q := by
  have he3 : 3 ≤ e := three_le_of_orderOf_eq_two hqe hord
  by_contra! hlt2
  interval_cases q
  · simp [Nat.coprime_zero_left] at hqe
    omega
  · simp at hord

/-- If $\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, setting $e_1 = \gcd(e, q - 1)$, the
quotients $x_0 = e / e_1$ and $y_0 = (q - 1) / e_1$ are coprime. -/
theorem coprime_div_gcd_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    (e / e.gcd (q - 1)).Coprime ((q - 1) / e.gcd (q - 1)) := by
  have he3 : 3 ≤ e := three_le_of_orderOf_eq_two hqe hord
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))

/-- Order-two dichotomy: when $\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, setting
$e_1 = \gcd(e, q - 1)$, either $m(q, e) = e_1$ or $m(q, e) = 2 e_1$. -/
theorem minPowerZeroSumLen_eq_or_two_mul_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    minPowerZeroSumLen q e = e.gcd (q - 1) ∨
      minPowerZeroSumLen q e = 2 * e.gcd (q - 1) := by
  have he3 : 3 ≤ e := three_le_of_orderOf_eq_two hqe hord
  have hq2 : 2 ≤ q := two_le_of_orderOf_eq_two hqe hord
  have he : 0 < e := by omega
  have hq1 : 1 ≤ q := by omega
  set e₁ := e.gcd (q - 1)
  have hdvd : e₁ ∣ minPowerZeroSumLen q e := gcd_sub_one_dvd_minPowerZeroSumLen he hq1
  have hle : minPowerZeroSumLen q e ≤ 2 * e₁ := by
    simpa [hord] using minPowerZeroSumLen_le_orderOf_mul_gcd_sub_one he hq1 hqe
  have hpos : 0 < minPowerZeroSumLen q e := minPowerZeroSumLen_pos he
  rcases hdvd with ⟨k, hk⟩
  have hk12 : k = 1 ∨ k = 2 := by
    have hk_pos : 0 < k := by nlinarith
    have hk_le2 : k ≤ 2 := by nlinarith
    omega
  rcases hk12 with rfl | rfl
  · exact Or.inl (hk.trans (mul_one e₁))
  · exact Or.inr (hk.trans (mul_comm e₁ 2))

/-- Explicit decision criterion for $m(q, e) = e_1$ in the order-two dichotomy: when
$\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, setting $e_1 = \gcd(e, q - 1)$, $x_0 = e / e_1$,
and $y_0 = (q - 1) / e_1$, we have $m(q, e) = e_1$ if and only if the canonical residue
representative (`ZMod.val`) of $-(y_0 : \mathbb{Z}/x_0\mathbb{Z})^{-1}$ is at most $e_1$. -/
theorem minPowerZeroSumLen_eq_gcd_iff_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    minPowerZeroSumLen q e = e.gcd (q - 1) ↔
      (-(((q - 1) / e.gcd (q - 1) : ZMod (e / e.gcd (q - 1)))⁻¹)).val ≤ e.gcd (q - 1) := by
  have he3 : 3 ≤ e := three_le_of_orderOf_eq_two hqe hord
  have hq2 : 2 ≤ q := two_le_of_orderOf_eq_two hqe hord
  have he : 0 < e := by omega
  set e₁ := e.gcd (q - 1)
  have he₁_pos : 0 < e₁ := Nat.gcd_pos_of_pos_left _ he
  set x₀ := e / e₁
  set y₀ := (q - 1) / e₁
  have he_eq : e = e₁ * x₀ := by
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left e (q - 1))).symm
  have hq1_eq : q - 1 = e₁ * y₀ := by
    rw [mul_comm]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right e (q - 1))).symm
  have hx₀_pos : 0 < x₀ := by
    rcases Nat.eq_zero_or_pos x₀ with hx0 | hpos
    · rw [hx0, mul_zero] at he_eq
      omega
    · exact hpos
  have : NeZero x₀ := ⟨hx₀_pos.ne'⟩
  have hcop : y₀.Coprime x₀ := (Nat.coprime_div_gcd_div_gcd he₁_pos).symm
  have hsum_iff : minPowerZeroSumLen q e = e₁ ↔ HasPowerZeroSum e q e₁ := by
    constructor
    · intro hm
      exact hm ▸ hasPowerZeroSum_minPowerZeroSumLen he
    · intro hsum
      exact le_antisymm (minPowerZeroSumLen_le_of_hasPowerZeroSum he₁_pos hsum)
        (gcd_sub_one_le_minPowerZeroSumLen he (by omega))
  rw [hsum_iff, hasPowerZeroSum_iff_exists_linear_of_orderOf_eq_two he hqe hord]
  set b₀ := (-((y₀ : ZMod x₀)⁻¹)).val
  constructor
  · rintro ⟨a, b, hab, hdvd⟩
    have hb_le : b ≤ e₁ := by omega
    have hlin : a + b * q = e₁ * (1 + b * y₀) := by
      have hq_eq : q = 1 + e₁ * y₀ := by omega
      have ha_eq : a = e₁ - b := by omega
      rw [ha_eq, hq_eq]
      zify [hb_le]
      ring
    rw [hlin, he_eq] at hdvd
    have hdvd_x₀ : x₀ ∣ 1 + b * y₀ := (Nat.mul_dvd_mul_iff_left he₁_pos).mp hdvd
    have hz : ((1 + b * y₀ : ℕ) : ZMod x₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_x₀
    push_cast at hz
    have hb_zmod : (b : ZMod x₀) = -((y₀ : ZMod x₀)⁻¹) := by
      have hmul1 : (y₀ : ZMod x₀) * (y₀ : ZMod x₀)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one y₀ hcop
      calc (b : ZMod x₀) = (b : ZMod x₀) * ((y₀ : ZMod x₀) * (y₀ : ZMod x₀)⁻¹) := by
            rw [hmul1, mul_one]
        _ = ((b : ZMod x₀) * (y₀ : ZMod x₀)) * (y₀ : ZMod x₀)⁻¹ := by ring
        _ = (-1) * (y₀ : ZMod x₀)⁻¹ := by
            rw [eq_neg_of_add_eq_zero_right hz]
        _ = -((y₀ : ZMod x₀)⁻¹) := by ring
    have hb₀_eq : b₀ = b % x₀ := by
      dsimp [b₀]
      rw [← hb_zmod, ZMod.val_natCast]
    exact (hb₀_eq ▸ Nat.mod_le b x₀).trans hb_le
  · intro hb₀_le
    refine ⟨e₁ - b₀, b₀, by omega, ?_⟩
    have hlin : (e₁ - b₀) + b₀ * q = e₁ * (1 + b₀ * y₀) := by
      have hq_eq : q = 1 + e₁ * y₀ := by omega
      rw [hq_eq]
      zify [hb₀_le]
      ring
    rw [hlin, he_eq]
    refine mul_dvd_mul_left e₁ ?_
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hb₀_cast : (b₀ : ZMod x₀) = -((y₀ : ZMod x₀)⁻¹) := ZMod.natCast_zmod_val _
    rw [hb₀_cast, neg_mul, mul_comm _ (y₀ : ZMod x₀), ZMod.coe_mul_inv_eq_one y₀ hcop,
      add_neg_cancel]

/-- Complementary decision criterion for $m(q, e) = 2 e_1$ in the order-two dichotomy: when
$\gcd(q, e) = 1$ and $\mathrm{ord}_e(q) = 2$, setting $e_1 = \gcd(e, q - 1)$, $x_0 = e / e_1$,
and $y_0 = (q - 1) / e_1$, we have $m(q, e) = 2 e_1$ if and only if the canonical residue
representative (`ZMod.val`) of $-(y_0 : \mathbb{Z}/x_0\mathbb{Z})^{-1}$ exceeds $e_1$. -/
theorem minPowerZeroSumLen_eq_two_mul_gcd_iff_of_orderOf_eq_two {q e : ℕ} (hqe : q.Coprime e)
    (hord : orderOf (q : ZMod e) = 2) :
    minPowerZeroSumLen q e = 2 * e.gcd (q - 1) ↔
      e.gcd (q - 1) < (-(((q - 1) / e.gcd (q - 1) : ZMod (e / e.gcd (q - 1)))⁻¹)).val := by
  have he3 : 3 ≤ e := three_le_of_orderOf_eq_two hqe hord
  have he₁_pos : 0 < e.gcd (q - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hne : e.gcd (q - 1) ≠ 2 * e.gcd (q - 1) := by omega
  have hiff_ne : minPowerZeroSumLen q e = 2 * e.gcd (q - 1) ↔
      minPowerZeroSumLen q e ≠ e.gcd (q - 1) := by
    rcases minPowerZeroSumLen_eq_or_two_mul_of_orderOf_eq_two hqe hord with h1 | h2
    · simp [h1, hne]
    · simp [h2, hne.symm]
  rw [hiff_ne, not_iff_comm, not_lt]
  exact (minPowerZeroSumLen_eq_gcd_iff_of_orderOf_eq_two hqe hord).symm

end OrderTwoDichotomy

section ConcreteWitnesses

/-- Concrete order-two witness on the nontrivial residue ring $\mathbb{Z}/15\mathbb{Z}$ realizing
the $2 e_1$ branch: $\mathrm{ord}_{15}(4) = 2$, $e_1 = \gcd(15, 3) = 3$, and
$m(4, 15) = 2 e_1 = 6$. -/
theorem minPowerZeroSumLen_four_fifteen : minPowerZeroSumLen 4 15 = 6 := by
  rw [← computeMinPowerZeroSumLen_eq]
  decide

/-- Concrete order-two witness on the nontrivial residue ring $\mathbb{Z}/9\mathbb{Z}$ realizing
the $2 e_1$ branch: $\mathrm{ord}_9(8) = 2$, $e_1 = \gcd(9, 7) = 1$, and
$m(8, 9) = 2 e_1 = 2$. -/
theorem minPowerZeroSumLen_eight_nine : minPowerZeroSumLen 8 9 = 2 := by
  rw [← computeMinPowerZeroSumLen_eq]
  decide

/-- Concrete order-two witness on the nontrivial residue ring $\mathbb{Z}/12\mathbb{Z}$ realizing
the $e_1$ branch: $\mathrm{ord}_{12}(7) = 2$, $e_1 = \gcd(12, 6) = 6$, and
$m(7, 12) = e_1 = 6$ (via $1 + 1 + 1 + 1 + 1 + 7 = 12$). -/
theorem minPowerZeroSumLen_seven_twelve : minPowerZeroSumLen 7 12 = 6 := by
  rw [← computeMinPowerZeroSumLen_eq]
  decide

/-- Concrete dyadic witness on the nontrivial residue ring $\mathbb{Z}/8\mathbb{Z}$ for
$q = 7 \equiv -1 \pmod 8$: $m(7, 8) = 2$ (via $1 + 7 = 8$). -/
theorem minPowerZeroSumLen_seven_eight : minPowerZeroSumLen 7 8 = 2 := by
  rw [← computeMinPowerZeroSumLen_eq]
  decide

/-- Concrete dyadic witness on the nontrivial residue ring $\mathbb{Z}/8\mathbb{Z}$ for
$q = 3 \equiv 3 \pmod 4$ with $[3]_8 \ne -1$: $m(3, 8) = 4$ (via $1 + 1 + 3 + 3 = 8$). -/
theorem minPowerZeroSumLen_three_eight : minPowerZeroSumLen 3 8 = 4 := by
  rw [← computeMinPowerZeroSumLen_eq]
  decide

end ConcreteWitnesses

end ZMod
