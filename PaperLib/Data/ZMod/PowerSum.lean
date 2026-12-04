module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Vanishing Power Sums Modulo Integers: Definitions, Characterizations, and Computability

This module introduces vanishing sums of powers modulo integers $e$ (`ZMod.HasPowerZeroSum`) and
their minimal positive length $m(q, e)$ (`ZMod.minPowerZeroSumLen`), establishes equivalent
formulations via bounded exponents, cyclic unit subgroups, multiplicity tuples, order-two linear
congruences, and finite reachability sets (`ZMod.powerSumReach`), and provides kernel-reducible
decision and evaluation procedures (`ZMod.instDecidableHasPowerZeroSum`,
`ZMod.computeMinPowerZeroSumLen`) valid for all $q, e, t \in \mathbb{N}$.

## Main declarations

- `ZMod.HasPowerZeroSum`, `ZMod.minPowerZeroSumLen`: vanishing power-sum predicate and minimal
  positive length $m(q, e)$ modulo $e$.
- `ZMod.orderOf_unitOfCoprime`, `ZMod.orderOf_natCast_pos`, `ZMod.orderOf_natCast_dvd_totient`,
  `ZMod.mem_zpowers_unitOfCoprime_iff`, `ZMod.hasPowerZeroSum_iff_exists_lt_orderOf`,
  `ZMod.hasPowerZeroSum_iff_exists_zpowers`, `ZMod.hasPowerZeroSum_iff_exists_multiplicity`,
  `ZMod.hasPowerZeroSum_tfae`: unit order bridges and bounded-exponent, cyclic unit-subgroup,
  multiplicity, and bundled four-way `List.TFAE` characterizations of vanishing power sums.
- `ZMod.powerSumReach`, `ZMod.powModListAux`, `ZMod.stepPowerModReach`, `ZMod.powerModReach`,
  `ZMod.instDecidableHasPowerZeroSum`, `ZMod.minPowerZeroSumLenAux`,
  `ZMod.computeMinPowerZeroSumLen`: finite reachability sets and kernel-reducible decision and
  evaluation procedures for `ZMod.HasPowerZeroSum` and $m(q, e)$ over all $q, e, t \in \mathbb{N}$.
-/

@[expose] public section

namespace ZMod

section BasicDefinitions

/-- Let $e, q, t \in \mathbb{N}$. We say that $q$ admits a vanishing power sum of length $t$
modulo $e$ (`ZMod.HasPowerZeroSum`) if there exists an exponent tuple
$a : \mathrm{Fin}\, t \to \mathbb{N}$ with $\sum_{i} (q : \mathbb{Z}/e\mathbb{Z})^{a_i} = 0$
in $\mathbb{Z}/e\mathbb{Z}$. -/
def HasPowerZeroSum (e q t : ℕ) : Prop :=
  ∃ a : Fin t → ℕ, ∑ i : Fin t, (q : ZMod e) ^ a i = 0

/-- Defining equivalence for `ZMod.HasPowerZeroSum`. -/
@[simp, grind =]
theorem hasPowerZeroSum_iff {e q t : ℕ} :
    HasPowerZeroSum e q t ↔ ∃ a : Fin t → ℕ, ∑ i : Fin t, (q : ZMod e) ^ a i = 0 :=
  Iff.rfl

/-- The minimal positive vanishing power-sum length $m(q, e) \in \mathbb{N}$, defined as the
infimum of $\{t \in \mathbb{N} \mid 0 < t \wedge \mathrm{HasPowerZeroSum}\, e\, q\, t\}$. -/
noncomputable def minPowerZeroSumLen (q e : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ HasPowerZeroSum e q t}

/-- Unfolding identity for `ZMod.minPowerZeroSumLen`. -/
theorem minPowerZeroSumLen_def (q e : ℕ) :
    minPowerZeroSumLen q e = sInf {t : ℕ | 0 < t ∧ HasPowerZeroSum e q t} :=
  rfl

/-- For every exponent tuple $a : \mathrm{Fin}\, t \to \mathbb{N}$, the modular power sum
$\sum_i (q : \mathbb{Z}/e\mathbb{Z})^{a_i}$ vanishes in $\mathbb{Z}/e\mathbb{Z}$ if and only if
$e \mid \sum_i q^{a_i}$ in $\mathbb{N}$. -/
theorem sum_natCast_pow_eq_zero_iff_dvd {e q t : ℕ} (a : Fin t → ℕ) :
    (∑ i : Fin t, (q : ZMod e) ^ a i = 0) ↔ e ∣ ∑ i : Fin t, q ^ a i := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

/-- For every exponent tuple $a : \mathrm{Fin}\, t \to \mathbb{N}$, the modular power sum
$\sum_i (q : \mathbb{Z}/e\mathbb{Z})^{a_i}$ vanishes in $\mathbb{Z}/e\mathbb{Z}$ if and only if
$\sum_i q^{a_i} \equiv 0 \pmod e$. -/
theorem sum_natCast_pow_eq_zero_iff_modEq_zero {e q t : ℕ} (a : Fin t → ℕ) :
    (∑ i : Fin t, (q : ZMod e) ^ a i = 0) ↔ (∑ i : Fin t, q ^ a i) ≡ 0 [MOD e] :=
  (sum_natCast_pow_eq_zero_iff_dvd a).trans Nat.modEq_zero_iff_dvd.symm

/-- Divisibility characterization of `ZMod.HasPowerZeroSum` in $\mathbb{N}$: $q$ admits a
vanishing power sum of length $t$ modulo $e$ if and only if $e \mid \sum_i q^{a_i}$ for some
tuple $a : \mathrm{Fin}\, t \to \mathbb{N}$. -/
theorem hasPowerZeroSum_iff_dvd_sum {e q t : ℕ} :
    HasPowerZeroSum e q t ↔ ∃ a : Fin t → ℕ, e ∣ ∑ i : Fin t, q ^ a i :=
  exists_congr sum_natCast_pow_eq_zero_iff_dvd

/-- Modular congruence characterization of `ZMod.HasPowerZeroSum`: $q$ admits a vanishing power
sum of length $t$ modulo $e$ if and only if $\sum_i q^{a_i} \equiv 0 \pmod e$ for some tuple
$a : \mathrm{Fin}\, t \to \mathbb{N}$. -/
theorem hasPowerZeroSum_iff_modEq_zero {e q t : ℕ} :
    HasPowerZeroSum e q t ↔ ∃ a : Fin t → ℕ, (∑ i : Fin t, q ^ a i) ≡ 0 [MOD e] :=
  exists_congr sum_natCast_pow_eq_zero_iff_modEq_zero

/-- The empty power sum ($t = 0$) vanishes modulo every $e \in \mathbb{N}$. -/
theorem hasPowerZeroSum_zero (e q : ℕ) : HasPowerZeroSum e q 0 :=
  ⟨Fin.elim0, by simp⟩

/-- At modulus $e = 0$ and positive length $t > 0$, $q$ admits a vanishing power sum modulo $0$
if and only if $q = 0$. -/
theorem hasPowerZeroSum_mod_zero_iff {q t : ℕ} (ht : 0 < t) :
    HasPowerZeroSum 0 q t ↔ q = 0 := by
  rw [hasPowerZeroSum_iff_dvd_sum]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · rw [zero_dvd_iff, Finset.sum_eq_zero_iff] at ha
    exact (Nat.pow_eq_zero.mp (ha ⟨0, ht⟩ (Finset.mem_univ _))).1
  · rintro rfl
    exact ⟨fun _ ↦ 1, by simp⟩

/-- Boundary evaluation $m(0, 0) = 1$. -/
@[simp]
theorem minPowerZeroSumLen_zero_zero : minPowerZeroSumLen 0 0 = 1 := by
  rw [minPowerZeroSumLen_def]
  have hmem : 1 ∈ {t : ℕ | 0 < t ∧ HasPowerZeroSum 0 0 t} :=
    ⟨Nat.zero_lt_one, (hasPowerZeroSum_mod_zero_iff Nat.zero_lt_one).mpr rfl⟩
  exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- Boundary evaluation $m(q, 0) = 0$ for every $q > 0$. -/
theorem minPowerZeroSumLen_pos_zero {q : ℕ} (hq : 0 < q) : minPowerZeroSumLen q 0 = 0 := by
  rw [minPowerZeroSumLen_def]
  suffices {t : ℕ | 0 < t ∧ HasPowerZeroSum 0 q t} = ∅ by rw [this, Nat.sInf_empty]
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun ht ↦ by rw [hasPowerZeroSum_mod_zero_iff ht]; exact hq.ne'

/-- Every base $q$ admits a vanishing power sum of length $e$ modulo $e$ via $a_i = 0$. -/
theorem hasPowerZeroSum_self (e q : ℕ) : HasPowerZeroSum e q e :=
  ⟨fun _ ↦ 0, by simp⟩

/-- When $e > 0$, $q$ admits a vanishing power sum of length $m(q, e)$ modulo $e$. -/
theorem hasPowerZeroSum_minPowerZeroSumLen {q e : ℕ} (he : 0 < e) :
    HasPowerZeroSum e q (minPowerZeroSumLen q e) :=
  (Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ HasPowerZeroSum e q t})
    ⟨e, he, hasPowerZeroSum_self e q⟩).2

/-- When $e > 0$, the minimal positive vanishing power-sum length $m(q, e)$ is positive. -/
theorem minPowerZeroSumLen_pos {q e : ℕ} (he : 0 < e) : 0 < minPowerZeroSumLen q e :=
  (Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ HasPowerZeroSum e q t})
    ⟨e, he, hasPowerZeroSum_self e q⟩).1

/-- Lower bound $1 \le m(q, e)$ for every $e > 0$. -/
theorem one_le_minPowerZeroSumLen {q e : ℕ} (he : 0 < e) : 1 ≤ minPowerZeroSumLen q e :=
  minPowerZeroSumLen_pos he

/-- Minimality of $m(q, e)$: if $t > 0$ and $q$ admits a vanishing power sum of length $t$
modulo $e$, then $m(q, e) \le t$. -/
theorem minPowerZeroSumLen_le_of_hasPowerZeroSum {q e t : ℕ} (ht : 0 < t)
    (h : HasPowerZeroSum e q t) : minPowerZeroSumLen q e ≤ t :=
  Nat.sInf_le ⟨ht, h⟩

/-- Universal upper bound $m(q, e) \le e$ for every $e > 0$. -/
theorem minPowerZeroSumLen_le_self {q e : ℕ} (he : 0 < e) : minPowerZeroSumLen q e ≤ e :=
  minPowerZeroSumLen_le_of_hasPowerZeroSum he (hasPowerZeroSum_self e q)

/-- No positive integer $s < m(q, e)$ admits a vanishing power sum of length $s$ modulo $e$. -/
theorem not_hasPowerZeroSum_of_lt_minPowerZeroSumLen {q e s : ℕ} (hs : 0 < s)
    (hlt : s < minPowerZeroSumLen q e) : ¬ HasPowerZeroSum e q s :=
  fun h ↦ hlt.not_ge (minPowerZeroSumLen_le_of_hasPowerZeroSum hs h)

/-- Exact characterization of $m(q, e) = t$ when $e > 0$: $t > 0$, $q$ admits a vanishing power
sum of length $t$ modulo $e$, and no $0 < s < t$ admits one. -/
theorem minPowerZeroSumLen_eq_iff {q e t : ℕ} (he : 0 < e) :
    minPowerZeroSumLen q e = t ↔
      0 < t ∧ HasPowerZeroSum e q t ∧ ∀ s : ℕ, 0 < s → s < t → ¬ HasPowerZeroSum e q s := by
  refine ⟨?_, fun ⟨ht, hsum, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨minPowerZeroSumLen_pos he, hasPowerZeroSum_minPowerZeroSumLen he,
      fun _ hs hlt ↦ not_hasPowerZeroSum_of_lt_minPowerZeroSumLen hs hlt⟩
  · refine le_antisymm (minPowerZeroSumLen_le_of_hasPowerZeroSum ht hsum) ?_
    by_contra! hlt
    exact hmin _ (minPowerZeroSumLen_pos he) hlt (hasPowerZeroSum_minPowerZeroSumLen he)

/-- Concrete positive witness on the nontrivial carrier $\mathbb{Z}/7\mathbb{Z}$:
$4^0 + 4^1 + 4^2 = 21 \equiv 0 \pmod 7$ gives a vanishing power sum of length $3$ for $q = 4$
modulo $e = 7$. -/
theorem hasPowerZeroSum_four_seven_three : HasPowerZeroSum 7 4 3 :=
  ⟨![0, 1, 2], by decide⟩

/-- Concrete negative witness on the nontrivial carrier $\mathbb{Z}/7\mathbb{Z}$: $q = 4$ has no
vanishing power sum of length $2$ modulo $e = 7$. -/
theorem not_hasPowerZeroSum_four_seven_two : ¬ HasPowerZeroSum 7 4 2 := by
  rintro ⟨a, ha⟩
  have hmod : ∀ n : ℕ, ((4 : ℕ) : ZMod 7) ^ n = ((4 : ℕ) : ZMod 7) ^ (n % 3) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, show ((4 : ℕ) : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
  rw [Fin.sum_univ_two, hmod (a 0), hmod (a 1)] at ha
  have h0 : a 0 % 3 < 3 := Nat.mod_lt _ (by decide)
  have h1 : a 1 % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases (a 0 % 3) <;> interval_cases (a 1 % 3) <;> revert ha <;> decide

/-- Concrete evaluation $m(4, 7) = 3$. -/
theorem minPowerZeroSumLen_four_seven : minPowerZeroSumLen 4 7 = 3 := by
  rw [minPowerZeroSumLen_eq_iff (by decide)]
  refine ⟨by decide, hasPowerZeroSum_four_seven_three, fun s hs hlt ↦ ?_⟩
  interval_cases s
  · rintro ⟨a, ha⟩
    have : Fact (1 < 7) := ⟨by decide⟩
    rw [Fin.sum_univ_one] at ha
    exact (IsUnit.pow (a 0) ((ZMod.isUnit_iff_coprime 4 7).mpr (by decide))).ne_zero ha
  · exact not_hasPowerZeroSum_four_seven_two

/-- Positive-length positive witness for `ZMod.HasPowerZeroSum` on a nontrivial residue ring
($e > 1$, $t > 0$). -/
theorem exists_hasPowerZeroSum : ∃ e q t : ℕ, 1 < e ∧ 0 < t ∧ HasPowerZeroSum e q t :=
  ⟨7, 4, 3, by decide, by decide, hasPowerZeroSum_four_seven_three⟩

/-- Positive-length negative witness for `ZMod.HasPowerZeroSum` on a nontrivial residue ring
($e > 1$, $t > 0$). -/
theorem exists_not_hasPowerZeroSum : ∃ e q t : ℕ, 1 < e ∧ 0 < t ∧ ¬ HasPowerZeroSum e q t :=
  ⟨7, 4, 2, by decide, by decide, not_hasPowerZeroSum_four_seven_two⟩

end BasicDefinitions

section CyclicUnitSubgroup

/-- For coprime $q$ and $e$, the multiplicative order of the unit `ZMod.unitOfCoprime` associated
to $q$ in $(\mathbb{Z}/e\mathbb{Z})^\times$ equals the multiplicative order of
$(q : \mathbb{Z}/e\mathbb{Z})$ in $\mathbb{Z}/e\mathbb{Z}$. -/
@[simp, grind =]
theorem orderOf_unitOfCoprime {q e : ℕ} (hqe : q.Coprime e) :
    orderOf (unitOfCoprime q hqe) = orderOf (q : ZMod e) := by
  rw [← orderOf_units, coe_unitOfCoprime]

/-- When $e > 0$ and $\gcd(q, e) = 1$, the multiplicative order $\mathrm{ord}_e(q)$ of
$(q : \mathbb{Z}/e\mathbb{Z})$ is strictly positive. -/
theorem orderOf_natCast_pos {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    0 < orderOf (q : ZMod e) := by
  have : NeZero e := ⟨he.ne'⟩
  rw [← orderOf_unitOfCoprime hqe]
  exact orderOf_pos (unitOfCoprime q hqe)

/-- When $e > 0$ and $\gcd(q, e) = 1$, the multiplicative order $\mathrm{ord}_e(q)$ divides
Euler's totient $\varphi(e)$. -/
theorem orderOf_natCast_dvd_totient {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    orderOf (q : ZMod e) ∣ e.totient := by
  have : NeZero e := ⟨he.ne'⟩
  rw [← orderOf_unitOfCoprime hqe, ← ZMod.card_units_eq_totient e]
  exact orderOf_dvd_card

/-- Bounded-exponent characterization of the cyclic unit subgroup (`Subgroup.zpowers`) generated by
`ZMod.unitOfCoprime`: when $e > 0$ and $\gcd(q, e) = 1$, a unit
$g \in (\mathbb{Z}/e\mathbb{Z})^\times$ lies in $\langle u_{q,e} \rangle$ if and only if
$u_{q,e}^a = g$ for some $0 \le a < \mathrm{ord}_e(q)$. -/
theorem mem_zpowers_unitOfCoprime_iff {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e)
    {g : (ZMod e)ˣ} :
    g ∈ Subgroup.zpowers (unitOfCoprime q hqe) ↔
      ∃ a < orderOf (q : ZMod e), unitOfCoprime q hqe ^ a = g := by
  have : NeZero e := ⟨he.ne'⟩
  refine ⟨fun hg ↦ ?_, fun ⟨a, _, ha⟩ ↦ ha ▸ Subgroup.npow_mem_zpowers _ a⟩
  rcases mem_powers_iff_mem_zpowers.mpr hg with ⟨k, rfl⟩
  refine ⟨k % orderOf (q : ZMod e), Nat.mod_lt _ (orderOf_natCast_pos he hqe), ?_⟩
  rw [← orderOf_unitOfCoprime hqe, pow_mod_orderOf]

/-- Bounded-exponent characterization: for $e > 0$ and $\gcd(q, e) = 1$, $q$ admits a vanishing
power sum of length $t$ modulo $e$ if and only if there exists $a : \mathrm{Fin}\, t \to \mathbb{N}$
with $a_i < \mathrm{ord}_e(q)$ for all $i$ and $\sum_i [q]_e^{a_i} = 0$. -/
theorem hasPowerZeroSum_iff_exists_lt_orderOf {e q t : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    HasPowerZeroSum e q t ↔
      ∃ a : Fin t → ℕ, (∀ i, a i < orderOf (q : ZMod e)) ∧
        ∑ i : Fin t, (q : ZMod e) ^ a i = 0 := by
  have hn : 0 < orderOf (q : ZMod e) := orderOf_natCast_pos he hqe
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨fun i ↦ a i % orderOf (q : ZMod e), fun i ↦ Nat.mod_lt _ hn, ?_⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  simpa [pow_mod_orderOf] using ha

/-- Normalized bounded-exponent characterization: when $e > 0$, $\gcd(q, e) = 1$, and $t > 0$,
one may additionally normalize $a_0 = 0$. -/
theorem hasPowerZeroSum_iff_exists_lt_orderOf_zero_first {e q t : ℕ} (he : 0 < e)
    (hqe : q.Coprime e) (ht : 0 < t) :
    HasPowerZeroSum e q t ↔
      ∃ a : Fin t → ℕ, (∀ i, a i < orderOf (q : ZMod e)) ∧ a ⟨0, ht⟩ = 0 ∧
        ∑ i : Fin t, (q : ZMod e) ^ a i = 0 := by
  set n := orderOf (q : ZMod e)
  have hn : 0 < n := orderOf_natCast_pos he hqe
  refine ⟨fun h ↦ ?_, fun ⟨a, _, _, ha⟩ ↦ ⟨a, ha⟩⟩
  rcases (hasPowerZeroSum_iff_exists_lt_orderOf he hqe).mp h with ⟨a, hlt, ha⟩
  let s := n - a ⟨0, ht⟩
  refine ⟨fun i ↦ (a i + s) % n, fun i ↦ Nat.mod_lt _ hn, ?_, ?_⟩
  · dsimp only; rw [Nat.add_sub_of_le (hlt ⟨0, ht⟩).le, Nat.mod_self]
  · have hcongr : ∑ i : Fin t, (q : ZMod e) ^ ((a i + s) % n) =
        (∑ i : Fin t, (q : ZMod e) ^ a i) * (q : ZMod e) ^ s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_mod_orderOf, pow_add]
    rw [hcongr, ha, zero_mul]

/-- Cyclic unit-subgroup characterization: when $e > 0$ and $\gcd(q, e) = 1$, $q$ admits a
vanishing power sum of length $t$ modulo $e$ if and only if $0 \in \mathbb{Z}/e\mathbb{Z}$ is a
sum of $t$ elements from the cyclic subgroup (`Subgroup.zpowers`) generated by
`ZMod.unitOfCoprime`. -/
theorem hasPowerZeroSum_iff_exists_zpowers {e q t : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    HasPowerZeroSum e q t ↔
      ∃ g : Fin t → Subgroup.zpowers (unitOfCoprime q hqe),
        ∑ i : Fin t, ((g i : (ZMod e)ˣ) : ZMod e) = 0 := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ ⟨unitOfCoprime q hqe ^ a i, Subgroup.npow_mem_zpowers _ (a i)⟩, ?_⟩
    simpa [Units.val_pow_eq_pow_val] using ha
  · choose a _ ha using fun i : Fin t ↦ (mem_zpowers_unitOfCoprime_iff he hqe).mp (g i).2
    refine ⟨a, ?_⟩
    rw [Finset.sum_congr rfl fun i _ ↦ ?_, hg]
    rw [← ha i, Units.val_pow_eq_pow_val, coe_unitOfCoprime]

end CyclicUnitSubgroup

section MultiplicityCharacterizations

private lemma sum_fiber_card_eq {t n : ℕ} (b : Fin t → Fin n) :
    (∑ j : Fin n, ({i : Fin t | b i = j} : Finset (Fin t)).card) = t := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin t))) (t := (Finset.univ : Finset (Fin n)))
    (f := b) (fun _ _ ↦ Finset.mem_univ _)
  simpa [Finset.filter_univ_mem] using h.symm

private lemma sum_fiber_card_mul_pow_eq {e q t n : ℕ} (b : Fin t → Fin n) :
    ∑ j : Fin n, (({i : Fin t | b i = j} : Finset (Fin t)).card : ZMod e) *
        (q : ZMod e) ^ (j : ℕ) =
      ∑ i : Fin t, (q : ZMod e) ^ (b i : ℕ) := by
  have h := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin t)))
    (t := (Finset.univ : Finset (Fin n))) (g := b)
    (f := fun i : Fin t ↦ (q : ZMod e) ^ (b i : ℕ)) (fun _ _ ↦ Finset.mem_univ _)
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h
  have hc : ∑ i ∈ ({i : Fin t | b i = j} : Finset (Fin t)), (q : ZMod e) ^ (b i : ℕ) =
      ∑ _i ∈ ({i : Fin t | b i = j} : Finset (Fin t)), (q : ZMod e) ^ (j : ℕ) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [hc, Finset.sum_const, nsmul_eq_mul]

private lemma exists_tuple_sum_pow_eq {e q m : ℕ} (d f : Fin m → ℕ) :
    ∃ a : Fin (∑ j, d j) → ℕ,
      ∑ i, (q : ZMod e) ^ a i = ∑ j, (d j : ZMod e) * (q : ZMod e) ^ f j := by
  induction m with
  | zero => exact ⟨fun i ↦ Fin.elim0 (Fin.cast (by simp) i), by simp⟩
  | succ m ih =>
    rcases ih (Fin.tail d) (Fin.tail f) with ⟨a', ha'⟩
    let ec : Fin (∑ j : Fin (m + 1), d j) ≃ Fin (d 0 + ∑ j : Fin m, Fin.tail d j) :=
      finCongr (Fin.sum_univ_succ d)
    refine ⟨fun i ↦ Fin.addCases (fun _ : Fin (d 0) ↦ f 0) a' (ec i), ?_⟩
    rw [← Equiv.sum_comp ec.symm]
    have hcomp : ∀ x, (q : ZMod e) ^ Fin.addCases (fun _ ↦ f 0) a' (ec (ec.symm x)) =
        Fin.addCases (fun _ ↦ (q : ZMod e) ^ f 0) (fun i ↦ (q : ZMod e) ^ a' i) x := fun x ↦ by
      rw [Equiv.apply_symm_apply]
      exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x
    rw [Finset.sum_congr rfl fun x _ ↦ hcomp x, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ha', Fin.sum_univ_succ]
    rfl

/-- Multiplicity-tuple characterization: when $e > 0$ and $\gcd(q, e) = 1$ with
$n = \mathrm{ord}_e(q)$, $q$ admits a vanishing power sum of length $t$ modulo $e$ if and only if
there exists $c : \mathrm{Fin}\, n \to \mathbb{N}$ with $\sum_j c_j = t$ and
$\sum_j c_j [q]_e^j = 0$ in $\mathbb{Z}/e\mathbb{Z}$. -/
theorem hasPowerZeroSum_iff_exists_multiplicity {e q t : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    HasPowerZeroSum e q t ↔
      ∃ c : Fin (orderOf (q : ZMod e)) → ℕ,
        (∑ j, c j = t) ∧ ∑ j, (c j : ZMod e) * (q : ZMod e) ^ (j : ℕ) = 0 := by
  set n := orderOf (q : ZMod e)
  refine ⟨fun h ↦ ?_, fun ⟨c, hct, hcsum⟩ ↦ ?_⟩
  · rcases (hasPowerZeroSum_iff_exists_lt_orderOf he hqe).mp h with ⟨a, hlt, ha⟩
    let b : Fin t → Fin n := fun i ↦ ⟨a i, hlt i⟩
    exact ⟨fun j ↦ ({i : Fin t | b i = j} : Finset (Fin t)).card,
      sum_fiber_card_eq b, (sum_fiber_card_mul_pow_eq b).trans ha⟩
  · rcases exists_tuple_sum_pow_eq (e := e) (q := q) c (fun j ↦ (j : ℕ)) with ⟨a, ha⟩
    refine ⟨a ∘ finCongr hct.symm, ?_⟩
    rw [← Equiv.sum_comp (finCongr hct.symm).symm]
    simpa [ha] using hcsum

/-- Normalized multiplicity characterization: when $e > 0$, $\gcd(q, e) = 1$, and $t > 0$, one
may additionally require $c_0 > 0$. -/
theorem hasPowerZeroSum_iff_exists_multiplicity_pos_zero {e q t : ℕ} (he : 0 < e)
    (hqe : q.Coprime e) (ht : 0 < t) :
    HasPowerZeroSum e q t ↔
      ∃ c : Fin (orderOf (q : ZMod e)) → ℕ,
        0 < c ⟨0, orderOf_natCast_pos he hqe⟩ ∧ (∑ j, c j = t) ∧
          ∑ j, (c j : ZMod e) * (q : ZMod e) ^ (j : ℕ) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, _, hct, hcsum⟩ ↦
    (hasPowerZeroSum_iff_exists_multiplicity he hqe).mpr ⟨c, hct, hcsum⟩⟩
  rcases (hasPowerZeroSum_iff_exists_lt_orderOf_zero_first he hqe ht).mp h with
    ⟨a, hlt, ha0, ha⟩
  let b : Fin t → Fin (orderOf (q : ZMod e)) := fun i ↦ ⟨a i, hlt i⟩
  refine ⟨fun j ↦ ({i : Fin t | b i = j} : Finset (Fin t)).card, ?_,
    sum_fiber_card_eq b, (sum_fiber_card_mul_pow_eq b).trans ha⟩
  exact Finset.card_pos.mpr ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ha0⟩⟩

/-- Bundled four-way equivalence (`List.TFAE`) for vanishing power sums when $e > 0$ and
$\gcd(q, e) = 1$, with $n = \mathrm{ord}_e(q)$ and unit
$u_{q,e} \in (\mathbb{Z}/e\mathbb{Z})^\times$ (`ZMod.unitOfCoprime`): for every
$t \in \mathbb{N}$, the following are equivalent:
(1) `ZMod.HasPowerZeroSum` holds for $(e, q, t)$;
(2) there exists $a : \mathrm{Fin}\, t \to \mathbb{N}$ with $a_i < n$ for all $i$ and
$\sum_i [q]_e^{a_i} = 0$ in $\mathbb{Z}/e\mathbb{Z}$;
(3) there exists $g : \mathrm{Fin}\, t \to \langle u_{q,e} \rangle$ (`Subgroup.zpowers`) whose
underlying residues sum to $0$ in $\mathbb{Z}/e\mathbb{Z}$;
(4) there exists a multiplicity tuple $c : \mathrm{Fin}\, n \to \mathbb{N}$ with $\sum_j c_j = t$
and $\sum_j c_j [q]_e^j = 0$ in $\mathbb{Z}/e\mathbb{Z}$. -/
theorem hasPowerZeroSum_tfae {e q : ℕ} (he : 0 < e) (hqe : q.Coprime e) (t : ℕ) :
    List.TFAE [
      HasPowerZeroSum e q t,
      ∃ a : Fin t → ℕ, (∀ i, a i < orderOf (q : ZMod e)) ∧
        ∑ i : Fin t, (q : ZMod e) ^ a i = 0,
      ∃ g : Fin t → Subgroup.zpowers (unitOfCoprime q hqe),
        ∑ i : Fin t, ((g i : (ZMod e)ˣ) : ZMod e) = 0,
      ∃ c : Fin (orderOf (q : ZMod e)) → ℕ,
        (∑ j, c j = t) ∧ ∑ j, (c j : ZMod e) * (q : ZMod e) ^ (j : ℕ) = 0] := by
  tfae_have 1 ↔ 2 := hasPowerZeroSum_iff_exists_lt_orderOf he hqe
  tfae_have 1 ↔ 3 := hasPowerZeroSum_iff_exists_zpowers he hqe
  tfae_have 1 ↔ 4 := hasPowerZeroSum_iff_exists_multiplicity he hqe
  tfae_finish

end MultiplicityCharacterizations

section OrderTwoLinearCongruence

/-- Order-two linear congruence characterization: when $e > 0$, $\gcd(q, e) = 1$, and
$\mathrm{ord}_e(q) = 2$, $q$ admits a vanishing power sum of length $t$ modulo $e$ if and only if
there exist $x, y \in \mathbb{N}$ with $x + y = t$ and $e \mid (x + y q)$. -/
theorem hasPowerZeroSum_iff_exists_linear_of_orderOf_eq_two {e q t : ℕ} (he : 0 < e)
    (hqe : q.Coprime e) (hord : orderOf (q : ZMod e) = 2) :
    HasPowerZeroSum e q t ↔ ∃ x y : ℕ, x + y = t ∧ e ∣ x + y * q := by
  rw [hasPowerZeroSum_iff_exists_multiplicity he hqe]
  refine ⟨fun ⟨c, hct, hcsum⟩ ↦ ?_, fun ⟨x, y, hxy, hdvd⟩ ↦ ?_⟩
  · let c' : Fin 2 → ℕ := c ∘ finCongr hord.symm
    refine ⟨c' 0, c' 1, ?_, ?_⟩
    · exact (Fin.sum_univ_two c').symm.trans ((Equiv.sum_comp (finCongr hord.symm) c).trans hct)
    · have hval : ∑ j : Fin 2, (c' j : ZMod e) * (q : ZMod e) ^ (j : ℕ) =
          ∑ j : Fin (orderOf (q : ZMod e)), (c j : ZMod e) * (q : ZMod e) ^ (j : ℕ) :=
        Equiv.sum_comp (finCongr hord.symm) (fun j ↦ (c j : ZMod e) * (q : ZMod e) ^ (j : ℕ))
      rw [hcsum, Fin.sum_univ_two] at hval
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one] at hval
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      exact hval
  · let c' : Fin 2 → ℕ := ![x, y]
    refine ⟨fun j ↦ c' (finCongr hord j), ?_, ?_⟩
    · rw [Equiv.sum_comp (finCongr hord) c', Fin.sum_univ_two]
      exact hxy
    · have hval : ∑ j : Fin (orderOf (q : ZMod e)),
          (c' (finCongr hord j) : ZMod e) * (q : ZMod e) ^ (j : ℕ) =
          ∑ j : Fin 2, (c' j : ZMod e) * (q : ZMod e) ^ (j : ℕ) :=
        Finset.sum_equiv (finCongr hord) (fun _ ↦ by simp) fun _ _ ↦ rfl
      rw [hval, Fin.sum_univ_two]
      simp only [c', Matrix.cons_val_zero, Fin.val_zero, pow_zero, mul_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.val_one, pow_one]
      have hz : ((x + y * q : ℕ) : ZMod e) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hz
      exact hz

/-- Order-two linear congruence formula for $m(q, e)$: when $e > 0$, $\gcd(q, e) = 1$, and
$\mathrm{ord}_e(q) = 2$, $m(q, e)$ is the least positive sum $x + y$ with $e \mid (x + y q)$. -/
theorem minPowerZeroSumLen_eq_sInf_linear_of_orderOf_eq_two {e q : ℕ} (he : 0 < e)
    (hqe : q.Coprime e) (hord : orderOf (q : ZMod e) = 2) :
    minPowerZeroSumLen q e = sInf {t : ℕ | 0 < t ∧ ∃ x y : ℕ, x + y = t ∧ e ∣ x + y * q} := by
  rw [minPowerZeroSumLen_def]
  congr 1
  ext t
  exact and_congr_right fun _ ↦ hasPowerZeroSum_iff_exists_linear_of_orderOf_eq_two he hqe hord

end OrderTwoLinearCongruence

section FiniteReachability

private lemma exists_pow_eq_lt {e : ℕ} (he : 0 < e) (z : ZMod e) (a : ℕ) :
    ∃ j < e, z ^ a = z ^ j := by
  have : NeZero e := ⟨he.ne'⟩
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases lt_or_ge a e with hlt | hge
    · exact ⟨a, hlt, rfl⟩
    · have hcard : Fintype.card (ZMod e) < Fintype.card (Fin (e + 1)) := by simp [ZMod.card]
      obtain ⟨i₁, i₂, hne, hfeq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (e + 1) ↦ z ^ (i : ℕ)) hcard
      obtain ⟨u, v, huv, hve, hpuv⟩ : ∃ u v : ℕ, u < v ∧ v ≤ e ∧ z ^ u = z ^ v := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨i₁, i₂, h, Nat.lt_succ_iff.mp i₂.isLt, hfeq⟩
        · exact ⟨i₂, i₁, h, Nat.lt_succ_iff.mp i₁.isLt, hfeq.symm⟩
      have hpow_red : z ^ a = z ^ (a - v + u) := by
        conv_lhs => rw [← Nat.sub_add_cancel (hve.trans hge)]
        rw [pow_add, ← hpuv, ← pow_add]
      obtain ⟨j, hj_lt, hj_eq⟩ := ih (a - v + u) (by omega)
      exact ⟨j, hj_lt, hpow_red.trans hj_eq⟩

/-- Finite reachability set (`ZMod.powerSumReach`) of $t$-term power sums of $q$ in
$\mathbb{Z}/e\mathbb{Z}$, defined recursively from $\{0\}$ by adding
$(q : \mathbb{Z}/e\mathbb{Z})^j$ for $0 \le j < \max(e, 1)$. -/
def powerSumReach (e q : ℕ) : ℕ → Finset (ZMod e)
  | 0 => {0}
  | t + 1 =>
    (powerSumReach e q t).biUnion fun s ↦
      (Finset.range (max e 1)).image fun j ↦ s + (q : ZMod e) ^ j

/-- Unfolding equation for `ZMod.powerSumReach`. -/
theorem powerSumReach_def (e q t : ℕ) :
    powerSumReach e q t =
      Nat.rec ({0} : Finset (ZMod e))
        (fun _ S ↦ S.biUnion fun s ↦
          (Finset.range (max e 1)).image fun j ↦ s + (q : ZMod e) ^ j) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [powerSumReach, ih]

/-- Base reachability set $S_0(q, e) = \{0\}$. -/
@[simp, grind =]
theorem powerSumReach_zero (e q : ℕ) : powerSumReach e q 0 = {0} := rfl

/-- Step equation for `ZMod.powerSumReach`. -/
@[simp, grind =]
theorem powerSumReach_succ (e q t : ℕ) :
    powerSumReach e q (t + 1) =
      (powerSumReach e q t).biUnion fun s ↦
        (Finset.range (max e 1)).image fun j ↦ s + (q : ZMod e) ^ j :=
  rfl

/-- Membership characterization of `ZMod.powerSumReach`: for every $e > 0$ and arbitrary
$q, t \in \mathbb{N}$, a residue $x \in \mathbb{Z}/e\mathbb{Z}$ lies in the $t$-step reachability
set $S_t(q, e)$ (`ZMod.powerSumReach`) if and only if
$x = \sum_{i : \mathrm{Fin}\, t} [q]_e^{a_i}$ for some $a : \mathrm{Fin}\, t \to \mathbb{N}$. -/
@[grind =]
theorem mem_powerSumReach_iff {e q t : ℕ} (he : 0 < e) {x : ZMod e} :
    x ∈ powerSumReach e q t ↔ ∃ a : Fin t → ℕ, ∑ i : Fin t, (q : ZMod e) ^ a i = x := by
  have hmax : max e 1 = e := max_eq_left he
  induction t generalizing x with
  | zero => simp [eq_comm]
  | succ t ih =>
    rw [powerSumReach_succ, hmax, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hx⟩
      rcases ih.mp hs with ⟨a, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact ⟨Fin.snoc a j, by rw [Fin.sum_univ_castSucc]; simp⟩
    · rintro ⟨a, rfl⟩
      rw [Fin.sum_univ_castSucc]
      obtain ⟨j, hj_lt, hj_eq⟩ := exists_pow_eq_lt he (q : ZMod e) (a (Fin.last t))
      exact ⟨∑ i : Fin t, (q : ZMod e) ^ a (Fin.castSucc i), ih.mpr ⟨a ∘ Fin.castSucc, rfl⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, by rw [hj_eq]⟩⟩

/-- Reachability characterization of `ZMod.HasPowerZeroSum`: for every $e > 0$ and arbitrary
$q, t \in \mathbb{N}$, $q$ admits a vanishing power sum of length $t$ modulo $e$ if and only if
$0 \in \mathrm{powerSumReach}\, e\, q\, t$. -/
theorem hasPowerZeroSum_iff_zero_mem_powerSumReach {e q t : ℕ} (he : 0 < e) :
    HasPowerZeroSum e q t ↔ (0 : ZMod e) ∈ powerSumReach e q t :=
  (mem_powerSumReach_iff he).symm

end FiniteReachability

section ModularPowerReachability

/-- Tail-recursive accumulator collecting the distinct modular powers $(q^j \bmod e)$ for
$e, q \in \mathbb{N}$ starting from a current residue $c \in \mathbb{N}$ and accumulated residue
list $L$ with fuel $k \in \mathbb{N}$. -/
def powModListAux (e q : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, cur, acc =>
    if acc.elem cur then acc
    else powModListAux e q k ((cur * q) % e) (cur :: acc)

/-- Unfolding equation for `ZMod.powModListAux`. -/
lemma powModListAux_def (e q k cur : ℕ) (acc : List ℕ) :
    powModListAux e q k cur acc =
      Nat.rec (motive := fun _ ↦ ℕ → List ℕ → List ℕ) (fun _ a ↦ a)
        (fun _ ih c a ↦ if a.elem c then a else ih ((c * q) % e) (c :: a)) k cur acc := by
  induction k generalizing cur acc with
  | zero => rfl
  | succ k ih => simp [powModListAux, ih]

/-- Base equation for `ZMod.powModListAux` at fuel $0$. -/
@[simp, grind =]
lemma powModListAux_zero (e q cur : ℕ) (acc : List ℕ) : powModListAux e q 0 cur acc = acc := rfl

/-- Step equation for `ZMod.powModListAux` at fuel $k + 1$. -/
@[simp, grind =]
lemma powModListAux_succ (e q k cur : ℕ) (acc : List ℕ) :
    powModListAux e q (k + 1) cur acc =
      if acc.elem cur then acc else powModListAux e q k ((cur * q) % e) (cur :: acc) :=
  rfl

private lemma pow_mod_reduce_of_lt {e q s i₀ : ℕ} (hi₀ : i₀ < s)
    (heq : q ^ i₀ % e = q ^ s % e) (a : ℕ) :
    ∃ j < s, q ^ a % e = q ^ j % e := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases lt_or_ge a s with hlt | hge
    · exact ⟨a, hlt, rfl⟩
    · have hred : q ^ a % e = q ^ (a - s + i₀) % e := by
        conv_lhs => rw [← Nat.sub_add_cancel hge]
        rw [pow_add, Nat.mul_mod, ← heq, ← Nat.mul_mod, ← pow_add]
      obtain ⟨j, hj_lt, hj_eq⟩ := ih (a - s + i₀) (by omega)
      exact ⟨j, hj_lt, hred.trans hj_eq⟩

private lemma mem_powModListAux_iff {e q k s cur : ℕ} {acc : List ℕ} (he : 0 < e)
    (hks : k + s = e + 1) (hcur : cur = q ^ s % e)
    (hacc : ∀ x, x ∈ acc ↔ ∃ i < s, q ^ i % e = x) {x : ℕ} :
    x ∈ powModListAux e q k cur acc ↔ ∃ a : ℕ, q ^ a % e = x := by
  induction k generalizing s cur acc with
  | zero =>
    rw [powModListAux_zero, hacc]
    refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, ?_⟩
    rintro ⟨a, rfl⟩
    have : NeZero e := ⟨he.ne'⟩
    obtain ⟨j, hj_lt, hj_eq⟩ := exists_pow_eq_lt he (q : ZMod e) a
    refine ⟨j, by omega, ?_⟩
    simpa [← Nat.cast_pow, ZMod.val_natCast] using (congrArg ZMod.val hj_eq).symm
  | succ k ih =>
    rw [powModListAux_succ]
    split_ifs with helem
    · rw [hacc]
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := (hacc cur).mp (List.mem_of_elem_eq_true helem)
      rw [hcur] at hi₀_eq
      refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, ?_⟩
      rintro ⟨a, rfl⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := pow_mod_reduce_of_lt hi₀_lt hi₀_eq a
      exact ⟨j, hj_lt, hj_eq.symm⟩
    · refine ih (s := s + 1) (by omega) ?_ fun y ↦ ?_
      · rw [hcur, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ]
      · rw [List.mem_cons, hacc]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨i, hi_lt, hi⟩)
          · exact ⟨s, Nat.lt_succ_self s, hcur.symm⟩
          · exact ⟨i, Nat.lt_succ_of_lt hi_lt, hi⟩
        · rintro ⟨i, hi_lt, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hlt | rfl
          · exact Or.inr ⟨i, hlt, rfl⟩
          · exact Or.inl hcur.symm

/-- Deduplicated modular sumset step mapping residue lists $P, R$ of natural numbers to the list
of residues $(s + p) \bmod e$ for $s \in R$ and $p \in P$. -/
def stepPowerModReach (e : ℕ) (pows reach : List ℕ) : List ℕ :=
  reach.foldl (fun acc s ↦ pows.foldl
    (fun acc' p ↦ if acc'.elem ((s + p) % e) then acc' else ((s + p) % e) :: acc') acc) []

/-- Unfolding identity for `ZMod.stepPowerModReach`. -/
lemma stepPowerModReach_def (e : ℕ) (pows reach : List ℕ) :
    stepPowerModReach e pows reach =
      reach.foldl (fun acc s ↦ pows.foldl
        (fun acc' p ↦ if acc'.elem ((s + p) % e) then acc' else ((s + p) % e) :: acc') acc) [] :=
  rfl

/-- Empty reachability list step for `ZMod.stepPowerModReach`. -/
@[simp, grind =]
lemma stepPowerModReach_nil_right (e : ℕ) (pows : List ℕ) : stepPowerModReach e pows [] = [] := rfl

private lemma mem_foldl_insert {α : Type*} (f : α → ℕ) (l : List α) (init : List ℕ) (x : ℕ) :
    x ∈ l.foldl (fun acc a ↦ if acc.elem (f a) then acc else f a :: acc) init ↔
      x ∈ init ∨ ∃ a ∈ l, f a = x := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih]
    split_ifs with helem
    · have hfa : f a ∈ init := List.mem_of_elem_eq_true helem
      simp only [List.mem_cons, exists_eq_or_imp]
      exact ⟨fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr),
        fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun hfx ↦ Or.inl (hfx ▸ hfa)) (Or.inr)⟩
    · simp only [List.mem_cons, exists_eq_or_imp]
      tauto

/-- Membership in `ZMod.stepPowerModReach` characterizes modular pairwise sums $(s + p) \bmod e$. -/
@[simp, grind =]
lemma mem_stepPowerModReach_iff {e x : ℕ} {pows reach : List ℕ} :
    x ∈ stepPowerModReach e pows reach ↔ ∃ s ∈ reach, ∃ p ∈ pows, (s + p) % e = x := by
  suffices ∀ init : List ℕ,
      x ∈ reach.foldl (fun acc s ↦ pows.foldl
        (fun acc' p ↦ if acc'.elem ((s + p) % e) then acc' else ((s + p) % e) :: acc') acc) init ↔
        x ∈ init ∨ ∃ s ∈ reach, ∃ p ∈ pows, (s + p) % e = x by
    simpa [stepPowerModReach_def] using this []
  intro init
  induction reach generalizing init with
  | nil => simp
  | cons s tl ih =>
    simp only [List.foldl_cons, ih, mem_foldl_insert (fun p ↦ (s + p) % e),
      List.mem_cons, exists_eq_or_imp]
    exact or_assoc

/-- Computable list of reachable modular power-sum residues $(\sum_{i=0}^{t-1} q^{a_i}) \bmod e$
in $\{0, \dots, e - 1\}$ for $e > 0$ (and $[0]$ at $t = 0$ for any $e, q \in \mathbb{N}$). -/
def powerModReach (e q : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 => stepPowerModReach e (powModListAux e q (e + 1) (1 % e) []) (powerModReach e q t)

/-- Unfolding equation for `ZMod.powerModReach`. -/
lemma powerModReach_def (e q t : ℕ) :
    powerModReach e q t =
      Nat.rec [0] (fun _ r ↦
        stepPowerModReach e (powModListAux e q (e + 1) (1 % e) []) r) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [powerModReach, ih]

/-- Base reachability residue list $[0]$ at length $0$. -/
@[simp, grind =]
lemma powerModReach_zero (e q : ℕ) : powerModReach e q 0 = [0] := rfl

/-- Step equation for `ZMod.powerModReach`. -/
@[simp, grind =]
lemma powerModReach_succ (e q t : ℕ) :
    powerModReach e q (t + 1) =
      stepPowerModReach e (powModListAux e q (e + 1) (1 % e) []) (powerModReach e q t) :=
  rfl

private lemma mem_powerModReach_iff {e q t x : ℕ} (he : 0 < e) :
    x ∈ powerModReach e q t ↔ ∃ a : Fin t → ℕ, (∑ i : Fin t, q ^ a i) % e = x := by
  have hpows : ∀ p : ℕ,
      p ∈ powModListAux e q (e + 1) (1 % e) [] ↔ ∃ a : ℕ, q ^ a % e = p := fun _ ↦
    mem_powModListAux_iff (s := 0) he (by omega) (by simp) (by simp)
  induction t generalizing x with
  | zero => simp [Nat.zero_mod, eq_comm]
  | succ t ih =>
    rw [powerModReach_succ, mem_stepPowerModReach_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, p, hp, rfl⟩
      rcases ih.mp hs with ⟨a, rfl⟩
      rcases (hpows p).mp hp with ⟨b, rfl⟩
      exact ⟨Fin.snoc a b, by rw [Fin.sum_univ_castSucc]; simp [Nat.add_mod]⟩
    · rintro ⟨a, rfl⟩
      rw [Fin.sum_univ_castSucc]
      exact ⟨(∑ i : Fin t, q ^ a (Fin.castSucc i)) % e, ih.mpr ⟨a ∘ Fin.castSucc, rfl⟩,
        q ^ a (Fin.last t) % e, (hpows _).mpr ⟨a (Fin.last t), rfl⟩, (Nat.add_mod _ _ _).symm⟩

/-- Boolean reachability characterization of `ZMod.HasPowerZeroSum` over $\mathbb{N}$. -/
lemma hasPowerZeroSum_iff_elem_powerModReach {e q t : ℕ} :
    (if e = 0 then (t == 0 || q == 0) else (powerModReach e q t).elem 0) = true ↔
      HasPowerZeroSum e q t := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [↓reduceIte, Bool.or_eq_true, beq_iff_eq]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp only [true_or, true_iff]
      exact hasPowerZeroSum_zero 0 q
    · simp only [ht.ne', false_or]
      exact (hasPowerZeroSum_mod_zero_iff ht).symm
  · simp only [he.ne', ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq]
    rw [mem_powerModReach_iff he, hasPowerZeroSum_iff_dvd_sum]
    exact exists_congr fun _ ↦ Nat.dvd_iff_mod_eq_zero.symm

/-- Computable kernel-reducible decision procedure for `ZMod.HasPowerZeroSum` over all
$e, q, t \in \mathbb{N}$. -/
instance instDecidableHasPowerZeroSum (e q t : ℕ) : Decidable (HasPowerZeroSum e q t) :=
  decidable_of_iff _ hasPowerZeroSum_iff_elem_powerModReach

end ModularPowerReachability

section ComputableMinLength

/-- Tail-recursive search helper finding the least length $t \ge 1$ (within a given fuel bound,
defaulting to $e$ when fuel reaches $0$) whose modular reachability residue list contains $0$. -/
def minPowerZeroSumLenAux (e : ℕ) (pows : List ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => e
  | fuel + 1, t, reach =>
    if reach.elem 0 then t
    else minPowerZeroSumLenAux e pows fuel (t + 1) (stepPowerModReach e pows reach)

/-- Unfolding equation for `ZMod.minPowerZeroSumLenAux`. -/
lemma minPowerZeroSumLenAux_def (e fuel t : ℕ) (pows reach : List ℕ) :
    minPowerZeroSumLenAux e pows fuel t reach =
      Nat.rec (motive := fun _ ↦ ℕ → List ℕ → ℕ) (fun _ _ ↦ e)
        (fun _ ih s r ↦ if r.elem 0 then s else ih (s + 1) (stepPowerModReach e pows r))
        fuel t reach := by
  induction fuel generalizing t reach with
  | zero => rfl
  | succ fuel ih => simp [minPowerZeroSumLenAux, ih]

/-- Base fuel-exhaustion equation for `ZMod.minPowerZeroSumLenAux`. -/
@[simp, grind =]
lemma minPowerZeroSumLenAux_zero (e t : ℕ) (pows reach : List ℕ) :
    minPowerZeroSumLenAux e pows 0 t reach = e := rfl

/-- Step equation for `ZMod.minPowerZeroSumLenAux`. -/
@[simp, grind =]
lemma minPowerZeroSumLenAux_succ (e fuel t : ℕ) (pows reach : List ℕ) :
    minPowerZeroSumLenAux e pows (fuel + 1) t reach =
      if reach.elem 0 then t
      else minPowerZeroSumLenAux e pows fuel (t + 1) (stepPowerModReach e pows reach) :=
  rfl

/-- Computable kernel-reducible evaluator for the minimal positive vanishing power-sum length
$m(q, e)$, agreeing with `ZMod.minPowerZeroSumLen` for all $q, e \in \mathbb{N}$. -/
def computeMinPowerZeroSumLen (q e : ℕ) : ℕ :=
  if e = 0 then if q = 0 then 1 else 0
  else
    let pows := powModListAux e q (e + 1) (1 % e) []
    minPowerZeroSumLenAux e pows e 1 (stepPowerModReach e pows [0])

/-- Unfolding identity for `ZMod.computeMinPowerZeroSumLen`. -/
theorem computeMinPowerZeroSumLen_def (q e : ℕ) :
    computeMinPowerZeroSumLen q e =
      if e = 0 then if q = 0 then 1 else 0
      else
        let pows := powModListAux e q (e + 1) (1 % e) []
        minPowerZeroSumLenAux e pows e 1 (stepPowerModReach e pows [0]) :=
  rfl

private lemma minPowerZeroSumLenAux_eq {q e fuel t : ℕ} (he : 0 < e) (ht : 0 < t)
    (hft : fuel + t = e + 1) (hmin : ∀ s : ℕ, 0 < s → s < t → ¬ HasPowerZeroSum e q s) :
    minPowerZeroSumLenAux e (powModListAux e q (e + 1) (1 % e) []) fuel t
        (powerModReach e q t) =
      minPowerZeroSumLen q e := by
  induction fuel generalizing t with
  | zero => exact False.elim (hmin e he (by omega) (hasPowerZeroSum_self e q))
  | succ fuel ih =>
    rw [minPowerZeroSumLenAux_succ]
    have hzero_iff : ((powerModReach e q t).elem 0 = true) ↔ HasPowerZeroSum e q t := by
      simpa [he.ne'] using (hasPowerZeroSum_iff_elem_powerModReach (e := e) (q := q) (t := t))
    split_ifs with helem
    · exact ((minPowerZeroSumLen_eq_iff he).mpr ⟨ht, hzero_iff.mp helem, hmin⟩).symm
    · rw [← powerModReach_succ]
      refine ih (by omega) (by omega) fun s hs hslt ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hslt) with hlt | rfl
      · exact hmin s hs hlt
      · exact fun h ↦ helem (hzero_iff.mpr h)

/-- Bridge identity showing `ZMod.computeMinPowerZeroSumLen` computes `ZMod.minPowerZeroSumLen`
for all $q, e \in \mathbb{N}$. -/
@[simp, grind =]
theorem computeMinPowerZeroSumLen_eq (q e : ℕ) :
    computeMinPowerZeroSumLen q e = minPowerZeroSumLen q e := by
  rw [computeMinPowerZeroSumLen_def]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · simp [hq.ne', minPowerZeroSumLen_pos_zero hq]
  · simp only [he.ne', ↓reduceIte]
    exact minPowerZeroSumLenAux_eq he Nat.zero_lt_one (by omega) (fun _ _ _ ↦ by omega)

/-- Kernel-reduced verification that `ZMod.computeMinPowerZeroSumLen` evaluates to $3$ at
$q = 4$ and $e = 7$. -/
theorem computeMinPowerZeroSumLen_four_seven : computeMinPowerZeroSumLen 4 7 = 3 := by
  decide

end ComputableMinLength

end ZMod
