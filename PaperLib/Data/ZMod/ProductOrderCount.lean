module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Totient

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Element Orders, Maximal-Order Enumeration, and Cross-Coprime Homomorphisms on Products of `ZMod`

This module develops exact element-order formulas, divisor-tuple totient enumerations, closed-form
maximal-order cardinalities, sharp dyadic divisibility criteria, and cross-coprime additive and
non-unital ring homomorphism diagonalizations on finite products `Π i, ZMod (m i)`:

1. **Element orders and order-`d` enumeration** (`orderOf_pi_eq_lcm`, `addOrderOf_pi_eq_lcm`,
   `orderOf_pi_eq_lcm_of_finite`, `addOrderOf_pi_eq_lcm_of_finite`, `ZMod.addOrderOf_pi_dvd_lcm`,
   `ZMod.addOrderOf_pi_one`, `ZMod.forall_addOrderOf_pi_le_iff`,
   `ZMod.card_filter_addOrderOf_pi_eq_sum_totient`, `ZMod.natCard_addOrderOf_pi_eq_sum_totient`):
   least-common-multiple order identities in finite products of groups, attainment of the exponent
   $\mathrm{lcm}_i(m_i)$ by $1 \in \prod_i \mathbb{Z}/m_i\mathbb{Z}$, and exact fiberwise totient
   product sums counting elements of additive order $d$.
2. **Prime-power and composite maximal-order counts and $2^{\omega(M)}$ divisibility**
   (`ZMod.natCard_addOrderOf_pi_prime_pow_max`, `ZMod.natCard_addOrderOf_pi_eq_lcm`,
   `ZMod.two_pow_card_primeFactors_lcm_dvd_natCard_maxAddOrder_iff`): closed-form prime-power
   maximal-order count via complementation of $p^{E - 1}$-torsion on maximal-exponent coordinates,
   Chinese remainder product formula over $p \in M.\mathrm{primeFactors}$ for
   $M = \mathrm{lcm}_i(n_i)$, and the exact criterion for $2^{\omega(M)}$ to divide the number of
   maximal-order elements of $\prod_i \mathbb{Z}/n_i\mathbb{Z}$.
3. **Cross-coprime homomorphism diagonalization and concrete examples**
   (`ZMod.piAddMonoidHomEquivOfCrossCoprime`, `ZMod.surjective_iff_of_crossCoprime`,
   `ZMod.piNonUnitalRingHomEquivOfCrossCoprime`, `ZMod.natCard_maxAddOrder_six_six`,
   `ZMod.natCard_maxAddOrder_two_six`): coordinatewise splitting of additive and non-unital ring
   homomorphisms $\prod_i \mathbb{Z}/m_i\mathbb{Z} \to \prod_i \mathbb{Z}/n_i\mathbb{Z}$ when
   $\gcd(m_i, n_j) = 1$ for $i \ne j$, coordinatewise surjectivity equivalence, and concrete
   evaluations on $\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ ($24$ elements of order
   $6$, divisible by $2^2$) versus $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ ($6$
   elements of order $6$, not divisible by $2^2$).

## Main declarations

- `orderOf_pi_eq_lcm`, `addOrderOf_pi_eq_lcm`, `orderOf_pi_eq_lcm_of_finite`,
  `addOrderOf_pi_eq_lcm_of_finite`: element order in a finite product of groups equals the least
  common multiple of coordinate orders.
- `ZMod.addOrderOf_pi_dvd_lcm`, `ZMod.addOrderOf_pi_one`, `ZMod.forall_addOrderOf_pi_le_iff`:
  divisibility into $\mathrm{lcm}_i(m_i)$, order of $1$, and characterization of maximal-order
  elements in $\prod_i \mathbb{Z}/m_i\mathbb{Z}$.
- `ZMod.card_filter_addOrderOf_pi_eq_sum_totient`, `ZMod.natCard_addOrderOf_pi_eq_sum_totient`:
  number of elements of additive order $d$ in $\prod_i \mathbb{Z}/m_i\mathbb{Z}$ as a divisor-tuple
  sum of Euler totient products.
- `ZMod.natCard_addOrderOf_pi_prime_pow_max`, `ZMod.natCard_addOrderOf_pi_eq_lcm`: closed-form
  number of maximal-order elements in prime-power and general finite products of `ZMod`.
- `ZMod.two_pow_card_primeFactors_lcm_dvd_natCard_maxAddOrder_iff`: sharp necessary and sufficient
  condition for $2^{\omega(\mathrm{lcm}_i(n_i))}$ to divide the maximal-order element count.
- `ZMod.piAddMonoidHomEquivOfCrossCoprime`,
  `ZMod.piAddMonoidHomEquivOfCrossCoprime_symm_apply`,
  `ZMod.piAddMonoidHomEquivOfCrossCoprime_apply_single`,
  `ZMod.piAddMonoidHomEquivOfCrossCoprime_apply_coord`,
  `ZMod.surjective_iff_of_crossCoprime`,
  `ZMod.piNonUnitalRingHomEquivOfCrossCoprime`,
  `ZMod.piNonUnitalRingHomEquivOfCrossCoprime_symm_apply`,
  `ZMod.piNonUnitalRingHomEquivOfCrossCoprime_apply_single`: cross-coprime diagonalization of
  additive and non-unital ring homomorphisms and coordinatewise surjectivity criterion.
- `ZMod.natCard_maxAddOrder_six_six`, `ZMod.natCard_maxAddOrder_two_six`,
  `ZMod.two_pow_dvd_natCard_maxAddOrder_six_six`,
  `ZMod.not_two_pow_dvd_natCard_maxAddOrder_two_six`: concrete examples illustrating the
  $2^{\omega(\mathrm{lcm}_i(n_i))}$ divisibility criterion.
-/

public section

open Finset

section PiOrderOf

/-- In a finite product of groups `Π i, G i`, if every coordinate `x i` has finite multiplicative
order, then the multiplicative order of `x` equals `Finset.univ.lcm (fun i ↦ orderOf (x i))`. -/
@[to_additive
/-- In a finite product of additive groups `Π i, G i`, if every coordinate `x i` has finite
additive order, then the additive order of `x` equals
`Finset.univ.lcm (fun i ↦ addOrderOf (x i))`. -/]
theorem orderOf_pi_eq_lcm {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    {x : Π i, G i} (hx : ∀ i, IsOfFinOrder (x i)) :
    orderOf x = Finset.univ.lcm fun i ↦ orderOf (x i) := by
  have hpos : 0 < Finset.univ.lcm fun i ↦ orderOf (x i) :=
    Nat.pos_of_ne_zero (mt Finset.lcm_eq_zero_iff.mp fun ⟨i, _, hi⟩ ↦ (hx i).orderOf_pos.ne' hi)
  refine (orderOf_eq_iff hpos).mpr ⟨?_, fun m hm hm0 hpow ↦ hm.not_ge ?_⟩
  · ext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · refine Nat.le_of_dvd hm0 (Finset.lcm_dvd fun i _ ↦ ?_)
    rw [orderOf_dvd_iff_pow_eq_one, ← Pi.pow_apply, hpow, Pi.one_apply]

/-- In a finite product of finite groups `Π i, G i`, the multiplicative order of any tuple `x`
equals `Finset.univ.lcm (fun i ↦ orderOf (x i))`. -/
@[to_additive
/-- In a finite product of finite additive groups `Π i, G i`, the additive order of any tuple `x`
equals `Finset.univ.lcm (fun i ↦ addOrderOf (x i))`. -/]
theorem orderOf_pi_eq_lcm_of_finite {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Finite (G i)] (x : Π i, G i) :
    orderOf x = Finset.univ.lcm fun i ↦ orderOf (x i) :=
  orderOf_pi_eq_lcm fun i ↦ isOfFinOrder_of_finite (x i)

end PiOrderOf

namespace ZMod

section PiOrderAndTotientSum

/-- In a finite product `Π i, ZMod (m i)` of nonzero moduli, the additive order of every element
divides `Finset.univ.lcm m`. -/
theorem addOrderOf_pi_dvd_lcm {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (x : Π i, ZMod (m i)) : addOrderOf x ∣ Finset.univ.lcm m := by
  rw [addOrderOf_pi_eq_lcm_of_finite]
  refine Finset.lcm_dvd fun i _ ↦ ?_
  have hdvd : addOrderOf (x i) ∣ m i := by
    simpa only [ZMod.card] using addOrderOf_dvd_card (x := x i)
  exact hdvd.trans (Finset.dvd_lcm (Finset.mem_univ i))

/-- In a finite product `Π i, ZMod (m i)` of nonzero moduli, the multiplicative identity `1` has
additive order `Finset.univ.lcm m`. -/
theorem addOrderOf_pi_one {ι : Type*} [Fintype ι] (m : ι → ℕ) [∀ i, NeZero (m i)] :
    addOrderOf (1 : Π i, ZMod (m i)) = Finset.univ.lcm m := by
  rw [addOrderOf_pi_eq_lcm_of_finite]
  exact Finset.lcm_congr rfl fun i _ ↦ ZMod.addOrderOf_one (m i)

/-- An element `x : Π i, ZMod (m i)` (with `m i ≠ 0` for all `i`) attains the maximum additive
order among all elements of `Π i, ZMod (m i)` if and only if `addOrderOf x = Finset.univ.lcm m`. -/
theorem forall_addOrderOf_pi_le_iff {ι : Type*} [Fintype ι] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {x : Π i, ZMod (m i)} :
    (∀ y : Π i, ZMod (m i), addOrderOf y ≤ addOrderOf x) ↔ addOrderOf x = Finset.univ.lcm m := by
  have hpos : 0 < Finset.univ.lcm m :=
    Nat.pos_of_ne_zero (mt Finset.lcm_eq_zero_iff.mp fun ⟨i, _, hi⟩ ↦ NeZero.ne (m i) hi)
  refine ⟨fun hmax ↦ le_antisymm (Nat.le_of_dvd hpos (addOrderOf_pi_dvd_lcm x)) ?_,
    fun hx y ↦ hx ▸ Nat.le_of_dvd hpos (addOrderOf_pi_dvd_lcm y)⟩
  simpa only [addOrderOf_pi_one m] using hmax 1

/-- In `Π i, ZMod (m i)` with `m i ≠ 0` for all `i`, the number of elements of additive order `d`
equals the sum of `∏ i, (t i).totient` over divisor tuples
`t ∈ Fintype.piFinset (fun i ↦ (m i).divisors)` satisfying `Finset.univ.lcm t = d`. -/
theorem card_filter_addOrderOf_pi_eq_sum_totient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (d : ℕ) :
    #{x : Π i, ZMod (m i) | addOrderOf x = d} =
      ∑ t ∈ (Fintype.piFinset fun i ↦ (m i).divisors).filter (fun t ↦ Finset.univ.lcm t = d),
        ∏ i, (t i).totient := by
  set S := (Fintype.piFinset fun i ↦ (m i).divisors).filter (fun t ↦ Finset.univ.lcm t = d)
  have hmem : ∀ x : Π i, ZMod (m i), addOrderOf x = d → (fun i ↦ addOrderOf (x i)) ∈ S := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
      ⟨?_, NeZero.ne (m i)⟩, ?_⟩
    · simpa only [ZMod.card] using addOrderOf_dvd_card (x := x i)
    · rwa [← addOrderOf_pi_eq_lcm_of_finite]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : Π i, ZMod (m i) ↦ fun i ↦ addOrderOf (x i)) (t := S)
    (fun x hx ↦ hmem x (Finset.mem_filter.mp hx).2)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht_mem := Finset.mem_filter.mp ht
  have ht_div : ∀ i, t i ∣ m i :=
    fun i ↦ (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp ht_mem.1 i)).1
  let P : ∀ i : ι, ZMod (m i) → Prop := fun i y ↦ addOrderOf y = t i
  have hfib : #({a ∈ {x : Π i, ZMod (m i) | addOrderOf x = d} |
        (fun i ↦ addOrderOf (a i)) = t}) =
      Fintype.card {x : Π i, ZMod (m i) // ∀ i, P i (x i)} := by
    have hfilt : (Finset.filter (fun a : Π i, ZMod (m i) ↦ (fun i ↦ addOrderOf (a i)) = t)
          (Finset.filter (fun x : Π i, ZMod (m i) ↦ addOrderOf x = d) Finset.univ)) =
        Finset.filter (fun x : Π i, ZMod (m i) ↦ ∀ i, P i (x i)) Finset.univ := by
      ext x
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(by
        rw [addOrderOf_pi_eq_lcm_of_finite, ← ht_mem.2]
        exact Finset.lcm_congr rfl fun i _ ↦ h i), h⟩⟩
    rw [hfilt, Fintype.card_subtype]
  have e_t : {x : Π i, ZMod (m i) // ∀ i, P i (x i)} ≃ ∀ i, {y : ZMod (m i) // P i y} :=
    Equiv.subtypePiEquivPi
  rw [hfib, Fintype.card_congr e_t, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [P]
  rw [Fintype.card_subtype]
  exact IsAddCyclic.card_addOrderOf_eq_totient (by simpa only [ZMod.card] using ht_div i)

/-- `Nat.card` form of `ZMod.card_filter_addOrderOf_pi_eq_sum_totient`: the subtype of elements in
`Π i, ZMod (m i)` (with `m i ≠ 0` for all `i`) of additive order `d` has cardinality equal to the
sum of `∏ i, (t i).totient` over divisor tuples with `Finset.univ.lcm t = d`. -/
theorem natCard_addOrderOf_pi_eq_sum_totient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (d : ℕ) :
    Nat.card {x : Π i, ZMod (m i) // addOrderOf x = d} =
      ∑ t ∈ (Fintype.piFinset fun i ↦ (m i).divisors).filter (fun t ↦ Finset.univ.lcm t = d),
        ∏ i, (t i).totient := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_addOrderOf_pi_eq_sum_totient]

end PiOrderAndTotientSum

section MaxOrderClosedForm

/-- For any finite set `s` and nonzero-valued function `f : ι → ℕ`, the `p`-adic valuation of
`s.lcm f` equals `s.sup (fun i ↦ (f i).factorization p)`. -/
private lemma factorization_lcm_eq_sup {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) (p : ℕ) :
    (s.lcm f).factorization p = s.sup fun i ↦ (f i).factorization p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht0 : t.lcm f ≠ 0 :=
      mt Finset.lcm_eq_zero_iff.mp fun ⟨i, hi, hfi⟩ ↦ hf i (Finset.mem_insert_of_mem hi) hfi
    rw [Finset.lcm_insert, Finset.sup_insert,
      ← ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    change ((f a).lcm (t.lcm f)).factorization p = _
    rw [Nat.factorization_lcm ha0 ht0, Finsupp.sup_apply]

/-- In `ZMod (p ^ E)` for prime `p` and `1 ≤ E`, the subtype of elements annihilated by
`p ^ (E - 1)` has `Nat.card` equal to `p ^ (E - 1)`. -/
private lemma natCard_nsmul_prime_pow_pred_eq_zero {p E : ℕ} (hp : p.Prime) (hE : 1 ≤ E) :
    Nat.card {y : ZMod (p ^ E) // p ^ (E - 1) • y = 0} = p ^ (E - 1) := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have : NeZero (p ^ (E - 1)) := ⟨pow_ne_zero (E - 1) hp.ne_zero⟩
  have hpow : p ^ (E - 1) * p = p ^ E := by rw [← pow_succ, Nat.sub_add_cancel hE]
  have hval : ∀ y : ZMod (p ^ E), p ^ (E - 1) • y = 0 ↔ p ∣ y.val := by
    intro y
    rw [nsmul_eq_mul, Nat.cast_pow]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hdvd : p ^ E ∣ p ^ (E - 1) * y.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]
        exact h
      have hdvd' : p ^ (E - 1) * p ∣ p ^ (E - 1) * y.val := hpow.symm ▸ hdvd
      exact (mul_dvd_mul_iff_left (pow_ne_zero (E - 1) hp.ne_zero)).mp hdvd'
    · rw [← ZMod.natCast_zmod_val y, hk, Nat.cast_mul, ← mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul,
        hpow, ZMod.natCast_self, zero_mul]
  have hlt : ∀ z : ZMod (p ^ (E - 1)), p * z.val < p ^ E := fun z ↦ by
    rw [← hpow, mul_comm]; exact Nat.mul_lt_mul_of_pos_right z.val_lt hp.pos
  let e : ZMod (p ^ (E - 1)) ≃ {y : ZMod (p ^ E) // p ^ (E - 1) • y = 0} :=
    { toFun := fun z ↦ ⟨(p * z.val : ℕ), (hval _).mpr ⟨z.val, ZMod.val_natCast_of_lt (hlt z)⟩⟩
      invFun := fun y ↦ (y.1.val / p : ℕ)
      left_inv := fun z ↦ by
        simp only [ZMod.val_natCast_of_lt (hlt z), Nat.mul_div_cancel_left _ hp.pos,
          ZMod.natCast_zmod_val]
      right_inv := fun y ↦ by
        rcases (hval y.1).mp y.2 with ⟨k, hk⟩
        have hk_lt : k < p ^ (E - 1) := lt_of_mul_lt_mul_left
          (by have := y.1.val_lt; rwa [hk, ← hpow, mul_comm (p ^ (E - 1))] at this) hp.pos.le
        ext
        dsimp only
        rw [hk, Nat.mul_div_cancel_left _ hp.pos, ZMod.val_natCast_of_lt hk_lt, ← hk,
          ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_zmod]

/-- Closed-form count of elements of maximal additive order `p ^ (Finset.univ.sup e)` in the
prime-power product `Π i, ZMod (p ^ e i)` when `p` is prime and `1 ≤ Finset.univ.sup e`. -/
theorem natCard_addOrderOf_pi_prime_pow_max {ι : Type*} [Fintype ι] {p : ℕ} (hp : p.Prime)
    (e : ι → ℕ) (hmax : 1 ≤ Finset.univ.sup e) :
    Nat.card {x : Π i, ZMod (p ^ e i) // addOrderOf x = p ^ Finset.univ.sup e} =
      (∏ i ∈ Finset.univ.filter (fun i ↦ e i < Finset.univ.sup e), p ^ e i) *
        p ^ ((Finset.univ.sup e - 1) * #{i : ι | e i = Finset.univ.sup e}) *
        (p ^ #{i : ι | e i = Finset.univ.sup e} - 1) := by
  set E := Finset.univ.sup e with hE_def
  have hne : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have hlcm : Finset.univ.lcm (fun i ↦ p ^ e i) = p ^ E := by
    refine Nat.dvd_antisymm
      (Finset.lcm_dvd fun i _ ↦ pow_dvd_pow p (Finset.le_sup (Finset.mem_univ i))) ?_
    have hne_univ : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      have h0 : E = 0 := by
        rw [hE_def, Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sup_empty, Nat.bot_eq_zero]
      omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ e
    rw [← hE_def] at hi₀
    rw [hi₀]
    exact Finset.dvd_lcm (Finset.mem_univ i₀)
  have hord_iff : ∀ x : Π i, ZMod (p ^ e i),
      addOrderOf x = p ^ E ↔ ¬ (∀ i, e i = E → p ^ (E - 1) • x i = 0) := by
    intro x
    have hdvdE : addOrderOf x ∣ p ^ E := hlcm ▸ addOrderOf_pi_dvd_lcm x
    obtain ⟨k, hk_le, hxk⟩ := (Nat.dvd_prime_pow hp).mp hdvdE
    have hkill_iff : p ^ (E - 1) • x = 0 ↔ ∀ i, e i = E → p ^ (E - 1) • x i = 0 := by
      rw [funext_iff]
      refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
      rcases lt_or_eq_of_le (Finset.le_sup (f := e) (Finset.mem_univ i)) with hlt | heq
      · rw [Pi.smul_apply, Pi.zero_apply, ← addOrderOf_dvd_iff_nsmul_eq_zero]
        have hdvd_i : addOrderOf (x i) ∣ p ^ e i := by
          simpa only [ZMod.card] using addOrderOf_dvd_card (x := x i)
        exact hdvd_i.trans (pow_dvd_pow p (Nat.le_sub_one_of_lt hlt))
      · exact h i heq
    rw [← hkill_iff, ← addOrderOf_dvd_iff_nsmul_eq_zero, hxk,
      Nat.pow_dvd_pow_iff_le_right hp.one_lt, pow_right_inj₀ hp.pos hp.ne_one]
    omega
  classical
  set S_lt := Finset.univ.filter (fun i : ι ↦ e i < E)
  set S_eq := Finset.univ.filter (fun i : ι ↦ e i = E)
  have hunion : (Finset.univ : Finset ι) = S_lt ∪ S_eq := by
    ext i
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun hi ↦ (lt_or_eq_of_le (Finset.le_sup (f := e) hi)).imp
      (fun h ↦ ⟨hi, h⟩) (fun h ↦ ⟨hi, h⟩), fun _ ↦ Finset.mem_univ i⟩
  have hdisj : Disjoint S_lt S_eq :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ (heq ▸ hlt).false
  have hcompl : Nat.card {x : Π i, ZMod (p ^ e i) // addOrderOf x = p ^ E} +
      Nat.card {x : Π i, ZMod (p ^ e i) // ∀ i, e i = E → p ^ (E - 1) • x i = 0} =
      Nat.card (Π i, ZMod (p ^ e i)) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hord_iff), add_comm, ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl _)]
  have htotal : Nat.card (Π i, ZMod (p ^ e i)) =
      (∏ i ∈ S_lt, p ^ e i) * p ^ (E * S_eq.card) := by
    rw [Nat.card_pi]
    simp only [Nat.card_zmod]
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    calc ∏ i ∈ S_eq, p ^ e i
        = ∏ _i ∈ S_eq, p ^ E := Finset.prod_congr rfl fun i hi ↦ by
          rw [(Finset.mem_filter.mp hi).2]
      _ = (p ^ E) ^ S_eq.card := Finset.prod_const _
      _ = p ^ (E * S_eq.card) := (pow_mul p E S_eq.card).symm
  have hbad : Nat.card {x : Π i, ZMod (p ^ e i) // ∀ i, e i = E → p ^ (E - 1) • x i = 0} =
      (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card) := by
    let P : ∀ i : ι, ZMod (p ^ e i) → Prop := fun i y ↦ e i = E → p ^ (E - 1) • y = 0
    have e_bad : {x : Π i, ZMod (p ^ e i) // ∀ i, P i (x i)} ≃ ∀ i, {y : ZMod (p ^ e i) // P i y} :=
      Equiv.subtypePiEquivPi
    rw [Nat.card_congr e_bad, Nat.card_pi, hunion, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hneE : e i ≠ E := (Finset.mem_filter.mp hi).2.ne
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ h ↦ (hneE h).elim), Nat.card_zmod]
    · calc ∏ i ∈ S_eq, Nat.card {y : ZMod (p ^ e i) // P i y}
          = ∏ _i ∈ S_eq, p ^ (E - 1) := Finset.prod_congr rfl fun i hi ↦ by
            have hiE : e i = E := (Finset.mem_filter.mp hi).2
            let eqv := (ZMod.ringEquivCongr (congrArg (p ^ ·) hiE)).toAddEquiv
            have heqv : {y : ZMod (p ^ e i) // P i y} ≃
                {z : ZMod (p ^ E) // p ^ (E - 1) • z = 0} :=
              eqv.toEquiv.subtypeEquiv fun y ↦ by
                dsimp only [P]
                rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ← map_nsmul eqv,
                  map_eq_zero_iff eqv eqv.injective]
                exact ⟨fun h ↦ h hiE, fun h _ ↦ h⟩
            rw [Nat.card_congr heqv]
            exact natCard_nsmul_prime_pow_pred_eq_zero hp hmax
        _ = (p ^ (E - 1)) ^ S_eq.card := Finset.prod_const _
        _ = p ^ ((E - 1) * S_eq.card) := (pow_mul p (E - 1) S_eq.card).symm
  have hdiff : (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card) * (p ^ S_eq.card - 1) +
      (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card) =
      (∏ i ∈ S_lt, p ^ e i) * p ^ (E * S_eq.card) := by
    have h1 : 1 ≤ p ^ S_eq.card := Nat.one_le_pow S_eq.card p hp.pos
    have hexp : (E - 1) * S_eq.card + S_eq.card = E * S_eq.card := by
      simpa only [one_mul] using (Nat.add_mul (E - 1) 1 S_eq.card).symm.trans
        (by rw [Nat.sub_add_cancel hmax])
    calc (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card) * (p ^ S_eq.card - 1) +
          (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card)
        = (∏ i ∈ S_lt, p ^ e i) * p ^ ((E - 1) * S_eq.card) * (p ^ S_eq.card - 1 + 1) := by
          rw [mul_add, mul_one]
      _ = (∏ i ∈ S_lt, p ^ e i) * (p ^ ((E - 1) * S_eq.card) * p ^ S_eq.card) := by
          rw [Nat.sub_add_cancel h1, mul_assoc]
      _ = (∏ i ∈ S_lt, p ^ e i) * p ^ (E * S_eq.card) := by rw [← pow_add, hexp]
  rw [htotal, hbad] at hcompl
  exact Nat.add_right_cancel (hcompl.trans hdiff.symm)

/-- Closed-form count of elements of maximal additive order `Finset.univ.lcm n` in any finite
product `Π i, ZMod (n i)` of nonzero moduli, expressed as an Euler-style product over the prime
factors of `Finset.univ.lcm n`. -/
theorem natCard_addOrderOf_pi_eq_lcm {ι : Type*} [Fintype ι] (n : ι → ℕ)
    [∀ i, NeZero (n i)] :
    Nat.card {x : Π i, ZMod (n i) // addOrderOf x = Finset.univ.lcm n} =
      ∏ p ∈ (Finset.univ.lcm n).primeFactors,
        (∏ i ∈ Finset.univ.filter
            (fun i ↦ (n i).factorization p < (Finset.univ.lcm n).factorization p),
          p ^ (n i).factorization p) *
        p ^ (((Finset.univ.lcm n).factorization p - 1) *
          #{i : ι | (n i).factorization p = (Finset.univ.lcm n).factorization p}) *
        (p ^ #{i : ι | (n i).factorization p = (Finset.univ.lcm n).factorization p} - 1) := by
  set M := Finset.univ.lcm n with hM_def
  have hM0 : M ≠ 0 :=
    mt Finset.lcm_eq_zero_iff.mp fun ⟨i, _, hi⟩ ↦ NeZero.ne (n i) hi
  set S := M.primeFactors with hS_def
  have hprod_ni : ∀ i : ι, (∏ p : S, (p : ℕ) ^ (n i).factorization p) = n i := by
    intro i
    rw [Finset.prod_coe_sort S (fun p ↦ p ^ (n i).factorization p)]
    have hsub : (n i).primeFactors ⊆ S :=
      Nat.primeFactors_mono (Finset.dvd_lcm (Finset.mem_univ i)) hM0
    rw [← Finset.prod_subset hsub fun p hpS hpnot ↦ by
      rw [Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
        hpnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpS, hdvd,
          NeZero.ne (n i)⟩), pow_zero]]
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (NeZero.ne (n i))
  have hcop_S : ∀ i : ι,
      Pairwise (Function.onFun Nat.Coprime fun p : S ↦ (p : ℕ) ^ (n i).factorization p) :=
    fun i p q hpq ↦ Nat.Coprime.pow _ _
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
        (Nat.prime_of_mem_primeFactors q.2)).mpr (Subtype.coe_ne_coe.mpr hpq))
  let e_i : ∀ i : ι, ZMod (n i) ≃+ Π p : S, ZMod ((p : ℕ) ^ (n i).factorization p) :=
    fun i ↦ (ZMod.ringEquivCongr (hprod_ni i).symm).toAddEquiv.trans
      (ZMod.prodEquivPi _ (hcop_S i)).toAddEquiv
  let Φ : (Π i : ι, ZMod (n i)) ≃+ (Π p : S, Π i : ι, ZMod ((p : ℕ) ^ (n i).factorization p)) :=
    (AddEquiv.piCongrRight e_i).trans
      { toFun := fun f p i ↦ f i p
        invFun := fun g i p ↦ g p i
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
  have hsup_eq : ∀ p : S,
      Finset.univ.sup (fun i ↦ (n i).factorization p) = M.factorization p :=
    fun p ↦ (factorization_lcm_eq_sup Finset.univ n (fun i _ ↦ NeZero.ne (n i)) p).symm
  have hne_pow : ∀ (p : S) (i : ι), NeZero ((p : ℕ) ^ (n i).factorization p) :=
    fun p i ↦ ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hord_iff : ∀ y : Π p : S, Π i : ι, ZMod ((p : ℕ) ^ (n i).factorization p),
      addOrderOf y = M ↔ ∀ p : S, addOrderOf (y p) = (p : ℕ) ^ M.factorization p := by
    intro y
    rw [addOrderOf_pi_eq_lcm_of_finite
      (G := fun p : S ↦ Π i : ι, ZMod ((p : ℕ) ^ (n i).factorization p)) y]
    have hdvd_p : ∀ p : S, addOrderOf (y p) ∣ (p : ℕ) ^ M.factorization p := by
      intro p
      refine (addOrderOf_pi_dvd_lcm (y p)).trans ?_
      rw [← hsup_eq p]
      exact Finset.lcm_dvd fun i _ ↦
        pow_dvd_pow (p : ℕ) (Finset.le_sup (f := fun i ↦ (n i).factorization p) (Finset.mem_univ i))
    refine ⟨fun hy p ↦ ?_, fun hy ↦ ?_⟩
    · have hp_prime := Nat.prime_of_mem_primeFactors p.2
      obtain ⟨k, hk_le, hyk⟩ := (Nat.dvd_prime_pow hp_prime).mp (hdvd_p p)
      rw [hyk]
      congr 1
      refine le_antisymm hk_le ?_
      have hval := congrArg (fun m ↦ m.factorization p) hy
      rw [factorization_lcm_eq_sup Finset.univ (fun q : S ↦ addOrderOf (y q))
        (fun q _ ↦ (isOfFinAddOrder_of_finite (y q)).addOrderOf_pos.ne') p] at hval
      rw [← hval]
      refine Finset.sup_le fun q _ ↦ ?_
      by_cases hqp : q = p
      · subst hqp
        rw [hyk, hp_prime.factorization_pow, Finsupp.single_eq_same]
      · have hq_prime := Nat.prime_of_mem_primeFactors q.2
        obtain ⟨j, _, hyj⟩ := (Nat.dvd_prime_pow hq_prime).mp (hdvd_p q)
        rw [hyj, hq_prime.factorization_pow,
          Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp).symm]
        exact Nat.zero_le k
    · have hM_lcm : Finset.univ.lcm (fun p : S ↦ (p : ℕ) ^ M.factorization p) = M := by
        have hL0 : Finset.univ.lcm (fun p : S ↦ (p : ℕ) ^ M.factorization p) ≠ 0 :=
          mt Finset.lcm_eq_zero_iff.mp fun ⟨p, _, hp⟩ ↦
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero hp
        refine Nat.dvd_antisymm (Finset.lcm_dvd fun p _ ↦ Nat.ordProj_dvd M p)
          ((Nat.factorization_le_iff_dvd hM0 hL0).mp fun q ↦ ?_)
        by_cases hq : q ∈ S
        · have hle := Nat.factorization_le_iff_dvd
            (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero) hL0 |>.mpr
            (Finset.dvd_lcm (Finset.mem_univ (⟨q, hq⟩ : S))) q
          rwa [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_same] at hle
        · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
          exact Nat.zero_le _
      rw [Finset.lcm_congr rfl fun p _ ↦ hy p, hM_lcm]
  have e_sub : {x : Π i, ZMod (n i) // addOrderOf x = M} ≃
      ∀ p : S, {z : Π i, ZMod ((p : ℕ) ^ (n i).factorization p) //
        addOrderOf z = (p : ℕ) ^ M.factorization p} :=
    (Φ.toEquiv.subtypeEquiv fun x ↦ by
      rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
        ← addOrderOf_injective Φ.toAddMonoidHom Φ.injective x, hord_iff]
      rfl).trans
      Equiv.subtypePiEquivPi
  rw [Nat.card_congr e_sub, Nat.card_pi,
    Finset.prod_coe_sort S (fun p ↦
      Nat.card {z : Π i, ZMod (p ^ (n i).factorization p) // addOrderOf z = p ^ M.factorization p})]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_pos : 1 ≤ M.factorization p :=
    hp_prime.factorization_pos_of_dvd hM0 (Nat.dvd_of_mem_primeFactors hp)
  have hsup_p := hsup_eq ⟨p, hp⟩
  simpa only [hsup_p] using
    natCard_addOrderOf_pi_prime_pow_max hp_prime (fun i ↦ (n i).factorization p)
      (hsup_p.symm ▸ hp_pos)

/-- `2`-adic valuation of `p ^ k - 1` for an odd prime `p` and `1 ≤ k`: it is always at least `1`,
and equals `1` if and only if `p ≡ 3 [MOD 4]` and `Odd k`. -/
private lemma factorization_two_odd_prime_pow_sub_one {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : 1 ≤ k) :
    1 ≤ (p ^ k - 1).factorization 2 ∧
      ((p ^ k - 1).factorization 2 = 1 ↔ p ≡ 3 [MOD 4] ∧ Odd k) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hpk_odd : Odd (p ^ k) := hp_odd.pow
  have hpk_gt1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  have hsub_ne0 : p ^ k - 1 ≠ 0 := by omega
  have h2_dvd : 2 ∣ p ^ k - 1 := by
    rcases hpk_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hge1 : 1 ≤ (p ^ k - 1).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hsub_ne0 h2_dvd
  refine ⟨hge1, ?_⟩
  have heq1_iff : (p ^ k - 1).factorization 2 = 1 ↔ ¬ (4 ∣ p ^ k - 1) := by
    have h4 : 2 ^ 2 ∣ p ^ k - 1 ↔ 2 ≤ (p ^ k - 1).factorization 2 :=
      Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hsub_ne0
    norm_num at h4
    omega
  rw [heq1_iff]
  have h4_iff : 4 ∣ p ^ k - 1 ↔ (p : ZMod 4) ^ k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpk_gt1.le, Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [h4_iff]
  rcases hp_odd with ⟨c, rfl⟩
  have hmod4 : (2 * c + 1) % 4 = 1 ∨ (2 * c + 1) % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · have hpz : ((2 * c + 1 : ℕ) : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod, h1, Nat.cast_one]
    have hn3 : ¬ (2 * c + 1 ≡ 3 [MOD 4]) := by rw [Nat.ModEq]; omega
    simp [hpz, hn3]
  · have hpz : ((2 * c + 1 : ℕ) : ZMod 4) = -1 := by
      rw [← ZMod.natCast_mod, h3]
      decide
    have hy3 : 2 * c + 1 ≡ 3 [MOD 4] := by rw [Nat.ModEq]; omega
    rw [hpz]
    rcases Nat.even_or_odd k with heven | hodd
    · simp [heven.neg_one_pow, Nat.not_odd_iff_even.mpr heven]
    · simp only [hodd.neg_one_pow, hy3, hodd, and_self, iff_true]
      decide

/-- Nonvanishing and `2`-adic valuation of the maximal-order element count in a prime-power product
`Π i, ZMod (p ^ e i)` when `p` is prime and `1 ≤ Finset.univ.sup e`. -/
private lemma factorization_two_natCard_pi_prime_pow_max {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : p.Prime) (e : ι → ℕ) (hmax : 1 ≤ Finset.univ.sup e) :
    Nat.card {x : Π i, ZMod (p ^ e i) // addOrderOf x = p ^ Finset.univ.sup e} ≠ 0 ∧
      (p ≠ 2 →
        1 ≤ (Nat.card {x : Π i, ZMod (p ^ e i) //
              addOrderOf x = p ^ Finset.univ.sup e}).factorization 2 ∧
          ((Nat.card {x : Π i, ZMod (p ^ e i) //
              addOrderOf x = p ^ Finset.univ.sup e}).factorization 2 = 1 ↔
            p ≡ 3 [MOD 4] ∧ Odd #{i : ι | e i = Finset.univ.sup e})) ∧
      (p = 2 →
        (Finset.univ.sup e = 1 →
          (Nat.card {x : Π i, ZMod (p ^ e i) //
              addOrderOf x = p ^ Finset.univ.sup e}).factorization 2 = 0) ∧
        (Finset.univ.sup e ≠ 1 →
          1 ≤ (Nat.card {x : Π i, ZMod (p ^ e i) //
              addOrderOf x = p ^ Finset.univ.sup e}).factorization 2)) := by
  rw [natCard_addOrderOf_pi_prime_pow_max hp e hmax]
  set E := Finset.univ.sup e with hE_def
  set k := #{i : ι | e i = E}
  have hk_pos : 1 ≤ k := by
    have hne_univ : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [hE_def, Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sup_empty,
        Nat.bot_eq_zero] at hmax
      omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ e
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
  set AB := (∏ i ∈ Finset.univ.filter (fun i ↦ e i < E), p ^ e i) * p ^ ((E - 1) * k)
  have hAB_ne0 : AB ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hp.ne_zero)
      (pow_ne_zero _ hp.ne_zero)
  have hsub_ne0 : p ^ k - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hp.one_lt)).ne'
  have hF_ne0 : AB * (p ^ k - 1) ≠ 0 := mul_ne_zero hAB_ne0 hsub_ne0
  refine ⟨hF_ne0, fun hp2 ↦ ?_, fun hp2 ↦ ?_⟩
  · have hp_odd : Odd p := hp.odd_of_ne_two hp2
    have hAB_odd : Odd AB :=
      (Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one (fun _ _ ↦ hp_odd.pow)).mul
        hp_odd.pow
    have hAB_val : AB.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd
        ((Nat.not_even_iff_odd.mpr hAB_odd) ∘ even_iff_two_dvd.mpr)
    rw [Nat.factorization_mul hAB_ne0 hsub_ne0, Finsupp.add_apply, hAB_val, zero_add]
    exact factorization_two_odd_prime_pow_sub_one hp hp2 hk_pos
  · subst hp2
    refine ⟨fun hE1 ↦ ?_, fun hE_ne1 ↦ ?_⟩
    · have hprod1 : (∏ i ∈ Finset.univ.filter (fun i ↦ e i < E), 2 ^ e i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hlt := (Finset.mem_filter.mp hi).2
          rw [hE1] at hlt
          rw [Nat.lt_one_iff.mp hlt, pow_zero]
      have hpow1 : 2 ^ ((E - 1) * k) = 1 := by rw [hE1, Nat.sub_self, zero_mul, pow_zero]
      have hodd_sub : ¬ (2 ∣ 2 ^ k - 1) := by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hk_pos
        have := Nat.one_le_pow r 2 Nat.zero_lt_two
        rw [hr, pow_succ']
        omega
      dsimp only [AB]
      rw [hprod1, hpow1, one_mul, one_mul]
      exact Nat.factorization_eq_zero_of_not_dvd hodd_sub
    · have hexp_pos : 1 ≤ (E - 1) * k := Nat.mul_pos (by omega) hk_pos
      have h2_dvd : 2 ∣ AB * (2 ^ k - 1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _) _
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hF_ne0 h2_dvd

/-- For a function `f : α → ℕ` bounded below by `1` on `s : Finset α`, the sum `∑ a ∈ s, f a` is at
least `s.card + 1` if and only if `1 < f a` for some `a ∈ s`. -/
private lemma card_add_one_le_sum_iff {α : Type*} {s : Finset α} {f : α → ℕ}
    (hf : ∀ a ∈ s, 1 ≤ f a) :
    s.card + 1 ≤ ∑ a ∈ s, f a ↔ ∃ a ∈ s, 1 < f a := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨a₀, ha₀, hgt⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have heq : ∑ a ∈ s, f a = s.card := by
      calc ∑ a ∈ s, f a
          = ∑ _a ∈ s, 1 := Finset.sum_congr rfl fun a ha ↦ le_antisymm (hall a ha) (hf a ha)
        _ = s.card := by simp
    omega
  · calc s.card + 1
        = (∑ _a ∈ s.erase a₀, 1) + 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ha₀]
          have := Finset.card_pos.mpr ⟨a₀, ha₀⟩
          omega
      _ ≤ (∑ a ∈ s.erase a₀, f a) + f a₀ :=
          add_le_add (Finset.sum_le_sum fun a ha ↦ hf a (Finset.mem_of_mem_erase ha)) hgt
      _ = ∑ a ∈ s, f a := Finset.sum_erase_add _ _ ha₀

/-- Sharp `2 ^ ω(M)` divisibility criterion for the number of maximal-order elements in
`Π i, ZMod (n i)` (with `n i ≠ 0` for all `i` and `M = Finset.univ.lcm n`):
`2 ^ M.primeFactors.card` divides `Nat.card {x : Π i, ZMod (n i) // addOrderOf x = M}` if and only
if `M` is not of the form `2 * α` where every prime divisor `p ∣ α` satisfies `p ≡ 3 [MOD 4]` and
attains the maximal `p`-adic valuation `M.factorization p` at an odd number of indices `i`. -/
theorem two_pow_card_primeFactors_lcm_dvd_natCard_maxAddOrder_iff {ι : Type*} [Fintype ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)] :
    2 ^ (Finset.univ.lcm n).primeFactors.card ∣
        Nat.card {x : Π i, ZMod (n i) // addOrderOf x = Finset.univ.lcm n} ↔
      ¬ ∃ α, Finset.univ.lcm n = 2 * α ∧
        ∀ p, p.Prime → p ∣ α →
          p ≡ 3 [MOD 4] ∧
            Odd #{i : ι | (n i).factorization p = (Finset.univ.lcm n).factorization p} := by
  set M := Finset.univ.lcm n with hM_def
  have hM0 : M ≠ 0 :=
    mt Finset.lcm_eq_zero_iff.mp fun ⟨i, _, hi⟩ ↦ NeZero.ne (n i) hi
  set S := M.primeFactors with hS_def
  let e : ℕ → ι → ℕ := fun p i ↦ (n i).factorization p
  let G : ℕ → ℕ := fun p ↦
    Nat.card {x : Π i, ZMod (p ^ e p i) // addOrderOf x = p ^ Finset.univ.sup (e p)}
  have hsup : ∀ p, Finset.univ.sup (e p) = M.factorization p :=
    fun p ↦ (factorization_lcm_eq_sup Finset.univ n (fun i _ ↦ NeZero.ne (n i)) p).symm
  have hpos : ∀ p ∈ S, 1 ≤ Finset.univ.sup (e p) := fun p hp ↦ by
    rw [hsup p]
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hM0
      (Nat.dvd_of_mem_primeFactors hp)
  have hcard_eq : Nat.card {x : Π i, ZMod (n i) // addOrderOf x = M} = ∏ p ∈ S, G p := by
    rw [natCard_addOrderOf_pi_eq_lcm n]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have key := natCard_addOrderOf_pi_prime_pow_max (Nat.prime_of_mem_primeFactors hp) (e p)
      (hpos p hp)
    simpa only [G, e, hsup p] using key.symm
  have hG_ne0 : ∀ p ∈ S, G p ≠ 0 := fun p hp ↦
    (factorization_two_natCard_pi_prime_pow_max (Nat.prime_of_mem_primeFactors hp) (e p)
      (hpos p hp)).1
  rw [hcard_eq,
    Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Finset.prod_ne_zero_iff.mpr hG_ne0),
    Nat.factorization_prod_apply hG_ne0]
  by_cases hE2 : M.factorization 2 = 1
  · have h2_mem : 2 ∈ S := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hM0⟩
    set α := M / 2
    have hM_eq : M = 2 * α := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors h2_mem)).symm
    have hα0 : α ≠ 0 := fun h0 ↦ hM0 (by rw [hM_eq, h0, mul_zero])
    have h2_ndvd_α : ¬ (2 ∣ α) := fun ⟨c, hc⟩ ↦ by
      have h4 : 2 ^ 2 ∣ M := ⟨c, by rw [hM_eq, hc]; ring⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hM0).mp h4
      omega
    have hG2_val : (G 2).factorization 2 = 0 :=
      ((factorization_two_natCard_pi_prime_pow_max Nat.prime_two (e 2) (hpos 2 h2_mem)).2.2
        rfl).1 ((hsup 2).trans hE2)
    have hS_split : S = insert 2 α.primeFactors := by
      rw [hS_def, hM_eq, Nat.Coprime.primeFactors_mul
        (Nat.prime_two.coprime_iff_not_dvd.mpr h2_ndvd_α), Nat.prime_two.primeFactors,
        Finset.singleton_union]
    have h2_not_α : 2 ∉ α.primeFactors :=
      fun hmem ↦ h2_ndvd_α (Nat.dvd_of_mem_primeFactors hmem)
    rw [hS_split, Finset.card_insert_of_notMem h2_not_α,
      Finset.sum_insert h2_not_α, hG2_val, zero_add]
    have hmem_S : ∀ p ∈ α.primeFactors, p ∈ S := fun p hp ↦ by
      rw [hS_split]; exact Finset.mem_insert_of_mem hp
    have hp_ne2 : ∀ p ∈ α.primeFactors, p ≠ 2 := fun p hp h ↦ h2_not_α (h ▸ hp)
    have hodd_G : ∀ p ∈ α.primeFactors,
        1 ≤ (G p).factorization 2 ∧
          ((G p).factorization 2 = 1 ↔
            p ≡ 3 [MOD 4] ∧ Odd #{i : ι | (n i).factorization p = M.factorization p}) := by
      intro p hp
      simpa only [G, e, hsup p] using
        (factorization_two_natCard_pi_prime_pow_max (Nat.prime_of_mem_primeFactors hp) (e p)
          (hpos p (hmem_S p hp))).2.1 (hp_ne2 p hp)
    rw [card_add_one_le_sum_iff fun p hp ↦ (hodd_G p hp).1]
    refine ⟨fun ⟨p, hp, hgt⟩ ⟨α', hM', hall⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · cases Nat.mul_left_cancel Nat.zero_lt_two (hM'.symm.trans hM_eq)
      have heq1 := (hodd_G p hp).2.mpr
        (hall p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
      omega
    · by_contra hall
      push Not at hall
      refine hnot ⟨α, hM_eq, fun p hp_prime hp_dvd ↦ ?_⟩
      have hp_mem : p ∈ α.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, hα0⟩
      exact (hodd_G p hp_mem).2.mp (le_antisymm (hall p hp_mem) (hodd_G p hp_mem).1)
  · have hall_ge1 : ∀ p ∈ S, 1 ≤ (G p).factorization 2 := by
      intro p hp
      have hGp := factorization_two_natCard_pi_prime_pow_max
        (Nat.prime_of_mem_primeFactors hp) (e p) (hpos p hp)
      by_cases hp2 : p = 2
      · subst hp2
        exact (hGp.2.2 rfl).2 fun h1 ↦ hE2 ((hsup 2).symm.trans h1)
      · exact (hGp.2.1 hp2).1
    have hsum_ge : S.card ≤ ∑ p ∈ S, (G p).factorization 2 := by
      simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hall_ge1
    refine ⟨fun _ ⟨α, hM_eq, hall⟩ ↦ ?_, fun _ ↦ hsum_ge⟩
    have hα0 : α ≠ 0 := fun h0 ↦ hM0 (by rw [hM_eq, h0, mul_zero])
    have h2_ndvd_α : ¬ (2 ∣ α) := fun h2α ↦ by
      have h2_mod := (hall 2 Nat.prime_two h2α).1
      rw [Nat.ModEq] at h2_mod; omega
    refine hE2 ?_
    rw [hM_eq, Nat.factorization_mul two_ne_zero hα0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2_ndvd_α, add_zero]

end MaxOrderClosedForm

section CrossCoprimeHom

/-- Every additive monoid homomorphism `ZMod m →+ ZMod n` vanishes when `m` and `n` are coprime. -/
private lemma addMonoidHom_eq_zero_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n)
    (ψ : ZMod m →+ ZMod n) (a : ZMod m) : ψ a = 0 := by
  have hm : (m : ℤ) • ψ a = 0 := by
    rw [natCast_zsmul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hn : (n : ℤ) • ψ a = 0 := by
    rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hbez := Nat.gcd_eq_gcd_ab m n
  rw [hmn.gcd_eq_one, Nat.cast_one] at hbez
  calc ψ a
      = (1 : ℤ) • ψ a := (one_zsmul _).symm
    _ = ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) • ψ a := by rw [← hbez]
    _ = Nat.gcdA m n • ((m : ℤ) • ψ a) + Nat.gcdB m n • ((n : ℤ) • ψ a) := by
        rw [add_zsmul, mul_comm (m : ℤ), mul_zsmul, mul_comm (n : ℤ), mul_zsmul]
    _ = 0 := by rw [hm, hn, zsmul_zero, zsmul_zero, add_zero]

/-- Cross-coprime diagonalization of additive group homomorphisms: when `Nat.Coprime (m i) (n j)`
for all `i ≠ j`, additive homomorphisms `(Π i, ZMod (m i)) →+ (Π i, ZMod (n i))` correspond
canonically via an `AddEquiv` to families `Π i, (ZMod (m i) →+ ZMod (n i))`. -/
@[expose]
noncomputable def piAddMonoidHomEquivOfCrossCoprime {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j)) :
    ((Π i, ZMod (m i)) →+ (Π i, ZMod (n i))) ≃+ Π i, (ZMod (m i) →+ ZMod (n i)) where
  toFun φ i :=
    (Pi.evalAddMonoidHom (fun j ↦ ZMod (n j)) i).comp
      (φ.comp
        { toFun := fun a ↦ @Pi.single ι (fun j ↦ ZMod (m j)) _ (Classical.decEq ι) i a
          map_zero' := by
            ext j; dsimp only [Pi.single, Function.update]
            split_ifs with h <;> [subst h; skip] <;> rfl
          map_add' := fun a b ↦ by
            ext j; simp only [Pi.add_apply, Pi.single, Function.update]
            split_ifs with h; · subst h; rfl
            · exact (zero_add 0).symm })
  invFun g :=
    { toFun := fun x i ↦ g i (x i)
      map_zero' := by ext i; exact map_zero (g i)
      map_add' := fun x y ↦ by ext i; exact map_add (g i) (x i) (y i) }
  left_inv φ := by
    ext x i
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    let s : ∀ j, ZMod (m j) →+ Π k, ZMod (m k) := fun j ↦
      { toFun := fun a ↦ @Pi.single ι (fun k ↦ ZMod (m k)) _ (Classical.decEq ι) j a
        map_zero' := by
          ext k; dsimp only [Pi.single, Function.update]
          split_ifs with h <;> [subst h; skip] <;> rfl
        map_add' := fun a b ↦ by
          ext k; simp only [Pi.add_apply, Pi.single, Function.update]
          split_ifs with h; · subst h; rfl
          · exact (zero_add 0).symm }
    have hsum : x = ∑ j : ι, s j (x j) := by
      ext k
      rw [Finset.sum_apply]
      refine ((Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)).trans ?_).symm
      · exact @Pi.single_eq_of_ne ι (fun k ↦ ZMod (m k)) _ (Classical.decEq ι) j k hjk.symm (x j)
      · exact @Pi.single_eq_same ι (fun k ↦ ZMod (m k)) _ (Classical.decEq ι) k (x k)
    conv_rhs => rw [hsum, map_sum, Finset.sum_apply]
    change φ (s i (x i)) i = ∑ j : ι, φ (s j (x j)) i
    refine (Finset.sum_eq_single (f := fun j ↦ φ (s j (x j)) i) i (fun j _ hji ↦ ?_)
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)).symm
    let ψ : ZMod (m j) →+ ZMod (n i) :=
      (Pi.evalAddMonoidHom (fun k ↦ ZMod (n k)) i).comp (φ.comp (s j))
    exact addMonoidHom_eq_zero_of_coprime (hcop j i hji) ψ (x j)
  right_inv g := by
    ext i a
    simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    exact congrArg (g i) (@Pi.single_eq_same ι (fun j ↦ ZMod (m j)) _ (Classical.decEq ι) i a)
  map_add' _ _ := rfl

/-- The inverse of `ZMod.piAddMonoidHomEquivOfCrossCoprime` acts coordinatewise:
`(piAddMonoidHomEquivOfCrossCoprime hcop).symm g x i = g i (x i)`. -/
@[simp, grind =]
theorem piAddMonoidHomEquivOfCrossCoprime_symm_apply {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (g : Π i, (ZMod (m i) →+ ZMod (n i))) (x : Π i, ZMod (m i)) (i : ι) :
    (piAddMonoidHomEquivOfCrossCoprime hcop).symm g x i = g i (x i) :=
  rfl

/-- Evaluating the `i`-th component of `ZMod.piAddMonoidHomEquivOfCrossCoprime hcop φ` at `x i`
recovers `φ x i`. -/
theorem piAddMonoidHomEquivOfCrossCoprime_apply_coord {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (φ : (Π i, ZMod (m i)) →+ (Π i, ZMod (n i))) (x : Π i, ZMod (m i)) (i : ι) :
    piAddMonoidHomEquivOfCrossCoprime hcop φ i (x i) = φ x i := by
  rw [← piAddMonoidHomEquivOfCrossCoprime_symm_apply hcop, AddEquiv.symm_apply_apply]

/-- Evaluating the `i`-th component of `ZMod.piAddMonoidHomEquivOfCrossCoprime hcop φ` at `a`
equals `φ (Pi.single i a) i`. -/
theorem piAddMonoidHomEquivOfCrossCoprime_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → ℕ} (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (φ : (Π i, ZMod (m i)) →+ (Π i, ZMod (n i))) (i : ι) (a : ZMod (m i)) :
    piAddMonoidHomEquivOfCrossCoprime hcop φ i a = φ (Pi.single i a) i := by
  simpa only [Pi.single_eq_same] using
    piAddMonoidHomEquivOfCrossCoprime_apply_coord hcop φ (Pi.single i a) i

/-- Under the cross-coprime hypothesis `∀ i j, i ≠ j → Nat.Coprime (m i) (n j)`, an additive
homomorphism `φ : (Π i, ZMod (m i)) →+ (Π i, ZMod (n i))` is surjective if and only if each
diagonal component `piAddMonoidHomEquivOfCrossCoprime hcop φ i` is surjective. -/
theorem surjective_iff_of_crossCoprime {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (φ : (Π i, ZMod (m i)) →+ (Π i, ZMod (n i))) :
    Function.Surjective φ ↔
      ∀ i, Function.Surjective (piAddMonoidHomEquivOfCrossCoprime hcop φ i) := by
  refine ⟨fun hsurj i b ↦ ?_, fun hsurj y ↦ ?_⟩
  · classical
    obtain ⟨x, hx⟩ := hsurj (Pi.single i b)
    refine ⟨x i, ?_⟩
    rw [piAddMonoidHomEquivOfCrossCoprime_apply_coord, hx, Pi.single_eq_same]
  · choose x hx using fun i ↦ hsurj i (y i)
    refine ⟨x, funext fun i ↦ ?_⟩
    rw [← piAddMonoidHomEquivOfCrossCoprime_apply_coord hcop φ x i, hx i]

/-- Cross-coprime diagonalization of non-unital ring homomorphisms: when
`Nat.Coprime (m i) (n j)` for all `i ≠ j`, non-unital ring homomorphisms
`(Π i, ZMod (m i)) →ₙ+* (Π i, ZMod (n i))` correspond bijectively to coordinatewise families
`Π i, (ZMod (m i) →ₙ+* ZMod (n i))`. -/
@[expose]
noncomputable def piNonUnitalRingHomEquivOfCrossCoprime {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j)) :
    ((Π i, ZMod (m i)) →ₙ+* (Π i, ZMod (n i))) ≃ Π i, (ZMod (m i) →ₙ+* ZMod (n i)) where
  toFun φ i :=
    { toFun := piAddMonoidHomEquivOfCrossCoprime hcop φ.toAddMonoidHom i
      map_mul' := fun a b ↦ by
        classical
        let x : Π j, ZMod (m j) := Pi.single i a
        let y : Π j, ZMod (m j) := Pi.single i b
        have hx : x i = a := by simp [x]
        have hy : y i = b := by simp [y]
        have hxy : (x * y) i = a * b := by rw [Pi.mul_apply, hx, hy]
        rw [← hxy, piAddMonoidHomEquivOfCrossCoprime_apply_coord,
          ← hx, piAddMonoidHomEquivOfCrossCoprime_apply_coord,
          ← hy, piAddMonoidHomEquivOfCrossCoprime_apply_coord]
        exact congrFun (map_mul φ x y) i
      map_zero' := map_zero (piAddMonoidHomEquivOfCrossCoprime hcop φ.toAddMonoidHom i)
      map_add' := map_add (piAddMonoidHomEquivOfCrossCoprime hcop φ.toAddMonoidHom i) }
  invFun g :=
    { toFun := fun x i ↦ g i (x i)
      map_mul' := fun x y ↦ by ext i; exact map_mul (g i) (x i) (y i)
      map_zero' := by ext i; exact map_zero (g i)
      map_add' := fun x y ↦ by ext i; exact map_add (g i) (x i) (y i) }
  left_inv φ := by
    ext x i
    exact piAddMonoidHomEquivOfCrossCoprime_apply_coord hcop φ.toAddMonoidHom x i
  right_inv g := by
    ext i a
    change piAddMonoidHomEquivOfCrossCoprime hcop
      ((piAddMonoidHomEquivOfCrossCoprime hcop).symm fun j ↦ (g j).toAddMonoidHom) i a = g i a
    rw [AddEquiv.apply_symm_apply]
    rfl

/-- The inverse of `ZMod.piNonUnitalRingHomEquivOfCrossCoprime` acts coordinatewise:
`(piNonUnitalRingHomEquivOfCrossCoprime hcop).symm g x i = g i (x i)`. -/
@[simp, grind =]
theorem piNonUnitalRingHomEquivOfCrossCoprime_symm_apply {ι : Type*} [Fintype ι] {m n : ι → ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (g : Π i, (ZMod (m i) →ₙ+* ZMod (n i))) (x : Π i, ZMod (m i)) (i : ι) :
    (piNonUnitalRingHomEquivOfCrossCoprime hcop).symm g x i = g i (x i) :=
  rfl

/-- Evaluating the `i`-th component of `ZMod.piNonUnitalRingHomEquivOfCrossCoprime hcop φ` at `a`
equals `φ (Pi.single i a) i`. -/
theorem piNonUnitalRingHomEquivOfCrossCoprime_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m n : ι → ℕ} (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (n j))
    (φ : (Π i, ZMod (m i)) →ₙ+* (Π i, ZMod (n i))) (i : ι) (a : ZMod (m i)) :
    piNonUnitalRingHomEquivOfCrossCoprime hcop φ i a = φ (Pi.single i a) i :=
  piAddMonoidHomEquivOfCrossCoprime_apply_single hcop φ.toAddMonoidHom i a

end CrossCoprimeHom

section ConcreteExamples

private lemma primeFactors_six : (6 : ℕ).primeFactors = {2, 3} := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

private lemma factorization_six_two : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

private lemma factorization_six_three : (6 : ℕ).factorization 3 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.prime_three.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide)]

private lemma fin_two_filter_eq {p : Fin 2 → Prop} [DecidablePred p] (s : Finset (Fin 2))
    (h0 : p 0 ↔ 0 ∈ s) (h1 : p 1 ↔ 1 ∈ s) : Finset.univ.filter p = s := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simpa using h0
  · rw [Fin.eq_zero j]; simpa using h1

/-- In `Π i : Fin 2, ZMod (![6, 6] i)` (`ℤ/6ℤ × ℤ/6ℤ`), the maximal additive order is
`lcm(6, 6) = 6`, and there are `24` elements of additive order `6` (divisible by `2 ^ 2 = 4`
because the prime `3 ≡ 3 [MOD 4]` attains its maximal valuation at `2` coordinates, an even
multiplicity). -/
theorem natCard_maxAddOrder_six_six :
    Nat.card {x : Π i : Fin 2, ZMod (![6, 6] i) // addOrderOf x = 6} = 24 := by
  have : ∀ i : Fin 2, NeZero (![6, 6] i) := Fin.forall_fin_two.mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  have hlcm : Finset.univ.lcm ![6, 6] = 6 := by decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun x : Π i : Fin 2, ZMod (![6, 6] i) ↦ addOrderOf x = Finset.univ.lcm ![6, 6])
      fun x ↦ by rw [hlcm]),
    natCard_addOrderOf_pi_eq_lcm ![6, 6], hlcm, primeFactors_six, Finset.prod_pair (by decide),
    fin_two_filter_eq ∅ (by simp) (by simp), fin_two_filter_eq Finset.univ (by simp) (by simp),
    fin_two_filter_eq ∅ (by simp) (by simp), fin_two_filter_eq Finset.univ (by simp) (by simp),
    factorization_six_two, factorization_six_three]
  decide

/-- In `Π i : Fin 2, ZMod (![2, 6] i)` (`ℤ/2ℤ × ℤ/6ℤ`), the maximal additive order is
`lcm(2, 6) = 6`, and there are `6` elements of additive order `6` (not divisible by `2 ^ 2 = 4`,
realizing the exceptional case `M = 2 * 3` where `3 ≡ 3 [MOD 4]` attains its maximal valuation at
`1` coordinate, an odd multiplicity). -/
theorem natCard_maxAddOrder_two_six :
    Nat.card {x : Π i : Fin 2, ZMod (![2, 6] i) // addOrderOf x = 6} = 6 := by
  have : ∀ i : Fin 2, NeZero (![2, 6] i) := Fin.forall_fin_two.mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  have hlcm : Finset.univ.lcm ![2, 6] = 6 := by decide
  have hf22 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have hf23 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun x : Π i : Fin 2, ZMod (![2, 6] i) ↦ addOrderOf x = Finset.univ.lcm ![2, 6])
      fun x ↦ by rw [hlcm]),
    natCard_addOrderOf_pi_eq_lcm ![2, 6], hlcm, primeFactors_six, Finset.prod_pair (by decide),
    fin_two_filter_eq ∅ (by simp [hf22, factorization_six_two]) (by simp),
    fin_two_filter_eq Finset.univ (by simp [hf22, factorization_six_two]) (by simp),
    fin_two_filter_eq {0} (by simp [hf23, factorization_six_three]) (by simp),
    fin_two_filter_eq {1} (by simp [hf23, factorization_six_three]) (by simp),
    Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, hf23, factorization_six_two, factorization_six_three]
  decide

/-- Positive divisibility example on `![6, 6]`: `2 ^ ω(lcm(6, 6)) = 4` divides `24`, the number
of elements of maximal additive order in `Π i : Fin 2, ZMod (![6, 6] i)`. -/
theorem two_pow_dvd_natCard_maxAddOrder_six_six :
    2 ^ (Finset.univ.lcm ![6, 6]).primeFactors.card ∣
      Nat.card {x : Π i : Fin 2, ZMod (![6, 6] i) // addOrderOf x = Finset.univ.lcm ![6, 6]} := by
  have hlcm : Finset.univ.lcm ![6, 6] = 6 := by decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [hlcm]), natCard_maxAddOrder_six_six,
    hlcm, primeFactors_six]
  decide

/-- Negative divisibility example on `![2, 6]`: `2 ^ ω(lcm(2, 6)) = 4` does not divide `6`, the
number of elements of maximal additive order in `Π i : Fin 2, ZMod (![2, 6] i)`. -/
theorem not_two_pow_dvd_natCard_maxAddOrder_two_six :
    ¬ 2 ^ (Finset.univ.lcm ![2, 6]).primeFactors.card ∣
      Nat.card {x : Π i : Fin 2, ZMod (![2, 6] i) // addOrderOf x = Finset.univ.lcm ![2, 6]} := by
  have hlcm : Finset.univ.lcm ![2, 6] = 6 := by decide
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by rw [hlcm]), natCard_maxAddOrder_two_six,
    hlcm, primeFactors_six]
  decide

end ConcreteExamples

end ZMod
