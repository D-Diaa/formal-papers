module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.GroupTheory.PGroup

/-!
# Hall–Zassenhaus Classification of Odd $p$-Groups with a Cyclic Maximal Subgroup

For an odd prime $p$ and a finite $p$-group $G$ of order $p^n$ admitting a cyclic subgroup
$M \le G$ of index $p$, Hall and Zassenhaus classified $G$ into three mutually non-isomorphic
families:
1. the cyclic $p$-group $\mathbb{Z} / p^n \mathbb{Z}$ ($n \ge 1$);
2. the abelian split product $(\mathbb{Z} / p\mathbb{Z}) \times (\mathbb{Z} / p^{n-1}\mathbb{Z})$
   ($n \ge 2$); and
3. the modular maximal-cyclic $p$-group $\mathrm{Mod}_{p, n-3}$ ($n \ge 3$).

We organize the development into three parts:
1. **Prime-power binomial lifting arithmetic**: exact power-order and congruence equivalences for
   $(1 + c p^u)^k \equiv 1 \pmod{p^{n+u}}$ (odd prime $p$, $u \ge 1$), $(1 + 2^u)^k \equiv 1
   \pmod{2^{n+u}}$ ($u \ge 2$), $5^k \equiv 1 \pmod{2^n}$ ($n \ge 2$), the lifting identity
   $5^{2^{n-3}} = 1 + 2^{n-1}$ in $\mathbb{Z}/2^n\mathbb{Z}$ ($n \ge 3$), and the odd-prime
   order-$p$ unit lemma modulo $p^{n-1}$ ($n \ge 3$).
2. **Universal recognition for `ModularMaximalCyclicGroup p (n - 3)`**: homomorphisms
   `ModularMaximalCyclicGroup.liftHomOdd` and recognition isomorphisms
   `ModularMaximalCyclicGroup.liftMulEquivOdd` from generator relations
   $\mathrm{ord}(a) = p^{n-1}$, $b^p = 1$, $b \notin \langle a \rangle$,
   $b a b^{-1} = a^{1 + p^{n-2}}$, and $|G| = p^n$.
3. **Hall–Zassenhaus classification and witnesses**: the cyclic, abelian non-cyclic, and
   non-abelian recognition theorems preserving the cyclic index-$p$ subgroup $M$, pairwise
   non-isomorphism of the three branches, the complete iff characterization, converse existence
   lemmas, concrete order-$27$ witnesses, and non-existence of an index-$3$ cyclic subgroup in
   $(\mathbb{Z}/3\mathbb{Z})^3$.

## Main declarations

* `ZMod.one_add_mul_prime_pow_pow_eq_one_iff`, `ZMod.one_add_prime_pow_pow_eq_one_iff`,
  `Nat.one_add_prime_pow_pow_sub_one_dvd_iff`, `Nat.five_lemma_mod_odd_mul`,
  `ZMod.one_add_two_pow_pow_eq_one_iff`, `Nat.one_add_two_pow_pow_sub_one_dvd_iff`,
  `ZMod.five_pow_eq_one_iff`, `ZMod.five_pow_two_pow_sub_three`,
  `ZMod.exists_eq_one_add_mul_prime_pow_of_pow_prime_eq_one`: prime-power binomial lifting
  arithmetic and odd-prime order-$p$ unit classification.
* `ModularMaximalCyclicGroup.liftHomOdd`, `ModularMaximalCyclicGroup.liftHomOdd_mk`,
  `ModularMaximalCyclicGroup.liftHomOdd_a`, `ModularMaximalCyclicGroup.liftHomOdd_s`,
  `ModularMaximalCyclicGroup.liftHomOdd_injective`, `ModularMaximalCyclicGroup.liftMulEquivOdd`,
  `ModularMaximalCyclicGroup.liftMulEquivOdd_apply`,
  `ModularMaximalCyclicGroup.liftMulEquivOdd_a`, `ModularMaximalCyclicGroup.liftMulEquivOdd_s`,
  `ModularMaximalCyclicGroup.liftMulEquivOdd_symm_a`,
  `ModularMaximalCyclicGroup.liftMulEquivOdd_symm_b`: universal recognition for
  $\mathrm{Mod}_{p, n-3}$.
* `IsPGroup.three_le_of_card_prime_pow_not_isMulCommutative`,
  `IsPGroup.exists_mulEquiv_zmod_prime_pow`, `IsPGroup.exists_mulEquiv_prod_prime_pow`,
  `IsPGroup.nonempty_mulEquiv_modular_prime_pow`,
  `IsPGroup.not_nonempty_mulEquiv_zmod_prod`, `IsPGroup.not_nonempty_mulEquiv_zmod_modular`,
  `IsPGroup.not_nonempty_mulEquiv_prod_modular`,
  `IsPGroup.nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime`,
  `IsPGroup.exists_isCyclic_index_eq_prime_zmod`,
  `IsPGroup.exists_isCyclic_index_eq_prime_prod`,
  `IsPGroup.exists_isCyclic_index_eq_prime_modularMaximal`,
  `IsPGroup.card_prime_pow_exists_isCyclic_index_eq_prime_iff`,
  `IsPGroup.witness_zmod_twentySeven`, `IsPGroup.witness_prod_three_nine`,
  `IsPGroup.witness_modularMaximal_three_zero`,
  `IsPGroup.not_exists_isCyclic_index_eq_three_elemAbelian_three_cube`:
  Hall–Zassenhaus three-family classification, pairwise separation, converses, and witnesses.
-/

public section

open Subgroup

/-! ### 1. Prime-Power Binomial Lifting Arithmetic -/

section PrimePowerLifting

namespace ZMod

/-- **General prime-power lifting criterion**: for a prime $p$, $u \ge 1$ with $u + 2 \le p u$,
and $c \in \mathbb{N}$ not divisible by $p$, $(1 + c p^u)^k = 1$ in $\mathbb{Z}/p^{n+u}\mathbb{Z}$
if and only if $p^n \mid k$. -/
theorem one_add_mul_prime_pow_pow_eq_one_iff {p u n c k : ℕ} (hp : p.Prime) (hu : 1 ≤ u)
    (hpu : u + 2 ≤ p * u) (hc : ¬ p ∣ c) :
    (1 + (c : ZMod (p ^ (n + u))) * (p : ZMod (p ^ (n + u))) ^ u) ^ k = 1 ↔ p ^ n ∣ k := by
  have _ := hu
  have hc' : ¬ (p : ℤ) ∣ (c : ℤ) := mt Int.natCast_dvd_natCast.mp hc
  have hord := ZMod.orderOf_one_add_mul_prime_pow hp u hpu (c : ℤ) hc' n
  have hcast :
      (1 + (p : ZMod (p ^ (n + u))) ^ u * (c : ℤ) : ZMod (p ^ (n + u))) =
        1 + (c : ZMod (p ^ (n + u))) * (p : ZMod (p ^ (n + u))) ^ u := by
    push_cast; ring
  rw [hcast] at hord
  rw [← orderOf_dvd_iff_pow_eq_one, hord]

/-- **Odd prime-power lifting in `ZMod`**: for an odd prime $p$ and $u, n \ge 1$,
$(p^u + 1)^k = 1$ in $\mathbb{Z}/p^{n+u}\mathbb{Z}$ if and only if $p^n \mid k$. -/
theorem one_add_prime_pow_pow_eq_one_iff {p u n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : 1 ≤ u)
    (hn : 1 ≤ n) :
    ((p : ZMod (p ^ (n + u))) ^ u + 1) ^ k = 1 ↔ p ^ n ∣ k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hp3 : 3 ≤ p := by have hp_two := hp.two_le; omega
  have hpu : u + 2 ≤ p * u := by nlinarith
  convert one_add_mul_prime_pow_pow_eq_one_iff (n := n' + 1) (c := 1) (k := k)
    hp hu hpu hp.not_dvd_one using 2
  ring

/-- **Dyadic lifting in `ZMod`**: for $u \ge 2$ and $n \ge 1$, $(2^u + 1)^k = 1$ in
$\mathbb{Z}/2^{n+u}\mathbb{Z}$ if and only if $2^n \mid k$. -/
theorem one_add_two_pow_pow_eq_one_iff {u n k : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    ((2 : ZMod (2 ^ (n + u))) ^ u + 1) ^ k = 1 ↔ 2 ^ n ∣ k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  convert one_add_mul_prime_pow_pow_eq_one_iff (p := 2) (u := u) (n := n' + 1) (c := 1) (k := k)
    Nat.prime_two (by omega) (by omega) Nat.prime_two.not_dvd_one using 2
  ring

/-- For $n \ge 2$, $(5 : \mathbb{Z}/2^n\mathbb{Z})^k = 1$ if and only if $2^{n-2} \mid k$. -/
theorem five_pow_eq_one_iff {n k : ℕ} (hn : 2 ≤ n) :
    (5 : ZMod (2 ^ n)) ^ k = 1 ↔ 2 ^ (n - 2) ∣ k := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, ← orderOf_dvd_iff_pow_eq_one, ZMod.orderOf_five e]

private lemma five_pow_two_pow_nat (e : ℕ) :
    ∃ t : ℕ, 5 ^ (2 ^ e) = 1 + 2 ^ (e + 2) * (1 + 2 * t) := by
  induction e with
  | zero => exact ⟨0, by norm_num⟩
  | succ e ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t + 2 ^ e * (1 + 2 * t) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, ht]
    have hexp : 2 ^ (e + 3) = 2 * 2 ^ (e + 2) := by ring
    have hexp2 : (2 ^ (e + 2)) ^ 2 = 2 ^ (e + 3) * (2 ^ (e + 1)) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc (1 + 2 ^ (e + 2) * (1 + 2 * t)) ^ 2
        = 1 + 2 * 2 ^ (e + 2) * (1 + 2 * t) + (2 ^ (e + 2)) ^ 2 * (1 + 2 * t) ^ 2 := by ring
      _ = 1 + 2 ^ (e + 3) * (1 + 2 * t) + 2 ^ (e + 3) * (2 ^ (e + 1) * (1 + 2 * t) ^ 2) := by
          rw [← hexp, hexp2]; ring
      _ = 1 + 2 ^ (e + 3) * (1 + 2 * (t + 2 ^ e * (1 + 2 * t) ^ 2)) := by
          rw [show 2 ^ (e + 1) = 2 * 2 ^ e by ring]; ring

/-- For $n \ge 3$, $5^{2^{n-3}} = 1 + 2^{n-1}$ in $\mathbb{Z}/2^n\mathbb{Z}$. -/
theorem five_pow_two_pow_sub_three {n : ℕ} (hn : 3 ≤ n) :
    (5 : ZMod (2 ^ n)) ^ (2 ^ (n - 3)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 3 := ⟨n - 3, by omega⟩
  obtain ⟨t, ht⟩ := five_pow_two_pow_nat e
  have hcast := congrArg (fun m : ℕ ↦ (m : ZMod (2 ^ (e + 3)))) ht
  push_cast at hcast
  rw [Nat.add_sub_cancel, show e + 3 - 1 = e + 2 by omega, hcast]
  have hpow0 : (2 : ZMod (2 ^ (e + 3))) ^ (e + 3) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 ^ (e + 3))
  have hzero : (2 : ZMod (2 ^ (e + 3))) ^ (e + 2) * (2 * (t : ZMod (2 ^ (e + 3)))) = 0 := by
    rw [← mul_assoc, mul_comm _ (2 : ZMod (2 ^ (e + 3))), ← pow_succ',
      show e + 2 + 1 = e + 3 by omega, hpow0, zero_mul]
  calc 1 + (2 : ZMod (2 ^ (e + 3))) ^ (e + 2) * (1 + 2 * (t : ZMod (2 ^ (e + 3))))
      = 1 + (2 : ZMod (2 ^ (e + 3))) ^ (e + 2) +
          (2 : ZMod (2 ^ (e + 3))) ^ (e + 2) * (2 * (t : ZMod (2 ^ (e + 3)))) := by ring
    _ = 1 + (2 : ZMod (2 ^ (e + 3))) ^ (e + 2) := by rw [hzero, add_zero]

/-- **Odd-prime order-$p$ unit lemma modulo $p^{n-1}$**: for an odd prime $p$ and $n \ge 3$, every
nontrivial unit $u \in (\mathbb{Z}/p^{n-1}\mathbb{Z})^\times$ satisfying $u^p = 1$ has the form
$u = 1 + c p^{n-2}$ for some $c \in \mathbb{N}$ with $1 \le c < p$. -/
theorem exists_eq_one_add_mul_prime_pow_of_pow_prime_eq_one {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hn : 3 ≤ n) {u : (ZMod (p ^ (n - 1)))ˣ} (hu : u ^ p = 1) (hu1 : u ≠ 1) :
    ∃ c : ℕ, 1 ≤ c ∧ c < p ∧
      (u : ZMod (p ^ (n - 1))) =
        1 + (c : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ (n - 2) := by
  have instFact : Fact p.Prime := ⟨hp⟩
  have hpn1_gt1 : 1 < p ^ (n - 1) := Nat.one_lt_pow (by omega) hp.one_lt
  have instNeZero : NeZero (p ^ (n - 1)) := ⟨by omega⟩
  set x : ℕ := (u : ZMod (p ^ (n - 1))).val with hx_def
  have hx_lt : x < p ^ (n - 1) := ZMod.val_lt _
  have hx_ne1 : x ≠ 1 := fun hx1 ↦ hu1 <| Units.ext <| by
    rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ (n - 1))), ← hx_def, hx1, Nat.cast_one,
      Units.val_one]
  have hup_val : (x : ZMod (p ^ (n - 1))) ^ p = 1 := by
    rw [hx_def, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hx_mod_p : (x : ZMod p) = 1 := by
    have hred := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hup_val
    simpa only [map_pow, map_natCast, map_one, ZMod.pow_card] using hred
  have hx_ge1 : 1 ≤ x := Nat.pos_of_ne_zero fun hx0 ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [hx0] using hx_mod_p.symm)
  have hp_dvd_x1 : p ∣ x - 1 := (ZMod.natCast_eq_zero_iff (x - 1) p).mp (by
    rw [Nat.cast_sub hx_ge1, Nat.cast_one, hx_mod_p, sub_self])
  have hx1_ne0 : x - 1 ≠ 0 := by omega
  obtain ⟨r, c, hpc, hrc⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx1_ne0 p hp.ne_one
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ hpc <| by
    rw [hr0, pow_zero, one_mul] at hrc; exact hrc ▸ hp_dvd_x1
  have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 ↦
    hx1_ne0 (by rwa [hc0, mul_zero] at hrc)
  have hr_lt : r < n - 1 := by
    by_contra hge
    have hdvd : p ^ (n - 1) ∣ x - 1 :=
      (Nat.pow_dvd_pow p (not_lt.mp hge)).trans (hrc ▸ dvd_mul_right (p ^ r) c)
    have hx_le := Nat.le_of_dvd (Nat.pos_of_ne_zero hx1_ne0) hdvd
    omega
  set m : ℕ := n - 1 - r
  have hm1 : 1 ≤ m := by omega
  have hmn : m + r = n - 1 := by omega
  have hp3 : 3 ≤ p := by have hp_two := hp.two_le; omega
  have hpu : r + 2 ≤ p * r := by nlinarith
  have hx_eq : x = 1 + c * p ^ r := by
    rw [show x = 1 + (x - 1) by omega, hrc, mul_comm (p ^ r) c]
  have hpow_zmod : (1 + (c : ZMod (p ^ (m + r))) * (p : ZMod (p ^ (m + r))) ^ r) ^ p = 1 := by
    rw [hmn]
    have h1 : (1 + (c : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) ^ r) =
        (x : ZMod (p ^ (n - 1))) := by rw [hx_eq]; push_cast; rfl
    exact h1 ▸ hup_val
  have hpm_dvd : p ^ m ∣ p :=
    (one_add_mul_prime_pow_pow_eq_one_iff (p := p) (u := r) (n := m) (c := c) (k := p)
      hp hr1 hpu hpc).mp hpow_zmod
  nth_rw 2 [← pow_one p] at hpm_dvd
  have hm_le1 : m ≤ 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpm_dvd
  have hr_eq : r = n - 2 := by omega
  refine ⟨c, hc_pos, ?_, ?_⟩
  · have hlt : 1 + c * p ^ (n - 2) < p * p ^ (n - 2) := by
      calc 1 + c * p ^ (n - 2) = x := by rw [← hr_eq, ← hx_eq]
        _ < p ^ (n - 1) := hx_lt
        _ = p * p ^ (n - 2) := by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    by_contra hc_ge
    have hmul := Nat.mul_le_mul_right (p ^ (n - 2)) (not_lt.mp hc_ge); omega
  · rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ (n - 1))), ← hx_def, hx_eq, hr_eq]
    push_cast; rfl

end ZMod

namespace Nat

/-- **Odd prime-power lifting congruence**: for an odd prime $p$, $u, n \ge 1$, and
$c \in \mathbb{N}$ with $p \nmid c$, $(1 + c p^u)^k \equiv 1 \pmod{p^{n+u}}$ if and only if
$p^n \mid k$. -/
theorem five_lemma_mod_odd_mul {p u n c k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : 1 ≤ u)
    (hn : 1 ≤ n) (hc : ¬ p ∣ c) :
    (1 + c * p ^ u) ^ k ≡ 1 [MOD p ^ (n + u)] ↔ p ^ n ∣ k := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hp3 : 3 ≤ p := by have hp_two := hp.two_le; omega
  have hpu : u + 2 ≤ p * u := by nlinarith
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.one_add_mul_prime_pow_pow_eq_one_iff hp hu hpu hc

/-- For an odd prime $p$ and $u, n \ge 1$, $p^{n+u} \mid (p^u + 1)^k - 1$ if and only if
$p^n \mid k$. -/
theorem one_add_prime_pow_pow_sub_one_dvd_iff {p u n k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : 1 ≤ u) (hn : 1 ≤ n) :
    p ^ (n + u) ∣ (p ^ u + 1) ^ k - 1 ↔ p ^ n ∣ k := by
  have h1le : 1 ≤ (p ^ u + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
  rw [← Nat.modEq_iff_dvd' h1le, Nat.ModEq.comm]
  simpa only [add_comm 1 (p ^ u), one_mul] using
    five_lemma_mod_odd_mul (c := 1) hp hp2 hu hn hp.not_dvd_one

/-- For $u \ge 2$ and $n \ge 1$, $2^{n+u} \mid (2^u + 1)^k - 1$ if and only if $2^n \mid k$. -/
theorem one_add_two_pow_pow_sub_one_dvd_iff {u n k : ℕ} (hu : 2 ≤ u) (hn : 1 ≤ n) :
    2 ^ (n + u) ∣ (2 ^ u + 1) ^ k - 1 ↔ 2 ^ n ∣ k := by
  have h1le : 1 ≤ (2 ^ u + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
  rw [← Nat.modEq_iff_dvd' h1le, Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact ZMod.one_add_two_pow_pow_eq_one_iff hu hn

end Nat

end PrimePowerLifting

/-! ### 2. Universal Recognition for `ModularMaximalCyclicGroup` -/

section ModularRecognition

namespace ModularMaximalCyclicGroup

private noncomputable def zmodPowerHom {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1) :
    Multiplicative (ZMod m) →* G :=
  (ZMod.lift m ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    simpa using congrArg Additive.ofMul hg⟩).toMultiplicativeLeft

private lemma zmodPowerHom_ofAdd_intCast {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1)
    (z : ℤ) : zmodPowerHom hg (Multiplicative.ofAdd (z : ZMod m)) = g ^ z := by
  let p : {f : ℤ →+ Additive G // f (m : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by simpa using congrArg Additive.ofMul hg⟩
  simpa only [zmodPowerHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
    congrArg Additive.toMul (ZMod.lift_coe m p z)

private lemma zmodPowerHom_ofAdd {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1)
    (i : ZMod m) : zmodPowerHom hg (Multiplicative.ofAdd i) = g ^ (ZMod.cast i : ℤ) := by
  simpa only [ZMod.intCast_zmod_cast] using zmodPowerHom_ofAdd_intCast hg (ZMod.cast i : ℤ)

private lemma zmodPowerHom_ofAdd_one {G : Type*} [Group G] {m : ℕ} {g : G} (hg : g ^ m = 1) :
    zmodPowerHom hg (Multiplicative.ofAdd (1 : ZMod m)) = g := by
  simpa only [Int.cast_one, zpow_one] using zmodPowerHom_ofAdd_intCast hg 1

private lemma zpow_zmod_cast_eq_of_intCast_eq {G : Type*} [Group G] {m : ℕ} {a : G}
    (ha : a ^ m = 1) {z : ℤ} {u : ZMod m} (hu : (z : ZMod m) = u) :
    a ^ (ZMod.cast u : ℤ) = a ^ z := by
  rw [zpow_eq_zpow_iff_modEq]
  apply Int.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one ha).natCast
  rw [← ZMod.intCast_eq_intCast_iff, ZMod.intCast_zmod_cast, hu]

private lemma conj_pow_nat_scale {G : Type*} [Group G] {m : ℕ} {a c : G} (ha : a ^ m = 1)
    {v : (ZMod m)ˣ} (hc : c * a * c⁻¹ = a ^ (ZMod.cast (v : ZMod m) : ℤ)) (k : ℕ) :
    c ^ k * a * (c ^ k)⁻¹ = a ^ (ZMod.cast ((v ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, inv_one, mul_one, Units.val_one]
    conv_lhs => rw [← zpow_one a]
    exact (zpow_zmod_cast_eq_of_intCast_eq ha (by simp : ((1 : ℤ) : ZMod m) = 1)).symm
  | succ k ih =>
    calc c ^ (k + 1) * a * (c ^ (k + 1))⁻¹
        = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by group
      _ = c * a ^ (ZMod.cast ((v ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) * c⁻¹ := by rw [ih]
      _ = (c * a * c⁻¹) ^ (ZMod.cast ((v ^ k : (ZMod m)ˣ) : ZMod m) : ℤ) := by rw [← conj_zpow]
      _ = a ^ ((ZMod.cast (v : ZMod m) : ℤ) *
            (ZMod.cast ((v ^ k : (ZMod m)ˣ) : ZMod m) : ℤ)) := by rw [hc, ← zpow_mul]
      _ = a ^ (ZMod.cast ((v ^ (k + 1) : (ZMod m)ˣ) : ZMod m) : ℤ) := by
            refine (zpow_zmod_cast_eq_of_intCast_eq ha ?_).symm
            push_cast
            exact (pow_succ' (v : ZMod m) k).symm

private lemma conj_zpow_scale {G : Type*} [Group G] {m : ℕ} {u : (ZMod m)ˣ} {a b : G}
    (ha : a ^ m = 1) (hconj : b * a * b⁻¹ = a ^ (ZMod.cast (u : ZMod m) : ℤ)) (z : ℤ) :
    b ^ z * a * (b ^ z)⁻¹ = a ^ (ZMod.cast ((u ^ z : (ZMod m)ˣ) : ZMod m) : ℤ) := by
  have hinv : b⁻¹ * a * (b⁻¹)⁻¹ = a ^ (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ) := by
    have h1 : a = a ^ ((ZMod.cast (u : ZMod m) : ℤ) *
        (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ)) := by
      conv_lhs => rw [← zpow_one a]
      rw [zpow_eq_zpow_iff_modEq]
      apply Int.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one ha).natCast
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      exact (Units.mul_inv u).symm
    calc b⁻¹ * a * (b⁻¹)⁻¹
        = b⁻¹ * (a ^ (ZMod.cast (u : ZMod m) : ℤ)) ^
            (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ) * (b⁻¹)⁻¹ := by
              conv_lhs => rw [h1, zpow_mul]
      _ = b⁻¹ * (b * a * b⁻¹) ^ (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ) * (b⁻¹)⁻¹ := by
            rw [hconj]
      _ = (b⁻¹ * (b * a * b⁻¹) * (b⁻¹)⁻¹) ^
            (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ) := by rw [← conj_zpow]
      _ = a ^ (ZMod.cast ((u⁻¹ : (ZMod m)ˣ) : ZMod m) : ℤ) := by
            have hbab : b⁻¹ * (b * a * b⁻¹) * (b⁻¹)⁻¹ = a := by group
            rw [hbab]
  cases z with
  | ofNat k => simpa using conj_pow_nat_scale ha hconj k
  | negSucc k => simpa [zpow_negSucc, ← inv_pow] using conj_pow_nat_scale ha hinv (k + 1)

/-- **Universal homomorphism out of `ModularMaximalCyclicGroup p (n - 3)`**: for $n \ge 3$ and
elements $a, b \in G$ satisfying $a^{p^{n-1}} = 1$, $b^p = 1$, and $b a b^{-1} = a^{1 + p^{n-2}}$,
`liftHomOdd` maps $\mathrm{Mod}_{p, n-3} \to G$ sending the canonical generators to $a$ and $b$.
-/
noncomputable def liftHomOdd {G : Type*} [Group G] {p n : ℕ} (hn : 3 ≤ n) {a b : G}
    (ha : a ^ (p ^ (n - 1)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    ModularMaximalCyclicGroup p (n - 3) →* G :=
  have hpow_eq : (n - 3) + 2 = n - 1 := by omega
  have hpow_eq' : (n - 3) + 1 = n - 2 := by omega
  have ha' : a ^ (p ^ ((n - 3) + 2)) = 1 := hpow_eq ▸ ha
  have hconj' : b * a * b⁻¹ =
      a ^ (ZMod.cast ((scaleUnit p (n - 3) : (ZMod (p ^ ((n - 3) + 2)))ˣ) :
        ZMod (p ^ ((n - 3) + 2))) : ℤ) := by
    rw [hconj]
    refine (zpow_zmod_cast_eq_of_intCast_eq ha' ?_).symm
    rw [val_scaleUnit, hpow_eq']
    push_cast; rfl
  SemidirectProduct.lift (zmodPowerHom ha') (zmodPowerHom hb) fun y ↦ by
    refine MonoidHom.ext fun x ↦ ?_
    change zmodPowerHom ha' (SplitMetacyclicGroup.action _ _ _ (scaleUnit_pow p (n - 3)) y x) =
      zmodPowerHom hb y * zmodPowerHom ha' x * (zmodPowerHom hb y)⁻¹
    let u := scaleUnit p (n - 3)
    let jz : ℤ := ZMod.cast (Multiplicative.toAdd y)
    let ix : ℤ := ZMod.cast (Multiplicative.toAdd x)
    have hconj_y : zmodPowerHom hb y * a * (zmodPowerHom hb y)⁻¹ =
        a ^ (ZMod.cast ((u ^ jz : (ZMod (p ^ ((n - 3) + 2)))ˣ) :
          ZMod (p ^ ((n - 3) + 2))) : ℤ) := by
      rw [← ofAdd_toAdd y, zmodPowerHom_ofAdd]
      exact conj_zpow_scale ha' hconj' jz
    have hright : zmodPowerHom hb y * zmodPowerHom ha' x * (zmodPowerHom hb y)⁻¹ =
        a ^ ((ZMod.cast ((u ^ jz : (ZMod (p ^ ((n - 3) + 2)))ˣ) :
          ZMod (p ^ ((n - 3) + 2))) : ℤ) * ix) := by
      rw [← ofAdd_toAdd x, zmodPowerHom_ofAdd, ← conj_zpow, hconj_y, ← zpow_mul]
    rw [hright, ← ofAdd_toAdd (SplitMetacyclicGroup.action _ _ _ (scaleUnit_pow p (n - 3)) y x),
      zmodPowerHom_ofAdd, SplitMetacyclicGroup.action_apply_toAdd]
    exact zpow_zmod_cast_eq_of_intCast_eq ha' (by simp [ix, jz, u])

/-- Evaluation of `ModularMaximalCyclicGroup.liftHomOdd` on `(x, y)`. -/
@[grind =]
theorem liftHomOdd_mk {G : Type*} [Group G] {p n : ℕ} (hn : 3 ≤ n) {a b : G}
    (ha : a ^ (p ^ (n - 1)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ))
    (x : Multiplicative (ZMod (p ^ ((n - 3) + 2)))) (y : Multiplicative (ZMod p)) :
    liftHomOdd hn ha hb hconj ⟨x, y⟩ =
      a ^ (ZMod.cast (Multiplicative.toAdd x) : ℤ) *
        b ^ (ZMod.cast (Multiplicative.toAdd y) : ℤ) := by
  have hpow_eq : (n - 3) + 2 = n - 1 := by omega
  change zmodPowerHom (hpow_eq ▸ ha) x * zmodPowerHom hb y = _
  nth_rw 1 [← ofAdd_toAdd x, ← ofAdd_toAdd y]
  rw [zmodPowerHom_ofAdd, zmodPowerHom_ofAdd]

/-- `ModularMaximalCyclicGroup.liftHomOdd` sends the base generator `a` to $a$. -/
@[simp, grind =]
theorem liftHomOdd_a {G : Type*} [Group G] {p n : ℕ} (hn : 3 ≤ n) {a b : G}
    (ha : a ^ (p ^ (n - 1)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    liftHomOdd hn ha hb hconj
        (SplitMetacyclicGroup.a (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
          (scaleUnit_pow p (n - 3))) = a := by
  rw [liftHomOdd, SplitMetacyclicGroup.a_def, SemidirectProduct.lift_inl, zmodPowerHom_ofAdd_one]

/-- `ModularMaximalCyclicGroup.liftHomOdd` sends the acting generator `s` to $b$. -/
@[simp, grind =]
theorem liftHomOdd_s {G : Type*} [Group G] {p n : ℕ} (hn : 3 ≤ n) {a b : G}
    (ha : a ^ (p ^ (n - 1)) = 1) (hb : b ^ p = 1)
    (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    liftHomOdd hn ha hb hconj
        (SplitMetacyclicGroup.s (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
          (scaleUnit_pow p (n - 3))) = b := by
  rw [liftHomOdd, SplitMetacyclicGroup.s_def, SemidirectProduct.lift_inr, zmodPowerHom_ofAdd_one]

/-- When $p$ is prime, $\mathrm{ord}(a) = p^{n-1}$, and $b \notin \langle a \rangle$,
`ModularMaximalCyclicGroup.liftHomOdd` is injective. -/
theorem liftHomOdd_injective {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a)
    (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    Function.Injective (liftHomOdd hn (hord ▸ pow_orderOf_eq_one a) hb hconj) := by
  have hpow_eq : (n - 3) + 2 = n - 1 := by omega
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have instNeZeroPow : NeZero (p ^ ((n - 3) + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [injective_iff_map_eq_one]
  rintro ⟨x, y⟩ hxy
  rw [liftHomOdd_mk] at hxy
  have hby_mem : b ^ (ZMod.cast (Multiplicative.toAdd y) : ℤ) ∈ Subgroup.zpowers a :=
    ⟨-(ZMod.cast (Multiplicative.toAdd x) : ℤ), by
      dsimp only
      rw [zpow_neg]
      exact (eq_inv_of_mul_eq_one_right hxy).symm⟩
  have hy0 : y = 1 := by
    by_contra hy_ne
    set yv : ℕ := (Multiplicative.toAdd y).val
    have hyv_pos : 0 < yv := Nat.pos_of_ne_zero fun h0 ↦
      hy_ne (Multiplicative.toAdd.injective ((ZMod.val_eq_zero _).mp h0))
    have hbyv_mem : b ^ yv ∈ Subgroup.zpowers a := by
      simpa only [ZMod.cast_eq_val, zpow_natCast] using hby_mem
    have hcop : Nat.Coprime yv p := (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hyv_pos (ZMod.val_lt _))))
    have hbez := Nat.gcd_eq_gcd_ab yv p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hb_eq : b = (b ^ yv) ^ (Nat.gcdA yv p) * (b ^ p) ^ (Nat.gcdB yv p) := by
      rw [← zpow_natCast b yv, ← zpow_natCast b p, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show (yv : ℤ) * Nat.gcdA yv p + (p : ℤ) * Nat.gcdB yv p = 1 from hbez.symm, zpow_one]
    exact hb_notMem (by rw [hb_eq, hb, one_zpow, mul_one]; exact zpow_mem hbyv_mem _)
  rw [hy0, toAdd_one, ZMod.cast_zero, zpow_zero, mul_one] at hxy
  have hdvd : (orderOf a : ℤ) ∣ (ZMod.cast (Multiplicative.toAdd x) : ℤ) :=
    orderOf_dvd_iff_zpow_eq_one.mpr hxy
  rw [hord, ← hpow_eq] at hdvd
  have hx0 : x = 1 := Multiplicative.toAdd.injective <| by
    rw [toAdd_one, ← ZMod.intCast_zmod_cast (Multiplicative.toAdd x),
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hdvd
  exact SemidirectProduct.ext hx0 hy0

/-- **Universal recognition isomorphism for `ModularMaximalCyclicGroup p (n - 3)`**: if $p$ is
prime, $n \ge 3$, $|G| = p^n$, $\mathrm{ord}(a) = p^{n-1}$, $b^p = 1$,
$b \notin \langle a \rangle$, and $b a b^{-1} = a^{1 + p^{n-2}}$, then `liftHomOdd` is a group
isomorphism $\mathrm{Mod}_{p, n-3} \simeq* G$. -/
noncomputable def liftMulEquivOdd {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    ModularMaximalCyclicGroup p (n - 3) ≃* G :=
  let instFinG : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  let instFinMod : Finite (ModularMaximalCyclicGroup p (n - 3)) :=
    ModularMaximalCyclicGroup.finite hp (n - 3)
  let φ := liftHomOdd hn (hord ▸ pow_orderOf_eq_one a) hb hconj
  have hinj : Function.Injective φ := liftHomOdd_injective hp hn hord hb hb_notMem hconj
  have hcard_eq : Nat.card (ModularMaximalCyclicGroup p (n - 3)) = Nat.card G := by
    rw [ModularMaximalCyclicGroup.nat_card, hcard, show (n - 3) + 3 = n by omega]
  MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩)

/-- Forward evaluation of `ModularMaximalCyclicGroup.liftMulEquivOdd`. -/
@[simp, grind =]
theorem liftMulEquivOdd_apply {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ))
    (x : ModularMaximalCyclicGroup p (n - 3)) :
    liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj x =
      liftHomOdd hn (hord ▸ pow_orderOf_eq_one a) hb hconj x :=
  MulEquiv.ofBijective_apply _ _ x

/-- `ModularMaximalCyclicGroup.liftMulEquivOdd` sends the canonical base generator `a` to $a$. -/
@[grind =]
theorem liftMulEquivOdd_a {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj
        (SplitMetacyclicGroup.a (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
          (scaleUnit_pow p (n - 3))) = a := by
  simp

/-- `ModularMaximalCyclicGroup.liftMulEquivOdd` sends the canonical acting generator `s` to
$b$. -/
@[grind =]
theorem liftMulEquivOdd_s {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj
        (SplitMetacyclicGroup.s (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
          (scaleUnit_pow p (n - 3))) = b := by
  simp

/-- Inverse of `ModularMaximalCyclicGroup.liftMulEquivOdd` sends $a$ back to the canonical base
generator `a`. -/
@[simp, grind =]
theorem liftMulEquivOdd_symm_a {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    (liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj).symm a =
      SplitMetacyclicGroup.a (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
        (scaleUnit_pow p (n - 3)) :=
  (liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj).symm_apply_eq.mpr
    (liftMulEquivOdd_a hp hn hcard hord hb hb_notMem hconj).symm

/-- Inverse of `ModularMaximalCyclicGroup.liftMulEquivOdd` sends $b$ back to the canonical acting
generator `s`. -/
@[simp, grind =]
theorem liftMulEquivOdd_symm_b {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (hcard : Nat.card G = p ^ n) {a b : G} (hord : orderOf a = p ^ (n - 1)) (hb : b ^ p = 1)
    (hb_notMem : b ∉ Subgroup.zpowers a) (hconj : b * a * b⁻¹ = a ^ (1 + p ^ (n - 2) : ℤ)) :
    (liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj).symm b =
      SplitMetacyclicGroup.s (p ^ ((n - 3) + 2)) p (scaleUnit p (n - 3))
        (scaleUnit_pow p (n - 3)) :=
  (liftMulEquivOdd hp hn hcard hord hb hb_notMem hconj).symm_apply_eq.mpr
    (liftMulEquivOdd_s hp hn hcard hord hb hb_notMem hconj).symm

end ModularMaximalCyclicGroup

end ModularRecognition

/-! ### 3. Hall–Zassenhaus Classification for Odd $p$-Groups with a Cyclic Maximal Subgroup -/

namespace IsPGroup

section Helpers

private lemma one_le_of_card_prime_pow_of_index_eq {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) {M : Subgroup G} (hMidx : M.index = p) :
    1 ≤ n := by
  by_contra hn0
  obtain rfl : n = 0 := by omega
  have hmul := M.card_mul_index
  rw [hMidx, hcard, pow_zero] at hmul
  have h1 : 1 ≤ Nat.card M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma natCard_subgroup_of_index_eq_prime {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) {M : Subgroup G} (hMidx : M.index = p) :
    Nat.card M = p ^ (n - 1) := by
  have hn1 := one_le_of_card_prime_pow_of_index_eq hp hcard hMidx
  have hmul := M.card_mul_index
  rw [hMidx, hcard, show p ^ n = p ^ (n - 1) * p by
    rw [← pow_succ, Nat.sub_add_cancel hn1]] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.pos hmul

private lemma normal_of_card_prime_pow_of_index_eq {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) {M : Subgroup G} (hMidx : M.index = p) :
    M.Normal := by
  have instFact : Fact p.Prime := ⟨hp⟩
  have instFinG : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have instNilp : Group.IsNilpotent G := hG.isNilpotent
  exact (hG.normal_and_index_eq_prime_of_isCoatom
    (Subgroup.isCoatom_of_index_prime (hMidx.symm ▸ hp))).1

private lemma exists_generator_of_card_eq_prime_pow_sub_one {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) {M : Subgroup G} [IsCyclic M]
    (hMidx : M.index = p) :
    ∃ a : G, M = Subgroup.zpowers a ∧ orderOf a = p ^ (n - 1) := by
  obtain ⟨⟨a, haM⟩, ha_gen⟩ := IsCyclic.exists_generator (α := M)
  have hMa : M = Subgroup.zpowers a := by
    ext x
    exact ⟨fun hx ↦ let ⟨k, hk⟩ := ha_gen ⟨x, hx⟩; ⟨k, congrArg Subtype.val hk⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ M.zpow_mem haM k⟩
  exact ⟨a, hMa, by
    rw [← Nat.card_zpowers, ← hMa]
    exact natCard_subgroup_of_index_eq_prime hp hcard hMidx⟩

private lemma not_mem_of_index_eq_prime {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) {M : Subgroup G} (hMidx : M.index = p) : ∃ x : G, x ∉ M := by
  by_contra h
  push Not at h
  have htop : M = ⊤ := (Subgroup.eq_top_iff' M).mpr h
  rw [htop, Subgroup.index_top] at hMidx
  exact hp.ne_one hMidx.symm

private lemma pow_prime_mem_of_index_eq_prime {G : Type*} [Group G] {p : ℕ}
    {M : Subgroup G} [M.Normal] (hMidx : M.index = p) (x : G) : x ^ p ∈ M := by
  rw [← QuotientGroup.eq_one_iff]
  have hq_card : Nat.card (G ⧸ M) = p := M.index_eq_card.symm.trans hMidx
  change (x : G ⧸ M) ^ p = 1
  rw [← hq_card]
  exact pow_card_eq_one'

private lemma zmodMonoidHomEquiv_symm_eq_one_iff {G : Type*} [Group G] {m : ℕ} [NeZero m]
    {g : G} (hg : g ^ m = 1) (hord : orderOf g = m) {x : Multiplicative (ZMod m)} :
    (TauCeti.zmodMonoidHomEquiv m G).symm ⟨g, hg⟩ x = 1 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_one]⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x = Multiplicative.ofAdd (k : ZMod m) := ⟨x.toAdd.val, by simp⟩
  have hgk : g ^ (k : ZMod m).val = 1 := by simpa using hx
  have hdvd : orderOf g ∣ (k : ZMod m).val := orderOf_dvd_of_pow_eq_one hgk
  rw [hord] at hdvd
  have h0 : (k : ZMod m).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt _)
  rw [← ZMod.natCast_zmod_val (k : ZMod m), h0, Nat.cast_zero, ofAdd_zero]

private lemma one_add_mul_pow_of_sq_eq_zero {R : Type*} [CommRing R] {c x : R} (hx : x ^ 2 = 0)
    (j : ℕ) : (1 + c * x) ^ j = 1 + (j : R) * c * x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (j : R) * c * x) * (1 + c * x)
        = 1 + ((j : R) + 1) * c * x + (j : R) * c ^ 2 * x ^ 2 := by ring
      _ = 1 + ((j : R) + 1) * c * x := by rw [hx, mul_zero, add_zero]

end Helpers

section ExponentBounds

private lemma two_le_of_card_prime_pow_not_isCyclic {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) : 2 ≤ n := by
  have instFact : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · rw [pow_zero] at hcard
    have instSub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact hnc inferInstance
  · rw [pow_one] at hcard
    exact hnc (isCyclic_of_prime_card (p := p) hcard)

/-- Any non-commutative group of prime-power order $p^n$ ($p$ prime) satisfies $3 \le n$. -/
theorem three_le_of_card_prime_pow_not_isMulCommutative {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card G = p ^ n) (hnc : ¬ IsMulCommutative G) : 3 ≤ n := by
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard fun _ ↦ hnc inferInstance
  by_contra hlt
  obtain rfl : n = 2 := by omega
  have instFact : Fact p.Prime := ⟨hp⟩
  have instFinG : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  exact hnc (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcard)

end ExponentBounds

section CyclicBranch

/-- **Cyclic branch of Hall–Zassenhaus**: if $G$ is a cyclic group of order $p^n$ ($p$ prime)
admitting a subgroup $M \le G$ of index $p$, then $1 \le n$ and there exists an isomorphism
$G \simeq* \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ carrying $M$ to $\langle p \rangle$.
-/
theorem exists_mulEquiv_zmod_prime_pow {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) [IsCyclic G] {M : Subgroup G} (hMidx : M.index = p) :
    1 ≤ n ∧
      ∃ e : G ≃* Multiplicative (ZMod (p ^ n)),
        M.map e.toMonoidHom = Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ n))) := by
  have hn1 := one_le_of_card_prime_pow_of_index_eq hp hcard hMidx
  have instNeZero : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have instFinG : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord_g : orderOf g = p ^ n := by
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hg, Subgroup.card_top, hcard]
  have hg_pow : g ^ (p ^ n) = 1 := hord_g ▸ pow_orderOf_eq_one g
  let φ : Multiplicative (ZMod (p ^ n)) →* G :=
    (TauCeti.zmodMonoidHomEquiv (p ^ n) G).symm ⟨g, hg_pow⟩
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun _ hx ↦
    (zmodMonoidHomEquiv_symm_eq_one_iff hg_pow hord_g).mp hx
  have hcard_eq : Nat.card (Multiplicative (ZMod (p ^ n))) = Nat.card G := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard]
  let e : G ≃* Multiplicative (ZMod (p ^ n)) :=
    (MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩)).symm
  refine ⟨hn1, e, ?_⟩
  let K : Subgroup (Multiplicative (ZMod (p ^ n))) := M.map e.toMonoidHom
  let P : Subgroup (Multiplicative (ZMod (p ^ n))) :=
    Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ n)))
  have hcardK : Nat.card K = p ^ (n - 1) := by
    rw [Subgroup.card_map_of_injective e.injective]
    exact natCard_subgroup_of_index_eq_prime hp hcard hMidx
  have hcardP : Nat.card P = p ^ (n - 1) := by
    rw [Nat.card_zpowers]
    change addOrderOf ((p : ℕ) : ZMod (p ^ n)) = p ^ (n - 1)
    rw [ZMod.addOrderOf_coe p (pow_ne_zero n hp.ne_zero),
      Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      show p ^ n = p * p ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn1],
      Nat.mul_div_cancel_left _ hp.pos]
  exact le_antisymm
    (IsCyclic.subgroup_le_iff_card_dvd.mpr (hcardK ▸ hcardP ▸ dvd_rfl))
    (IsCyclic.subgroup_le_iff_card_dvd.mpr (hcardK ▸ hcardP ▸ dvd_rfl))

end CyclicBranch

section AbelianBranch

/-- **Abelian non-cyclic branch of Hall–Zassenhaus**: if $G$ is a commutative non-cyclic group of
order $p^n$ ($p$ prime) admitting a cyclic subgroup $M \le G$ of index $p$, then $2 \le n$ and
there exists an isomorphism $G \simeq* C_p \times C_{p^{n-1}}$ carrying $M$ to the second factor.
-/
theorem exists_mulEquiv_prod_prime_pow {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ n) (hnc : ¬ IsCyclic G) {M : Subgroup G} [IsCyclic M]
    (hMidx : M.index = p) (hcomm : IsMulCommutative G) :
    2 ≤ n ∧
      ∃ e : G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))),
        M.map e.toMonoidHom =
          (⊥ : Subgroup (Multiplicative (ZMod p))).prod
            (⊤ : Subgroup (Multiplicative (ZMod (p ^ (n - 1))))) := by
  have instFact : Fact p.Prime := ⟨hp⟩
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hn2 : 2 ≤ n := two_le_of_card_prime_pow_not_isCyclic hp hcard hnc
  have instNeZeroPow : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have instFinG : Finite G :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  have instNormal : M.Normal := normal_of_card_prime_pow_of_index_eq hp hcard hMidx
  obtain ⟨a, hMa, hord_a⟩ := exists_generator_of_card_eq_prime_pow_sub_one hp hcard hMidx
  obtain ⟨x, hxM⟩ := not_mem_of_index_eq_prime hp hMidx
  obtain ⟨k, hkx⟩ := hMa ▸ pow_prime_mem_of_index_eq_prime hMidx x
  have hpdvd_k : (p : ℤ) ∣ k := by
    by_contra hndvd
    have hcop_p : Nat.Coprime k.natAbs p :=
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)).symm
    have hord_ak : orderOf (a ^ k) = p ^ (n - 1) := by
      rw [orderOf_zpow, hord_a, (hcop_p.pow_right (n - 1)).symm.gcd_eq_one, Nat.div_one]
    have hxp_ne1 : x ^ (p ^ (n - 1)) ≠ 1 := by
      rw [show n - 1 = 1 + (n - 2) by omega, pow_add, pow_one, pow_mul, ← hkx, ← zpow_natCast,
        ← zpow_mul]
      intro h1
      have h1' : (a ^ k) ^ ((p ^ (n - 2) : ℕ) : ℤ) = 1 := by rw [← zpow_mul]; exact h1
      have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr h1'
      rw [hord_ak] at hdvd
      have hdvd_nat : p ^ (n - 1) ∣ p ^ (n - 2) := Int.natCast_dvd_natCast.mp hdvd
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd_nat
      have hlt : p ^ (n - 2) < p ^ (n - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    obtain ⟨r, _, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard x)
    have hr_n : r = n := by
      by_contra hr_ne
      exact hxp_ne1 (orderOf_dvd_iff_pow_eq_one.mp (hr_eq ▸ Nat.pow_dvd_pow p (by omega)))
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hr_eq, hr_n, hcard])⟩)
  obtain ⟨t, rfl⟩ := hpdvd_k
  let b : G := x * a ^ (-t)
  have hbp : b ^ p = 1 := by
    have hcomm_ax : Commute x (a ^ (-t)) := mul_comm' x (a ^ (-t))
    rw [hcomm_ax.mul_pow, ← hkx, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      show (p : ℤ) * t + (-t) * (p : ℤ) = 0 by ring, zpow_zero]
  have hb_notMem : b ∉ M := fun hbM ↦ hxM <| by
    rw [show x = b * a ^ t by simp [b, mul_assoc]]
    exact M.mul_mem hbM (M.zpow_mem (hMa ▸ Subgroup.mem_zpowers a) t)
  have hord_b : orderOf b = p := orderOf_eq_prime hbp fun hb1 ↦ hb_notMem (hb1 ▸ M.one_mem)
  have hdisj : Subgroup.zpowers b ⊓ M = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzb, hzM⟩
    have hord_z : orderOf z ∣ p := by
      rw [← hord_b]
      exact orderOf_dvd_iff_pow_eq_one.mpr ((Subgroup.mem_zpowers_iff.mp hzb).elim fun m hm ↦ by
        rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          pow_orderOf_eq_one, one_zpow])
    rcases hp.eq_one_or_self_of_dvd _ hord_z with hz1 | hzp
    · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hz1)
    · exfalso
      have hsub_b : Subgroup.zpowers z = Subgroup.zpowers b :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzb)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, hzp, hord_b])
      exact hb_notMem (hsub_b ▸ Subgroup.zpowers_le.mpr hzM <| Subgroup.mem_zpowers b)
  let φB : Multiplicative (ZMod p) →* G := (TauCeti.zmodMonoidHomEquiv p G).symm ⟨b, hbp⟩
  let φA : Multiplicative (ZMod (p ^ (n - 1))) →* G :=
    (TauCeti.zmodMonoidHomEquiv (p ^ (n - 1)) G).symm ⟨a, hord_a ▸ pow_orderOf_eq_one a⟩
  let φ : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))) →* G :=
    { toFun := fun xy ↦ φB xy.1 * φA xy.2
      map_one' := by simp
      map_mul' := fun xy₁ xy₂ ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc φB xy₁.1 * φB xy₂.1 * (φA xy₁.2 * φA xy₂.2)
            = φB xy₁.1 * (φB xy₂.1 * φA xy₁.2) * φA xy₂.2 := by group
          _ = φB xy₁.1 * (φA xy₁.2 * φB xy₂.1) * φA xy₂.2 := by
              rw [mul_comm' (φB xy₂.1) (φA xy₁.2)]
          _ = (φB xy₁.1 * φA xy₁.2) * (φB xy₂.1 * φA xy₂.2) := by group }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨y, z⟩ hyz
    change φB y * φA z = 1 at hyz
    have hy_mem : φB y ∈ Subgroup.zpowers b := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = Multiplicative.ofAdd (k : ZMod p) := ⟨y.toAdd.val, by simp⟩
      simp [φB]
    have hz_mem : φA z ∈ M := by
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, z = Multiplicative.ofAdd (k : ZMod (p ^ (n - 1))) :=
        ⟨z.toAdd.val, by simp⟩
      simpa [φA] using hMa ▸ pow_mem (Subgroup.mem_zpowers a) _
    have hbot : φB y = 1 := Subgroup.mem_bot.mp
      (hdisj ▸ Subgroup.mem_inf.mpr ⟨hy_mem, eq_inv_of_mul_eq_one_left hyz ▸ M.inv_mem hz_mem⟩)
    have hbotA : φA z = 1 := by rwa [hbot, one_mul] at hyz
    exact Prod.ext
      ((zmodMonoidHomEquiv_symm_eq_one_iff hbp hord_b).mp hbot)
      ((zmodMonoidHomEquiv_symm_eq_one_iff (hord_a ▸ pow_orderOf_eq_one a) hord_a).mp hbotA)
  have hcard_eq :
      Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = Nat.card G := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ', Nat.sub_add_cancel (by omega), hcard]
  let eInv : Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))) ≃* G :=
    MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_eq⟩)
  let e : G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))) := eInv.symm
  refine ⟨hn2, e, ?_⟩
  have he_a : e a = (1, Multiplicative.ofAdd 1) := by
    apply eInv.injective
    rw [MulEquiv.apply_symm_apply]
    change a = φ (1, Multiplicative.ofAdd 1)
    have h1lt : 1 < p ^ (n - 1) := Nat.one_lt_pow (by omega) hp.one_lt
    simp [φ, φB, φA, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
  rw [hMa, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, he_a]
  ext ⟨u, v⟩
  simp only [Subgroup.mem_zpowers_iff, Subgroup.mem_prod, Subgroup.mem_bot, Subgroup.mem_top,
    and_true]
  refine ⟨fun ⟨m, hm⟩ ↦ (Prod.ext_iff.mp hm).1.symm.trans (by simp), ?_⟩
  rintro rfl
  refine ⟨(ZMod.cast (Multiplicative.toAdd v) : ℤ), Prod.ext (by simp) ?_⟩
  apply Multiplicative.toAdd.injective
  simp [zsmul_eq_mul]

end AbelianBranch

section NonAbelianBranch

private lemma pow_sum_geom_eq_of_conj {G : Type*} [Group G] {a b : G} {u : ℤ}
    (hconj : b * a * b⁻¹ = a ^ u) (k : ℤ) (m : ℕ) :
    (a ^ k * b) ^ m = a ^ (k * ∑ j ∈ Finset.range m, u ^ j) * b ^ m := by
  have hstep : ∀ j : ℕ, b ^ j * a ^ k * (b ^ j)⁻¹ = a ^ (k * u ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc b ^ (j + 1) * a ^ k * (b ^ (j + 1))⁻¹
          = b * (b ^ j * a ^ k * (b ^ j)⁻¹) * b⁻¹ := by group
        _ = b * a ^ (k * u ^ j) * b⁻¹ := by rw [ih]
        _ = (b * a * b⁻¹) ^ (k * u ^ j) := by rw [← conj_zpow]
        _ = a ^ (u * (k * u ^ j)) := by rw [hconj, ← zpow_mul]
        _ = a ^ (k * u ^ (j + 1)) := by congr 1; ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_range_succ, mul_add]
    calc (a ^ (k * ∑ j ∈ Finset.range m, u ^ j) * b ^ m) * (a ^ k * b)
        = a ^ (k * ∑ j ∈ Finset.range m, u ^ j) * (b ^ m * a ^ k * (b ^ m)⁻¹) * (b ^ m * b) := by
            group
      _ = a ^ (k * ∑ j ∈ Finset.range m, u ^ j) * a ^ (k * u ^ m) * b ^ (m + 1) := by
            rw [hstep m, pow_succ]
      _ = a ^ (k * ∑ j ∈ Finset.range m, u ^ j + k * u ^ m) * b ^ (m + 1) := by rw [zpow_add]

private lemma sum_geom_one_add_pow_mod {p n : ℕ} (hp2 : p ≠ 2) (hp : p.Prime) (hn : 3 ≤ n) :
    ((∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j : ℤ) : ZMod (p ^ (n - 1))) = p := by
  have hsq : ((p : ZMod (p ^ (n - 1))) ^ (n - 2)) ^ 2 = 0 := by
    rw [← pow_mul]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
  have hcast_sum :
      ((∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j : ℤ) : ZMod (p ^ (n - 1))) =
        ∑ j ∈ Finset.range p,
          (1 + (j : ZMod (p ^ (n - 1))) * (1 : ZMod (p ^ (n - 1))) *
            (p : ZMod (p ^ (n - 1))) ^ (n - 2)) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    simpa only [one_mul] using
      one_add_mul_pow_of_sq_eq_zero (c := (1 : ZMod (p ^ (n - 1)))) hsq j
  rw [hcast_sum]
  simp only [mul_one, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_mul]
  rw [show (∑ j ∈ Finset.range p, (j : ZMod (p ^ (n - 1)))) = (p.choose 2 : ℕ) by
    rw [← Nat.cast_sum, Finset.sum_range_id, Nat.choose_two_right]]
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨q, hq⟩ : p ∣ p.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hodd odd_one).two_dvd]
    exact dvd_mul_right p _
  rw [hq, Nat.cast_mul, mul_assoc, mul_comm (q : ZMod (p ^ (n - 1))), ← mul_assoc, ← pow_succ',
    show (n - 2) + 1 = n - 1 by omega, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]

private lemma isMulCommutative_of_closure_pair_eq_top {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hcomm : Commute a b) :
    IsMulCommutative G := by
  have hcomm_mem : ∀ x ∈ Subgroup.closure ({a, b} : Set G),
      ∀ y ∈ Subgroup.closure ({a, b} : Set G), Commute x y := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem u hu =>
      intro y hy
      induction hy using Subgroup.closure_induction with
      | mem v hv =>
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · rw [hu, hv]
        · rw [hu, hv]; exact hcomm
        · rw [hu, hv]; exact hcomm.symm
        · rw [hu, hv]
      | one => exact Commute.one_right u
      | mul _ _ _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
      | inv _ _ ih => exact ih.inv_right
    | one => intro y _; exact Commute.one_left y
    | mul _ _ _ _ ih₁ ih₂ => intro y hy; exact (ih₁ y hy).mul_left (ih₂ y hy)
    | inv _ _ ih => intro y hy; exact (ih y hy).inv_left
  refine ⟨⟨fun x y ↦ hcomm_mem x (hgen ▸ Subgroup.mem_top x) y (hgen ▸ Subgroup.mem_top y)⟩⟩

/-- **Non-abelian branch of Hall–Zassenhaus**: for an odd prime $p$, if $G$ is a non-commutative
group of order $p^n$ admitting a cyclic subgroup $M \le G$ of index $p$, then $3 \le n$ and there
exists an isomorphism $G \simeq* \mathrm{Mod}_{p, n-3}$ carrying $M$ to the canonical cyclic base
subgroup `SplitMetacyclicGroup.baseSubgroup`. -/
theorem nonempty_mulEquiv_modular_prime_pow {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ n) {M : Subgroup G} [IsCyclic M]
    (hMidx : M.index = p) (hnc_comm : ¬ IsMulCommutative G) :
    3 ≤ n ∧
      ∃ e : G ≃* ModularMaximalCyclicGroup p (n - 3),
        M.map e.toMonoidHom =
          SplitMetacyclicGroup.baseSubgroup (p ^ ((n - 3) + 2)) p
            (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
            (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)) := by
  have instFact : Fact p.Prime := ⟨hp⟩
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  have hn3 : 3 ≤ n := three_le_of_card_prime_pow_not_isMulCommutative hp hcard hnc_comm
  have instNeZeroPow : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have instNormal : M.Normal := normal_of_card_prime_pow_of_index_eq hp hcard hMidx
  obtain ⟨a₀, hMa₀, hord_a₀⟩ := exists_generator_of_card_eq_prime_pow_sub_one hp hcard hMidx
  obtain ⟨b₀, hb₀M⟩ := not_mem_of_index_eq_prime hp hMidx
  obtain ⟨r₀, hr₀⟩ := hMa₀ ▸ instNormal.conj_mem a₀ (hMa₀ ▸ Subgroup.mem_zpowers a₀) b₀
  have hb₀p_mem : b₀ ^ p ∈ M := pow_prime_mem_of_index_eq_prime hMidx b₀
  have hconj_pow : ∀ k : ℕ, b₀ ^ k * a₀ * (b₀ ^ k)⁻¹ = a₀ ^ (r₀ ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc b₀ ^ (k + 1) * a₀ * (b₀ ^ (k + 1))⁻¹
          = b₀ * (b₀ ^ k * a₀ * (b₀ ^ k)⁻¹) * b₀⁻¹ := by group
        _ = b₀ * a₀ ^ (r₀ ^ k) * b₀⁻¹ := by rw [ih]
        _ = (b₀ * a₀ * b₀⁻¹) ^ (r₀ ^ k) := by rw [← conj_zpow]
        _ = a₀ ^ (r₀ ^ (k + 1)) := by rw [← hr₀, ← zpow_mul, pow_succ']
  have hcomm_b₀p : b₀ ^ p * a₀ * (b₀ ^ p)⁻¹ = a₀ := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hMa₀ ▸ hb₀p_mem)
    rw [← hm]
    nth_rw 2 [← zpow_one a₀]
    rw [← zpow_neg, ← zpow_add, ← zpow_add, show m + 1 + -m = 1 by ring, zpow_one]
  have hr₀_pow : (r₀ : ZMod (p ^ (n - 1))) ^ p = 1 := by
    have hpow_eq : a₀ ^ (r₀ ^ p) = a₀ ^ (1 : ℤ) := by
      simpa only [zpow_one] using (hconj_pow p).symm.trans hcomm_b₀p
    have hdvd : (orderOf a₀ : ℤ) ∣ r₀ ^ p - 1 :=
      Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp hpow_eq).symm
    rw [hord_a₀] at hdvd
    have hz : ((r₀ ^ p - 1 : ℤ) : ZMod (p ^ (n - 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hdvd)
    push_cast at hz
    exact sub_eq_zero.mp hz
  let u₀ : (ZMod (p ^ (n - 1)))ˣ :=
    ⟨(r₀ : ZMod (p ^ (n - 1))), (r₀ : ZMod (p ^ (n - 1))) ^ (p - 1),
      by rw [← pow_succ', Nat.sub_add_cancel hp.pos, hr₀_pow],
      by rw [← pow_succ, Nat.sub_add_cancel hp.pos, hr₀_pow]⟩
  have hu₀_val : (u₀ : ZMod (p ^ (n - 1))) = r₀ := rfl
  have hu₀_pow : u₀ ^ p = 1 :=
    Units.ext (by simpa [Units.val_pow_eq_pow_val, hu₀_val] using hr₀_pow)
  have hu₀_ne1 : u₀ ≠ 1 := by
    intro hu1
    have hr1 : (r₀ : ZMod (p ^ (n - 1))) = 1 := hu₀_val.symm.trans (congrArg Units.val hu1)
    have hba_comm : b₀ * a₀ * b₀⁻¹ = a₀ := by
      rw [← hr₀]
      conv_rhs => rw [← zpow_one a₀]
      rw [zpow_eq_zpow_iff_modEq]
      apply Int.ModEq.of_dvd (by rw [hord_a₀])
      rw [← ZMod.intCast_eq_intCast_iff, hr1, Int.cast_one]
    have hcomm_ab : Commute a₀ b₀ := by
      have hmul := congrArg (· * b₀) hba_comm
      simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul; exact hmul.symm
    have hgen : Subgroup.closure ({a₀, b₀} : Set G) = ⊤ := by
      have hM_lt : M < M ⊔ Subgroup.zpowers b₀ := lt_of_le_of_ne le_sup_left fun h ↦
        hb₀M (h ▸ (le_sup_right : Subgroup.zpowers b₀ ≤ M ⊔ Subgroup.zpowers b₀)
          (Subgroup.mem_zpowers b₀))
      have hsup : M ⊔ Subgroup.zpowers b₀ = ⊤ :=
        (Subgroup.isCoatom_of_index_prime (hMidx.symm ▸ hp)).2 _ hM_lt
      rw [← hsup, hMa₀, Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure,
        ← Subgroup.closure_union, Set.singleton_union]
    exact hnc_comm (isMulCommutative_of_closure_pair_eq_top hgen hcomm_ab)
  obtain ⟨c, hc1, hcp, hu₀_eq⟩ :=
    ZMod.exists_eq_one_add_mul_prime_pow_of_pow_prime_eq_one hp hp2 hn3 hu₀_pow hu₀_ne1
  let d : ℕ := ((c : ZMod p)⁻¹).val
  have hcd_mod : (c : ZMod p) * (d : ZMod p) = 1 := by
    have hc_ne0 : (c : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt hc1 hcp
    simp [d, mul_inv_cancel₀ hc_ne0]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
    (zero_ne_one : (0 : ZMod p) ≠ 1) (by rwa [hd0, Nat.cast_zero, mul_zero] at hcd_mod)
  let b₁ : G := b₀ ^ d
  have hb₁_notMem : b₁ ∉ M := fun hb₁M ↦ by
    have hqp : (b₀ : G ⧸ M) ^ d = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hb₁M
    have hord_q : orderOf (b₀ : G ⧸ M) = p := orderOf_eq_prime
      (by rw [← M.index_eq_card.symm.trans hMidx]; exact pow_card_eq_one')
      (fun h1 ↦ hb₀M (QuotientGroup.eq_one_iff b₀ |>.mp h1))
    have hdvd := hord_q ▸ orderOf_dvd_of_pow_eq_one hqp
    have hd_lt : d < p := ZMod.val_lt _
    have hd_le := Nat.le_of_dvd hd_pos hdvd
    omega
  have hconj₁ : b₁ * a₀ * b₁⁻¹ = a₀ ^ (1 + p ^ (n - 2) : ℤ) := by
    rw [show b₁ * a₀ * b₁⁻¹ = a₀ ^ (r₀ ^ d) from hconj_pow d, zpow_eq_zpow_iff_modEq]
    apply Int.ModEq.of_dvd (by rw [hord_a₀])
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [← hu₀_val, hu₀_eq]
    have hsq : ((p : ZMod (p ^ (n - 1))) ^ (n - 2)) ^ 2 = 0 := by
      rw [← pow_mul]
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
    rw [one_add_mul_pow_of_sq_eq_zero hsq d]
    obtain ⟨q, hq⟩ : p ∣ c * d - 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by
      rw [Nat.cast_sub (Nat.mul_pos hc1 hd_pos), Nat.cast_mul, Nat.cast_one, hcd_mod, sub_self])
    have hcd_pos : 1 ≤ c * d := Nat.mul_pos hc1 hd_pos
    have hcd_nat : d * c = 1 + q * p := by rw [mul_comm d c, mul_comm q p]; omega
    have hcast_dc : (d : ZMod (p ^ (n - 1))) * (c : ZMod (p ^ (n - 1))) =
        1 + (q : ZMod (p ^ (n - 1))) * (p : ZMod (p ^ (n - 1))) := by
      exact_mod_cast congrArg (fun m : ℕ ↦ (m : ZMod (p ^ (n - 1)))) hcd_nat
    have hpow_pn1 : (p : ZMod (p ^ (n - 1))) ^ (n - 1) = 0 := by
      exact_mod_cast ZMod.natCast_self (p ^ (n - 1))
    rw [hcast_dc, add_mul, one_mul, mul_assoc, ← pow_succ', show n - 2 + 1 = n - 1 by omega,
      hpow_pn1, mul_zero, add_zero]
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp
    (hMa₀ ▸ pow_prime_mem_of_index_eq_prime hMidx b₁)
  have hpdvd_s : (p : ℤ) ∣ s := by
    have hconj_bp : b₁ * b₁ ^ p * b₁⁻¹ = b₁ ^ p := by group
    rw [← hs, ← conj_zpow, hconj₁, ← zpow_mul] at hconj_bp
    have hdvd : (orderOf a₀ : ℤ) ∣ (1 + (p : ℤ) ^ (n - 2)) * s - s :=
      Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp hconj_bp).symm
    rw [hord_a₀, show (1 + (p : ℤ) ^ (n - 2)) * s - s = (p : ℤ) ^ (n - 2) * s by ring,
      show (n - 1 : ℕ) = (n - 2) + 1 by omega, pow_succ', Int.natCast_mul, Int.natCast_pow,
      mul_comm (p : ℤ) _] at hdvd
    exact (Int.mul_dvd_mul_iff_left (pow_ne_zero (n - 2) (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
      hdvd
  obtain ⟨t, rfl⟩ := hpdvd_s
  let b : G := a₀ ^ (-t) * b₁
  have hbp : b ^ p = 1 := by
    rw [pow_sum_geom_eq_of_conj hconj₁ (-t) p, ← hs]
    have hsum_dvd : ((p ^ (n - 1) : ℕ) : ℤ) ∣
        ((∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j) - p) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sum_geom_one_add_pow_mod hp2 hp hn3,
        Int.cast_natCast, sub_self]
    have ha_pow : a₀ ^ ((-t) * ∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j) =
        a₀ ^ ((-t) * (p : ℤ)) := by
      rw [zpow_eq_zpow_iff_modEq, Int.modEq_iff_dvd, hord_a₀,
        show (-t) * (p : ℤ) - (-t) * ∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j =
          t * ((∑ j ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ j) - p) by ring]
      exact dvd_mul_of_dvd_right hsum_dvd t
    rw [ha_pow, ← zpow_add, show (-t) * (p : ℤ) + (p : ℤ) * t = 0 by ring, zpow_zero]
  have hb_notMem : b ∉ Subgroup.zpowers a₀ := fun hbM ↦ hb₁_notMem <| by
    rw [show b₁ = a₀ ^ t * b by simp [b, ← mul_assoc]]
    exact M.mul_mem (M.zpow_mem (hMa₀ ▸ Subgroup.mem_zpowers a₀) t) (hMa₀ ▸ hbM)
  have hconj : b * a₀ * b⁻¹ = a₀ ^ (1 + p ^ (n - 2) : ℤ) := by
    have hcomm_at : Commute (a₀ ^ (-t)) (a₀ ^ (1 + p ^ (n - 2) : ℤ)) :=
      (Commute.refl a₀).zpow_zpow (-t) (1 + p ^ (n - 2) : ℤ)
    calc b * a₀ * b⁻¹
        = a₀ ^ (-t) * (b₁ * a₀ * b₁⁻¹) * a₀ ^ t := by
            simp only [b, mul_inv_rev, zpow_neg, inv_inv, mul_assoc]
      _ = a₀ ^ (-t) * a₀ ^ (1 + p ^ (n - 2) : ℤ) * a₀ ^ t := by rw [hconj₁]
      _ = a₀ ^ (1 + p ^ (n - 2) : ℤ) * a₀ ^ (-t) * a₀ ^ t := by rw [hcomm_at.eq]
      _ = a₀ ^ (1 + p ^ (n - 2) : ℤ) := by
            rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  let eInv : ModularMaximalCyclicGroup p (n - 3) ≃* G :=
    ModularMaximalCyclicGroup.liftMulEquivOdd hp hn3 hcard hord_a₀ hbp hb_notMem hconj
  let e : G ≃* ModularMaximalCyclicGroup p (n - 3) := eInv.symm
  refine ⟨hn3, e, ?_⟩
  rw [hMa₀, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom,
    ModularMaximalCyclicGroup.liftMulEquivOdd_symm_a, SplitMetacyclicGroup.a_def]
  ext g
  rw [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff, SplitMetacyclicGroup.mem_baseSubgroup_iff]
  exact ⟨fun ⟨_, hi⟩ ↦ hi ▸ rfl,
    fun hg ↦ ⟨Multiplicative.toAdd g.left, SemidirectProduct.ext (by simp) hg⟩⟩

end NonAbelianBranch

section ClassificationAndWitnesses

/-- Branch 1 (`Multiplicative (ZMod (p ^ n))`) and Branch 2
(`Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))`) are non-isomorphic for every
prime $p$ and $n \ge 2$. -/
theorem not_nonempty_mulEquiv_zmod_prod {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ n)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) := by
  rintro ⟨e⟩
  have hcyc : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) :=
    isCyclic_of_surjective e e.surjective
  rw [Group.isCyclic_prod_iff] at hcyc
  have hcop := hcyc.2.2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, Nat.card_zmod] at hcop
  have hp_dvd : p ∣ Nat.gcd p (p ^ (n - 1)) :=
    Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
  rw [hcop.gcd_eq_one] at hp_dvd
  exact hp.not_dvd_one hp_dvd

/-- Branch 1 (`Multiplicative (ZMod (p ^ n))`) and Branch 3
(`ModularMaximalCyclicGroup p (n - 3)`) are non-isomorphic for every prime $p$ and
$n \in \mathbb{N}$. -/
theorem not_nonempty_mulEquiv_zmod_modular {p n : ℕ} (hp : p.Prime) :
    ¬ Nonempty (Multiplicative (ZMod (p ^ n)) ≃* ModularMaximalCyclicGroup p (n - 3)) := by
  rintro ⟨e⟩
  exact ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3)
    ⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- Branch 2 (`Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))`) and Branch 3
(`ModularMaximalCyclicGroup p (n - 3)`) are non-isomorphic for every prime $p$ and
$n \in \mathbb{N}$. -/
theorem not_nonempty_mulEquiv_prod_modular {p n : ℕ} (hp : p.Prime) :
    ¬ Nonempty ((Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ≃*
      ModularMaximalCyclicGroup p (n - 3)) := by
  rintro ⟨e⟩
  exact ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3)
    ⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- **Hall–Zassenhaus classification of finite odd-$p$-groups with a cyclic maximal subgroup**:
if $p$ is an odd prime and $G$ is a finite group of order $p^n$ admitting a cyclic subgroup $M$ of
index $p$, then $1 \le n$ and $G$ is isomorphic to **exactly one** of:
1. `Multiplicative (ZMod (p ^ n))` (preserving $M \mapsto \langle p \rangle$);
2. `Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))` ($n \ge 2$, preserving
   $M \mapsto \{1\} \times C_{p^{n-1}}$);
3. `ModularMaximalCyclicGroup p (n - 3)` ($n \ge 3$, preserving
   $M \mapsto \mathrm{baseSubgroup}$). -/
theorem nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = p ^ n) {M : Subgroup G} [IsCyclic M]
    (hMidx : M.index = p) :
    1 ≤ n ∧
      ((∃ e : G ≃* Multiplicative (ZMod (p ^ n)),
          M.map e.toMonoidHom = Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ n)))) ∨
        (2 ≤ n ∧ ∃ e : G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))),
          M.map e.toMonoidHom =
            (⊥ : Subgroup (Multiplicative (ZMod p))).prod
              (⊤ : Subgroup (Multiplicative (ZMod (p ^ (n - 1)))))) ∨
        (3 ≤ n ∧ ∃ e : G ≃* ModularMaximalCyclicGroup p (n - 3),
          M.map e.toMonoidHom =
            SplitMetacyclicGroup.baseSubgroup (p ^ ((n - 3) + 2)) p
              (ModularMaximalCyclicGroup.scaleUnit p (n - 3))
              (ModularMaximalCyclicGroup.scaleUnit_pow p (n - 3)))) ∧
      ¬ (Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
         2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∧
      ¬ (Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
         3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) ∧
      ¬ ((2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∧
         3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) := by
  have hn1 := one_le_of_card_prime_pow_of_index_eq hp hcard hMidx
  have h12 : ¬ (Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
      2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) :=
    fun ⟨⟨e₁⟩, hn2, ⟨e₂⟩⟩ ↦ not_nonempty_mulEquiv_zmod_prod hp hn2 ⟨e₁.symm.trans e₂⟩
  have h13 : ¬ (Nonempty (G ≃* Multiplicative (ZMod (p ^ n))) ∧
      3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) :=
    fun ⟨⟨e₁⟩, _, ⟨e₃⟩⟩ ↦ not_nonempty_mulEquiv_zmod_modular hp ⟨e₁.symm.trans e₃⟩
  have h23 : ¬ ((2 ≤ n ∧
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∧
      3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) :=
    fun ⟨⟨_, ⟨e₂⟩⟩, _, ⟨e₃⟩⟩ ↦ not_nonempty_mulEquiv_prod_modular hp ⟨e₂.symm.trans e₃⟩
  refine ⟨hn1, ?_, h12, h13, h23⟩
  by_cases hcyc : IsCyclic G
  · exact Or.inl (exists_mulEquiv_zmod_prime_pow hp hcard hMidx).2
  · by_cases hcomm : IsMulCommutative G
    · exact Or.inr (Or.inl (exists_mulEquiv_prod_prime_pow hp hcard hcyc hMidx hcomm))
    · exact Or.inr (Or.inr (nonempty_mulEquiv_modular_prime_pow hp hp2 hcard hMidx hcomm))

/-- For prime $p$ and $n \ge 1$, `Multiplicative (ZMod (p ^ n))` has order $p^n$, is cyclic, and
admits the index-$p$ cyclic subgroup $\langle p \rangle$. -/
theorem exists_isCyclic_index_eq_prime_zmod {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n ∧
      IsCyclic (Multiplicative (ZMod (p ^ n))) ∧
      ∃ M : Subgroup (Multiplicative (ZMod (p ^ n))), IsCyclic M ∧ M.index = p := by
  let M : Subgroup (Multiplicative (ZMod (p ^ n))) :=
    Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ n)))
  have hcard : Nat.card (Multiplicative (ZMod (p ^ n))) = p ^ n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcardM : Nat.card M = p ^ (n - 1) := by
    rw [Nat.card_zpowers]
    change addOrderOf ((p : ℕ) : ZMod (p ^ n)) = p ^ (n - 1)
    rw [ZMod.addOrderOf_coe p (pow_ne_zero n hp.ne_zero),
      Nat.gcd_eq_right (dvd_pow_self p (by omega)),
      show p ^ n = p * p ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn],
      Nat.mul_div_cancel_left _ hp.pos]
  have hMidx : M.index = p := by
    have hmul := M.card_mul_index
    rw [hcardM, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (n - 1))
      (hmul.trans (by rw [← pow_succ, Nat.sub_add_cancel hn]))
  exact ⟨hcard, inferInstance, M, inferInstance, hMidx⟩

/-- For prime $p$ and $n \ge 2$, `Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))`
has order $p^n$, is non-cyclic commutative, and admits an index-$p$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_prime_prod {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n ∧
      ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∧
      IsMulCommutative (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) ∧
      ∃ M : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))),
        IsCyclic M ∧ M.index = p := by
  have hcard :
      Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) = p ^ n := by
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hnc : ¬ IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) := by
    rw [Group.isCyclic_prod_iff]
    rintro ⟨_, _, hcop⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod] at hcop
    have hp_dvd : p ∣ Nat.gcd p (p ^ (n - 1)) :=
      Nat.dvd_gcd dvd_rfl (dvd_pow_self p (by omega))
    rw [hcop.gcd_eq_one] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  let M : Subgroup (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1)))) :=
    Subgroup.comap
      (MonoidHom.fst (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ (n - 1))))) ⊥
  let eM : M ≃* Multiplicative (ZMod (p ^ (n - 1))) :=
    { toFun := fun x ↦ x.1.2
      invFun := fun y ↦ ⟨(1, y), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hMidx : M.index = p := by
    rw [Subgroup.index_comap_of_surjective _ Prod.fst_surjective, Subgroup.index_bot,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨hcard, hnc, inferInstance, M, isCyclic_of_surjective eM.symm eM.symm.surjective, hMidx⟩

/-- For prime $p$ and $n \ge 3$, `ModularMaximalCyclicGroup p (n - 3)` has order $p^n$, is
non-commutative, and admits an index-$p$ cyclic subgroup. -/
theorem exists_isCyclic_index_eq_prime_modularMaximal {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n) :
    Nat.card (ModularMaximalCyclicGroup p (n - 3)) = p ^ n ∧
      ¬ IsMulCommutative (ModularMaximalCyclicGroup p (n - 3)) ∧
      ∃ M : Subgroup (ModularMaximalCyclicGroup p (n - 3)), IsCyclic M ∧ M.index = p :=
  ⟨by rw [ModularMaximalCyclicGroup.nat_card]; congr 1; omega,
    ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3),
    SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
    SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩

private lemma transport_cyclic_maximal_odd {G H : Type*} [Group G] [Group H] {p n : ℕ}
    (e : G ≃* H)
    (hH : Nat.card H = p ^ n ∧ ∃ M : Subgroup H, IsCyclic M ∧ M.index = p) :
    Nat.card G = p ^ n ∧ ∃ M : Subgroup G, IsCyclic M ∧ M.index = p := by
  rcases hH with ⟨hcard, M, _, hMidx⟩
  refine ⟨(Nat.card_congr e.toEquiv).trans hcard, M.comap e.toMonoidHom, ?_, ?_⟩
  · let eM : M.comap e.toMonoidHom ≃* M :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1) }
    exact isCyclic_of_surjective eM.symm eM.symm.surjective
  · rw [Subgroup.index_comap_of_surjective M e.surjective, hMidx]

/-- **Complete iff form of the Hall–Zassenhaus classification**: for an odd prime $p$, a group $G$
has order $p^n$ and possesses a cyclic subgroup of index $p$ if and only if it belongs to one of
the three canonical families. -/
theorem card_prime_pow_exists_isCyclic_index_eq_prime_iff {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (Nat.card G = p ^ n ∧ ∃ M : Subgroup G, IsCyclic M ∧ M.index = p) ↔
      (1 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod (p ^ n)))) ∨
        (2 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ (n - 1))))) ∨
        (3 ≤ n ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p (n - 3))) := by
  constructor
  · rintro ⟨hcard, M, _, hMidx⟩
    obtain ⟨hn1, ⟨e, _⟩ | ⟨hn2, e, _⟩ | ⟨hn3, e, _⟩, _⟩ :=
      nonempty_mulEquiv_of_card_prime_pow_of_index_eq_prime hp hp2 hcard hMidx
    · exact Or.inl ⟨hn1, ⟨e⟩⟩
    · exact Or.inr (Or.inl ⟨hn2, ⟨e⟩⟩)
    · exact Or.inr (Or.inr ⟨hn3, ⟨e⟩⟩)
  · rintro (⟨hn1, ⟨e⟩⟩ | ⟨hn2, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩)
    · obtain ⟨hc, _, hM⟩ := exists_isCyclic_index_eq_prime_zmod hp hn1
      exact transport_cyclic_maximal_odd e ⟨hc, hM⟩
    · obtain ⟨hc, _, _, hM⟩ := exists_isCyclic_index_eq_prime_prod hp hn2
      exact transport_cyclic_maximal_odd e ⟨hc, hM⟩
    · obtain ⟨hc, _, hM⟩ := exists_isCyclic_index_eq_prime_modularMaximal hp hn3
      exact transport_cyclic_maximal_odd e ⟨hc, hM⟩

/-- Concrete `[Nontrivial]` witness at $p = 3$, $n = 3$ for the cyclic branch:
`Multiplicative (ZMod 27)`. -/
theorem witness_zmod_twentySeven :
    Nontrivial (Multiplicative (ZMod 27)) ∧ Nat.card (Multiplicative (ZMod 27)) = 3 ^ 3 ∧
      IsCyclic (Multiplicative (ZMod 27)) ∧
      ∃ M : Subgroup (Multiplicative (ZMod 27)), IsCyclic M ∧ M.index = 3 :=
  ⟨⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩,
    exists_isCyclic_index_eq_prime_zmod (p := 3) (n := 3) (by decide) (by decide)⟩

/-- Concrete `[Nontrivial]` witness at $p = 3$, $n = 3$ for the abelian non-cyclic branch:
`Multiplicative (ZMod 3) × Multiplicative (ZMod 9)`. -/
theorem witness_prod_three_nine :
    Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 9)) ∧
      Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 9)) = 3 ^ 3 ∧
      ¬ IsCyclic (Multiplicative (ZMod 3) × Multiplicative (ZMod 9)) ∧
      IsMulCommutative (Multiplicative (ZMod 3) × Multiplicative (ZMod 9)) ∧
      ∃ M : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 9)),
        IsCyclic M ∧ M.index = 3 :=
  ⟨⟨⟨(1, 1), (Multiplicative.ofAdd 1, 1), by decide⟩⟩,
    exists_isCyclic_index_eq_prime_prod (p := 3) (n := 3) (by decide) (by decide)⟩

/-- Concrete `[Nontrivial]` witness at $p = 3$, $n = 3$ for the modular branch:
`ModularMaximalCyclicGroup 3 0`. -/
theorem witness_modularMaximal_three_zero :
    Nontrivial (ModularMaximalCyclicGroup 3 0) ∧
      Nat.card (ModularMaximalCyclicGroup 3 0) = 3 ^ 3 ∧
      ¬ IsMulCommutative (ModularMaximalCyclicGroup 3 0) ∧
      ∃ M : Subgroup (ModularMaximalCyclicGroup 3 0), IsCyclic M ∧ M.index = 3 :=
  ⟨⟨⟨1, SplitMetacyclicGroup.s _ _ _ _, fun h ↦
      absurd (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right h :
        (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1)) (by decide)⟩⟩,
    exists_isCyclic_index_eq_prime_modularMaximal (p := 3) (n := 3) (by decide) (by decide)⟩

/-- Negative separation witness at $p = 3$, $n = 3$: `Multiplicative (Fin 3 → ZMod 3)` has order
$3^3 = 27$ and is non-cyclic, yet possesses no cyclic subgroup of index $3$. -/
theorem not_exists_isCyclic_index_eq_three_elemAbelian_three_cube :
    Nontrivial (Multiplicative (Fin 3 → ZMod 3)) ∧
      Nat.card (Multiplicative (Fin 3 → ZMod 3)) = 3 ^ 3 ∧
      ¬ IsCyclic (Multiplicative (Fin 3 → ZMod 3)) ∧
      ¬ ∃ M : Subgroup (Multiplicative (Fin 3 → ZMod 3)), IsCyclic M ∧ M.index = 3 := by
  have hcard : Nat.card (Multiplicative (Fin 3 → ZMod 3)) = 3 ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_pi]; simp
  have hpow3 : ∀ x : Multiplicative (Fin 3 → ZMod 3), x ^ 3 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective; ext i
    change (3 : ℕ) • Multiplicative.toAdd x i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hnc : ¬ IsCyclic (Multiplicative (Fin 3 → ZMod 3)) := by
    intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord : orderOf g = 27 := by
      rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcard]; norm_num
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (hpow3 g)
    rw [hord] at hdvd; omega
  have hnoM : ¬ ∃ M : Subgroup (Multiplicative (Fin 3 → ZMod 3)), IsCyclic M ∧ M.index = 3 := by
    rintro ⟨M, hMcyc, hMidx⟩
    have hcardM : Nat.card M = 9 := by
      have hmul := M.card_mul_index; rw [hMidx, hcard] at hmul; omega
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hMcyc
    have hord : orderOf g = 9 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcardM]
    have hdvd : orderOf g ∣ 3 := orderOf_dvd_of_pow_eq_one (Subtype.ext (hpow3 g.1))
    rw [hord] at hdvd; omega
  have hnt : Nontrivial (Multiplicative (Fin 3 → ZMod 3)) :=
    ⟨⟨1, Multiplicative.ofAdd (fun _ ↦ 1), fun h ↦
      (by decide : (0 : ZMod 3) ≠ 1) (congrFun (Multiplicative.ofAdd.injective h) 0)⟩⟩
  exact ⟨hnt, hcard, hnc, hnoM⟩

end ClassificationAndWitnesses

end IsPGroup

end
