/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing

import TauCeti.Analysis.AbsoluteValue.FiniteOrder

/-!
# Power Trichotomy, Finite Multiplicative Order, Kronecker Criteria, and Fraction-Ring Extensions

Building on `TauCeti.Analysis.AbsoluteValue.FiniteOrder`
(`AbsoluteValue.map_eq_one_of_isOfFinOrder`) and `TauCeti.Algebra.Order.AbsoluteValue.FractionRing`
(`TauCeti.fractionRingAbsoluteValue`), this module establishes power trichotomy, nilpotence and
preperiodicity rigidity, triviality on finite groups and finite division rings, finite-orbit and
discrete-subring Kronecker unit-sphere criteria, and functorial properties of fraction-field
extensions for absolute values:

1. **Power trichotomy, torsion, nilpotents, preperiodic elements, and finite division rings**:
   For `n ≠ 0` and an absolute value `v : AbsoluteValue R S` into a linearly ordered strict ordered
   ring `S`, `v (x ^ n)` compares to `1` (`= 1`, `< 1`, `> 1`) exactly as `v x` does. Elements of
   finite multiplicative order (including finite-order units, roots of unity, `ℤ`-powers in division
   rings, and homomorphic images of finite groups) have value `1`; nilpotents vanish
   (`IsReduced R`); preperiodic (`x ^ m = x ^ n`, `m < n`) and idempotent elements satisfy
   `v x = 0 ∨ v x = 1`; and every absolute value on a finite division ring is trivial.
2. **Finite-orbit and discrete-subring Kronecker criteria**: Finiteness of `{x ^ n | n : ℕ}` forces
   `v x = 0 ∨ v x = 1` (hence `v x = 1` whenever `x ≠ 0`), and in a domain with `x ≠ 0` it is
   equivalent to `IsOfFinOrder x`. When a subring `A` of a domain `R` has finite intersection with
   the closed unit ball `{y | v y ≤ 1}`, a nonzero element `x ∈ A` satisfies `v x ≤ 1` if and only
   if `IsOfFinOrder x`, if and only if `v x = 1 ∧ (Set.range fun n : ℕ ↦ x ^ n).Finite`
   (`PaperLib.AbsoluteValue.apply_le_one_tfae_of_finite_inter_unitBall`), witnessed on `ℤ` at `-1`
   and `2`.
3. **Fraction-field extension invariants**: `TauCeti.fractionRingAbsoluteValue F v` lies over `v`,
   evaluates as `v a / v b` on quotients `algebraMap R F a / algebraMap R F b` and localization
   fractions `IsLocalization.mk' F a s`, preserves `IsNontrivial` and `IsEquiv` bidirectionally, and
   recovers `Rat.AbsoluteValue.real` when extending the standard absolute value from `ℤ` to `ℚ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.AbsoluteValue.pow_apply_eq_one_iff`, `PaperLib.AbsoluteValue.pow_apply_lt_one_iff`,
  `PaperLib.AbsoluteValue.one_lt_pow_apply_iff`, `PaperLib.AbsoluteValue.apply_pow_eq_one_iff`,
  `PaperLib.AbsoluteValue.apply_pow_lt_one_iff`, `PaperLib.AbsoluteValue.one_lt_apply_pow_iff`:
  power trichotomy at `1` for positive natural exponents.
* `PaperLib.AbsoluteValue.apply_eq_one_of_pow_eq_one`,
  `PaperLib.AbsoluteValue.apply_coe_units_eq_one_of_isOfFinOrder`,
  `PaperLib.AbsoluteValue.apply_coe_rootsOfUnity`,
  `PaperLib.AbsoluteValue.apply_coe_mem_rootsOfUnity`,
  `PaperLib.AbsoluteValue.apply_zpow_eq_one_of_isOfFinOrder`: unit-sphere rigidity on torsion
  elements, roots of unity, and `ℤ`-powers in division rings.
* `PaperLib.AbsoluteValue.eq_zero_of_isNilpotent`,
  `PaperLib.AbsoluteValue.isReduced_of_absoluteValue`,
  `PaperLib.AbsoluteValue.apply_eq_zero_or_eq_one_of_pow_eq_pow`,
  `PaperLib.AbsoluteValue.apply_eq_zero_or_eq_one_of_isIdempotentElem`: vanishing on nilpotents
  and `0`-or-`1` rigidity on preperiodic and idempotent elements.
* `PaperLib.AbsoluteValue.apply_coe_monoidHom_eq_one`,
  `PaperLib.AbsoluteValue.apply_eq_one_of_ne_zero_of_finite`,
  `PaperLib.AbsoluteValue.not_isNontrivial_of_finite`,
  `PaperLib.AbsoluteValue.eq_trivial_of_finite`: triviality on finite groups and finite division
  rings.
* `PaperLib.AbsoluteValue.apply_eq_zero_or_eq_one_of_finite_range_pow`,
  `PaperLib.AbsoluteValue.apply_eq_one_of_finite_range_pow`,
  `PaperLib.AbsoluteValue.finite_range_pow_iff_isOfFinOrder`,
  `PaperLib.AbsoluteValue.apply_le_one_tfae_of_finite_inter_unitBall`,
  `PaperLib.AbsoluteValue.apply_le_one_iff_isOfFinOrder_of_finite_inter_unitBall`,
  `PaperLib.AbsoluteValue.int_abs_kronecker_witness`: Kronecker unit-sphere criteria and `ℤ`
  witness.
* `PaperLib.AbsoluteValue.under_fractionRingAbsoluteValue`,
  `PaperLib.AbsoluteValue.instLiesOverFractionRingAbsoluteValue`,
  `PaperLib.AbsoluteValue.fractionRingAbsoluteValue_div_algebraMap`,
  `PaperLib.AbsoluteValue.fractionRingAbsoluteValue_mk'`,
  `PaperLib.AbsoluteValue.isNontrivial_fractionRingAbsoluteValue_iff`,
  `PaperLib.AbsoluteValue.isEquiv_fractionRingAbsoluteValue_iff`,
  `PaperLib.AbsoluteValue.fractionRingAbsoluteValue_rat_int_eq_real`: fraction-field extension
  properties and rational specialization.

## References

* [N. Bourbaki, *Commutative Algebra. Chapters 1--7*][bourbaki1989b] (1989), Elements of
  Mathematics, Ch. VI, §6, ISBN 3-540-19371-5.
* [F. Q. Gouvêa, *p-adic Numbers: An Introduction*][gouvea1997] (1997), Universitext, vi+298, Ch.
  2--3, doi:10.1007/978-3-642-59058-0, ISBN 3-540-62911-4, MR1488696.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, xviii+571, Ch. I, §7 & Ch. II, §3, doi:10.1007/978-3-662-03983-0, ISBN
  3-540-65399-6.

## Tags

absolute value, finite order, roots of unity, Kronecker criterion, fraction field
-/

public section

namespace PaperLib.AbsoluteValue

/-! ### Power Trichotomy, Torsion, Nilpotents, Preperiodicity, and Finite Division Rings -/

section Nilpotent

variable {R S : Type*} [Semiring R] [Semiring S] [PartialOrder S]

private theorem apply_pow_succ (v : AbsoluteValue R S) (x : R) (k : ℕ) :
    v (x ^ (k + 1)) = v x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ x (k + 1), v.map_mul, ih, pow_succ (v x) (k + 1)]

variable [NoZeroDivisors S]

/-- Every nilpotent element of a semiring admitting an absolute value into a partially ordered
semiring without zero divisors is zero. -/
theorem eq_zero_of_isNilpotent (v : AbsoluteValue R S) {x : R} (hx : IsNilpotent x) : x = 0 := by
  obtain ⟨n, hxn⟩ := hx
  rcases n with _ | k
  · rw [pow_zero] at hxn
    have : Subsingleton R := subsingleton_of_zero_eq_one hxn.symm
    exact Subsingleton.elim x 0
  · have hv0 : v x ^ (k + 1) = 0 := by
      rw [← apply_pow_succ, hxn, v.map_zero]
    exact v.eq_zero.mp (eq_zero_of_pow_eq_zero hv0)

/-- Any semiring admitting an absolute value into a partially ordered semiring without zero divisors
is reduced. -/
theorem isReduced_of_absoluteValue (v : AbsoluteValue R S) : IsReduced R :=
  ⟨fun _ hx ↦ eq_zero_of_isNilpotent v hx⟩

end Nilpotent

section PowerComparisonWithoutNontrivial

variable {R S : Type*} [Semiring R] [Ring S] [LinearOrder S] [IsStrictOrderedRing S]

/-- Power trichotomy on values (equality case): for `n ≠ 0`, `v x ^ n = 1 ↔ v x = 1`. -/
@[scoped simp, scoped grind =]
theorem pow_apply_eq_one_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    v x ^ n = 1 ↔ v x = 1 :=
  pow_eq_one_iff_of_nonneg (v.nonneg x) hn

/-- Power trichotomy on values (`< 1` case): for `n ≠ 0`, `v x ^ n < 1 ↔ v x < 1`. -/
@[scoped simp, scoped grind =]
theorem pow_apply_lt_one_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    v x ^ n < 1 ↔ v x < 1 :=
  pow_lt_one_iff_of_nonneg (v.nonneg x) hn

/-- Power trichotomy on values (`1 <` case): for `n ≠ 0`, `1 < v x ^ n ↔ 1 < v x`. -/
@[scoped simp, scoped grind =]
theorem one_lt_pow_apply_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    1 < v x ^ n ↔ 1 < v x :=
  one_lt_pow_iff_of_nonneg (v.nonneg x) hn

/-- If `x ^ m = x ^ n` for `m < n`, then `v x = 0` or `v x = 1`. -/
theorem apply_eq_zero_or_eq_one_of_pow_eq_pow (v : AbsoluteValue R S) {x : R} {m n : ℕ}
    (hmn : m < n) (hx : x ^ m = x ^ n) : v x = 0 ∨ v x = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact .inl (by simp [Subsingleton.elim x 0])
  by_cases hx0 : x = 0
  · exact .inl (by simp [hx0])
  refine .inr ?_
  have hpow : v x ^ m * 1 = v x ^ m * v x ^ (n - m) := by
    rw [mul_one, ← pow_add, Nat.add_sub_cancel' hmn.le, ← v.map_pow x n, ← hx, v.map_pow]
  have hsub : v x ^ (n - m) = 1 :=
    (mul_left_cancel₀ (pow_ne_zero m (v.ne_zero hx0)) hpow).symm
  exact (pow_apply_eq_one_iff v x (Nat.sub_ne_zero_of_lt hmn)).mp hsub

/-- Every idempotent element `x` (`x * x = x`) satisfies `v x = 0` or `v x = 1`. -/
theorem apply_eq_zero_or_eq_one_of_isIdempotentElem (v : AbsoluteValue R S) {x : R}
    (hx : IsIdempotentElem x) : v x = 0 ∨ v x = 1 :=
  apply_eq_zero_or_eq_one_of_pow_eq_pow v one_lt_two (by rw [pow_one, sq, hx.eq])

/-- If the set of powers `{x ^ n | n : ℕ}` is finite, then `v x = 0` or `v x = 1`. -/
theorem apply_eq_zero_or_eq_one_of_finite_range_pow (v : AbsoluteValue R S) {x : R}
    (hfin : (Set.range fun n : ℕ ↦ x ^ n).Finite) : v x = 0 ∨ v x = 1 := by
  have : Finite (Set.range fun n : ℕ ↦ x ^ n) := hfin.to_subtype
  obtain ⟨m, n, hmn, hpow⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨x ^ n, ⟨n, rfl⟩⟩ : Set.range (x ^ ·)))
  have hpow' : x ^ m = x ^ n := congrArg Subtype.val hpow
  rcases hmn.lt_or_gt with hlt | hlt
  · exact apply_eq_zero_or_eq_one_of_pow_eq_pow v hlt hpow'
  · exact apply_eq_zero_or_eq_one_of_pow_eq_pow v hlt hpow'.symm

/-- If `x ≠ 0` and `{x ^ n | n : ℕ}` is finite, then `v x = 1`. -/
theorem apply_eq_one_of_finite_range_pow (v : AbsoluteValue R S) {x : R} (hx : x ≠ 0)
    (hfin : (Set.range fun n : ℕ ↦ x ^ n).Finite) : v x = 1 :=
  (apply_eq_zero_or_eq_one_of_finite_range_pow v hfin).resolve_left (v.ne_zero hx)

end PowerComparisonWithoutNontrivial

section PowerTrichotomyAndUnits

variable {R S : Type*} [Semiring R] [Nontrivial R] [Ring S] [LinearOrder S]
  [IsStrictOrderedRing S]

/-- Power trichotomy (equality case): for `n ≠ 0`, `v (x ^ n) = 1 ↔ v x = 1`. -/
@[scoped grind =]
theorem apply_pow_eq_one_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    v (x ^ n) = 1 ↔ v x = 1 := by
  rw [v.map_pow, pow_apply_eq_one_iff v x hn]

/-- Power trichotomy (`< 1` case): for `n ≠ 0`, `v (x ^ n) < 1 ↔ v x < 1`. -/
@[scoped grind =]
theorem apply_pow_lt_one_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    v (x ^ n) < 1 ↔ v x < 1 := by
  rw [v.map_pow, pow_apply_lt_one_iff v x hn]

/-- Power trichotomy (`1 <` case): for `n ≠ 0`, `1 < v (x ^ n) ↔ 1 < v x`. -/
@[scoped grind =]
theorem one_lt_apply_pow_iff (v : AbsoluteValue R S) (x : R) {n : ℕ} (hn : n ≠ 0) :
    1 < v (x ^ n) ↔ 1 < v x := by
  rw [v.map_pow, one_lt_pow_apply_iff v x hn]

/-- If `x ^ n = 1` for `n ≠ 0`, then `v x = 1`. -/
theorem apply_eq_one_of_pow_eq_one (v : AbsoluteValue R S) {x : R} {n : ℕ} (hn : n ≠ 0)
    (hx : x ^ n = 1) : v x = 1 := by
  rw [← apply_pow_eq_one_iff v x hn, hx, v.map_one]

/-- Every unit `u : Rˣ` of finite multiplicative order has absolute value `1`. -/
theorem apply_coe_units_eq_one_of_isOfFinOrder (v : AbsoluteValue R S) {u : Rˣ}
    (hu : IsOfFinOrder u) : v (u : R) = 1 := by
  obtain ⟨n, hn, hun⟩ := hu.exists_pow_eq_one
  exact apply_eq_one_of_pow_eq_one v hn.ne' (by rw [← Units.val_pow_eq_pow_val, hun, Units.val_one])

/-- Every element in the image of a homomorphism from a finite group `G` into `Rˣ` has absolute
value `1`. -/
theorem apply_coe_monoidHom_eq_one {G : Type*} [Group G] [Finite G] (v : AbsoluteValue R S)
    (ρ : G →* Rˣ) (g : G) : v (ρ g : R) = 1 := by
  obtain ⟨n, hn, hgn⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  refine apply_coe_units_eq_one_of_isOfFinOrder v (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
  rw [← map_pow, hgn, map_one]

end PowerTrichotomyAndUnits

section RootsOfUnity

variable {R S : Type*} [CommSemiring R] [Nontrivial R] [Ring S] [LinearOrder S]
  [IsStrictOrderedRing S]

/-- Every `n`-th root of unity (`n ≠ 0`) has absolute value `1`. -/
theorem apply_coe_mem_rootsOfUnity (v : AbsoluteValue R S) {n : ℕ} [NeZero n] {u : Rˣ}
    (hu : u ∈ rootsOfUnity n R) : v (u : R) = 1 :=
  apply_eq_one_of_pow_eq_one v (NeZero.ne n) ((mem_rootsOfUnity' n u).mp hu)

/-- Coercing any bundled `n`-th root of unity (`n ≠ 0`) into `R` gives absolute value `1`. -/
@[scoped simp]
theorem apply_coe_rootsOfUnity (v : AbsoluteValue R S) {n : ℕ} [NeZero n]
    (ζ : rootsOfUnity n R) : v ((ζ : Rˣ) : R) = 1 :=
  apply_coe_mem_rootsOfUnity v ζ.2

end RootsOfUnity

section DivisionRingAndFiniteField

variable {F S : Type*} [DivisionRing F] [Ring S] [LinearOrder S] [IsStrictOrderedRing S]

/-- In a division ring `F`, every `ℤ`-power of an element of finite multiplicative order has
absolute value `1`. -/
theorem apply_zpow_eq_one_of_isOfFinOrder (v : AbsoluteValue F S) {x : F} (hx : IsOfFinOrder x)
    (k : ℤ) : v (x ^ k) = 1 := by
  obtain ⟨n, hn, hxn⟩ := hx.exists_pow_eq_one
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hxn
    exact zero_ne_one hxn
  let u : Fˣ := Units.mk0 x hx0
  have hun : u ^ n = 1 := Units.ext (by simpa [u] using hxn)
  have huz : IsOfFinOrder (u ^ k) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨n, hn, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hun, one_zpow]
  have hxk : ((u ^ k : Fˣ) : F) = x ^ k := by simp [u]
  rw [← hxk]
  exact apply_coe_units_eq_one_of_isOfFinOrder v huz

/-- Every nonzero element of a finite division ring has absolute value `1`. -/
theorem apply_eq_one_of_ne_zero_of_finite [Finite F] (v : AbsoluteValue F S) {x : F}
    (hx : x ≠ 0) : v x = 1 :=
  apply_coe_units_eq_one_of_isOfFinOrder v (isOfFinOrder_of_finite (Units.mk0 x hx))

/-- No absolute value on a finite division ring is nontrivial. -/
theorem not_isNontrivial_of_finite [Finite F] (v : AbsoluteValue F S) : ¬ v.IsNontrivial :=
  v.not_isNontrivial_iff.mpr fun _ hx ↦ apply_eq_one_of_ne_zero_of_finite v hx

/-- Every absolute value on a finite division ring equals `AbsoluteValue.trivial`. -/
theorem eq_trivial_of_finite [Finite F] [DecidablePred fun x : F ↦ x = 0]
    (v : AbsoluteValue F S) : v = _root_.AbsoluteValue.trivial :=
  not_not.mp ((v.isNontrivial_iff_ne_trivial).not.mp (not_isNontrivial_of_finite v))

end DivisionRingAndFiniteField

/-! ### Finite-Orbit and Discrete-Subring Kronecker Unit-Sphere Criteria -/

section DomainKronecker

/-- In a domain `R`, a nonzero element `x` has finitely many natural powers if and only if `x` has
finite multiplicative order. -/
theorem finite_range_pow_iff_isOfFinOrder {R : Type*} [Semiring R] [IsDomain R] {x : R}
    (hx : x ≠ 0) : (Set.range fun n : ℕ ↦ x ^ n).Finite ↔ IsOfFinOrder x := by
  constructor
  · intro hfin
    have : Finite (Set.range fun n : ℕ ↦ x ^ n) := hfin.to_subtype
    obtain ⟨m, n, hmn, hpow⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨x ^ n, ⟨n, rfl⟩⟩ : Set.range (x ^ ·)))
    have hpow' : x ^ m = x ^ n := congrArg Subtype.val hpow
    clear hpow
    wlog hlt : m < n generalizing m n
    · exact this n m hmn.symm hpow'.symm (hmn.lt_or_gt.resolve_left hlt)
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨n - m, Nat.sub_pos_of_lt hlt, ?_⟩
    have hmul : x ^ m * 1 = x ^ m * x ^ (n - m) := by
      rw [mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, hpow']
    exact (mul_left_cancel₀ (pow_ne_zero m hx) hmul).symm
  · intro hfin
    obtain ⟨d, hd, hxd⟩ := hfin.exists_pow_eq_one
    refine ((Finset.range d).finite_toSet.image (fun r : ℕ ↦ x ^ r)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨n % d, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt n hd)), ?_⟩
    calc
      x ^ (n % d) = (x ^ d) ^ (n / d) * x ^ (n % d) := by rw [hxd, one_pow, one_mul]
      _ = x ^ (d * (n / d) + n % d) := by rw [← pow_mul, ← pow_add]
      _ = x ^ n := by rw [Nat.div_add_mod]

/-- In a domain `R`, a nonzero element `x` has finite power set if and only if `IsOfFinOrder x` and
`v x = 1`. -/
theorem finite_range_pow_iff_isOfFinOrder_and_apply_eq_one {R S : Type*} [Semiring R] [IsDomain R]
    [Ring S] [LinearOrder S] [IsStrictOrderedRing S] (v : AbsoluteValue R S) {x : R}
    (hx : x ≠ 0) :
    (Set.range fun n : ℕ ↦ x ^ n).Finite ↔ IsOfFinOrder x ∧ v x = 1 :=
  ⟨fun h ↦ ⟨(finite_range_pow_iff_isOfFinOrder hx).mp h, apply_eq_one_of_finite_range_pow v hx h⟩,
    fun h ↦ (finite_range_pow_iff_isOfFinOrder hx).mpr h.1⟩

section Subring

variable {R S : Type*} [Ring R] [IsDomain R] [Ring S] [LinearOrder S] [IsStrictOrderedRing S]

/-- **Discrete-subring Kronecker unit-sphere criterion (`List.TFAE`).** Let `A` be a subring of a
domain `R` whose intersection with the closed unit ball `{y | v y ≤ 1}` is finite. Then for every
nonzero `x ∈ A`, the following are equivalent:
1. `v x ≤ 1`;
2. `IsOfFinOrder x`;
3. `v x = 1 ∧ (Set.range fun n : ℕ ↦ x ^ n).Finite`. -/
theorem apply_le_one_tfae_of_finite_inter_unitBall (v : AbsoluteValue R S) {A : Subring R}
    (hfin : ((A : Set R) ∩ {y : R | v y ≤ 1}).Finite) {x : R} (hxA : x ∈ A) (hx0 : x ≠ 0) :
    List.TFAE [v x ≤ 1, IsOfFinOrder x, v x = 1 ∧ (Set.range fun n : ℕ ↦ x ^ n).Finite] := by
  tfae_have 1 → 2
  | hv => by
    refine (finite_range_pow_iff_isOfFinOrder hx0).mp (hfin.subset ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨A.pow_mem hxA n, ?_⟩
    simp only [Set.mem_ofPred_eq, v.map_pow]
    exact pow_le_one₀ (v.nonneg x) hv
  tfae_have 2 → 3
  | hord => ⟨v.map_eq_one_of_isOfFinOrder hord, (finite_range_pow_iff_isOfFinOrder hx0).mpr hord⟩
  tfae_have 3 → 1
  | h => h.1.le
  tfae_finish

/-- For a subring `A` of a domain `R` whose intersection with `{y | v y ≤ 1}` is finite and a
nonzero `x ∈ A`, `v x ≤ 1 ↔ IsOfFinOrder x`. -/
theorem apply_le_one_iff_isOfFinOrder_of_finite_inter_unitBall (v : AbsoluteValue R S)
    {A : Subring R} (hfin : ((A : Set R) ∩ {y : R | v y ≤ 1}).Finite) {x : R} (hxA : x ∈ A)
    (hx0 : x ≠ 0) : v x ≤ 1 ↔ IsOfFinOrder x :=
  (apply_le_one_tfae_of_finite_inter_unitBall v hfin hxA hx0).out 1 2

/-- For a subring `A` of a domain `R` whose intersection with `{y | v y ≤ 1}` is finite and a
nonzero `x ∈ A`, `v x ≤ 1 ↔ v x = 1 ∧ (Set.range fun n : ℕ ↦ x ^ n).Finite`. -/
theorem apply_le_one_iff_eq_one_and_finite_range_pow_of_finite_inter_unitBall
    (v : AbsoluteValue R S) {A : Subring R} (hfin : ((A : Set R) ∩ {y : R | v y ≤ 1}).Finite)
    {x : R} (hxA : x ∈ A) (hx0 : x ≠ 0) :
    v x ≤ 1 ↔ v x = 1 ∧ (Set.range fun n : ℕ ↦ x ^ n).Finite :=
  (apply_le_one_tfae_of_finite_inter_unitBall v hfin hxA hx0).out 1 3

/-- For a subring `A` of a domain `R` whose intersection with `{y | v y ≤ 1}` is finite and a
nonzero `x ∈ A`, `v x ≤ 1 ↔ v x = 1`. -/
theorem apply_le_one_iff_eq_one_of_finite_inter_unitBall (v : AbsoluteValue R S) {A : Subring R}
    (hfin : ((A : Set R) ∩ {y : R | v y ≤ 1}).Finite) {x : R} (hxA : x ∈ A) (hx0 : x ≠ 0) :
    v x ≤ 1 ↔ v x = 1 :=
  ⟨fun h ↦
    ((apply_le_one_iff_eq_one_and_finite_range_pow_of_finite_inter_unitBall v hfin hxA hx0).mp h).1,
    fun h ↦ h.le⟩

end Subring

/-- The closed unit ball of `AbsoluteValue.abs` on `ℤ` has finite intersection with
`(⊤ : Subring ℤ)`. -/
theorem finite_top_inter_unitBall_int_abs :
    (((⊤ : Subring ℤ) : Set ℤ) ∩
      {y : ℤ | (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ) y ≤ 1}).Finite := by
  refine (Finset.Icc (-1 : ℤ) 1).finite_toSet.subset ?_
  rintro y ⟨-, hy⟩
  rw [Finset.mem_coe, Finset.mem_Icc, ← abs_le]
  exact hy

/-- Concrete Kronecker witness on `ℤ` with `AbsoluteValue.abs`: `(-1 : ℤ)` is a nonzero element of
bounded absolute value and finite multiplicative order, while `(2 : ℤ)` is a nonzero element of
absolute value exceeding `1` and infinite multiplicative order. -/
theorem int_abs_kronecker_witness :
    (((⊤ : Subring ℤ) : Set ℤ) ∩
      {y : ℤ | (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ) y ≤ 1}).Finite ∧
      ((-1 : ℤ) ≠ 0 ∧ (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (-1) ≤ 1 ∧
        IsOfFinOrder (-1 : ℤ)) ∧
      ((2 : ℤ) ≠ 0 ∧ ¬ (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ) 2 ≤ 1 ∧
        ¬ IsOfFinOrder (2 : ℤ)) := by
  refine ⟨finite_top_inter_unitBall_int_abs, ⟨by decide, by decide, ?_⟩,
    ⟨by decide, by decide, ?_⟩⟩
  · rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, two_pos, by norm_num⟩
  · intro h2
    have habs : (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ) 2 = 1 :=
      (_root_.AbsoluteValue.abs : AbsoluteValue ℤ ℤ).map_eq_one_of_isOfFinOrder h2
    norm_num [_root_.AbsoluteValue.abs_apply] at habs

end DomainKronecker

/-! ### Extension of Absolute Values to Fraction Fields -/

section FractionRing

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [IsDomain R] [Field S] [LinearOrder S] [IsStrictOrderedRing S]
  (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

/-- Restricting `TauCeti.fractionRingAbsoluteValue F v` back to `R` recovers `v`. -/
@[scoped simp]
theorem under_fractionRingAbsoluteValue (v : AbsoluteValue R S) :
    (TauCeti.fractionRingAbsoluteValue F v).under R = v := by
  ext a
  simp [_root_.AbsoluteValue.under_apply]

/-- `TauCeti.fractionRingAbsoluteValue F v` canonically lies over `v`. -/
scoped instance instLiesOverFractionRingAbsoluteValue (v : AbsoluteValue R S) :
    (TauCeti.fractionRingAbsoluteValue F v).LiesOver v :=
  ⟨under_fractionRingAbsoluteValue F v⟩

/-- Quotient formula for `TauCeti.fractionRingAbsoluteValue F v` on ratios `algebraMap R F a /
algebraMap R F b` (including `b = 0`, where both sides equal `0`). -/
@[scoped grind =]
theorem fractionRingAbsoluteValue_div_algebraMap (v : AbsoluteValue R S) (a b : R) :
    TauCeti.fractionRingAbsoluteValue F v (algebraMap R F a / algebraMap R F b) = v a / v b := by
  simp

/-- Quotient formula for `TauCeti.fractionRingAbsoluteValue F v` on localization fractions
`IsLocalization.mk' F a s` (`s ∈ R⁰`). -/
@[scoped grind =]
theorem fractionRingAbsoluteValue_mk' (v : AbsoluteValue R S) (a : R) (s : R⁰) :
    TauCeti.fractionRingAbsoluteValue F v (IsLocalization.mk' F a s) = v a / v s := by
  rw [IsFractionRing.mk'_eq_div, fractionRingAbsoluteValue_div_algebraMap]

/-- `TauCeti.fractionRingAbsoluteValue F v` is nontrivial on `F` if and only if `v` is nontrivial on
`R`. -/
@[scoped simp, scoped grind =]
theorem isNontrivial_fractionRingAbsoluteValue_iff (v : AbsoluteValue R S) :
    (TauCeti.fractionRingAbsoluteValue F v).IsNontrivial ↔ v.IsNontrivial := by
  constructor
  · rintro ⟨x, hx0, hx1⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hx0
    rw [fractionRingAbsoluteValue_div_algebraMap] at hx1
    by_contra hv
    rw [v.not_isNontrivial_apply hv ha0, v.not_isNontrivial_apply hv hb0,
      div_self one_ne_zero] at hx1
    exact hx1 rfl
  · rintro ⟨a, ha0, ha1⟩
    refine ⟨algebraMap R F a, ?_, by simpa using ha1⟩
    exact (map_ne_zero_iff (algebraMap R F) (FaithfulSMul.algebraMap_injective R F)).mpr ha0

/-- Two extensions `TauCeti.fractionRingAbsoluteValue F v` and
`TauCeti.fractionRingAbsoluteValue F w` are equivalent on `F` if and only if `v` and `w` are
equivalent on `R`. -/
@[scoped simp, scoped grind =]
theorem isEquiv_fractionRingAbsoluteValue_iff (v w : AbsoluteValue R S) :
    (TauCeti.fractionRingAbsoluteValue F v).IsEquiv (TauCeti.fractionRingAbsoluteValue F w) ↔
      v.IsEquiv w := by
  constructor
  · intro h a b
    simpa using h (algebraMap R F a) (algebraMap R F b)
  · intro h x y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective R y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
    simp only [fractionRingAbsoluteValue_div_algebraMap]
    rw [div_le_div_iff₀ (v.pos hb0) (v.pos hd0), div_le_div_iff₀ (w.pos hb0) (w.pos hd0),
      ← v.map_mul, ← v.map_mul, ← w.map_mul, ← w.map_mul]
    exact h (a * d) (c * b)

end FractionRing

/-- Extending the standard integer absolute value `z ↦ |(z : ℝ)|` from `ℤ` to `ℚ` via
`TauCeti.fractionRingAbsoluteValue ℚ` yields `Rat.AbsoluteValue.real`. -/
theorem fractionRingAbsoluteValue_rat_int_eq_real :
    TauCeti.fractionRingAbsoluteValue ℚ
        ((_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp
          (f := Int.castRingHom ℝ) Int.cast_injective) =
      Rat.AbsoluteValue.real :=
  (TauCeti.fractionRingAbsoluteValue_unique ℚ
    ((_root_.AbsoluteValue.abs : AbsoluteValue ℝ ℝ).comp
      (f := Int.castRingHom ℝ) Int.cast_injective)
    Rat.AbsoluteValue.real fun a ↦ by simp).symm

end PaperLib.AbsoluteValue
