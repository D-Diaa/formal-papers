module

public import PaperLib.RepresentationTheory.GeometricSatake.BadPrime
public import TauCeti.LinearAlgebra.RootSystem.Duality

import Mathlib.Data.Nat.Squarefree

/-!
# Bad-Prime Products, Weyl Group Orders, and Centralizer Bad-Prime Closure

This module develops explicit finite sets and squarefree products of Springer--Steinberg bad
(torsion) primes on `TauCeti.DynkinType` and `Finset TauCeti.DynkinType`, Langlands/root-system
duality invariance, Weyl group orders and the exact comparison between bad primes and Weyl prime
divisors, and simple Lie algebra dimensions with Borel--de Siebenthal / Springer centralizer
bad-prime monotonicity.

## Main declarations

- `TauCeti.DynkinType.isBadPrime_dual_iff`, `TauCeti.DynkinType.isGoodCharacteristic_dual_iff`,
  `TauCeti.DynkinType.isGoodPrimeBound_dual_iff`: Langlands duality invariance of bad primes, good
  characteristics, and numerical good-prime bounds.
- `TauCeti.DynkinType.badPrimeFinset`, `TauCeti.DynkinType.badPrimeProd`: the explicit finite set
  and squarefree product (`1`, `2`, `6`, `30`) of bad primes of a Dynkin type, together with ring
  unit characterizations (`TauCeti.DynkinType.isUnit_natCast_badPrimeProd_iff`).
- `TauCeti.DynkinType.groupBadPrimeFinset`, `TauCeti.DynkinType.groupBadPrimeProd`: multi-factor
  finite union and squarefree product of bad primes across `Finset TauCeti.DynkinType`, with
  monotonicity (`TauCeti.DynkinType.dvd_groupBadPrimeProd_of_forall_imp`), duality invariance,
  type-`A` triviality, and universal ring-unit characterization
  (`TauCeti.DynkinType.isUnit_natCast_groupBadPrimeProd_iff`).
- `TauCeti.DynkinType.weylGroupOrder`: the order of the Weyl group of a Dynkin type, divisibility
  of `weylGroupOrder` by every bad prime (`TauCeti.DynkinType.IsBadPrime.dvd_weylGroupOrder`,
  `TauCeti.DynkinType.badPrimeProd_dvd_weylGroupOrder`), and the exact classification of valid
  Dynkin types (`B 2`, `F4`, `G2`) whose Weyl prime divisors coincide with their bad primes
  (`TauCeti.DynkinType.forall_prime_dvd_weylGroupOrder_iff_isBadPrime`).
- `TauCeti.DynkinType.lieDim`, `TauCeti.DynkinType.IsTypeA`, `TauCeti.DynkinType.IsClassical`,
  `TauCeti.DynkinType.IsAdmissibleCentralizerFactor`: simple Lie algebra dimensions, type-`A` and
  classical family predicates, Borel--de Siebenthal / Springer centralizer admissibility, and
  Springer's bad-prime closure (`TauCeti.DynkinType.IsAdmissibleCentralizerFactor.isBadPrime`,
  `TauCeti.DynkinType.dvd_groupBadPrimeProd_of_admissibleCentralizerFactors`).
-/

@[expose] public section

namespace TauCeti.DynkinType

/-! ### 1. Langlands / root-system duality invariance of bad primes -/

/-- Langlands/root-system duality preserves the number of roots. -/
@[simp, grind =]
theorem numRoots_dual (t : DynkinType) : t.dual.numRoots = t.numRoots := by
  cases t <;> rfl

/-- Langlands/root-system duality preserves the Coxeter number. -/
@[simp, grind =]
theorem coxeterNumber_dual (t : DynkinType) : t.dual.coxeterNumber = t.coxeterNumber := by
  cases t <;> rfl

/-- Langlands/root-system duality preserves Springer--Steinberg bad primes. -/
@[simp, grind =]
theorem isBadPrime_dual_iff (t : DynkinType) (p : ℕ) :
    t.dual.IsBadPrime p ↔ t.IsBadPrime p := by
  cases t <;> simp

/-- Langlands/root-system duality preserves good characteristics. -/
@[grind =]
theorem isGoodCharacteristic_dual_iff (t : DynkinType) (p : ℕ) :
    t.dual.IsGoodCharacteristic p ↔ t.IsGoodCharacteristic p := by
  simp [isGoodCharacteristic_iff]

/-- Langlands/root-system duality preserves the numerical good-prime lower bound. -/
@[simp, grind =]
theorem isGoodPrimeBound_dual_iff (t : DynkinType) (ℓ : ℕ) :
    t.dual.IsGoodPrimeBound ℓ ↔ t.IsGoodPrimeBound ℓ := by
  cases t <;> simp

/-! ### 2. Explicit finite sets and squarefree products of bad primes -/

/-- The explicit finite set of bad primes of a Dynkin type: `∅` for `A n`, `{2}` for `B n`, `C n`,
`D n`, `{2, 3}` for `E6`, `E7`, `F4`, `G2`, and `{2, 3, 5}` for `E8`. -/
def badPrimeFinset : DynkinType → Finset ℕ
  | .A _ => ∅
  | .B _ | .C _ | .D _ => {2}
  | .E6 | .E7 | .F4 | .G2 => {2, 3}
  | .E8 => {2, 3, 5}

/-- Definitional unfolding of `TauCeti.DynkinType.badPrimeFinset`. -/
theorem badPrimeFinset_def (t : DynkinType) :
    t.badPrimeFinset =
      match t with
      | .A _ => ∅
      | .B _ | .C _ | .D _ => {2}
      | .E6 | .E7 | .F4 | .G2 => {2, 3}
      | .E8 => {2, 3, 5} :=
  rfl

/-- Type `A n` has empty bad-prime finset. -/
@[simp, grind =] theorem badPrimeFinset_A (n : ℕ) : (A n).badPrimeFinset = ∅ := rfl

/-- Type `B n` has bad-prime finset `{2}`. -/
@[simp, grind =] theorem badPrimeFinset_B (n : ℕ) : (B n).badPrimeFinset = {2} := rfl

/-- Type `C n` has bad-prime finset `{2}`. -/
@[simp, grind =] theorem badPrimeFinset_C (n : ℕ) : (C n).badPrimeFinset = {2} := rfl

/-- Type `D n` has bad-prime finset `{2}`. -/
@[simp, grind =] theorem badPrimeFinset_D (n : ℕ) : (D n).badPrimeFinset = {2} := rfl

/-- Type `E6` has bad-prime finset `{2, 3}`. -/
@[simp, grind =] theorem badPrimeFinset_E6 : E6.badPrimeFinset = {2, 3} := rfl

/-- Type `E7` has bad-prime finset `{2, 3}`. -/
@[simp, grind =] theorem badPrimeFinset_E7 : E7.badPrimeFinset = {2, 3} := rfl

/-- Type `E8` has bad-prime finset `{2, 3, 5}`. -/
@[simp, grind =] theorem badPrimeFinset_E8 : E8.badPrimeFinset = {2, 3, 5} := rfl

/-- Type `F4` has bad-prime finset `{2, 3}`. -/
@[simp, grind =] theorem badPrimeFinset_F4 : F4.badPrimeFinset = {2, 3} := rfl

/-- Type `G2` has bad-prime finset `{2, 3}`. -/
@[simp, grind =] theorem badPrimeFinset_G2 : G2.badPrimeFinset = {2, 3} := rfl

/-- Membership in `t.badPrimeFinset` coincides with `t.IsBadPrime`. -/
@[simp, grind =]
theorem mem_badPrimeFinset_iff (t : DynkinType) (p : ℕ) :
    p ∈ t.badPrimeFinset ↔ t.IsBadPrime p := by
  cases t <;> simp

/-- Every element of `t.badPrimeFinset` is prime. -/
theorem prime_of_mem_badPrimeFinset {t : DynkinType} {p : ℕ} (hp : p ∈ t.badPrimeFinset) :
    p.Prime :=
  ((mem_badPrimeFinset_iff t p).mp hp).prime

/-- Langlands/root-system duality preserves `badPrimeFinset`. -/
@[simp, grind =]
theorem badPrimeFinset_dual (t : DynkinType) : t.dual.badPrimeFinset = t.badPrimeFinset := by
  ext p
  simp

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)
    fun _ hp ↦ (hs _ hp).prime.squarefree

private lemma prime_dvd_prod_primes_iff {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) {p : ℕ}
    (hp : p.Prime) : p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  have hne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs q hq).pos).ne'
  conv_rhs => rw [← Nat.primeFactors_prod hs]
  rw [Nat.mem_primeFactors_of_ne_zero hne]
  exact ⟨fun hdvd ↦ ⟨hp, hdvd⟩, fun h ↦ h.2⟩

/-- The squarefree product of all bad primes of a Dynkin type (`1` for `A n`, `2` for `B n`, `C n`,
`D n`, `6` for `E6`, `E7`, `F4`, `G2`, and `30` for `E8`). -/
def badPrimeProd (t : DynkinType) : ℕ :=
  ∏ p ∈ t.badPrimeFinset, p

/-- Definitional unfolding of `TauCeti.DynkinType.badPrimeProd`. -/
theorem badPrimeProd_def (t : DynkinType) : t.badPrimeProd = ∏ p ∈ t.badPrimeFinset, p :=
  rfl

/-- Type `A n` has bad-prime product `1`. -/
@[simp, grind =] theorem badPrimeProd_A (n : ℕ) : (A n).badPrimeProd = 1 := rfl

/-- Type `B n` has bad-prime product `2`. -/
@[simp, grind =] theorem badPrimeProd_B (n : ℕ) : (B n).badPrimeProd = 2 := rfl

/-- Type `C n` has bad-prime product `2`. -/
@[simp, grind =] theorem badPrimeProd_C (n : ℕ) : (C n).badPrimeProd = 2 := rfl

/-- Type `D n` has bad-prime product `2`. -/
@[simp, grind =] theorem badPrimeProd_D (n : ℕ) : (D n).badPrimeProd = 2 := rfl

/-- Type `E6` has bad-prime product `6`. -/
@[simp, grind =] theorem badPrimeProd_E6 : E6.badPrimeProd = 6 := by decide

/-- Type `E7` has bad-prime product `6`. -/
@[simp, grind =] theorem badPrimeProd_E7 : E7.badPrimeProd = 6 := by decide

/-- Type `E8` has bad-prime product `30`. -/
@[simp, grind =] theorem badPrimeProd_E8 : E8.badPrimeProd = 30 := by decide

/-- Type `F4` has bad-prime product `6`. -/
@[simp, grind =] theorem badPrimeProd_F4 : F4.badPrimeProd = 6 := by decide

/-- Type `G2` has bad-prime product `6`. -/
@[simp, grind =] theorem badPrimeProd_G2 : G2.badPrimeProd = 6 := by decide

/-- For every Dynkin type `t`, `t.badPrimeProd` is positive. -/
theorem badPrimeProd_pos (t : DynkinType) : 0 < t.badPrimeProd :=
  Finset.prod_pos fun _ hp ↦ (prime_of_mem_badPrimeFinset hp).pos

/-- For every Dynkin type `t`, `t.badPrimeProd` is squarefree. -/
theorem squarefree_badPrimeProd (t : DynkinType) : Squarefree t.badPrimeProd :=
  squarefree_prod_primes fun _ ↦ prime_of_mem_badPrimeFinset

/-- A prime `p` divides `t.badPrimeProd` if and only if `p` is a bad prime of `t`. -/
theorem prime_dvd_badPrimeProd_iff {t : DynkinType} {p : ℕ} (hp : p.Prime) :
    p ∣ t.badPrimeProd ↔ t.IsBadPrime p := by
  rw [badPrimeProd_def, prime_dvd_prod_primes_iff (fun _ ↦ prime_of_mem_badPrimeFinset) hp,
    mem_badPrimeFinset_iff]

/-- Every bad prime of `t` divides `t.badPrimeProd`. -/
theorem IsBadPrime.dvd_badPrimeProd {t : DynkinType} {p : ℕ} (hp : t.IsBadPrime p) :
    p ∣ t.badPrimeProd :=
  (prime_dvd_badPrimeProd_iff hp.prime).mpr hp

/-- Langlands/root-system duality preserves `badPrimeProd`. -/
@[simp, grind =]
theorem badPrimeProd_dual (t : DynkinType) : t.dual.badPrimeProd = t.badPrimeProd := by
  rw [badPrimeProd_def, badPrimeProd_def, badPrimeFinset_dual]

/-- Over any commutative semiring `R`, `(t.badPrimeProd : R)` is a unit if and only if `(p : R)` is
a unit for every bad prime `p` of `t`. -/
theorem isUnit_natCast_badPrimeProd_iff {R : Type*} [CommSemiring R] (t : DynkinType) :
    IsUnit (t.badPrimeProd : R) ↔ ∀ p, t.IsBadPrime p → IsUnit (p : R) := by
  rw [badPrimeProd_def, Nat.cast_prod, IsUnit.prod_iff]
  simp only [mem_badPrimeFinset_iff]

/-- The finite set of all primes that are bad for at least one factor in `factors`. -/
def groupBadPrimeFinset (factors : Finset DynkinType) : Finset ℕ :=
  factors.biUnion badPrimeFinset

/-- Definitional unfolding of `TauCeti.DynkinType.groupBadPrimeFinset`. -/
theorem groupBadPrimeFinset_def (factors : Finset DynkinType) :
    groupBadPrimeFinset factors = factors.biUnion badPrimeFinset :=
  rfl

/-- Membership in `groupBadPrimeFinset factors` holds iff `p` is a bad prime of some factor in
`factors`. -/
@[simp, grind =]
theorem mem_groupBadPrimeFinset_iff (factors : Finset DynkinType) (p : ℕ) :
    p ∈ groupBadPrimeFinset factors ↔ ∃ t ∈ factors, t.IsBadPrime p := by
  simp [groupBadPrimeFinset_def]

/-- Every element of `groupBadPrimeFinset factors` is prime. -/
theorem prime_of_mem_groupBadPrimeFinset {factors : Finset DynkinType} {p : ℕ}
    (hp : p ∈ groupBadPrimeFinset factors) : p.Prime := by
  obtain ⟨_, _, hbad⟩ := (mem_groupBadPrimeFinset_iff factors p).mp hp
  exact hbad.prime

/-- The empty factor set has empty bad-prime finset. -/
@[simp, grind =]
theorem groupBadPrimeFinset_empty : groupBadPrimeFinset ∅ = ∅ :=
  Finset.biUnion_empty

/-- A singleton factor set `{t}` has bad-prime finset `t.badPrimeFinset`. -/
@[simp, grind =]
theorem groupBadPrimeFinset_singleton (t : DynkinType) :
    groupBadPrimeFinset {t} = t.badPrimeFinset :=
  Finset.singleton_biUnion

/-- Binary union distributes over `groupBadPrimeFinset`. -/
@[simp, grind =]
theorem groupBadPrimeFinset_union (factors₁ factors₂ : Finset DynkinType) :
    groupBadPrimeFinset (factors₁ ∪ factors₂) =
      groupBadPrimeFinset factors₁ ∪ groupBadPrimeFinset factors₂ := by
  ext p
  simp only [mem_groupBadPrimeFinset_iff, Finset.mem_union]
  exact ⟨fun ⟨t, ht, hp⟩ ↦ ht.elim (fun h ↦ Or.inl ⟨t, h, hp⟩) (fun h ↦ Or.inr ⟨t, h, hp⟩),
    fun h ↦ h.elim (fun ⟨t, ht, hp⟩ ↦ ⟨t, Or.inl ht, hp⟩) (fun ⟨t, ht, hp⟩ ↦ ⟨t, Or.inr ht, hp⟩)⟩

/-- Inserting a factor adjoins `t.badPrimeFinset` to `groupBadPrimeFinset factors`. -/
@[simp, grind =]
theorem groupBadPrimeFinset_insert (t : DynkinType) (factors : Finset DynkinType) :
    groupBadPrimeFinset (insert t factors) = t.badPrimeFinset ∪ groupBadPrimeFinset factors :=
  Finset.biUnion_insert

/-- Langlands/root-system duality preserves `groupBadPrimeFinset`. -/
@[simp, grind =]
theorem groupBadPrimeFinset_image_dual (factors : Finset DynkinType) :
    groupBadPrimeFinset (factors.image dual) = groupBadPrimeFinset factors := by
  ext p
  simp

/-- The squarefree product of all bad primes across a finite set of Dynkin factors. -/
def groupBadPrimeProd (factors : Finset DynkinType) : ℕ :=
  ∏ p ∈ groupBadPrimeFinset factors, p

/-- Definitional unfolding of `TauCeti.DynkinType.groupBadPrimeProd`. -/
theorem groupBadPrimeProd_def (factors : Finset DynkinType) :
    groupBadPrimeProd factors = ∏ p ∈ groupBadPrimeFinset factors, p :=
  rfl

/-- The empty factor set has `groupBadPrimeProd ∅ = 1`. -/
@[simp, grind =]
theorem groupBadPrimeProd_empty : groupBadPrimeProd ∅ = 1 := by
  simp [groupBadPrimeProd_def]

/-- A singleton factor set `{t}` has `groupBadPrimeProd {t} = t.badPrimeProd`. -/
@[simp, grind =]
theorem groupBadPrimeProd_singleton (t : DynkinType) :
    groupBadPrimeProd {t} = t.badPrimeProd := by
  simp [groupBadPrimeProd_def, badPrimeProd_def]

/-- For every finite set `factors`, `groupBadPrimeProd factors` is positive. -/
theorem groupBadPrimeProd_pos (factors : Finset DynkinType) : 0 < groupBadPrimeProd factors :=
  Finset.prod_pos fun _ hp ↦ (prime_of_mem_groupBadPrimeFinset hp).pos

/-- For every finite set `factors`, `groupBadPrimeProd factors` is squarefree. -/
theorem squarefree_groupBadPrimeProd (factors : Finset DynkinType) :
    Squarefree (groupBadPrimeProd factors) :=
  squarefree_prod_primes fun _ ↦ prime_of_mem_groupBadPrimeFinset

/-- A prime `p` divides `groupBadPrimeProd factors` iff `p` is a bad prime of some `t ∈ factors`. -/
theorem prime_dvd_groupBadPrimeProd_iff {factors : Finset DynkinType} {p : ℕ} (hp : p.Prime) :
    p ∣ groupBadPrimeProd factors ↔ ∃ t ∈ factors, t.IsBadPrime p := by
  rw [groupBadPrimeProd_def,
    prime_dvd_prod_primes_iff (fun _ ↦ prime_of_mem_groupBadPrimeFinset) hp,
    mem_groupBadPrimeFinset_iff]

/-- If every bad prime of `factors₁` is also a bad prime of `factors₂`, then
`groupBadPrimeProd factors₁` divides `groupBadPrimeProd factors₂`. -/
theorem dvd_groupBadPrimeProd_of_forall_imp {factors₁ factors₂ : Finset DynkinType}
    (h : ∀ p, (∃ t ∈ factors₁, t.IsBadPrime p) → ∃ t ∈ factors₂, t.IsBadPrime p) :
    groupBadPrimeProd factors₁ ∣ groupBadPrimeProd factors₂ := by
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp ↦ ?_
  rw [mem_groupBadPrimeFinset_iff] at hp ⊢
  exact h p hp

/-- Subset inclusion of Dynkin factor sets implies divisibility of `groupBadPrimeProd`. -/
theorem dvd_groupBadPrimeProd_of_subset {factors₁ factors₂ : Finset DynkinType}
    (hsub : factors₁ ⊆ factors₂) :
    groupBadPrimeProd factors₁ ∣ groupBadPrimeProd factors₂ :=
  dvd_groupBadPrimeProd_of_forall_imp fun _ ⟨t, ht, hbad⟩ ↦ ⟨t, hsub ht, hbad⟩

/-- Every member `t ∈ factors` satisfies `t.badPrimeProd ∣ groupBadPrimeProd factors`. -/
theorem badPrimeProd_dvd_groupBadPrimeProd {factors : Finset DynkinType} {t : DynkinType}
    (ht : t ∈ factors) : t.badPrimeProd ∣ groupBadPrimeProd factors := by
  rw [← groupBadPrimeProd_singleton]
  exact dvd_groupBadPrimeProd_of_subset (Finset.singleton_subset_iff.mpr ht)

/-- Langlands/root-system duality preserves `groupBadPrimeProd`. -/
@[simp, grind =]
theorem groupBadPrimeProd_image_dual (factors : Finset DynkinType) :
    groupBadPrimeProd (factors.image dual) = groupBadPrimeProd factors := by
  rw [groupBadPrimeProd_def, groupBadPrimeProd_def, groupBadPrimeFinset_image_dual]

/-- If every factor in `factors` is of type `A`, then `groupBadPrimeProd factors = 1`. -/
theorem groupBadPrimeProd_eq_one_of_forall_A {factors : Finset DynkinType}
    (hA : ∀ t ∈ factors, ∃ n, t = .A n) : groupBadPrimeProd factors = 1 := by
  have hempty : groupBadPrimeFinset factors = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro p hp
    obtain ⟨t, ht, hbad⟩ := (mem_groupBadPrimeFinset_iff factors p).mp hp
    obtain ⟨n, rfl⟩ := hA t ht
    exact not_isBadPrime_A n p hbad
  rw [groupBadPrimeProd_def, hempty, Finset.prod_empty]

/-- Universal ring-unit criterion: over any commutative semiring `R`,
`(groupBadPrimeProd factors : R)` is a unit if and only if `(p : R)` is a unit for every
`t ∈ factors` and every bad prime `p` of `t`. -/
theorem isUnit_natCast_groupBadPrimeProd_iff {R : Type*} [CommSemiring R]
    (factors : Finset DynkinType) :
    IsUnit (groupBadPrimeProd factors : R) ↔
      ∀ t ∈ factors, ∀ p, t.IsBadPrime p → IsUnit (p : R) := by
  rw [groupBadPrimeProd_def, Nat.cast_prod, IsUnit.prod_iff]
  simp only [mem_groupBadPrimeFinset_iff]
  exact ⟨fun h t ht p hp ↦ h p ⟨t, ht, hp⟩, fun h p ⟨t, ht, hp⟩ ↦ h t ht p hp⟩

/-! ### 3. Weyl group orders and exact comparison of bad primes vs Weyl prime divisors -/

/-- The order `|W(Φ)|` of the Weyl group of a Dynkin type: `(n + 1)!` for `A n`, `2 ^ n * n!` for
`B n` and `C n`, `2 ^ (n - 1) * n!` for `D n` (`1` when `n = 0`), `51840` for `E6`, `2903040` for
`E7`, `696729600` for `E8`, `1152` for `F4`, and `12` for `G2`. -/
def weylGroupOrder : DynkinType → ℕ
  | .A n => (n + 1).factorial
  | .B n | .C n => 2 ^ n * n.factorial
  | .D n => if n = 0 then 1 else 2 ^ (n - 1) * n.factorial
  | .E6 => 51840
  | .E7 => 2903040
  | .E8 => 696729600
  | .F4 => 1152
  | .G2 => 12

/-- Definitional unfolding of `TauCeti.DynkinType.weylGroupOrder`. -/
theorem weylGroupOrder_def (t : DynkinType) :
    t.weylGroupOrder =
      match t with
      | .A n => (n + 1).factorial
      | .B n | .C n => 2 ^ n * n.factorial
      | .D n => if n = 0 then 1 else 2 ^ (n - 1) * n.factorial
      | .E6 => 51840
      | .E7 => 2903040
      | .E8 => 696729600
      | .F4 => 1152
      | .G2 => 12 :=
  rfl

/-- Type `A n` has Weyl group order `(n + 1)!`. -/
@[simp, grind =]
theorem weylGroupOrder_A (n : ℕ) : (A n).weylGroupOrder = (n + 1).factorial := rfl

/-- Type `B n` has Weyl group order `2 ^ n * n!`. -/
@[simp, grind =]
theorem weylGroupOrder_B (n : ℕ) : (B n).weylGroupOrder = 2 ^ n * n.factorial := rfl

/-- Type `C n` has Weyl group order `2 ^ n * n!`. -/
@[simp, grind =]
theorem weylGroupOrder_C (n : ℕ) : (C n).weylGroupOrder = 2 ^ n * n.factorial := rfl

/-- Type `D n` has Weyl group order `if n = 0 then 1 else 2 ^ (n - 1) * n!`. -/
@[simp, grind =]
theorem weylGroupOrder_D (n : ℕ) :
    (D n).weylGroupOrder = if n = 0 then 1 else 2 ^ (n - 1) * n.factorial := rfl

/-- For `1 ≤ n`, `(D n).weylGroupOrder = 2 ^ (n - 1) * n!`. -/
theorem weylGroupOrder_D_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (D n).weylGroupOrder = 2 ^ (n - 1) * n.factorial := by
  rw [weylGroupOrder_D, ite_eq_right (by omega)]

/-- Type `E6` has Weyl group order `51840`. -/
@[simp, grind =] theorem weylGroupOrder_E6 : E6.weylGroupOrder = 51840 := rfl

/-- Type `E7` has Weyl group order `2903040`. -/
@[simp, grind =] theorem weylGroupOrder_E7 : E7.weylGroupOrder = 2903040 := rfl

/-- Type `E8` has Weyl group order `696729600`. -/
@[simp, grind =] theorem weylGroupOrder_E8 : E8.weylGroupOrder = 696729600 := rfl

/-- Type `F4` has Weyl group order `1152`. -/
@[simp, grind =] theorem weylGroupOrder_F4 : F4.weylGroupOrder = 1152 := rfl

/-- Type `G2` has Weyl group order `12`. -/
@[simp, grind =] theorem weylGroupOrder_G2 : G2.weylGroupOrder = 12 := rfl

/-- For every Dynkin type `t`, `t.weylGroupOrder` is positive. -/
theorem weylGroupOrder_pos (t : DynkinType) : 0 < t.weylGroupOrder := by
  cases t with
  | A n => exact Nat.factorial_pos (n + 1)
  | B n | C n => exact Nat.mul_pos (by positivity) (Nat.factorial_pos n)
  | D n =>
    simp only [weylGroupOrder_D]
    split_ifs
    · omega
    · exact Nat.mul_pos (by positivity) (Nat.factorial_pos n)
  | E6 | E7 | E8 | F4 | G2 => decide

/-- Langlands/root-system duality preserves `weylGroupOrder`. -/
@[simp, grind =]
theorem weylGroupOrder_dual (t : DynkinType) : t.dual.weylGroupOrder = t.weylGroupOrder := by
  cases t <;> rfl

/-- Every bad prime of a valid Dynkin type divides its Weyl group order. -/
theorem IsBadPrime.dvd_weylGroupOrder {t : DynkinType} {p : ℕ} (ht : t.Valid)
    (hp : t.IsBadPrime p) : p ∣ t.weylGroupOrder := by
  cases t with
  | A n => exact (not_isBadPrime_A n p hp).elim
  | B n =>
    have hn : 2 ≤ n := valid_B.mp ht
    rw [isBadPrime_B] at hp
    subst hp
    rw [weylGroupOrder_B]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  | C n =>
    have hn : 3 ≤ n := valid_C.mp ht
    rw [isBadPrime_C] at hp
    subst hp
    rw [weylGroupOrder_C]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    rw [isBadPrime_D] at hp
    subst hp
    rw [weylGroupOrder_D_of_one_le (by omega)]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  | E6 =>
    rw [isBadPrime_E6] at hp
    rcases hp with rfl | rfl <;> decide
  | E7 =>
    rw [isBadPrime_E7] at hp
    rcases hp with rfl | rfl <;> decide
  | E8 =>
    rw [isBadPrime_E8] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  | F4 =>
    rw [isBadPrime_F4] at hp
    rcases hp with rfl | rfl <;> decide
  | G2 =>
    rw [isBadPrime_G2] at hp
    rcases hp with rfl | rfl <;> decide

/-- For every valid Dynkin type `t`, the squarefree bad-prime product `t.badPrimeProd` divides
`t.weylGroupOrder`. -/
theorem badPrimeProd_dvd_weylGroupOrder {t : DynkinType} (ht : t.Valid) :
    t.badPrimeProd ∣ t.weylGroupOrder := by
  have hne : t.weylGroupOrder ≠ 0 := (weylGroupOrder_pos t).ne'
  rw [← Nat.prod_primeFactors_of_squarefree (squarefree_badPrimeProd t),
    Nat.prod_primeFactors_dvd_iff hne]
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  obtain ⟨hprime, hdvd, _⟩ := hp
  exact ⟨hprime, ((prime_dvd_badPrimeProd_iff hprime).mp hdvd).dvd_weylGroupOrder ht, hne⟩

private lemma prime_dvd_two_pow_three_iff {p : ℕ} (hp : p.Prime) : p ∣ 8 ↔ p = 2 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; decide⟩
  exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h))

private lemma prime_dvd_1152_iff {p : ℕ} (hp : p.Prime) : p ∣ 1152 ↔ p = 2 ∨ p = 3 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> decide⟩
  have hmul : p ∣ 2 ^ 7 * 3 ^ 2 := h
  rcases hp.dvd_mul.mp hmul with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3))

private lemma prime_dvd_12_iff {p : ℕ} (hp : p.Prime) : p ∣ 12 ↔ p = 2 ∨ p = 3 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> decide⟩
  have hmul : p ∣ 2 ^ 2 * 3 := h
  rcases hp.dvd_mul.mp hmul with h2 | h3
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)

/-- Exact classification of valid Dynkin types whose Weyl-group prime divisors coincide with their
Springer--Steinberg bad primes: among valid types, `(∀ p, p.Prime → (p ∣ t.weylGroupOrder ↔
t.IsBadPrime p))` holds if and only if `t = .B 2`, `t = .F4`, or `t = .G2`. -/
theorem forall_prime_dvd_weylGroupOrder_iff_isBadPrime {t : DynkinType} (ht : t.Valid) :
    (∀ p, p.Prime → (p ∣ t.weylGroupOrder ↔ t.IsBadPrime p)) ↔
      t = .B 2 ∨ t = .F4 ∨ t = .G2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases t with
    | A n =>
      have hn : 1 ≤ n := valid_A.mp ht
      have h2 : 2 ∣ (A n).weylGroupOrder := by
        rw [weylGroupOrder_A]
        exact Nat.dvd_factorial (by decide) (by omega)
      exact absurd ((h 2 Nat.prime_two).mp h2) (not_isBadPrime_A n 2)
    | B n =>
      have hn : 2 ≤ n := valid_B.mp ht
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact Or.inl rfl
      · have h3 : 3 ∣ (B n).weylGroupOrder := by
          rw [weylGroupOrder_B]
          exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) _
        have hbad := (h 3 Nat.prime_three).mp h3
        simp at hbad
    | C n =>
      have hn : 3 ≤ n := valid_C.mp ht
      have h3 : 3 ∣ (C n).weylGroupOrder := by
        rw [weylGroupOrder_C]
        exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) hn) _
      have hbad := (h 3 Nat.prime_three).mp h3
      simp at hbad
    | D n =>
      have hn : 4 ≤ n := valid_D.mp ht
      have h3 : 3 ∣ (D n).weylGroupOrder := by
        rw [weylGroupOrder_D_of_one_le (by omega)]
        exact dvd_mul_of_dvd_right (Nat.dvd_factorial (by decide) (by omega)) _
      have hbad := (h 3 Nat.prime_three).mp h3
      simp at hbad
    | E6 =>
      have hbad := (h 5 (by decide)).mp (by decide)
      simp at hbad
    | E7 =>
      have hbad := (h 5 (by decide)).mp (by decide)
      simp at hbad
    | E8 =>
      have hbad := (h 7 (by decide)).mp (by decide)
      simp at hbad
    | F4 => exact Or.inr (Or.inl rfl)
    | G2 => exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) p hp
    · change p ∣ 8 ↔ (B 2).IsBadPrime p
      rw [prime_dvd_two_pow_three_iff hp, isBadPrime_B]
    · rw [weylGroupOrder_F4, prime_dvd_1152_iff hp, isBadPrime_F4]
    · rw [weylGroupOrder_G2, prime_dvd_12_iff hp, isBadPrime_G2]

/-! ### 4. Simple Lie algebra dimensions and Borel--de Siebenthal / Springer centralizers -/

/-- The dimension `dim 𝔤(Φ) = rank(Φ) + |Φ|` of the simple Lie algebra / algebraic group attached
to a Dynkin type: `n * (n + 2)` for `A n`, `n * (2 * n + 1)` for `B n` and `C n`,
`n * (2 * n - 1)` for `D n` (`1 ≤ n`), `78` for `E6`, `133` for `E7`, `248` for `E8`, `52` for
`F4`, and `14` for `G2`. -/
def lieDim (t : DynkinType) : ℕ :=
  t.rank + t.numRoots

/-- Definitional unfolding of `TauCeti.DynkinType.lieDim`. -/
theorem lieDim_def (t : DynkinType) : t.lieDim = t.rank + t.numRoots :=
  rfl

/-- For every Dynkin type `t`, `t.lieDim = t.rank * (t.coxeterNumber + 1)`. -/
theorem lieDim_eq_rank_mul_coxeterNumber_add_one (t : DynkinType) :
    t.lieDim = t.rank * (t.coxeterNumber + 1) := by
  rw [lieDim_def, numRoots_eq_rank_mul_coxeterNumber]
  ring

/-- Type `A n` has Lie algebra dimension `n * (n + 2)`. -/
@[simp, grind =]
theorem lieDim_A (n : ℕ) : (A n).lieDim = n * (n + 2) := by
  rw [lieDim_def, rank_A, numRoots_A]
  ring

/-- Type `B n` has Lie algebra dimension `n * (2 * n + 1)`. -/
@[simp, grind =]
theorem lieDim_B (n : ℕ) : (B n).lieDim = n * (2 * n + 1) := by
  rw [lieDim_def, rank_B, numRoots_B]
  ring

/-- Type `C n` has Lie algebra dimension `n * (2 * n + 1)`. -/
@[simp, grind =]
theorem lieDim_C (n : ℕ) : (C n).lieDim = n * (2 * n + 1) := by
  rw [lieDim_def, rank_C, numRoots_C]
  ring

/-- Type `D n` has Lie algebra dimension `n + 2 * n * (n - 1)`. -/
@[simp, grind =]
theorem lieDim_D (n : ℕ) : (D n).lieDim = n + 2 * n * (n - 1) :=
  rfl

/-- For `1 ≤ n`, `(D n).lieDim = n * (2 * n - 1)`. -/
theorem lieDim_D_of_one_le {n : ℕ} (hn : 1 ≤ n) : (D n).lieDim = n * (2 * n - 1) := by
  rcases n with _ | m
  · omega
  · simp only [lieDim_D, Nat.add_sub_cancel]
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [h2]
    ring

/-- Type `E6` has Lie algebra dimension `78`. -/
@[simp, grind =] theorem lieDim_E6 : E6.lieDim = 78 := rfl

/-- Type `E7` has Lie algebra dimension `133`. -/
@[simp, grind =] theorem lieDim_E7 : E7.lieDim = 133 := rfl

/-- Type `E8` has Lie algebra dimension `248`. -/
@[simp, grind =] theorem lieDim_E8 : E8.lieDim = 248 := rfl

/-- Type `F4` has Lie algebra dimension `52`. -/
@[simp, grind =] theorem lieDim_F4 : F4.lieDim = 52 := rfl

/-- Type `G2` has Lie algebra dimension `14`. -/
@[simp, grind =] theorem lieDim_G2 : G2.lieDim = 14 := rfl

/-- Langlands/root-system duality preserves `lieDim`. -/
@[simp, grind =]
theorem lieDim_dual (t : DynkinType) : t.dual.lieDim = t.lieDim := by
  rw [lieDim_def, lieDim_def, rank_dual, numRoots_dual]

/-- Every valid Dynkin type has positive Lie algebra dimension. -/
theorem lieDim_pos {t : DynkinType} (ht : t.Valid) : 0 < t.lieDim := by
  have hr := rank_pos ht
  rw [lieDim_def]
  omega

/-- Strict dimension bound `E6.lieDim < 248`. -/
theorem lieDim_E6_lt_248 : E6.lieDim < 248 := by decide

/-- Strict dimension bound `E7.lieDim < 248`. -/
theorem lieDim_E7_lt_248 : E7.lieDim < 248 := by decide

/-- Strict dimension bound `F4.lieDim < 248`. -/
theorem lieDim_F4_lt_248 : F4.lieDim < 248 := by decide

/-- Strict dimension bound `G2.lieDim < 248`. -/
theorem lieDim_G2_lt_248 : G2.lieDim < 248 := by decide

/-- Predicate carving out Dynkin types in the `A` family. -/
def IsTypeA : DynkinType → Prop
  | .A _ => True
  | .B _ | .C _ | .D _ | .E6 | .E7 | .E8 | .F4 | .G2 => False

/-- Definitional unfolding of `TauCeti.DynkinType.IsTypeA`. -/
theorem isTypeA_def (t : DynkinType) :
    t.IsTypeA =
      match t with
      | .A _ => True
      | .B _ | .C _ | .D _ | .E6 | .E7 | .E8 | .F4 | .G2 => False :=
  rfl

/-- Decidability of `TauCeti.DynkinType.IsTypeA`. -/
instance instDecidablePredIsTypeA : DecidablePred IsTypeA := fun t ↦
  match t with
  | .A _ => inferInstanceAs (Decidable True)
  | .B _ | .C _ | .D _ | .E6 | .E7 | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp, grind .] theorem isTypeA_A (n : ℕ) : (A n).IsTypeA := trivial

@[simp, grind .] theorem not_isTypeA_B (n : ℕ) : ¬ (B n).IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_C (n : ℕ) : ¬ (C n).IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_D (n : ℕ) : ¬ (D n).IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_E6 : ¬ E6.IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_E7 : ¬ E7.IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_E8 : ¬ E8.IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_F4 : ¬ F4.IsTypeA := not_false

@[simp, grind .] theorem not_isTypeA_G2 : ¬ G2.IsTypeA := not_false

/-- Characterization of `t.IsTypeA` as `∃ n, t = .A n`. -/
theorem isTypeA_iff_exists (t : DynkinType) : t.IsTypeA ↔ ∃ n, t = .A n := by
  cases t <;> simp

/-- Langlands/root-system duality preserves `IsTypeA`. -/
@[simp, grind =]
theorem isTypeA_dual_iff (t : DynkinType) : t.dual.IsTypeA ↔ t.IsTypeA := by
  cases t <;> simp

/-- Predicate carving out the four classical Dynkin families `A`, `B`, `C`, `D`. -/
def IsClassical : DynkinType → Prop
  | .A _ | .B _ | .C _ | .D _ => True
  | .E6 | .E7 | .E8 | .F4 | .G2 => False

/-- Definitional unfolding of `TauCeti.DynkinType.IsClassical`. -/
theorem isClassical_def (t : DynkinType) :
    t.IsClassical =
      match t with
      | .A _ | .B _ | .C _ | .D _ => True
      | .E6 | .E7 | .E8 | .F4 | .G2 => False :=
  rfl

/-- Decidability of `TauCeti.DynkinType.IsClassical`. -/
instance instDecidablePredIsClassical : DecidablePred IsClassical := fun t ↦
  match t with
  | .A _ | .B _ | .C _ | .D _ => inferInstanceAs (Decidable True)
  | .E6 | .E7 | .E8 | .F4 | .G2 => inferInstanceAs (Decidable False)

@[simp, grind .] theorem isClassical_A (n : ℕ) : (A n).IsClassical := trivial

@[simp, grind .] theorem isClassical_B (n : ℕ) : (B n).IsClassical := trivial

@[simp, grind .] theorem isClassical_C (n : ℕ) : (C n).IsClassical := trivial

@[simp, grind .] theorem isClassical_D (n : ℕ) : (D n).IsClassical := trivial

@[simp, grind .] theorem not_isClassical_E6 : ¬ E6.IsClassical := not_false

@[simp, grind .] theorem not_isClassical_E7 : ¬ E7.IsClassical := not_false

@[simp, grind .] theorem not_isClassical_E8 : ¬ E8.IsClassical := not_false

@[simp, grind .] theorem not_isClassical_F4 : ¬ F4.IsClassical := not_false

@[simp, grind .] theorem not_isClassical_G2 : ¬ G2.IsClassical := not_false

/-- Every type-`A` Dynkin symbol is classical. -/
theorem IsTypeA.isClassical {t : DynkinType} (h : t.IsTypeA) : t.IsClassical := by
  cases t <;> simp_all

/-- Langlands/root-system duality preserves `IsClassical`. -/
@[simp, grind =]
theorem isClassical_dual_iff (t : DynkinType) : t.dual.IsClassical ↔ t.IsClassical := by
  cases t <;> simp

/-- Borel--de Siebenthal / Springer centralizer admissibility: `child` is an admissible simple
factor of a centralizer (or closed reductive subgroup of maximal rank) in `parent` if
`child.lieDim ≤ parent.lieDim`, type-`A` parents have only type-`A` factors, and classical parents
(`A`, `B`, `C`, `D`) have only classical factors. -/
def IsAdmissibleCentralizerFactor (parent child : DynkinType) : Prop :=
  child.lieDim ≤ parent.lieDim ∧
    (parent.IsTypeA → child.IsTypeA) ∧
    (parent.IsClassical → child.IsClassical)

/-- Definitional unfolding of `TauCeti.DynkinType.IsAdmissibleCentralizerFactor`. -/
theorem isAdmissibleCentralizerFactor_def (parent child : DynkinType) :
    IsAdmissibleCentralizerFactor parent child =
      (child.lieDim ≤ parent.lieDim ∧
        (parent.IsTypeA → child.IsTypeA) ∧
        (parent.IsClassical → child.IsClassical)) :=
  rfl

/-- Characterization of `IsAdmissibleCentralizerFactor parent child`. -/
@[simp, grind =]
theorem isAdmissibleCentralizerFactor_iff (parent child : DynkinType) :
    IsAdmissibleCentralizerFactor parent child ↔
      child.lieDim ≤ parent.lieDim ∧
        (parent.IsTypeA → child.IsTypeA) ∧
        (parent.IsClassical → child.IsClassical) :=
  Iff.rfl

/-- Decidability of `TauCeti.DynkinType.IsAdmissibleCentralizerFactor`. -/
instance instDecidableRelIsAdmissibleCentralizerFactor (parent : DynkinType) :
    DecidablePred (IsAdmissibleCentralizerFactor parent) := fun child ↦
  inferInstanceAs
    (Decidable
      (child.lieDim ≤ parent.lieDim ∧
        (parent.IsTypeA → child.IsTypeA) ∧
        (parent.IsClassical → child.IsClassical)))

/-- Reflexivity of `IsAdmissibleCentralizerFactor`. -/
theorem IsAdmissibleCentralizerFactor.refl (t : DynkinType) :
    IsAdmissibleCentralizerFactor t t :=
  ⟨le_rfl, id, id⟩

/-- Transitivity of `IsAdmissibleCentralizerFactor`. -/
theorem IsAdmissibleCentralizerFactor.trans {t₁ t₂ t₃ : DynkinType}
    (h₁₂ : IsAdmissibleCentralizerFactor t₁ t₂) (h₂₃ : IsAdmissibleCentralizerFactor t₂ t₃) :
    IsAdmissibleCentralizerFactor t₁ t₃ :=
  ⟨h₂₃.1.trans h₁₂.1, fun hA ↦ h₂₃.2.1 (h₁₂.2.1 hA), fun hC ↦ h₂₃.2.2 (h₁₂.2.2 hC)⟩

/-- Langlands/root-system duality invariance of `IsAdmissibleCentralizerFactor`. -/
@[grind =]
theorem isAdmissibleCentralizerFactor_dual_iff (parent child : DynkinType) :
    IsAdmissibleCentralizerFactor parent.dual child.dual ↔
      IsAdmissibleCentralizerFactor parent child := by
  simp

/-- **Springer's centralizer bad-prime monotonicity theorem**: if `child` is an admissible
centralizer factor of `parent`, then every bad prime of `child` is a bad prime of `parent`. -/
theorem IsAdmissibleCentralizerFactor.isBadPrime {parent child : DynkinType} {p : ℕ}
    (hadm : IsAdmissibleCentralizerFactor parent child) (hp : child.IsBadPrime p) :
    parent.IsBadPrime p := by
  obtain ⟨hdim, hA, hClass⟩ := hadm
  cases parent with
  | A n =>
    obtain ⟨m, rfl⟩ := (isTypeA_iff_exists child).mp (hA (isTypeA_A n))
    exact (not_isBadPrime_A m p hp).elim
  | B n =>
    have hcl := hClass (isClassical_B n)
    cases child <;> simp_all
  | C n =>
    have hcl := hClass (isClassical_C n)
    cases child <;> simp_all
  | D n =>
    have hcl := hClass (isClassical_D n)
    cases child <;> simp_all
  | E6 =>
    cases child with
    | E8 => simp only [lieDim_E8, lieDim_E6] at hdim; omega
    | _ => simp_all
  | E7 =>
    cases child with
    | E8 => simp only [lieDim_E8, lieDim_E7] at hdim; omega
    | _ => simp_all
  | F4 =>
    cases child with
    | E8 => simp only [lieDim_E8, lieDim_F4] at hdim; omega
    | _ => simp_all
  | G2 =>
    cases child with
    | E8 => simp only [lieDim_E8, lieDim_G2] at hdim; omega
    | _ => simp_all
  | E8 =>
    cases child <;> simp_all <;> tauto

/-- Single-factor divisibility under `IsAdmissibleCentralizerFactor`: `child.badPrimeProd` divides
`parent.badPrimeProd`. -/
theorem IsAdmissibleCentralizerFactor.badPrimeProd_dvd {parent child : DynkinType}
    (hadm : IsAdmissibleCentralizerFactor parent child) :
    child.badPrimeProd ∣ parent.badPrimeProd := by
  rw [← groupBadPrimeProd_singleton, ← groupBadPrimeProd_singleton]
  refine dvd_groupBadPrimeProd_of_forall_imp ?_
  rintro p ⟨c, hc, hp⟩
  rw [Finset.mem_singleton] at hc
  subst hc
  exact ⟨parent, Finset.mem_singleton_self parent, hadm.isBadPrime hp⟩

/-- Multi-factor Borel--de Siebenthal / Springer divisibility: if every simple factor in
`childFactors` is an admissible centralizer factor of some simple factor in `parentFactors`, then
`groupBadPrimeProd childFactors` divides `groupBadPrimeProd parentFactors`. -/
theorem dvd_groupBadPrimeProd_of_admissibleCentralizerFactors
    {parentFactors childFactors : Finset DynkinType}
    (hadm : ∀ c ∈ childFactors, ∃ t ∈ parentFactors, IsAdmissibleCentralizerFactor t c) :
    groupBadPrimeProd childFactors ∣ groupBadPrimeProd parentFactors :=
  dvd_groupBadPrimeProd_of_forall_imp fun _ ⟨c, hc, hp⟩ ↦
    let ⟨t, ht, htc⟩ := hadm c hc
    ⟨t, ht, htc.isBadPrime hp⟩

/-- Multi-factor unit transfer under centralizer admissibility: over any commutative semiring `R`,
if `(groupBadPrimeProd parentFactors : R)` is a unit and every `c ∈ childFactors` is an admissible
centralizer factor of some `t ∈ parentFactors`, then `(groupBadPrimeProd childFactors : R)` is a
unit. -/
theorem isUnit_natCast_groupBadPrimeProd_of_admissibleCentralizerFactors
    {R : Type*} [CommSemiring R] {parentFactors childFactors : Finset DynkinType}
    (hadm : ∀ c ∈ childFactors, ∃ t ∈ parentFactors, IsAdmissibleCentralizerFactor t c)
    (hunit : IsUnit (groupBadPrimeProd parentFactors : R)) :
    IsUnit (groupBadPrimeProd childFactors : R) := by
  obtain ⟨k, hk⟩ := dvd_groupBadPrimeProd_of_admissibleCentralizerFactors hadm
  rw [hk, Nat.cast_mul] at hunit
  exact isUnit_of_mul_isUnit_left hunit

/-! ### 5. Explicit positive and negative witnesses -/

/-- Positive witness: `B 2` has Weyl prime divisors equal to its bad primes (`{2}`). -/
theorem forall_prime_dvd_weylGroupOrder_B_two :
    ∀ p, p.Prime → (p ∣ (B 2).weylGroupOrder ↔ (B 2).IsBadPrime p) :=
  (forall_prime_dvd_weylGroupOrder_iff_isBadPrime (by simp)).mpr (Or.inl rfl)

/-- Positive witness: `F4` has Weyl prime divisors equal to its bad primes (`{2, 3}`). -/
theorem forall_prime_dvd_weylGroupOrder_F4 :
    ∀ p, p.Prime → (p ∣ F4.weylGroupOrder ↔ F4.IsBadPrime p) :=
  (forall_prime_dvd_weylGroupOrder_iff_isBadPrime valid_F4).mpr (Or.inr (Or.inl rfl))

/-- Positive witness: `G2` has Weyl prime divisors equal to its bad primes (`{2, 3}`). -/
theorem forall_prime_dvd_weylGroupOrder_G2 :
    ∀ p, p.Prime → (p ∣ G2.weylGroupOrder ↔ G2.IsBadPrime p) :=
  (forall_prime_dvd_weylGroupOrder_iff_isBadPrime valid_G2).mpr (Or.inr (Or.inr rfl))

/-- Negative witness: `A 1` has `2 ∣ |W(A₁)| = 2` while `2` is not a bad prime of `A 1`. -/
theorem not_forall_prime_dvd_weylGroupOrder_A_one :
    ¬ ∀ p, p.Prime → (p ∣ (A 1).weylGroupOrder ↔ (A 1).IsBadPrime p) := by
  rw [forall_prime_dvd_weylGroupOrder_iff_isBadPrime (by simp)]
  simp

/-- Negative witness: `B 3` has `3 ∣ |W(B₃)| = 48` while `3` is not a bad prime of `B 3`. -/
theorem not_forall_prime_dvd_weylGroupOrder_B_three :
    ¬ ∀ p, p.Prime → (p ∣ (B 3).weylGroupOrder ↔ (B 3).IsBadPrime p) := by
  rw [forall_prime_dvd_weylGroupOrder_iff_isBadPrime (by simp)]
  simp

/-- Negative witness: `E6` has `5 ∣ |W(E₆)| = 51840` while `5` is not a bad prime of `E6`. -/
theorem not_forall_prime_dvd_weylGroupOrder_E6 :
    ¬ ∀ p, p.Prime → (p ∣ E6.weylGroupOrder ↔ E6.IsBadPrime p) := by
  rw [forall_prime_dvd_weylGroupOrder_iff_isBadPrime valid_E6]
  simp

/-- Negative witness: `E8` has `7 ∣ |W(E₈)| = 696729600` while `7` is not a bad prime of `E8`. -/
theorem not_forall_prime_dvd_weylGroupOrder_E8 :
    ¬ ∀ p, p.Prime → (p ∣ E8.weylGroupOrder ↔ E8.IsBadPrime p) := by
  rw [forall_prime_dvd_weylGroupOrder_iff_isBadPrime valid_E8]
  simp

/-- Concrete group bad-prime product witness: `groupBadPrimeProd {.A 3, .B 2} = 2`. -/
theorem groupBadPrimeProd_A3_B2 : groupBadPrimeProd {.A 3, .B 2} = 2 := by
  rw [groupBadPrimeProd_def, groupBadPrimeFinset_insert, groupBadPrimeFinset_singleton]
  decide

/-- Concrete group bad-prime product witness: `groupBadPrimeProd {.E6, .G2} = 6`. -/
theorem groupBadPrimeProd_E6_G2 : groupBadPrimeProd {.E6, .G2} = 6 := by
  rw [groupBadPrimeProd_def, groupBadPrimeFinset_insert, groupBadPrimeFinset_singleton]
  decide

/-- Concrete group bad-prime product witness: `groupBadPrimeProd {.E8} = 30`. -/
theorem groupBadPrimeProd_E8_singleton : groupBadPrimeProd {.E8} = 30 := by
  simp

/-- Positive centralizer admissibility witness: `E6` is an admissible centralizer factor of `E7`
(`78 ≤ 133`). -/
theorem isAdmissibleCentralizerFactor_E7_E6 : IsAdmissibleCentralizerFactor .E7 .E6 := by decide

/-- Negative centralizer admissibility witness: `E8` is not an admissible centralizer factor of `E7`
(`248 > 133`). -/
theorem not_isAdmissibleCentralizerFactor_E7_E8 : ¬ IsAdmissibleCentralizerFactor .E7 .E8 := by
  decide

/-- Negative centralizer admissibility witness: `G2` (`dim = 14`) is not an admissible centralizer
factor of classical `B 3` (`dim = 21`). -/
theorem not_isAdmissibleCentralizerFactor_B3_G2 : ¬ IsAdmissibleCentralizerFactor (.B 3) .G2 := by
  decide

end TauCeti.DynkinType
