/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.LatticeNormalReflection.LatticeReflection
public import PaperLib.GroupTheory.Order.Spectrum
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import TauCeti.Data.ZMod.Two

/-!
# Unique Involution, Element-Order Spectrum, and Dedekind/Hamiltonian Classification of `Q_{4n}`

This module bridges `TauCeti`'s coset-parity and rotation-subgroup infrastructure for the
generalized quaternion (dicyclic) groups `QuaternionGroup n` ($Q_{4n}$, $n \in \mathbb{N}$) with
their exact element-order spectrum (`Monoid.orderSpectrum`), prime spectrum and Gruenberg–Kegel
prime graph (`Monoid.primeSpectrum`, `Monoid.primeGraph`), unique involution rigidity, exact
element counts by order, and the classification of Dedekind and Hamiltonian generalized quaternion
groups (`Group.IsDedekind`, `Group.IsHamiltonian`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

None; this module provides interoperability results connecting `QuaternionGroup`,
`TauCeti.quaternionCosetParity`, `TauCeti.quaternionRotations`, `Monoid.orderSpectrum`,
`Monoid.primeSpectrum`, `Monoid.primeGraph`, `Group.IsDedekind`, and `Group.IsHamiltonian`.

## Main results

* **Coset parity and rotation subgroup**:
  `PaperLib.GroupTheory.OrderOfElement.quaternionCosetParity_ker_eq_rotations`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionCosetParity_eq_one_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionCosetParity_ne_one_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionCosetParity_eq_ofAdd_one_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionRotations_isCoatom`, and
  `PaperLib.GroupTheory.OrderOfElement.quaternionCosetParity_maximalCyclicIndexTwo`.
* **Element-order spectrum, prime graph, and unique involution**:
  `PaperLib.GroupTheory.OrderOfElement.mem_quaternionGroup_orderSpectrum_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionTwoPow_orderSpectrum`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_orderSpectrum`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionZero_orderSpectrum`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionZero_range_orderOf`,
  `PaperLib.GroupTheory.OrderOfElement.mem_quaternionGroup_primeSpectrum_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_primeSpectrum`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_connected_primeGraph`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_uniqueElement_orderTwo`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_card_orderOf_eq_two`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_card_orderOf_eq_four_of_odd`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_card_orderOf_eq_four_of_even`, and
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_order_counts`.
* **Dedekind and Hamiltonian characterization**:
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_subgroup_classification`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_isDedekind`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionEight_isHamiltonian`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_isDedekind_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_isHamiltonian_iff`,
  `PaperLib.GroupTheory.OrderOfElement.quaternionGroup_zero_not_isDedekind`, and concrete
  separation theorems for `QuaternionGroup 1`, `QuaternionGroup 2`, `QuaternionGroup 4`, and
  `DihedralGroup 4`.

## References

* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in
  Mathematics **80**, Springer-Verlag, New York, 1996, doi:10.1007/978-1-4419-8594-1.
* J. J. Rotman, *An Introduction to the Theory of Groups*, 4th ed., Graduate Texts in
  Mathematics **148**, Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4176-8.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, Providence, RI, 2008, doi:10.1090/gsm/092.
-/

public section

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### 1. Private Arithmetic and Element Helpers -/

private lemma a_pow {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (QuaternionGroup.a i : QuaternionGroup n) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * n))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private lemma inv_a {n : ℕ} (i : ZMod (2 * n)) :
    (QuaternionGroup.a i : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right
    (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])

private lemma a_zpow {n : ℕ} (i : ZMod (2 * n)) (k : ℤ) :
    (QuaternionGroup.a i : QuaternionGroup n) ^ k =
      QuaternionGroup.a (i * (k : ZMod (2 * n))) := by
  cases k with
  | ofNat m => simp [a_pow]
  | negSucc m =>
    rw [zpow_negSucc, a_pow, inv_a]
    congr 1
    push_cast
    ring

private lemma a_n_ne_one {n : ℕ} [NeZero n] :
    (QuaternionGroup.a (n : ZMod (2 * n)) : QuaternionGroup n) ≠ 1 := by
  intro h
  rw [QuaternionGroup.one_def] at h
  have hval := congrArg ZMod.val (QuaternionGroup.a.inj h)
  have hn : n < 2 * n := by have := NeZero.pos n; omega
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hn] at hval
  exact NeZero.ne n hval

private lemma two_mul_n_zmod_eq_zero (n : ℕ) :
    (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  rw [← two_mul, show (2 : ZMod (2 * n)) * n = ((2 * n : ℕ) : ZMod (2 * n)) by
    push_cast; ring, ZMod.natCast_self]

private lemma a_n_mem_center_aux (n : ℕ) :
    (QuaternionGroup.a (n : ZMod (2 * n)) : QuaternionGroup n) ∈
      Subgroup.center (QuaternionGroup n) := by
  rw [Subgroup.mem_center_iff]
  intro y
  rcases y with j | j
  · simp only [QuaternionGroup.a_mul_a, add_comm]
  · simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, QuaternionGroup.xa.injEq]
    have h2n := two_mul_n_zmod_eq_zero n
    calc
      j + (n : ZMod (2 * n)) = j + (n : ZMod (2 * n)) - 0 := by ring
      _ = j + (n : ZMod (2 * n)) - ((n : ZMod (2 * n)) + n) := by rw [h2n]
      _ = j - (n : ZMod (2 * n)) := by ring

private lemma two_mul_eq_zero_zmod_iff {n : ℕ} [NeZero n] (i : ZMod (2 * n)) :
    i + i = 0 ↔ i = 0 ∨ i = (n : ZMod (2 * n)) := by
  refine ⟨fun hi ↦ ?_, ?_⟩
  · have hcast : ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val i, two_mul i, hi]
    have hdvd : 2 * n ∣ 2 * i.val := (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * n)).mp hcast
    have hndvd : n ∣ i.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    obtain ⟨q, hq⟩ := hndvd
    have hlt : i.val < 2 * n := i.val_lt
    have hq_lt : q < 2 := by
      by_contra hge
      have hge2 : 2 ≤ q := by omega
      have hle : 2 * n ≤ n * q := by
        calc
          2 * n = n * 2 := mul_comm 2 n
          _ ≤ n * q := Nat.mul_le_mul_left n hge2
      omega
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      rw [← ZMod.natCast_zmod_val i, hq, mul_zero, Nat.cast_zero]
    · right
      rw [← ZMod.natCast_zmod_val i, hq, mul_one]
  · rintro (rfl | rfl)
    · simp
    · exact two_mul_n_zmod_eq_zero n

/-! ### 2. Coset Parity and Maximal Cyclic Index-2 Rotation Subgroup -/

/-- The kernel of `TauCeti.quaternionCosetParity n` is `TauCeti.quaternionRotations n`. -/
theorem quaternionCosetParity_ker_eq_rotations (n : ℕ) :
    (TauCeti.quaternionCosetParity n).ker = TauCeti.quaternionRotations n := by
  ext g
  rw [MonoidHom.mem_ker, TauCeti.mem_quaternionRotations_iff]
  rcases g with i | i
  · simp [TauCeti.quaternionCosetParity_a]
  · simp only [TauCeti.quaternionCosetParity_xa, reduceCtorEq, exists_false, iff_false]
    intro h
    exact absurd (Multiplicative.ofAdd.injective h) (by decide)

/-- Coset parity is `1` if and only if the element lies in the quaternion rotation subgroup. -/
theorem quaternionCosetParity_eq_one_iff {n : ℕ} {g : QuaternionGroup n} :
    TauCeti.quaternionCosetParity n g = 1 ↔ g ∈ TauCeti.quaternionRotations n := by
  rw [← quaternionCosetParity_ker_eq_rotations n, MonoidHom.mem_ker]

/-- Coset parity is nontrivial if and only if the element lies outside the rotation subgroup. -/
theorem quaternionCosetParity_ne_one_iff {n : ℕ} {g : QuaternionGroup n} :
    TauCeti.quaternionCosetParity n g ≠ 1 ↔ g ∉ TauCeti.quaternionRotations n :=
  quaternionCosetParity_eq_one_iff.not

/-- Coset parity equals `Multiplicative.ofAdd 1` iff the element lies outside the rotations. -/
theorem quaternionCosetParity_eq_ofAdd_one_iff {n : ℕ} {g : QuaternionGroup n} :
    TauCeti.quaternionCosetParity n g = Multiplicative.ofAdd 1 ↔
      g ∉ TauCeti.quaternionRotations n := by
  rw [← quaternionCosetParity_ne_one_iff]
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rcases (TauCeti.quaternionCosetParity n g).eq_one_or_eq_ofAdd_one with h | h
  · simp [h, hne.symm]
  · simp [h, hne]

/-- Because `TauCeti.quaternionRotations n` has prime index `2`, it is a maximal subgroup
(a coatom in `Subgroup (QuaternionGroup n)`). -/
theorem quaternionRotations_isCoatom (n : ℕ) : IsCoatom (TauCeti.quaternionRotations n) :=
  Subgroup.isCoatom_of_index_prime (by rw [TauCeti.index_quaternionRotations]; exact Nat.prime_two)

/-- Bundle characterization of `TauCeti.quaternionRotations n` as the kernel of coset parity,
a normal cyclic subgroup of index `2`, and a maximal subgroup (coatom). -/
theorem quaternionCosetParity_maximalCyclicIndexTwo (n : ℕ) :
    (TauCeti.quaternionCosetParity n).ker = TauCeti.quaternionRotations n ∧
      (TauCeti.quaternionRotations n).Normal ∧
      IsCyclic (TauCeti.quaternionRotations n) ∧
      (TauCeti.quaternionRotations n).index = 2 ∧
      IsCoatom (TauCeti.quaternionRotations n) :=
  ⟨quaternionCosetParity_ker_eq_rotations n,
    TauCeti.quaternionRotations_normal n,
    TauCeti.isCyclic_quaternionRotations n,
    TauCeti.index_quaternionRotations n,
    quaternionRotations_isCoatom n⟩

/-- The rotation subgroup equals the cyclic subgroup generated by `QuaternionGroup.a 1`. -/
theorem quaternionRotations_eq_zpowers_a_one (n : ℕ) :
    TauCeti.quaternionRotations n = Subgroup.zpowers (QuaternionGroup.a 1) := by
  ext g
  rw [TauCeti.mem_quaternionRotations_iff, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    exact ⟨k, by rw [a_zpow, one_mul]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ZMod (2 * n)), by rw [a_zpow, one_mul]⟩

/-- The natural-number cardinality of `TauCeti.quaternionRotations n` is `2 * n`. -/
theorem quaternionRotations_card (n : ℕ) : Nat.card (TauCeti.quaternionRotations n) = 2 * n := by
  rw [Nat.card_congr (TauCeti.quaternionRotationsMulEquiv n).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The natural-number cardinality of `QuaternionGroup n` is `4 * n`. -/
theorem quaternionGroup_card_eq_four_mul (n : ℕ) : Nat.card (QuaternionGroup n) = 4 * n := by
  rcases eq_zero_or_neZero n with rfl | hn
  · rw [Nat.card_congr QuaternionGroup.quaternionGroupZeroEquivDihedralGroupZero.toEquiv,
      DihedralGroup.nat_card, mul_zero, mul_zero]
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-! ### 3. Element-Order Spectrum and Unique Involution of `Q_{4n}` -/

/-- Every element outside `TauCeti.quaternionRotations n` squares to `QuaternionGroup.a n`. -/
theorem quaternionGroup_sq_eq_a_n_of_notMem_rotations {n : ℕ} {g : QuaternionGroup n}
    (hg : g ∉ TauCeti.quaternionRotations n) :
    g ^ 2 = QuaternionGroup.a n := by
  rcases g with i | i
  · exact absurd (TauCeti.a_mem_quaternionRotations i) hg
  · exact QuaternionGroup.xa_sq i

/-- For `n ≠ 0`, every element outside `TauCeti.quaternionRotations n` has order `4`. -/
theorem quaternionGroup_orderOf_eq_four_of_notMem_rotations {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : g ∉ TauCeti.quaternionRotations n) :
    orderOf g = 4 := by
  rcases g with i | i
  · exact absurd (TauCeti.a_mem_quaternionRotations i) hg
  · exact QuaternionGroup.orderOf_xa i

/-- For `n ≠ 0`, every element with nontrivial coset parity has order `4`. -/
theorem quaternionGroup_orderOf_eq_four_of_cosetParity_ne_one {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : TauCeti.quaternionCosetParity n g ≠ 1) :
    orderOf g = 4 :=
  quaternionGroup_orderOf_eq_four_of_notMem_rotations (quaternionCosetParity_ne_one_iff.mp hg)

/-- The element order of a rotation element agrees with its image under
`TauCeti.quaternionRotationsMulEquiv`. -/
theorem quaternionRotations_orderOf_eq_mulEquiv {n : ℕ}
    (x : TauCeti.quaternionRotations n) :
    orderOf (x : QuaternionGroup n) = orderOf (TauCeti.quaternionRotationsMulEquiv n x) := by
  rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq]

/-- Every element in `TauCeti.quaternionRotations n` has order dividing `2 * n`. -/
theorem quaternionRotations_orderOf_dvd {n : ℕ} {g : QuaternionGroup n}
    (hg : g ∈ TauCeti.quaternionRotations n) :
    orderOf g ∣ 2 * n := by
  obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hg
  apply orderOf_dvd_of_pow_eq_one
  rw [a_pow, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ZMod (2 * n)) * n = ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring,
    ZMod.natCast_self, mul_zero, QuaternionGroup.a_zero]

/-- For `n ≠ 0`, every divisor `d ∣ 2 * n` is realized as the order of a rotation element. -/
theorem exists_mem_quaternionRotations_orderOf_eq {n : ℕ} [NeZero n] {d : ℕ}
    (hd : d ∣ 2 * n) :
    ∃ g ∈ TauCeti.quaternionRotations n, orderOf g = d := by
  have hn : 0 < n := NeZero.pos n
  have h2n : 0 < 2 * n := by positivity
  have hdiv : 2 * n / d ∣ 2 * n := Nat.div_dvd_of_dvd hd
  refine ⟨(QuaternionGroup.a 1 : QuaternionGroup n) ^ (2 * n / d), ?_, ?_⟩
  · rw [quaternionRotations_eq_zpowers_a_one]
    exact Subgroup.npow_mem_zpowers (QuaternionGroup.a 1) (2 * n / d)
  · rw [orderOf_pow, QuaternionGroup.orderOf_a_one, Nat.gcd_eq_right hdiv,
      Nat.div_div_self hd h2n.ne']

/-- Exact element-order spectrum of `QuaternionGroup n` for `n ≠ 0`: an integer `d` belongs to
`Monoid.orderSpectrum (QuaternionGroup n)` if and only if `d ∣ 2 * n` or `d = 4`. -/
theorem mem_quaternionGroup_orderSpectrum_iff {n : ℕ} [NeZero n] {d : ℕ} :
    d ∈ Monoid.orderSpectrum (QuaternionGroup n) ↔ d ∣ 2 * n ∨ d = 4 := by
  rw [Monoid.mem_orderSpectrum_iff]
  constructor
  · rintro ⟨g, _, rfl⟩
    by_cases hg : g ∈ TauCeti.quaternionRotations n
    · exact Or.inl (quaternionRotations_orderOf_dvd hg)
    · exact Or.inr (quaternionGroup_orderOf_eq_four_of_notMem_rotations hg)
  · rintro (hd | rfl)
    · obtain ⟨g, _, rfl⟩ := exists_mem_quaternionRotations_orderOf_eq hd
      exact ⟨g, isOfFinOrder_of_finite g, rfl⟩
    · exact ⟨QuaternionGroup.xa 0, isOfFinOrder_of_finite _, QuaternionGroup.orderOf_xa 0⟩

/-- For `k ≥ 1`, the order spectrum of `QuaternionGroup (2 ^ k)` is the divisor set of
`2 ^ (k + 1)`. -/
theorem quaternionTwoPow_orderSpectrum {k : ℕ} (hk : 1 ≤ k) :
    Monoid.orderSpectrum (QuaternionGroup (2 ^ k)) = {d : ℕ | d ∣ 2 ^ (k + 1)} := by
  ext d
  rw [mem_quaternionGroup_orderSpectrum_iff, Set.mem_ofPred_eq,
    show 2 * 2 ^ k = 2 ^ (k + 1) by ring]
  have h4 : 4 ∣ 2 ^ (k + 1) := by
    change 2 ^ 2 ∣ 2 ^ (k + 1)
    exact pow_dvd_pow 2 (by omega)
  exact ⟨fun h ↦ h.elim id (fun h4eq ↦ h4eq ▸ h4), Or.inl⟩

/-- The element-order spectrum of `Q_8 = QuaternionGroup 2` is `{1, 2, 4}`. -/
theorem quaternionEight_orderSpectrum :
    Monoid.orderSpectrum (QuaternionGroup 2) = ({1, 2, 4} : Set ℕ) := by
  ext d
  rw [mem_quaternionGroup_orderSpectrum_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hd | rfl)
    · have hle : d ≤ 4 := Nat.le_of_dvd (by decide) hd
      interval_cases d <;> simp_all
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> decide

private lemma quaternionZero_a_orderOf_eq_zero {i : ZMod (2 * 0)} (hi : i ≠ 0) :
    orderOf (QuaternionGroup.a i : QuaternionGroup 0) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro k hk hpow
  rw [a_pow, QuaternionGroup.one_def, QuaternionGroup.a.injEq] at hpow
  have hk0 : (k : ZMod (2 * 0)) ≠ 0 := by
    have : CharZero (ZMod (2 * 0)) := ZMod.charZero
    exact Nat.cast_ne_zero.mpr hk.ne'
  have hnz : NoZeroDivisors (ZMod (2 * 0)) := by
    change NoZeroDivisors ℤ
    infer_instance
  exact absurd hpow (mul_ne_zero hi hk0)

private lemma quaternionZero_xa_orderOf_eq_two (i : ZMod (2 * 0)) :
    orderOf (QuaternionGroup.xa i : QuaternionGroup 0) = 2 := by
  refine orderOf_eq_prime ?_ (fun h ↦ by rw [QuaternionGroup.one_def] at h; nomatch h)
  rw [QuaternionGroup.xa_sq, Nat.cast_zero, QuaternionGroup.a_zero]

/-- At `n = 0`, the finite element-order spectrum `Monoid.orderSpectrum (QuaternionGroup 0)` is
`{1, 2}`. -/
theorem quaternionZero_orderSpectrum :
    Monoid.orderSpectrum (QuaternionGroup 0) = ({1, 2} : Set ℕ) := by
  ext d
  rw [Monoid.mem_orderSpectrum_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hfin, rfl⟩
    rcases g with i | i
    · by_cases hi : i = 0
      · subst hi
        exact Or.inl orderOf_one
      · have hpos : 0 < orderOf (QuaternionGroup.a i : QuaternionGroup 0) := hfin.orderOf_pos
        rw [quaternionZero_a_orderOf_eq_zero hi] at hpos
        omega
    · exact Or.inr (quaternionZero_xa_orderOf_eq_two i)
  · rintro (rfl | rfl)
    · exact ⟨1, IsOfFinOrder.one, orderOf_one⟩
    · exact ⟨QuaternionGroup.xa 0,
        orderOf_pos_iff.mp (by rw [quaternionZero_xa_orderOf_eq_two]; decide),
        quaternionZero_xa_orderOf_eq_two 0⟩

/-- At `n = 0`, the full range of `orderOf` on `QuaternionGroup 0` (including infinite-order
rotations `0`) is `{0, 1, 2}`. -/
theorem quaternionZero_range_orderOf :
    Set.range (orderOf : QuaternionGroup 0 → ℕ) = ({0, 1, 2} : Set ℕ) := by
  ext d
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rcases g with i | i
    · by_cases hi : i = 0
      · subst hi
        exact Or.inr (Or.inl orderOf_one)
      · exact Or.inl (quaternionZero_a_orderOf_eq_zero hi)
    · exact Or.inr (Or.inr (quaternionZero_xa_orderOf_eq_two i))
  · rintro (rfl | rfl | rfl)
    · exact ⟨QuaternionGroup.a 1, QuaternionGroup.orderOf_a_one⟩
    · exact ⟨1, orderOf_one⟩
    · exact ⟨QuaternionGroup.xa 0, quaternionZero_xa_orderOf_eq_two 0⟩

/-- Exact prime spectrum of `QuaternionGroup n` for `n ≠ 0`: a natural number `p` lies in
`Monoid.primeSpectrum (QuaternionGroup n)` iff `p.Prime` and `p ∣ 2 * n`. -/
theorem mem_quaternionGroup_primeSpectrum_iff {n : ℕ} [NeZero n] {p : ℕ} :
    p ∈ Monoid.primeSpectrum (QuaternionGroup n) ↔ p.Prime ∧ p ∣ 2 * n := by
  rw [Monoid.mem_primeSpectrum_iff, mem_quaternionGroup_orderSpectrum_iff]
  constructor
  · rintro ⟨hd | rfl, hp⟩
    · exact ⟨hp, hd⟩
    · exact absurd hp (by decide)
  · rintro ⟨hp, hd⟩
    exact ⟨Or.inl hd, hp⟩

/-- The prime spectrum of `Q_8 = QuaternionGroup 2` is `{2}`. -/
theorem quaternionEight_primeSpectrum :
    Monoid.primeSpectrum (QuaternionGroup 2) = ({2} : Set ℕ) := by
  ext p
  rw [mem_quaternionGroup_primeSpectrum_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hd⟩
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hd
    interval_cases p <;> first | exact absurd hd (by decide) | exact absurd hp (by decide) | rfl
  · rintro rfl
    exact ⟨Nat.prime_two, by decide⟩

/-- For every `n ≠ 0`, the Gruenberg–Kegel prime graph `Monoid.primeGraph (QuaternionGroup n)` is
connected, because the unique involution `a n` lies in the center. -/
theorem quaternionGroup_connected_primeGraph {n : ℕ} [NeZero n] :
    (Monoid.primeGraph (QuaternionGroup n)).Connected := by
  let z : Subgroup.center (QuaternionGroup n) :=
    ⟨QuaternionGroup.a n, a_n_mem_center_aux n⟩
  have hord : orderOf z = 2 := by
    rw [← Subgroup.orderOf_coe z]
    exact orderOf_eq_prime (by rw [sq, QuaternionGroup.a_mul_a, two_mul_n_zmod_eq_zero,
      QuaternionGroup.a_zero]) a_n_ne_one
  have hz : 2 ∈ Monoid.primeSpectrum (Subgroup.center (QuaternionGroup n)) :=
    ⟨⟨z, orderOf_pos_iff.mp (hord ▸ by decide), hord⟩, Nat.prime_two⟩
  exact Group.connected_primeGraph_of_primeSpectrum_center_nonempty ⟨2, hz⟩

/-- For `n ≠ 0`, `g ^ 2 = 1` in `QuaternionGroup n` iff `g = 1` or `g = QuaternionGroup.a n`. -/
theorem quaternionGroup_sq_eq_one_iff {n : ℕ} [NeZero n] {g : QuaternionGroup n} :
    g ^ 2 = 1 ↔ g = 1 ∨ g = QuaternionGroup.a n := by
  rcases g with i | i
  · rw [sq, QuaternionGroup.a_mul_a, QuaternionGroup.one_def,
      QuaternionGroup.a.injEq, QuaternionGroup.a.injEq, QuaternionGroup.a.injEq]
    exact two_mul_eq_zero_zmod_iff i
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rw [QuaternionGroup.xa_sq] at h
      exact absurd h a_n_ne_one
    · rintro (h | h) <;> rw [QuaternionGroup.one_def] at * <;> nomatch h

/-- For `n ≠ 0`, an element `g : QuaternionGroup n` has order `2` iff `g = QuaternionGroup.a n`. -/
theorem quaternionGroup_orderOf_eq_two_iff_eq_a_n {n : ℕ} [NeZero n] {g : QuaternionGroup n} :
    orderOf g = 2 ↔ g = QuaternionGroup.a n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff, quaternionGroup_sq_eq_one_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ a_n_ne_one⟩⟩

/-- For `n ≠ 0`, `QuaternionGroup n` has a unique element of order `2` (namely `a n`). -/
theorem quaternionGroup_uniqueElement_orderTwo {n : ℕ} [NeZero n] :
    ∃! g : QuaternionGroup n, orderOf g = 2 :=
  ⟨QuaternionGroup.a n, quaternionGroup_orderOf_eq_two_iff_eq_a_n.mpr rfl,
    fun _ hg ↦ quaternionGroup_orderOf_eq_two_iff_eq_a_n.mp hg⟩

/-- For `n ≠ 0`, the unique involution lies in `TauCeti.quaternionRotations n`. -/
theorem quaternionGroup_orderOf_eq_two_mem_rotations {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : orderOf g = 2) :
    g ∈ TauCeti.quaternionRotations n := by
  rw [quaternionGroup_orderOf_eq_two_iff_eq_a_n.mp hg]
  exact TauCeti.a_mem_quaternionRotations n

/-- For any `n ≠ 0`, the unique involution lies in the center of `QuaternionGroup n`. -/
theorem quaternionGroup_orderOf_eq_two_mem_center_of_neZero {n : ℕ} [NeZero n]
    {g : QuaternionGroup n} (hg : orderOf g = 2) :
    g ∈ Subgroup.center (QuaternionGroup n) := by
  rw [quaternionGroup_orderOf_eq_two_iff_eq_a_n.mp hg]
  exact a_n_mem_center_aux n

/-- For `2 ≤ n`, the unique involution lies in the center of `QuaternionGroup n`. -/
theorem quaternionGroup_orderOf_eq_two_mem_center {n : ℕ} (hn : 2 ≤ n)
    {g : QuaternionGroup n} (hg : orderOf g = 2) :
    g ∈ Subgroup.center (QuaternionGroup n) := by
  have : NeZero n := ⟨by omega⟩
  exact quaternionGroup_orderOf_eq_two_mem_center_of_neZero hg

/-- For every `n : ℕ`, `QuaternionGroup n` has exactly `1` element of order `1`. -/
theorem quaternionGroup_card_orderOf_eq_one {n : ℕ} :
    Nat.card {g : QuaternionGroup n // orderOf g = 1} = 1 := by
  let e : {g : QuaternionGroup n // orderOf g = 1} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨1, orderOf_one⟩
      left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext (orderOf_eq_one_iff.mp hg).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

/-- For `n ≠ 0`, `QuaternionGroup n` has exactly `1` element of order `2`. -/
theorem quaternionGroup_card_orderOf_eq_two {n : ℕ} [NeZero n] :
    Nat.card {g : QuaternionGroup n // orderOf g = 2} = 1 := by
  let e : {g : QuaternionGroup n // orderOf g = 2} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨QuaternionGroup.a n, quaternionGroup_orderOf_eq_two_iff_eq_a_n.mpr rfl⟩
      left_inv := fun ⟨g, hg⟩ ↦
        Subtype.ext (quaternionGroup_orderOf_eq_two_iff_eq_a_n.mp hg).symm
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

private def orderFourEquiv (n : ℕ) [NeZero n] :
    {g : QuaternionGroup n // orderOf g = 4} ≃
      {x : TauCeti.quaternionRotations n // orderOf x = 4} ⊕ ZMod (2 * n) where
  toFun g := match g.1, g.2 with
    | QuaternionGroup.a i, hg =>
      Sum.inl ⟨⟨QuaternionGroup.a i, TauCeti.a_mem_quaternionRotations i⟩,
        by simpa [Subgroup.orderOf_coe] using hg⟩
    | QuaternionGroup.xa i, _ => Sum.inr i
  invFun
    | Sum.inl x => ⟨(x.1 : QuaternionGroup n), by simpa [Subgroup.orderOf_coe] using x.2⟩
    | Sum.inr i => ⟨QuaternionGroup.xa i, QuaternionGroup.orderOf_xa i⟩
  left_inv := by
    rintro ⟨g, hg⟩
    cases g with
    | a i => rfl
    | xa i => rfl
  right_inv := by
    rintro (⟨⟨x, hx⟩, hord⟩ | i)
    · obtain ⟨i, hix⟩ := TauCeti.mem_quaternionRotations_iff.mp hx
      subst hix
      rfl
    · rfl

private lemma card_orderFour_split (n : ℕ) [NeZero n] :
    Nat.card {g : QuaternionGroup n // orderOf g = 4} =
      Nat.card {x : TauCeti.quaternionRotations n // orderOf x = 4} + 2 * n := by
  have : Finite (TauCeti.quaternionRotations n) := Subtype.finite
  rw [Nat.card_congr (orderFourEquiv n), Nat.card_sum, Nat.card_zmod]

/-- When `n` is odd (`n ≠ 0`), `QuaternionGroup n` has exactly `2 * n` elements of order `4`
(precisely the `2 * n` non-rotation elements `xa i`). -/
theorem quaternionGroup_card_orderOf_eq_four_of_odd {n : ℕ} [NeZero n] (hn : Odd n) :
    Nat.card {g : QuaternionGroup n // orderOf g = 4} = 2 * n := by
  rw [card_orderFour_split]
  have hempty : IsEmpty {x : TauCeti.quaternionRotations n // orderOf x = 4} := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have hdvd : 4 ∣ 2 * n := by
      rw [← hx, ← Subgroup.orderOf_coe]
      exact quaternionRotations_orderOf_dvd x.2
    obtain ⟨m, hm⟩ := hdvd
    have h2 : 2 ∣ n := ⟨m, by omega⟩
    exact hn.not_two_dvd_nat h2
  rw [Nat.card_of_isEmpty, zero_add]

/-- When `n` is even (`n ≠ 0`), `QuaternionGroup n` has exactly `2 * n + 2` elements of order `4`
(the `2 * n` elements `xa i` together with `2` elements in the rotation subgroup). -/
theorem quaternionGroup_card_orderOf_eq_four_of_even {n : ℕ} [NeZero n] (hn : Even n) :
    Nat.card {g : QuaternionGroup n // orderOf g = 4} = 2 * n + 2 := by
  rw [card_orderFour_split]
  have : Finite (TauCeti.quaternionRotations n) := Subtype.finite
  let instFintype : Fintype (TauCeti.quaternionRotations n) := Fintype.ofFinite _
  have hcard : Fintype.card (TauCeti.quaternionRotations n) = 2 * n := by
    rw [← Nat.card_eq_fintype_card, quaternionRotations_card]
  have h4 : 4 ∣ Fintype.card (TauCeti.quaternionRotations n) := by
    rw [hcard]
    obtain ⟨m, rfl⟩ := hn
    exact ⟨m, by ring⟩
  have hrot : Nat.card {x : TauCeti.quaternionRotations n // orderOf x = 4} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    convert (IsCyclic.card_orderOf_eq_totient h4).trans (by decide : Nat.totient 4 = 2)
  rw [hrot, add_comm]

/-- Exact element-order census in `Q_8 = QuaternionGroup 2`: `1` element of order `1`, `1` element
of order `2`, and `6` elements of order `4`. -/
theorem quaternionEight_order_counts :
    Nat.card {g : QuaternionGroup 2 // orderOf g = 1} = 1 ∧
      Nat.card {g : QuaternionGroup 2 // orderOf g = 2} = 1 ∧
      Nat.card {g : QuaternionGroup 2 // orderOf g = 4} = 6 :=
  ⟨quaternionGroup_card_orderOf_eq_one,
    quaternionGroup_card_orderOf_eq_two,
    by simpa using quaternionGroup_card_orderOf_eq_four_of_even (by decide : Even 2)⟩

/-! ### 4. Subgroup Classification of `Q_8` and Dedekind/Hamiltonian Classification -/

private lemma q8_exhaustive (g : QuaternionGroup 2) :
    g = QuaternionGroup.a 0 ∨ g = QuaternionGroup.a 1 ∨ g = QuaternionGroup.a 2 ∨
      g = QuaternionGroup.a 3 ∨ g = QuaternionGroup.xa 0 ∨ g = QuaternionGroup.xa 1 ∨
      g = QuaternionGroup.xa 2 ∨ g = QuaternionGroup.xa 3 := by
  cases g with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

private lemma q8_a_three_eq_inv :
    (QuaternionGroup.a 3 : QuaternionGroup 2) = (QuaternionGroup.a 1)⁻¹ := by decide

private lemma q8_a_two_eq_sq_a_one :
    (QuaternionGroup.a 2 : QuaternionGroup 2) = (QuaternionGroup.a 1) ^ 2 := by decide

private lemma q8_a_two_eq_sq_xa_zero :
    (QuaternionGroup.a 2 : QuaternionGroup 2) = (QuaternionGroup.xa 0) ^ 2 := by decide

private lemma q8_a_two_eq_sq_xa_one :
    (QuaternionGroup.a 2 : QuaternionGroup 2) = (QuaternionGroup.xa 1) ^ 2 := by decide

private lemma q8_xa_two_eq_inv :
    (QuaternionGroup.xa 2 : QuaternionGroup 2) = (QuaternionGroup.xa 0)⁻¹ := by decide

private lemma q8_xa_three_eq_inv :
    (QuaternionGroup.xa 3 : QuaternionGroup 2) = (QuaternionGroup.xa 1)⁻¹ := by decide

private lemma q8_a_one_mul_xa_zero :
    (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 = QuaternionGroup.xa 3 := by
  decide

private lemma q8_a_one_mul_xa_one :
    (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 1 = QuaternionGroup.xa 0 := by
  decide

private lemma q8_xa_zero_mul_xa_one :
    (QuaternionGroup.xa 0 : QuaternionGroup 2) * QuaternionGroup.xa 1 = QuaternionGroup.a 3 := by
  decide

private lemma q8_eq_top_of_all_gen {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∈ H) (hx0 : QuaternionGroup.xa 0 ∈ H)
    (hx1 : QuaternionGroup.xa 1 ∈ H) : H = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H.one_mem
  · exact ha1
  · rw [q8_a_two_eq_sq_a_one]; exact H.pow_mem ha1 2
  · rw [q8_a_three_eq_inv]; exact H.inv_mem ha1
  · exact hx0
  · exact hx1
  · rw [q8_xa_two_eq_inv]; exact H.inv_mem hx0
  · rw [q8_xa_three_eq_inv]; exact H.inv_mem hx1

private lemma q8_notMem_a_three {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∉ H) : QuaternionGroup.a 3 ∉ H := fun h ↦
  ha1 (by rw [← inv_inv (QuaternionGroup.a 1), ← q8_a_three_eq_inv]; exact H.inv_mem h)

private lemma q8_notMem_xa_two {H : Subgroup (QuaternionGroup 2)}
    (hx0 : QuaternionGroup.xa 0 ∉ H) : QuaternionGroup.xa 2 ∉ H := fun h ↦
  hx0 (by rw [← inv_inv (QuaternionGroup.xa 0), ← q8_xa_two_eq_inv]; exact H.inv_mem h)

private lemma q8_notMem_xa_three {H : Subgroup (QuaternionGroup 2)}
    (hx1 : QuaternionGroup.xa 1 ∉ H) : QuaternionGroup.xa 3 ∉ H := fun h ↦
  hx1 (by rw [← inv_inv (QuaternionGroup.xa 1), ← q8_xa_three_eq_inv]; exact H.inv_mem h)

private lemma q8_eq_rotations {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∈ H) (hx0 : QuaternionGroup.xa 0 ∉ H)
    (hx1 : QuaternionGroup.xa 1 ∉ H) : H = TauCeti.quaternionRotations 2 := by
  ext g
  rw [TauCeti.mem_quaternionRotations_iff]
  rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true H.one_mem ⟨0, rfl⟩
  · exact iff_of_true ha1 ⟨1, rfl⟩
  · exact iff_of_true (by rw [q8_a_two_eq_sq_a_one]; exact H.pow_mem ha1 2) ⟨2, rfl⟩
  · exact iff_of_true (by rw [q8_a_three_eq_inv]; exact H.inv_mem ha1) ⟨3, rfl⟩
  · exact iff_of_false hx0 (by rintro ⟨i, hi⟩; nomatch hi)
  · exact iff_of_false hx1 (by rintro ⟨i, hi⟩; nomatch hi)
  · exact iff_of_false (q8_notMem_xa_two hx0) (by rintro ⟨i, hi⟩; nomatch hi)
  · exact iff_of_false (q8_notMem_xa_three hx1) (by rintro ⟨i, hi⟩; nomatch hi)

private lemma q8_eq_zpowers_xa_zero {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∉ H) (hx0 : QuaternionGroup.xa 0 ∈ H)
    (hx1 : QuaternionGroup.xa 1 ∉ H) : H = Subgroup.zpowers (QuaternionGroup.xa 0) := by
  apply le_antisymm
  · intro g hg
    rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact absurd hg ha1
    · rw [q8_a_two_eq_sq_xa_zero]; exact Subgroup.npow_mem_zpowers _ 2
    · exact absurd hg (q8_notMem_a_three ha1)
    · exact Subgroup.mem_zpowers _
    · exact absurd hg hx1
    · rw [q8_xa_two_eq_inv]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    · exact absurd hg (q8_notMem_xa_three hx1)
  · exact Subgroup.zpowers_le.mpr hx0

private lemma q8_eq_zpowers_xa_one {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∉ H) (hx0 : QuaternionGroup.xa 0 ∉ H)
    (hx1 : QuaternionGroup.xa 1 ∈ H) : H = Subgroup.zpowers (QuaternionGroup.xa 1) := by
  apply le_antisymm
  · intro g hg
    rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact absurd hg ha1
    · rw [q8_a_two_eq_sq_xa_one]; exact Subgroup.npow_mem_zpowers _ 2
    · exact absurd hg (q8_notMem_a_three ha1)
    · exact absurd hg hx0
    · exact Subgroup.mem_zpowers _
    · exact absurd hg (q8_notMem_xa_two hx0)
    · rw [q8_xa_three_eq_inv]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  · exact Subgroup.zpowers_le.mpr hx1

private lemma q8_eq_zpowers_a_two {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∉ H) (hx0 : QuaternionGroup.xa 0 ∉ H)
    (hx1 : QuaternionGroup.xa 1 ∉ H) (ha2 : QuaternionGroup.a 2 ∈ H) :
    H = Subgroup.zpowers (QuaternionGroup.a 2) := by
  apply le_antisymm
  · intro g hg
    rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact absurd hg ha1
    · exact Subgroup.mem_zpowers _
    · exact absurd hg (q8_notMem_a_three ha1)
    · exact absurd hg hx0
    · exact absurd hg hx1
    · exact absurd hg (q8_notMem_xa_two hx0)
    · exact absurd hg (q8_notMem_xa_three hx1)
  · exact Subgroup.zpowers_le.mpr ha2

private lemma q8_eq_bot {H : Subgroup (QuaternionGroup 2)}
    (ha1 : QuaternionGroup.a 1 ∉ H) (hx0 : QuaternionGroup.xa 0 ∉ H)
    (hx1 : QuaternionGroup.xa 1 ∉ H) (ha2 : QuaternionGroup.a 2 ∉ H) : H = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases q8_exhaustive g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd hg ha1
  · exact absurd hg ha2
  · exact absurd hg (q8_notMem_a_three ha1)
  · exact absurd hg hx0
  · exact absurd hg hx1
  · exact absurd hg (q8_notMem_xa_two hx0)
  · exact absurd hg (q8_notMem_xa_three hx1)

/-- Complete subgroup lattice classification of `Q_8 = QuaternionGroup 2`: `Q_8` has exactly six
subgroups (`⊥`, `⟨a 2⟩`, `TauCeti.quaternionRotations 2`, `⟨xa 0⟩`, `⟨xa 1⟩`, `⊤`), and every
proper nontrivial subgroup is cyclic and contains the unique involution `a 2`. -/
theorem quaternionEight_subgroup_classification (H : Subgroup (QuaternionGroup 2)) :
    (H = ⊥ ∨
      H = Subgroup.zpowers (QuaternionGroup.a 2) ∨
      H = TauCeti.quaternionRotations 2 ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 0) ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 1) ∨
      H = ⊤) ∧
      (H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ QuaternionGroup.a 2 ∈ H) := by
  -- Step 1: Classify `H` by membership of the three generators `a 1`, `xa 0`, `xa 1`.
  have hlist :
      H = ⊥ ∨
      H = Subgroup.zpowers (QuaternionGroup.a 2) ∨
      H = TauCeti.quaternionRotations 2 ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 0) ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 1) ∨
      H = ⊤ := by
    by_cases ha1 : QuaternionGroup.a 1 ∈ H <;>
      by_cases hx0 : QuaternionGroup.xa 0 ∈ H <;>
      by_cases hx1 : QuaternionGroup.xa 1 ∈ H
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (q8_eq_top_of_all_gen ha1 hx0 hx1)))))
    · have hx1' : QuaternionGroup.xa 1 ∈ H := by
        rw [← inv_inv (QuaternionGroup.xa 1), ← q8_xa_three_eq_inv, ← q8_a_one_mul_xa_zero]
        exact H.inv_mem (H.mul_mem ha1 hx0)
      exact absurd hx1' hx1
    · have hx0' : QuaternionGroup.xa 0 ∈ H := by
        rw [← q8_a_one_mul_xa_one]; exact H.mul_mem ha1 hx1
      exact absurd hx0' hx0
    · exact Or.inr (Or.inr (Or.inl (q8_eq_rotations ha1 hx0 hx1)))
    · have ha1' : QuaternionGroup.a 1 ∈ H := by
        rw [← inv_inv (QuaternionGroup.a 1), ← q8_a_three_eq_inv, ← q8_xa_zero_mul_xa_one]
        exact H.inv_mem (H.mul_mem hx0 hx1)
      exact absurd ha1' ha1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (q8_eq_zpowers_xa_zero ha1 hx0 hx1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (q8_eq_zpowers_xa_one ha1 hx0 hx1)))))
    · by_cases ha2 : QuaternionGroup.a 2 ∈ H
      · exact Or.inr (Or.inl (q8_eq_zpowers_a_two ha1 hx0 hx1 ha2))
      · exact Or.inl (q8_eq_bot ha1 hx0 hx1 ha2)
  -- Step 2: Deduce cyclicity and containment of `a 2` for every proper nontrivial subgroup.
  refine ⟨hlist, fun hbot htop ↦ ?_⟩
  rcases hlist with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hbot
  · exact ⟨inferInstance, Subgroup.mem_zpowers _⟩
  · exact ⟨TauCeti.isCyclic_quaternionRotations 2, TauCeti.a_mem_quaternionRotations 2⟩
  · exact ⟨inferInstance, by rw [q8_a_two_eq_sq_xa_zero]; exact Subgroup.npow_mem_zpowers _ 2⟩
  · exact ⟨inferInstance, by rw [q8_a_two_eq_sq_xa_one]; exact Subgroup.npow_mem_zpowers _ 2⟩
  · exact absurd rfl htop

private lemma q8_zpowers_xa_index_two (i : ZMod (2 * 2)) :
    (Subgroup.zpowers (QuaternionGroup.xa i)).index = 2 := by
  have hmul := (Subgroup.zpowers (QuaternionGroup.xa i)).index_mul_card
  rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa, quaternionGroup_card_eq_four_mul] at hmul
  omega

/-- Every subgroup of `Q_8 = QuaternionGroup 2` is normal. -/
theorem quaternionEight_forall_subgroup_normal : ∀ H : Subgroup (QuaternionGroup 2), H.Normal := by
  intro H
  rcases (quaternionEight_subgroup_classification H).1 with
    rfl | rfl | rfl | rfl | rfl | rfl
  · infer_instance
  · constructor
    intro x hx g
    have hz : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) :=
      a_n_mem_center_aux 2
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hpow : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ k ∈
        Subgroup.center (QuaternionGroup 2) :=
      (Subgroup.center _).zpow_mem hz k
    rw [(Subgroup.mem_center_iff.mp hpow) g, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers _ k
  · exact TauCeti.quaternionRotations_normal 2
  · exact Subgroup.normal_of_index_eq_two (q8_zpowers_xa_index_two 0)
  · exact Subgroup.normal_of_index_eq_two (q8_zpowers_xa_index_two 1)
  · infer_instance

/-- `Q_8 = QuaternionGroup 2` is a Dedekind group (`Group.IsDedekind`). -/
theorem quaternionEight_isDedekind : Group.IsDedekind (QuaternionGroup 2) :=
  ⟨quaternionEight_forall_subgroup_normal⟩

/-- `Q_8 = QuaternionGroup 2` is a Hamiltonian group (`Group.IsHamiltonian`). -/
theorem quaternionEight_isHamiltonian : Group.IsHamiltonian (QuaternionGroup 2) where
  forall_normal := quaternionEight_forall_subgroup_normal
  exists_not_commute := ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, by
    rw [commute_iff_eq]; decide⟩

private lemma quaternionGroup_not_isDedekind_of_ne_one_of_ne_two {n : ℕ}
    (h1 : n ≠ 1) (h2 : n ≠ 2) : ¬ Group.IsDedekind (QuaternionGroup n) := by
  rw [Group.isDedekind_iff_forall_conj_mem_zpowers]
  intro h
  have hmem := h (QuaternionGroup.xa 0) (QuaternionGroup.a 1)
  have hconj : (QuaternionGroup.a 1 : QuaternionGroup n) * QuaternionGroup.xa 0 *
      (QuaternionGroup.a 1)⁻¹ = QuaternionGroup.xa (-2) := by
    rw [inv_a, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_sub]
    congr 1
    ring
  rw [hconj, Subgroup.mem_zpowers_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hk_mod : (QuaternionGroup.xa 0 : QuaternionGroup n) ^ k =
      (QuaternionGroup.xa 0 : QuaternionGroup n) ^ (k % 4) := by
    have h4 : ((QuaternionGroup.xa 0 : QuaternionGroup n) ^ (4 : ℤ)) = 1 := by
      simp
    conv_lhs => rw [← Int.mul_ediv_add_emod k 4, zpow_add, zpow_mul, h4, one_zpow, one_mul]
  rw [hk_mod] at hk
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  have hz : (-2 : ZMod (2 * n)) = 0 ∨ (-2 : ZMod (2 * n)) = n := by
    rcases hrem with hr | hr | hr | hr <;> rw [hr] at hk
    · rw [zpow_zero, QuaternionGroup.one_def] at hk; nomatch hk
    · rw [zpow_one] at hk; exact Or.inl (QuaternionGroup.xa.inj hk).symm
    · rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, QuaternionGroup.xa_sq] at hk; nomatch hk
    · rw [show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, pow_succ, QuaternionGroup.xa_sq,
        QuaternionGroup.a_mul_xa, zero_sub] at hk
      have hneg : -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) :=
        neg_eq_iff_add_eq_zero.mpr (two_mul_n_zmod_eq_zero n)
      rw [hneg] at hk
      exact Or.inr (QuaternionGroup.xa.inj hk).symm
  rcases hz with hz0 | hzn
  · have hpos : (2 : ZMod (2 * n)) = 0 := by
      have := congrArg Neg.neg hz0
      simpa using this
    have hdvd : 2 * n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * n)).mp hpos
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hdvd
    · have := Nat.le_of_dvd (by decide) hdvd
      omega
  · have hpos : ((n + 2 : ℕ) : ZMod (2 * n)) = 0 := by
      push_cast
      rw [← hzn]
      ring
    have hdvd : 2 * n ∣ n + 2 := (ZMod.natCast_eq_zero_iff (n + 2) (2 * n)).mp hpos
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hdvd
    · have := Nat.le_of_dvd (by omega) hdvd
      omega

/-- Classification of Dedekind groups in the generalized quaternion family `QuaternionGroup n`
(`n ≠ 0`): `Group.IsDedekind (QuaternionGroup n)` holds if and only if `n = 1` or `n = 2`. -/
theorem quaternionGroup_isDedekind_iff {n : ℕ} [NeZero n] :
    Group.IsDedekind (QuaternionGroup n) ↔ n = 1 ∨ n = 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    exact quaternionGroup_not_isDedekind_of_ne_one_of_ne_two hnot.1 hnot.2 h
  · rintro (rfl | rfl)
    · refine ⟨fun H ↦ ⟨fun x hx g ↦ ?_⟩⟩
      have hcomm : g * x = x * g :=
        (QuaternionGroup.quaternionGroup_one_isCyclic.isMulCommutative.is_comm.comm g x)
      rw [hcomm, mul_inv_cancel_right]
      exact hx
    · exact quaternionEight_isDedekind

/-- Classification of Hamiltonian groups in the generalized quaternion family `QuaternionGroup n`
(`n ≠ 0`): `Group.IsHamiltonian (QuaternionGroup n)` holds if and only if `n = 2` (`Q_8`). -/
theorem quaternionGroup_isHamiltonian_iff {n : ℕ} [NeZero n] :
    Group.IsHamiltonian (QuaternionGroup n) ↔ n = 2 := by
  rw [Group.isHamiltonian_iff, quaternionGroup_isDedekind_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl, ⟨a, b, hab⟩⟩
    · exact absurd
        (QuaternionGroup.quaternionGroup_one_isCyclic.isMulCommutative.is_comm.comm a b) hab
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, Group.isHamiltonian_quaternionGroup_two.exists_not_commute⟩

/-- At `n = 0`, `QuaternionGroup 0` (the infinite dicyclic group, isomorphic to the infinite
dihedral group) is not a Dedekind group. -/
theorem quaternionGroup_zero_not_isDedekind : ¬ Group.IsDedekind (QuaternionGroup 0) :=
  quaternionGroup_not_isDedekind_of_ne_one_of_ne_two (by decide) (by decide)

/-! ### 5. Concrete Separation Theorems -/

/-- `Q_4 = QuaternionGroup 1` (cyclic of order `4`) is a Dedekind group that is not
Hamiltonian. -/
theorem quaternionOne_isDedekind_and_not_hamiltonian :
    Group.IsDedekind (QuaternionGroup 1) ∧ ¬ Group.IsHamiltonian (QuaternionGroup 1) :=
  ⟨(quaternionGroup_isDedekind_iff (n := 1)).mpr (Or.inl rfl),
    by rw [quaternionGroup_isHamiltonian_iff]; decide⟩

example : Group.IsHamiltonian (QuaternionGroup 2) :=
  quaternionEight_isHamiltonian

/-- `Q_{16} = QuaternionGroup 4` is not a Dedekind group. -/
theorem quaternionSixteen_not_isDedekind : ¬ Group.IsDedekind (QuaternionGroup 4) := by
  rw [quaternionGroup_isDedekind_iff]
  decide

/-- At order `8`, `Q_8 = QuaternionGroup 2` and `D_8 = DihedralGroup 4` are separated by the
Dedekind/Hamiltonian property: `Q_8` is Hamiltonian while `D_8` is not Dedekind. -/
theorem quaternionEight_vs_dihedralFour_dedekind_separation :
    Nat.card (QuaternionGroup 2) = 8 ∧
      Nat.card (DihedralGroup 4) = 8 ∧
      Group.IsHamiltonian (QuaternionGroup 2) ∧
      ¬ Group.IsDedekind (DihedralGroup 4) :=
  ⟨quaternionGroup_card_eq_four_mul 2, by rw [DihedralGroup.nat_card],
    Group.isHamiltonian_quaternionGroup_two, Group.not_isDedekind_dihedralGroup_four⟩

end PaperLib.GroupTheory.OrderOfElement

end
