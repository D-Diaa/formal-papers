module

public import PaperLib.Data.ZMod.PowerSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Algebra.Order.FloorDiv
import PaperLib.Combinatorics.Additive.Kneser
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Vanishing Unit Sums in Rings and Kneser's Upper Bound

This module develops vanishing sums of units drawn from a subgroup `A : Subgroup Rˣ` of the unit
group of a (not necessarily commutative) unital semiring or ring `R`, defines the minimal positive
vanishing unit-sum length `Subgroup.minVanishingUnitSumLen`, establishes its basic algebraic and
functorial API (boundary values, positive-characteristic and finite-ring existence, subgroup
monotonicity, ring homomorphism functoriality, ring isomorphism invariance, and exact product-ring
characterization with `lcm`/submultiplicative bounds), proves Kneser's ceiling upper bound
`A.minVanishingUnitSumLen ≤ ⌈|R| / |A|⌉` for every finite (not necessarily commutative) ring `R`,
and bridges to modular vanishing power sums `ZMod.minPowerZeroSumLen`.

## Main declarations

* `Subgroup.HasUnitZeroSum`, `Subgroup.hasUnitZeroSum_iff`, `Subgroup.minVanishingUnitSumLen`,
  `Subgroup.minVanishingUnitSumLen_def`: vanishing unit-sum predicate and minimal positive length.
* `Subgroup.hasUnitZeroSum_zero`, `Subgroup.hasUnitZeroSum_one_iff`, `Subgroup.HasUnitZeroSum.add`,
  `Subgroup.HasUnitZeroSum.mul_left`, `Subgroup.HasUnitZeroSum.mul_right`,
  `Subgroup.HasUnitZeroSum.of_dvd`, `Subgroup.hasUnitZeroSum_minVanishingUnitSumLen`,
  `Subgroup.minVanishingUnitSumLen_pos_iff`, `Subgroup.minVanishingUnitSumLen_eq_zero_iff`,
  `Subgroup.minVanishingUnitSumLen_le_of_hasUnitZeroSum`,
  `Subgroup.not_hasUnitZeroSum_of_lt_minVanishingUnitSumLen`,
  `Subgroup.minVanishingUnitSumLen_eq_one_iff`, `Subgroup.minVanishingUnitSumLen_of_subsingleton`,
  `Subgroup.two_le_minVanishingUnitSumLen_of_pos`, `Subgroup.minVanishingUnitSumLen_eq_iff_of_pos`,
  `Subgroup.minVanishingUnitSumLen_eq_iff`: core minimality and boundary API.
* `Subgroup.hasUnitZeroSum_of_charP`, `Subgroup.minVanishingUnitSumLen_pos_of_charP`,
  `Subgroup.minVanishingUnitSumLen_le_of_charP`, `Subgroup.minVanishingUnitSumLen_bot_of_charZero`,
  `Subgroup.hasUnitZeroSum_two_of_neg_one_mem`,
  `Subgroup.minVanishingUnitSumLen_le_two_of_neg_one_mem`,
  `Subgroup.minVanishingUnitSumLen_eq_two_of_neg_one_mem`, `Subgroup.hasUnitZeroSum_natCard`,
  `Subgroup.minVanishingUnitSumLen_pos_of_finite`, `Subgroup.minVanishingUnitSumLen_le_natCard`:
  characteristic, negation, and finite-ring bounds.
* `Subgroup.HasUnitZeroSum.mono`, `Subgroup.minVanishingUnitSumLen_antitone_of_exists`,
  `Subgroup.minVanishingUnitSumLen_antitone_of_charP`,
  `Subgroup.minVanishingUnitSumLen_antitone_of_finite`, `Subgroup.HasUnitZeroSum.map`,
  `Subgroup.minVanishingUnitSumLen_map_le_of_exists`,
  `Subgroup.minVanishingUnitSumLen_map_le_of_finite`,
  `Subgroup.hasUnitZeroSum_map_ringEquiv_iff`, `Subgroup.minVanishingUnitSumLen_map_ringEquiv`,
  `Subgroup.hasUnitZeroSum_prod_iff`, `Subgroup.HasUnitZeroSum.prod`,
  `Subgroup.minVanishingUnitSumLen_prod_le_lcm`, `Subgroup.minVanishingUnitSumLen_prod_le_mul`,
  `Subgroup.max_le_minVanishingUnitSumLen_prod_of_exists`: functoriality and product rings.
* `Subgroup.minVanishingUnitSumLen_le_of_natCard_le_mul`,
  `Subgroup.minVanishingUnitSumLen_le_add_sub_one_div_natCard`,
  `Subgroup.minVanishingUnitSumLen_le_ceil_div_natCard`,
  `Subgroup.minVanishingUnitSumLen_le_ceil_div_natCard_real`,
  `Subgroup.minVanishingUnitSumLen_le_ceil_div_card`,
  `Subgroup.minVanishingUnitSumLen_le_ceil_div_card_real`: Kneser ceiling upper bound for arbitrary
  finite (not necessarily commutative) rings.
* `Subgroup.hasUnitZeroSum_zpowers_unitOfCoprime_iff`,
  `Subgroup.minVanishingUnitSumLen_zpowers_unitOfCoprime`,
  `ZMod.minPowerZeroSumLen_le_add_sub_one_div_orderOf`,
  `ZMod.minPowerZeroSumLen_le_ceil_div_orderOf`,
  `ZMod.minPowerZeroSumLen_le_ceil_div_orderOf_real`: bridge to `ZMod.minPowerZeroSumLen`.
* `Subgroup.hasUnitZeroSum_zpowers_four_seven_three`,
  `Subgroup.not_hasUnitZeroSum_zpowers_four_seven_two`,
  `Subgroup.minVanishingUnitSumLen_zpowers_four_seven`,
  `Subgroup.exists_hasUnitZeroSum_nontrivial`, `Subgroup.exists_not_hasUnitZeroSum_nontrivial`,
  `Subgroup.exists_minVanishingUnitSumLen_eq_ceil_div_natCard`,
  `Subgroup.minVanishingUnitSumLen_int_bot_and_top`,
  `Subgroup.exists_noncomm_finite_ring_minVanishingUnitSumLen`: non-vacuity, Kneser sharpness,
  characteristic-zero separation, and noncommutative finite-ring witnesses.
-/

open scoped Pointwise

namespace Subgroup

public section

/-! ### Definitions and core API -/

section BasicDefinitions

variable {R : Type*} [Semiring R]

/-- A subgroup $A \le R^\times$ of the unit group of a unital semiring $R$ admits a vanishing unit
sum of length $t \in \mathbb{N}$ (`Subgroup.HasUnitZeroSum`) if there exists a tuple
$a : \mathrm{Fin}\, t \to A$ whose underlying elements sum to $0$ in $R$. -/
@[expose] def HasUnitZeroSum (A : Subgroup Rˣ) (t : ℕ) : Prop :=
  ∃ a : Fin t → A, ∑ i : Fin t, ((a i : Rˣ) : R) = 0

/-- Defining equivalence for `Subgroup.HasUnitZeroSum`. -/
theorem hasUnitZeroSum_iff {A : Subgroup Rˣ} {t : ℕ} :
    A.HasUnitZeroSum t ↔ ∃ a : Fin t → A, ∑ i : Fin t, ((a i : Rˣ) : R) = 0 :=
  Iff.rfl

/-- The minimal positive vanishing unit-sum length of a subgroup $A \le R^\times$ in a unital
semiring $R$, defined as the infimum of
$\{t \in \mathbb{N} \mid 0 < t \wedge A.\mathrm{HasUnitZeroSum}\, t\}$ in $\mathbb{N}$
(which equals $0$ when no positive-length vanishing unit sum exists). -/
@[expose] noncomputable def minVanishingUnitSumLen (A : Subgroup Rˣ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t}

/-- Unfolding identity for `Subgroup.minVanishingUnitSumLen`. -/
theorem minVanishingUnitSumLen_def (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen = sInf {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t} :=
  rfl

/-- The empty unit sum ($t = 0$) vanishes for every unit subgroup $A \le R^\times$. -/
theorem hasUnitZeroSum_zero (A : Subgroup Rˣ) : A.HasUnitZeroSum 0 :=
  ⟨Fin.elim0, by simp⟩

/-- A subgroup $A \le R^\times$ admits a length-$1$ vanishing unit sum if and only if $R$ is
subsingleton (i.e.\ $0 = 1$ in $R$). -/
theorem hasUnitZeroSum_one_iff (A : Subgroup Rˣ) : A.HasUnitZeroSum 1 ↔ Subsingleton R := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun _ ↦ ⟨fun _ ↦ 1, by simp [Subsingleton.elim (1 : R) 0]⟩⟩
  rw [Fin.sum_univ_one] at ha
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = (↑((a 0 : Rˣ)⁻¹) : R) * ((a 0 : Rˣ) : R) := ((a 0 : Rˣ).inv_mul).symm
      _ = (↑((a 0 : Rˣ)⁻¹) : R) * 0 := by rw [ha]
      _ = 0 := mul_zero _
  exact subsingleton_of_zero_eq_one h10.symm

/-- Concatenation closure: if $A \le R^\times$ admits vanishing unit sums of lengths $s$ and $t$,
then it admits a vanishing unit sum of length $s + t$. -/
theorem HasUnitZeroSum.add {A : Subgroup Rˣ} {s t : ℕ}
    (hs : A.HasUnitZeroSum s) (ht : A.HasUnitZeroSum t) : A.HasUnitZeroSum (s + t) := by
  rcases hs with ⟨a, ha⟩
  rcases ht with ⟨b, hb⟩
  refine ⟨Fin.addCases a b, ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, ha, hb, add_zero]

/-- Left-multiple closure: if $A \le R^\times$ admits a vanishing unit sum of length $t$, then it
admits one of length $k \cdot t$ for every $k \in \mathbb{N}$. -/
theorem HasUnitZeroSum.mul_left {A : Subgroup Rˣ} {t : ℕ} (h : A.HasUnitZeroSum t) (k : ℕ) :
    A.HasUnitZeroSum (k * t) := by
  induction k with
  | zero =>
    rw [zero_mul]
    exact hasUnitZeroSum_zero A
  | succ k ih =>
    rw [Nat.succ_mul]
    exact ih.add h

/-- Right-multiple closure: if $A \le R^\times$ admits a vanishing unit sum of length $t$, then it
admits one of length $t \cdot k$ for every $k \in \mathbb{N}$. -/
theorem HasUnitZeroSum.mul_right {A : Subgroup Rˣ} {t : ℕ} (h : A.HasUnitZeroSum t) (k : ℕ) :
    A.HasUnitZeroSum (t * k) := by
  rw [mul_comm]
  exact h.mul_left k

/-- Divisibility closure: if $A \le R^\times$ admits a vanishing unit sum of length $s$ and
$s \mid t$, then $A$ admits a vanishing unit sum of length $t$. -/
theorem HasUnitZeroSum.of_dvd {A : Subgroup Rˣ} {s t : ℕ}
    (hs : A.HasUnitZeroSum s) (hdvd : s ∣ t) : A.HasUnitZeroSum t := by
  rcases hdvd with ⟨k, rfl⟩
  exact hs.mul_right k

/-- Minimality: if $t > 0$ and $A \le R^\times$ admits a vanishing unit sum of length $t$, then
$A.\mathrm{minVanishingUnitSumLen} \le t$. -/
theorem minVanishingUnitSumLen_le_of_hasUnitZeroSum {A : Subgroup Rˣ} {t : ℕ} (ht : 0 < t)
    (h : A.HasUnitZeroSum t) : A.minVanishingUnitSumLen ≤ t :=
  Nat.sInf_le ⟨ht, h⟩

/-- No positive length $s$ strictly below $A.\mathrm{minVanishingUnitSumLen}$ admits a vanishing
unit sum from $A$. -/
theorem not_hasUnitZeroSum_of_lt_minVanishingUnitSumLen {A : Subgroup Rˣ} {s : ℕ} (hs : 0 < s)
    (hlt : s < A.minVanishingUnitSumLen) : ¬ A.HasUnitZeroSum s :=
  fun h ↦ hlt.not_ge (minVanishingUnitSumLen_le_of_hasUnitZeroSum hs h)

/-- Positivity characterization: $0 < A.\mathrm{minVanishingUnitSumLen}$ if and only if $A$ admits
some positive-length vanishing unit sum. -/
theorem minVanishingUnitSumLen_pos_iff {A : Subgroup Rˣ} :
    0 < A.minVanishingUnitSumLen ↔ ∃ t, 0 < t ∧ A.HasUnitZeroSum t := by
  rw [minVanishingUnitSumLen_def]
  refine ⟨fun hpos ↦ ?_,
    fun hne ↦ (Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t}) hne).1⟩
  by_contra hne
  have hempty : {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ hne ⟨t, ht⟩
  rw [hempty, Nat.sInf_empty] at hpos
  exact hpos.false

/-- Vanishing characterization: $A.\mathrm{minVanishingUnitSumLen} = 0$ if and only if $A$ admits
no positive-length vanishing unit sum. -/
theorem minVanishingUnitSumLen_eq_zero_iff {A : Subgroup Rˣ} :
    A.minVanishingUnitSumLen = 0 ↔ ∀ t, 0 < t → ¬ A.HasUnitZeroSum t := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, minVanishingUnitSumLen_pos_iff]
  push Not
  rfl

/-- Every unit subgroup $A \le R^\times$ admits a vanishing unit sum of length
$A.\mathrm{minVanishingUnitSumLen}$ (which is the empty sum when no positive-length vanishing sum
exists). -/
theorem hasUnitZeroSum_minVanishingUnitSumLen (A : Subgroup Rˣ) :
    A.HasUnitZeroSum A.minVanishingUnitSumLen := by
  by_cases hne : ∃ t, 0 < t ∧ A.HasUnitZeroSum t
  · exact (Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t}) hne).2
  · have hzero : A.minVanishingUnitSumLen = 0 := by
      rw [minVanishingUnitSumLen_eq_zero_iff]
      intro t ht hsum
      exact hne ⟨t, ht, hsum⟩
    rw [hzero]
    exact hasUnitZeroSum_zero A

/-- Exact characterization of $A.\mathrm{minVanishingUnitSumLen} = 1$: it holds if and only if $R$
is subsingleton. -/
theorem minVanishingUnitSumLen_eq_one_iff (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen = 1 ↔ Subsingleton R := by
  refine ⟨fun h1 ↦ ?_, fun hsub ↦ ?_⟩
  · have hsum : A.HasUnitZeroSum 1 := h1 ▸ hasUnitZeroSum_minVanishingUnitSumLen A
    exact (hasUnitZeroSum_one_iff A).mp hsum
  · have hmem : 1 ∈ {t : ℕ | 0 < t ∧ A.HasUnitZeroSum t} :=
      ⟨Nat.zero_lt_one, (hasUnitZeroSum_one_iff A).mpr hsub⟩
    exact le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1

/-- On any subsingleton semiring, every unit subgroup has minimal vanishing unit-sum length $1$. -/
@[simp]
theorem minVanishingUnitSumLen_of_subsingleton [Subsingleton R] (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen = 1 :=
  (minVanishingUnitSumLen_eq_one_iff A).mpr inferInstance

/-- On a nontrivial semiring, every positive minimal vanishing unit-sum length is at least $2$. -/
theorem two_le_minVanishingUnitSumLen_of_pos [Nontrivial R] {A : Subgroup Rˣ}
    (hpos : 0 < A.minVanishingUnitSumLen) : 2 ≤ A.minVanishingUnitSumLen := by
  have hne1 : A.minVanishingUnitSumLen ≠ 1 := fun h1 ↦
    not_subsingleton R ((minVanishingUnitSumLen_eq_one_iff A).mp h1)
  omega

/-- Exact characterization of $A.\mathrm{minVanishingUnitSumLen} = t$ for any positive $t > 0$. -/
theorem minVanishingUnitSumLen_eq_iff_of_pos {A : Subgroup Rˣ} {t : ℕ} (ht : 0 < t) :
    A.minVanishingUnitSumLen = t ↔
      A.HasUnitZeroSum t ∧ ∀ s : ℕ, 0 < s → s < t → ¬ A.HasUnitZeroSum s := by
  refine ⟨?_, fun ⟨hsum, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hasUnitZeroSum_minVanishingUnitSumLen A,
      fun _ hs hlt ↦ not_hasUnitZeroSum_of_lt_minVanishingUnitSumLen hs hlt⟩
  · refine le_antisymm (minVanishingUnitSumLen_le_of_hasUnitZeroSum ht hsum) ?_
    by_contra! hlt
    have hpos : 0 < A.minVanishingUnitSumLen := minVanishingUnitSumLen_pos_iff.mpr ⟨t, ht, hsum⟩
    exact hmin _ hpos hlt (hasUnitZeroSum_minVanishingUnitSumLen A)

/-- Exact characterization of $A.\mathrm{minVanishingUnitSumLen} = t$ whenever $A$ admits a
positive-length vanishing unit sum. -/
theorem minVanishingUnitSumLen_eq_iff {A : Subgroup Rˣ}
    (h : ∃ u, 0 < u ∧ A.HasUnitZeroSum u) {t : ℕ} :
    A.minVanishingUnitSumLen = t ↔
      0 < t ∧ A.HasUnitZeroSum t ∧ ∀ s : ℕ, 0 < s → s < t → ¬ A.HasUnitZeroSum s := by
  refine ⟨?_, fun ⟨ht, hsum, hmin⟩ ↦ (minVanishingUnitSumLen_eq_iff_of_pos ht).mpr ⟨hsum, hmin⟩⟩
  rintro rfl
  have hpos : 0 < A.minVanishingUnitSumLen := minVanishingUnitSumLen_pos_iff.mpr h
  exact ⟨hpos, hasUnitZeroSum_minVanishingUnitSumLen A,
    fun _ hs hlt ↦ not_hasUnitZeroSum_of_lt_minVanishingUnitSumLen hs hlt⟩

end BasicDefinitions

/-! ### Characteristic, negation, and finite-ring bounds -/

section CharacteristicAndFinite

/-- In a semiring of characteristic $p$, every unit subgroup $A \le R^\times$ admits a vanishing
unit sum of length $p$ (summing $1 \in A$ $p$ times). -/
theorem hasUnitZeroSum_of_charP {R : Type*} [Semiring R] (A : Subgroup Rˣ) (p : ℕ) [CharP R p] :
    A.HasUnitZeroSum p := by
  refine ⟨fun _ ↦ 1, ?_⟩
  simp

/-- In a semiring of positive characteristic $p > 0$, every unit subgroup has positive minimal
vanishing unit-sum length. -/
theorem minVanishingUnitSumLen_pos_of_charP {R : Type*} [Semiring R] (A : Subgroup Rˣ) {p : ℕ}
    [CharP R p] (hp : 0 < p) : 0 < A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_pos_iff.mpr ⟨p, hp, hasUnitZeroSum_of_charP A p⟩

/-- In a semiring of positive characteristic $p > 0$, every unit subgroup satisfies
$A.\mathrm{minVanishingUnitSumLen} \le p$. -/
theorem minVanishingUnitSumLen_le_of_charP {R : Type*} [Semiring R] (A : Subgroup Rˣ) {p : ℕ}
    [CharP R p] (hp : 0 < p) : A.minVanishingUnitSumLen ≤ p :=
  minVanishingUnitSumLen_le_of_hasUnitZeroSum hp (hasUnitZeroSum_of_charP A p)

/-- In a characteristic-zero semiring, the trivial unit subgroup $\{1\} \le R^\times$ admits no
positive-length vanishing unit sum, so its minimal vanishing unit-sum length is $0$. -/
theorem minVanishingUnitSumLen_bot_of_charZero {R : Type*} [Semiring R] [CharZero R] :
    (⊥ : Subgroup Rˣ).minVanishingUnitSumLen = 0 := by
  rw [minVanishingUnitSumLen_eq_zero_iff]
  rintro t ht ⟨a, ha⟩
  have h1 : ∀ i : Fin t, ((a i : Rˣ) : R) = 1 := fun i ↦ by
    have hm : (a i : Rˣ) = 1 := Subgroup.mem_bot.mp (a i).2
    rw [hm, Units.val_one]
  have hsum : ∑ i : Fin t, ((a i : Rˣ) : R) = (t : R) := by
    simp [h1]
  rw [hsum, Nat.cast_eq_zero] at ha
  exact ht.ne' ha

/-- In any ring $R$, if $-1 \in A \le R^\times$, then $A$ admits the length-$2$ vanishing unit sum
$1 + (-1) = 0$. -/
theorem hasUnitZeroSum_two_of_neg_one_mem {R : Type*} [Ring R] {A : Subgroup Rˣ}
    (h : (-1 : Rˣ) ∈ A) : A.HasUnitZeroSum 2 := by
  refine ⟨![⟨1, A.one_mem⟩, ⟨-1, h⟩], ?_⟩
  rw [Fin.sum_univ_two]
  simp

/-- In any ring $R$, if $-1 \in A \le R^\times$, then $A.\mathrm{minVanishingUnitSumLen} \le 2$. -/
theorem minVanishingUnitSumLen_le_two_of_neg_one_mem {R : Type*} [Ring R] {A : Subgroup Rˣ}
    (h : (-1 : Rˣ) ∈ A) : A.minVanishingUnitSumLen ≤ 2 :=
  minVanishingUnitSumLen_le_of_hasUnitZeroSum (by decide) (hasUnitZeroSum_two_of_neg_one_mem h)

/-- In any nontrivial ring $R$, if $-1 \in A \le R^\times$, then
$A.\mathrm{minVanishingUnitSumLen} = 2$. -/
theorem minVanishingUnitSumLen_eq_two_of_neg_one_mem {R : Type*} [Ring R] [Nontrivial R]
    {A : Subgroup Rˣ} (h : (-1 : Rˣ) ∈ A) : A.minVanishingUnitSumLen = 2 := by
  refine le_antisymm (minVanishingUnitSumLen_le_two_of_neg_one_mem h) ?_
  refine two_le_minVanishingUnitSumLen_of_pos ?_
  exact minVanishingUnitSumLen_pos_iff.mpr ⟨2, by decide, hasUnitZeroSum_two_of_neg_one_mem h⟩

/-- In any finite ring $R$, every unit subgroup $A \le R^\times$ admits a vanishing unit sum of
length $|R|$ (summing $1 \in A$ $|R|$ times in the finite additive group $(R, +)$). -/
theorem hasUnitZeroSum_natCard {R : Type*} [Ring R] [Finite R] (A : Subgroup Rˣ) :
    A.HasUnitZeroSum (Nat.card R) := by
  cases nonempty_fintype R
  refine ⟨fun _ ↦ 1, ?_⟩
  change ∑ _i : Fin (Nat.card R), (1 : R) = 0
  rw [Finset.sum_const, Finset.card_fin, Nat.card_eq_fintype_card, card_nsmul_eq_zero]

/-- In any finite ring $R$, every unit subgroup $A \le R^\times$ has positive minimal vanishing
unit-sum length. -/
theorem minVanishingUnitSumLen_pos_of_finite {R : Type*} [Ring R] [Finite R] (A : Subgroup Rˣ) :
    0 < A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_pos_iff.mpr ⟨Nat.card R, Nat.card_pos, hasUnitZeroSum_natCard A⟩

/-- In any finite ring $R$, every unit subgroup $A \le R^\times$ satisfies
$A.\mathrm{minVanishingUnitSumLen} \le |R|$. -/
theorem minVanishingUnitSumLen_le_natCard {R : Type*} [Ring R] [Finite R] (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen ≤ Nat.card R :=
  minVanishingUnitSumLen_le_of_hasUnitZeroSum Nat.card_pos (hasUnitZeroSum_natCard A)

end CharacteristicAndFinite

/-! ### Functoriality and product rings -/

section FunctorialityAndProducts

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Subgroup monotonicity: enlarging $A \le B \le R^\times$ preserves vanishing unit sums. -/
theorem HasUnitZeroSum.mono {A B : Subgroup Rˣ} (hAB : A ≤ B) {t : ℕ} (h : A.HasUnitZeroSum t) :
    B.HasUnitZeroSum t := by
  rcases h with ⟨a, ha⟩
  exact ⟨fun i ↦ ⟨(a i : Rˣ), hAB (a i).2⟩, ha⟩

/-- Subgroup antitonicity of `minVanishingUnitSumLen` whenever the smaller subgroup admits a
positive-length vanishing unit sum. -/
theorem minVanishingUnitSumLen_antitone_of_exists {A B : Subgroup Rˣ} (hAB : A ≤ B)
    (hA : ∃ t, 0 < t ∧ A.HasUnitZeroSum t) :
    B.minVanishingUnitSumLen ≤ A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_le_of_hasUnitZeroSum (minVanishingUnitSumLen_pos_iff.mpr hA)
    ((hasUnitZeroSum_minVanishingUnitSumLen A).mono hAB)

/-- Subgroup antitonicity of `minVanishingUnitSumLen` in any semiring of positive
characteristic $p > 0$. -/
theorem minVanishingUnitSumLen_antitone_of_charP {p : ℕ} [CharP R p] (hp : 0 < p)
    {A B : Subgroup Rˣ} (hAB : A ≤ B) :
    B.minVanishingUnitSumLen ≤ A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_antitone_of_exists hAB ⟨p, hp, hasUnitZeroSum_of_charP A p⟩

/-- Ring-homomorphism pushforward: a unital ring homomorphism $f : R \to S$ sends vanishing unit
sums from $A \le R^\times$ to vanishing unit sums from $f(A) \le S^\times$. -/
theorem HasUnitZeroSum.map {A : Subgroup Rˣ} {t : ℕ} (h : A.HasUnitZeroSum t) (f : R →+* S) :
    (A.map (Units.map (f : R →* S))).HasUnitZeroSum t := by
  rcases h with ⟨a, ha⟩
  refine ⟨fun i ↦ ⟨Units.map (f : R →* S) (a i), Subgroup.mem_map_of_mem _ (a i).2⟩, ?_⟩
  have hsum : ∑ i : Fin t, ((Units.map (f : R →* S) (a i) : Sˣ) : S) =
      f (∑ i : Fin t, ((a i : Rˣ) : R)) := by
    rw [map_sum]
    rfl
  rw [hsum, ha, map_zero]

/-- Ring-homomorphism monotonicity of `minVanishingUnitSumLen` whenever $A$ admits a
positive-length vanishing unit sum. -/
theorem minVanishingUnitSumLen_map_le_of_exists {A : Subgroup Rˣ}
    (hA : ∃ t, 0 < t ∧ A.HasUnitZeroSum t) (f : R →+* S) :
    (A.map (Units.map (f : R →* S))).minVanishingUnitSumLen ≤ A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_le_of_hasUnitZeroSum (minVanishingUnitSumLen_pos_iff.mpr hA)
    ((hasUnitZeroSum_minVanishingUnitSumLen A).map f)

/-- Ring-isomorphism invariance of `Subgroup.HasUnitZeroSum`. -/
theorem hasUnitZeroSum_map_ringEquiv_iff (A : Subgroup Rˣ) (e : R ≃+* S) (t : ℕ) :
    (A.map (Units.map (e : R →* S))).HasUnitZeroSum t ↔ A.HasUnitZeroSum t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (e : R →+* S)⟩
  have hback :
      ((A.map (Units.map (e : R →* S))).map (Units.map (e.symm : S →* R))).HasUnitZeroSum t :=
    h.map (e.symm : S →+* R)
  have hcomp : (A.map (Units.map (e : R →* S))).map (Units.map (e.symm : S →* R)) = A := by
    rw [Subgroup.map_map]
    have hid : (Units.map (e.symm : S →* R)).comp (Units.map (e : R →* S)) = MonoidHom.id Rˣ := by
      ext u
      simp
    rw [hid, Subgroup.map_id]
  rwa [hcomp] at hback

/-- Ring-isomorphism invariance of `Subgroup.minVanishingUnitSumLen`. -/
theorem minVanishingUnitSumLen_map_ringEquiv (A : Subgroup Rˣ) (e : R ≃+* S) :
    (A.map (Units.map (e : R →* S))).minVanishingUnitSumLen = A.minVanishingUnitSumLen := by
  rw [minVanishingUnitSumLen_def, minVanishingUnitSumLen_def]
  congr 1
  ext t
  exact and_congr_right fun _ ↦ hasUnitZeroSum_map_ringEquiv_iff A e t

/-- Exact coordinatewise characterization of vanishing unit sums in a product semiring $R \times S$
for the product unit subgroup $(A \times B)$ pulled back along `MulEquiv.prodUnits`. -/
theorem hasUnitZeroSum_prod_iff (A : Subgroup Rˣ) (B : Subgroup Sˣ) (t : ℕ) :
    ((A.prod B).comap MulEquiv.prodUnits.toMonoidHom).HasUnitZeroSum t ↔
      A.HasUnitZeroSum t ∧ B.HasUnitZeroSum t := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨?_, ?_⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ ⟨(MulEquiv.prodUnits (u i : (R × S)ˣ)).1, (u i).2.1⟩, ?_⟩
    have h1 : (∑ i : Fin t, ((u i : (R × S)ˣ) : R × S).1) = 0 := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hu
    exact h1
  · refine ⟨fun i ↦ ⟨(MulEquiv.prodUnits (u i : (R × S)ˣ)).2, (u i).2.2⟩, ?_⟩
    have h2 : (∑ i : Fin t, ((u i : (R × S)ˣ) : R × S).2) = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hu
    exact h2
  · refine ⟨fun i ↦ ⟨MulEquiv.prodUnits.symm (a i, b i), by
      change MulEquiv.prodUnits (MulEquiv.prodUnits.symm (a i, b i)) ∈ A.prod B
      rw [MulEquiv.apply_symm_apply]
      exact Subgroup.mem_prod.mpr ⟨(a i).2, (b i).2⟩⟩, ?_⟩
    ext
    · change (∑ i : Fin t, (((MulEquiv.prodUnits.symm (a i, b i) : (R × S)ˣ) : R × S))).1 = 0
      rw [Prod.fst_sum]
      exact ha
    · change (∑ i : Fin t, (((MulEquiv.prodUnits.symm (a i, b i) : (R × S)ˣ) : R × S))).2 = 0
      rw [Prod.snd_sum]
      exact hb

/-- Product multiplicativity for `Subgroup.HasUnitZeroSum`: if $A$ has a vanishing unit sum of
length $s$ and $B$ has one of length $t$, then $A \times B \le (R \times S)^\times$ has one of
length $s \cdot t$. -/
theorem HasUnitZeroSum.prod {A : Subgroup Rˣ} {B : Subgroup Sˣ} {s t : ℕ}
    (hs : A.HasUnitZeroSum s) (ht : B.HasUnitZeroSum t) :
    ((A.prod B).comap MulEquiv.prodUnits.toMonoidHom).HasUnitZeroSum (s * t) :=
  (hasUnitZeroSum_prod_iff A B (s * t)).mpr ⟨hs.mul_right t, ht.mul_left s⟩

/-- Product least-common-multiple upper bound for `minVanishingUnitSumLen` on $R \times S$
(unconditional over arbitrary semirings $R, S$). -/
theorem minVanishingUnitSumLen_prod_le_lcm (A : Subgroup Rˣ) (B : Subgroup Sˣ) :
    ((A.prod B).comap MulEquiv.prodUnits.toMonoidHom).minVanishingUnitSumLen ≤
      Nat.lcm A.minVanishingUnitSumLen B.minVanishingUnitSumLen := by
  set C := (A.prod B).comap MulEquiv.prodUnits.toMonoidHom
  by_cases hA : ∃ s, 0 < s ∧ A.HasUnitZeroSum s
  · by_cases hB : ∃ t, 0 < t ∧ B.HasUnitZeroSum t
    · have hmA : 0 < A.minVanishingUnitSumLen := minVanishingUnitSumLen_pos_iff.mpr hA
      have hmB : 0 < B.minVanishingUnitSumLen := minVanishingUnitSumLen_pos_iff.mpr hB
      have hlcm_pos : 0 < Nat.lcm A.minVanishingUnitSumLen B.minVanishingUnitSumLen :=
        Nat.lcm_pos hmA hmB
      have hC : C.HasUnitZeroSum (Nat.lcm A.minVanishingUnitSumLen B.minVanishingUnitSumLen) :=
        (hasUnitZeroSum_prod_iff A B _).mpr
          ⟨(hasUnitZeroSum_minVanishingUnitSumLen A).of_dvd (Nat.dvd_lcm_left _ _),
           (hasUnitZeroSum_minVanishingUnitSumLen B).of_dvd (Nat.dvd_lcm_right _ _)⟩
      exact minVanishingUnitSumLen_le_of_hasUnitZeroSum hlcm_pos hC
    · have hC0 : C.minVanishingUnitSumLen = 0 := by
        rw [minVanishingUnitSumLen_eq_zero_iff]
        intro t ht hC
        exact hB ⟨t, ht, ((hasUnitZeroSum_prod_iff A B t).mp hC).2⟩
      rw [hC0]
      exact Nat.zero_le _
  · have hC0 : C.minVanishingUnitSumLen = 0 := by
      rw [minVanishingUnitSumLen_eq_zero_iff]
      intro t ht hC
      exact hA ⟨t, ht, ((hasUnitZeroSum_prod_iff A B t).mp hC).1⟩
    rw [hC0]
    exact Nat.zero_le _

/-- Product submultiplicativity for `minVanishingUnitSumLen` on $R \times S$ (unconditional over
arbitrary semirings $R, S$). -/
theorem minVanishingUnitSumLen_prod_le_mul (A : Subgroup Rˣ) (B : Subgroup Sˣ) :
    ((A.prod B).comap MulEquiv.prodUnits.toMonoidHom).minVanishingUnitSumLen ≤
      A.minVanishingUnitSumLen * B.minVanishingUnitSumLen := by
  refine (minVanishingUnitSumLen_prod_le_lcm A B).trans ?_
  rcases Nat.eq_zero_or_pos (A.minVanishingUnitSumLen * B.minVanishingUnitSumLen) with h0 | hpos
  · rw [h0]
    rcases Nat.mul_eq_zero.mp h0 with hA0 | hB0
    · simp [hA0]
    · simp [hB0]
  · exact Nat.le_of_dvd hpos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

/-- Product lower bound: when both $A \le R^\times$ and $B \le S^\times$ admit positive-length
vanishing unit sums, the minimal vanishing unit-sum length on $R \times S$ is at least
$\max(m(A), m(B))$. -/
theorem max_le_minVanishingUnitSumLen_prod_of_exists {A : Subgroup Rˣ} {B : Subgroup Sˣ}
    (hA : ∃ s, 0 < s ∧ A.HasUnitZeroSum s) (hB : ∃ t, 0 < t ∧ B.HasUnitZeroSum t) :
    max A.minVanishingUnitSumLen B.minVanishingUnitSumLen ≤
      ((A.prod B).comap MulEquiv.prodUnits.toMonoidHom).minVanishingUnitSumLen := by
  set C := (A.prod B).comap MulEquiv.prodUnits.toMonoidHom
  rcases hA with ⟨s, hs, hAs⟩
  rcases hB with ⟨t, ht, hBt⟩
  have hCpos : 0 < C.minVanishingUnitSumLen :=
    minVanishingUnitSumLen_pos_iff.mpr ⟨s * t, Nat.mul_pos hs ht, hAs.prod hBt⟩
  have hCab := (hasUnitZeroSum_prod_iff A B C.minVanishingUnitSumLen).mp
    (hasUnitZeroSum_minVanishingUnitSumLen C)
  exact max_le (minVanishingUnitSumLen_le_of_hasUnitZeroSum hCpos hCab.1)
    (minVanishingUnitSumLen_le_of_hasUnitZeroSum hCpos hCab.2)

end FunctorialityAndProducts

section FiniteFunctoriality

/-- Subgroup antitonicity of `minVanishingUnitSumLen` in any finite ring. -/
theorem minVanishingUnitSumLen_antitone_of_finite {R : Type*} [Ring R] [Finite R]
    {A B : Subgroup Rˣ} (hAB : A ≤ B) :
    B.minVanishingUnitSumLen ≤ A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_antitone_of_exists hAB ⟨Nat.card R, Nat.card_pos, hasUnitZeroSum_natCard A⟩

/-- Ring-homomorphism monotonicity of `minVanishingUnitSumLen` on any finite ring. -/
theorem minVanishingUnitSumLen_map_le_of_finite {R S : Type*} [Ring R] [Finite R] [Semiring S]
    (A : Subgroup Rˣ) (f : R →+* S) :
    (A.map (Units.map (f : R →* S))).minVanishingUnitSumLen ≤ A.minVanishingUnitSumLen :=
  minVanishingUnitSumLen_map_le_of_exists ⟨Nat.card R, Nat.card_pos, hasUnitZeroSum_natCard A⟩ f

end FiniteFunctoriality

end

/-! ### Kneser upper bound for arbitrary finite rings -/

section KneserUpperBound

private def unitSumSet {R : Type*} [AddCommGroup R] [DecidableEq R] (A₁ : Finset R) : ℕ → Finset R
  | 0 => A₁
  | k + 1 => unitSumSet A₁ k + insert 0 A₁

private lemma unitSumSet_subset_succ {R : Type*} [AddCommGroup R] [DecidableEq R]
    (A₁ : Finset R) (k : ℕ) : unitSumSet A₁ k ⊆ unitSumSet A₁ (k + 1) := by
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, Finset.mem_insert_self 0 A₁, add_zero x⟩

private lemma base_subset_unitSumSet {R : Type*} [AddCommGroup R] [DecidableEq R]
    (A₁ : Finset R) (k : ℕ) : A₁ ⊆ unitSumSet A₁ k := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact ih.trans (unitSumSet_subset_succ A₁ k)

private lemma hasUnitZeroSum_of_mem_unitSumSet {R : Type*} [Ring R] [DecidableEq R]
    (A : Subgroup Rˣ) [Fintype A] :
    ∀ (k : ℕ) {x : R},
      x ∈ unitSumSet (Finset.univ.image fun u : A ↦ ((u : Rˣ) : R)) k →
      ∃ t, 0 < t ∧ t ≤ k + 1 ∧ ∃ a : Fin t → A, ∑ i : Fin t, ((a i : Rˣ) : R) = x
  | 0, x, hx => by
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact ⟨1, Nat.zero_lt_one, le_rfl, fun _ ↦ u, by simp⟩
  | k + 1, x, hx => by
    rcases Finset.mem_add.mp hx with ⟨y, hy, b, hb, rfl⟩
    rcases hasUnitZeroSum_of_mem_unitSumSet A k hy with ⟨t, ht_pos, ht_le, a, ha⟩
    rcases Finset.mem_insert.mp hb with rfl | hbA
    · exact ⟨t, ht_pos, by omega, a, by simpa using ha⟩
    · rcases Finset.mem_image.mp hbA with ⟨u, _, rfl⟩
      refine ⟨t + 1, Nat.succ_pos t, by omega, Fin.snoc a u, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [ha]

private lemma card_unitSumSet_ge_of_zero_notMem {R : Type*} [AddCommGroup R] [Finite R]
    [DecidableEq R] {A₁ : Finset R} (hA₁ : A₁.Nonempty) :
    ∀ k : ℕ, (0 : R) ∉ unitSumSet A₁ k → (k + 1) * A₁.card ≤ (unitSumSet A₁ k).card
  | 0, _ => by simp [unitSumSet]
  | k + 1, h0 => by
    cases nonempty_fintype R
    set S := unitSumSet A₁ k
    set B := insert (0 : R) A₁
    set T := S + B
    have hT_eq : unitSumSet A₁ (k + 1) = T := rfl
    rw [hT_eq] at h0 ⊢
    have hS_sub_T : S ⊆ T := unitSumSet_subset_succ A₁ k
    have hA₁_sub_S : A₁ ⊆ S := base_subset_unitSumSet A₁ k
    have h0S : (0 : R) ∉ S := fun h ↦ h0 (hS_sub_T h)
    have h0A₁ : (0 : R) ∉ A₁ := fun h ↦ h0S (hA₁_sub_S h)
    have hB_card : B.card = A₁.card + 1 := Finset.card_insert_of_notMem h0A₁
    have hS_ne : S.Nonempty := hA₁.mono hA₁_sub_S
    have hB_ne : B.Nonempty := Finset.insert_nonempty 0 A₁
    have hT_ne : T.Nonempty := hS_ne.add hB_ne
    have hIH : (k + 1) * A₁.card ≤ S.card := card_unitSumSet_ge_of_zero_notMem hA₁ k h0S
    set H := T.addStabilizer
    have h0H : (0 : R) ∈ H := Finset.zero_mem_addStabilizer hT_ne
    have hB_inter_H : B ∩ H = {0} := by
      ext h
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hhB, hhH⟩ ↦ ?_, fun h0eq ↦ h0eq ▸ ⟨Finset.mem_insert_self 0 A₁, h0H⟩⟩
      by_contra hne
      have hhA₁ : h ∈ A₁ := (Finset.mem_insert.mp hhB).resolve_left hne
      have hhT : h ∈ T := hS_sub_T (hA₁_sub_S hhA₁)
      have hnsmul : ∀ n : ℕ, (n + 1) • h ∈ T := by
        intro n
        induction n with
        | zero => simpa using hhT
        | succ n ihn =>
          have hstep : h + (n + 1) • h ∈ T := by
            have hstab := (Finset.mem_addStabilizer_iff hT_ne).mp hhH
            rw [← hstab]
            exact Finset.vadd_mem_vadd_finset ihn
          simpa [add_nsmul, add_comm] using hstep
      have hcard_pos : 0 < Fintype.card R := Fintype.card_pos
      have h0_mem : (Fintype.card R) • h ∈ T := by
        have := hnsmul (Fintype.card R - 1)
        rwa [Nat.sub_add_cancel hcard_pos] at this
      rw [card_nsmul_eq_zero] at h0_mem
      exact h0 h0_mem
    have hBH_union : B ∪ H ⊆ B + H := Finset.union_subset
      (fun b hb ↦ Finset.mem_add.mpr ⟨b, hb, 0, h0H, add_zero b⟩)
      (fun h hh ↦ Finset.mem_add.mpr ⟨0, Finset.mem_insert_self 0 A₁, h, hh, zero_add h⟩)
    have hcard_BH : B.card + H.card ≤ (B + H).card + 1 := by
      have hu := Finset.card_union_add_card_inter B H
      rw [hB_inter_H, Finset.card_singleton] at hu
      have hle := Finset.card_le_card hBH_union
      omega
    have hcard_SH : S.card ≤ (S + H).card :=
      Finset.card_le_card fun s hs ↦ Finset.mem_add.mpr ⟨s, hs, 0, h0H, add_zero s⟩
    have hkneser : (S + H).card + (B + H).card ≤ T.card + H.card :=
      Finset.card_add_stabilizer_add_le hS_ne hB_ne
    have hstep : S.card + A₁.card ≤ T.card := by omega
    calc (k + 1 + 1) * A₁.card = (k + 1) * A₁.card + A₁.card := by rw [Nat.add_mul, one_mul]
      _ ≤ S.card + A₁.card := Nat.add_le_add_right hIH A₁.card
      _ ≤ T.card := hstep

public section

/-- Master Kneser bound for arbitrary finite (not necessarily commutative) rings: if $R$ is a
finite ring, $A \le R^\times$ is any subgroup, and $m \in \mathbb{N}$ satisfies
$|R| \le m \cdot |A|$, then $A.\mathrm{minVanishingUnitSumLen} \le m$. -/
theorem minVanishingUnitSumLen_le_of_natCard_le_mul {R : Type*} [Ring R] [Finite R]
    (A : Subgroup Rˣ) {m : ℕ} (hm : Nat.card R ≤ m * Nat.card A) :
    A.minVanishingUnitSumLen ≤ m := by
  classical
  cases nonempty_fintype R
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hm
    exact Nat.not_lt.mpr hm Nat.card_pos
  set A₁ : Finset R := Finset.univ.image fun u : A ↦ ((u : Rˣ) : R)
  have hA₁_ne : A₁.Nonempty := ⟨1, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  have hA₁_card : A₁.card = Nat.card A := by
    change (Finset.univ.image (Units.val ∘ Subtype.val : A → R)).card = Nat.card A
    rw [Finset.card_image_of_injective _ (Units.val_injective.comp Subtype.val_injective),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have h0_mem : (0 : R) ∈ unitSumSet A₁ (m - 1) := by
    by_contra h0_not
    have hge := card_unitSumSet_ge_of_zero_notMem hA₁_ne (m - 1) h0_not
    rw [Nat.sub_add_cancel hm_pos, hA₁_card] at hge
    have hsub : unitSumSet A₁ (m - 1) ⊆ Finset.univ.erase (0 : R) :=
      Finset.subset_erase.mpr ⟨Finset.subset_univ _, h0_not⟩
    have hle : (unitSumSet A₁ (m - 1)).card ≤ Nat.card R - 1 := by
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card] at hc
    have hRpos : 0 < Nat.card R := Nat.card_pos
    omega
  rcases hasUnitZeroSum_of_mem_unitSumSet A (m - 1) h0_mem with ⟨t, ht_pos, ht_le, a, ha⟩
  rw [Nat.sub_add_cancel hm_pos] at ht_le
  exact (minVanishingUnitSumLen_le_of_hasUnitZeroSum ht_pos ⟨a, ha⟩).trans ht_le

/-- Natural-number ceiling-division Kneser bound for every finite (not necessarily commutative)
ring $R$ and every subgroup $A \le R^\times$:
$A.\mathrm{minVanishingUnitSumLen} \le \lfloor (|R| + |A| - 1) / |A| \rfloor$. -/
theorem minVanishingUnitSumLen_le_add_sub_one_div_natCard {R : Type*} [Ring R] [Finite R]
    (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen ≤ (Nat.card R + Nat.card A - 1) / Nat.card A := by
  refine minVanishingUnitSumLen_le_of_natCard_le_mul A ?_
  have hA : 0 < Nat.card A := Nat.card_pos
  have hdiv := Nat.div_add_mod (Nat.card R + Nat.card A - 1) (Nat.card A)
  have hmod : (Nat.card R + Nat.card A - 1) % Nat.card A < Nat.card A := Nat.mod_lt _ hA
  have hmul : Nat.card A * ((Nat.card R + Nat.card A - 1) / Nat.card A) =
      ((Nat.card R + Nat.card A - 1) / Nat.card A) * Nat.card A := mul_comm _ _
  omega

/-- Rational ceiling Kneser bound for every finite (not necessarily commutative) ring $R$ and
every subgroup $A \le R^\times$:
$A.\mathrm{minVanishingUnitSumLen} \le \lceil |R| / |A| \rceil$. -/
theorem minVanishingUnitSumLen_le_ceil_div_natCard {R : Type*} [Ring R] [Finite R]
    (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen ≤ ⌈(Nat.card R : ℚ) / Nat.card A⌉₊ := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  exact minVanishingUnitSumLen_le_add_sub_one_div_natCard A

/-- Real ceiling Kneser bound for every finite (not necessarily commutative) ring $R$ and every
subgroup $A \le R^\times$:
$A.\mathrm{minVanishingUnitSumLen} \le \lceil |R| / |A| \rceil$. -/
theorem minVanishingUnitSumLen_le_ceil_div_natCard_real {R : Type*} [Ring R] [Finite R]
    (A : Subgroup Rˣ) :
    A.minVanishingUnitSumLen ≤ ⌈(Nat.card R : ℝ) / Nat.card A⌉₊ := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  exact minVanishingUnitSumLen_le_add_sub_one_div_natCard A

/-- `Fintype.card` rational ceiling Kneser bound for every finite (not necessarily commutative)
ring $R$ and every subgroup $A \le R^\times$. -/
theorem minVanishingUnitSumLen_le_ceil_div_card {R : Type*} [Ring R] [Fintype R]
    (A : Subgroup Rˣ) [Fintype A] :
    A.minVanishingUnitSumLen ≤ ⌈(Fintype.card R : ℚ) / Fintype.card A⌉₊ := by
  simpa [Nat.card_eq_fintype_card] using minVanishingUnitSumLen_le_ceil_div_natCard A

/-- `Fintype.card` real ceiling Kneser bound for every finite (not necessarily commutative) ring
$R$ and every subgroup $A \le R^\times$. -/
theorem minVanishingUnitSumLen_le_ceil_div_card_real {R : Type*} [Ring R] [Fintype R]
    (A : Subgroup Rˣ) [Fintype A] :
    A.minVanishingUnitSumLen ≤ ⌈(Fintype.card R : ℝ) / Fintype.card A⌉₊ := by
  simpa [Nat.card_eq_fintype_card] using minVanishingUnitSumLen_le_ceil_div_natCard_real A

end

end KneserUpperBound

/-! ### Bridge to modular vanishing power sums -/

public section

section ZModBridge

/-- For $e > 0$ and $\gcd(q, e) = 1$, vanishing unit sums from the cyclic subgroup
$\langle u_{q,e} \rangle \le (\mathbb{Z}/e\mathbb{Z})^\times$ coincide with vanishing power sums
`ZMod.HasPowerZeroSum`. -/
theorem hasUnitZeroSum_zpowers_unitOfCoprime_iff {e q t : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    (Subgroup.zpowers (ZMod.unitOfCoprime q hqe)).HasUnitZeroSum t ↔
      ZMod.HasPowerZeroSum e q t :=
  (ZMod.hasPowerZeroSum_iff_exists_zpowers he hqe).symm

/-- For $e > 0$ and $\gcd(q, e) = 1$, the minimal vanishing unit-sum length of the cyclic subgroup
$\langle u_{q,e} \rangle \le (\mathbb{Z}/e\mathbb{Z})^\times$ equals $m(q, e)$
(`ZMod.minPowerZeroSumLen`). -/
theorem minVanishingUnitSumLen_zpowers_unitOfCoprime {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    (Subgroup.zpowers (ZMod.unitOfCoprime q hqe)).minVanishingUnitSumLen =
      ZMod.minPowerZeroSumLen q e := by
  rw [minVanishingUnitSumLen_def, ZMod.minPowerZeroSumLen_def]
  congr 1
  ext t
  exact and_congr_right fun _ ↦ hasUnitZeroSum_zpowers_unitOfCoprime_iff he hqe

end ZModBridge

end

end Subgroup

public section

namespace ZMod

/-- Natural-number ceiling-division Kneser upper bound for modular vanishing power sums: for every
$e > 0$ and $\gcd(q, e) = 1$,
$m(q, e) \le \lfloor (e + \mathrm{ord}_e(q) - 1) / \mathrm{ord}_e(q) \rfloor$. -/
theorem minPowerZeroSumLen_le_add_sub_one_div_orderOf {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e ≤ (e + orderOf (q : ZMod e) - 1) / orderOf (q : ZMod e) := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  rw [← Subgroup.minVanishingUnitSumLen_zpowers_unitOfCoprime he hqe]
  have h := Subgroup.minVanishingUnitSumLen_le_add_sub_one_div_natCard
    (Subgroup.zpowers (unitOfCoprime q hqe))
  rwa [Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_zpowers,
    orderOf_unitOfCoprime hqe] at h

/-- Rational ceiling Kneser upper bound for modular vanishing power sums: for every $e > 0$ and
$\gcd(q, e) = 1$, $m(q, e) \le \lceil e / \mathrm{ord}_e(q) \rceil$. -/
theorem minPowerZeroSumLen_le_ceil_div_orderOf {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e ≤ ⌈(e : ℚ) / orderOf (q : ZMod e)⌉₊ := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  exact minPowerZeroSumLen_le_add_sub_one_div_orderOf he hqe

/-- Real ceiling Kneser upper bound for modular vanishing power sums: for every $e > 0$ and
$\gcd(q, e) = 1$, $m(q, e) \le \lceil e / \mathrm{ord}_e(q) \rceil$. -/
theorem minPowerZeroSumLen_le_ceil_div_orderOf_real {q e : ℕ} (he : 0 < e) (hqe : q.Coprime e) :
    minPowerZeroSumLen q e ≤ ⌈(e : ℝ) / orderOf (q : ZMod e)⌉₊ := by
  rw [Nat.ceil_div_eq_add_sub_one_div]
  exact minPowerZeroSumLen_le_add_sub_one_div_orderOf he hqe

end ZMod

/-! ### Non-vacuity, sharpness, and noncommutative witnesses -/

namespace Subgroup

section Witnesses

/-- Concrete positive witness on the nontrivial finite ring $\mathbb{Z}/7\mathbb{Z}$: the cyclic
unit subgroup $\langle 4 \rangle \le (\mathbb{Z}/7\mathbb{Z})^\times$ admits a vanishing unit sum
of length $3$ ($1 + 4 + 2 = 0$). -/
theorem hasUnitZeroSum_zpowers_four_seven_three :
    (Subgroup.zpowers (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7))).HasUnitZeroSum 3 :=
  (hasUnitZeroSum_zpowers_unitOfCoprime_iff (by decide) (by decide)).mpr
    ZMod.hasPowerZeroSum_four_seven_three

/-- Concrete negative witness on the nontrivial finite ring $\mathbb{Z}/7\mathbb{Z}$: the cyclic
unit subgroup $\langle 4 \rangle \le (\mathbb{Z}/7\mathbb{Z})^\times$ admits no vanishing unit sum
of length $2$. -/
theorem not_hasUnitZeroSum_zpowers_four_seven_two :
    ¬ (Subgroup.zpowers (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7))).HasUnitZeroSum 2 :=
  fun h ↦ ZMod.not_hasPowerZeroSum_four_seven_two
    ((hasUnitZeroSum_zpowers_unitOfCoprime_iff (by decide) (by decide)).mp h)

/-- Exact evaluation on $\mathbb{Z}/7\mathbb{Z}$ with $\langle 4 \rangle$:
$\mathrm{minVanishingUnitSumLen} = 3 = \lceil 7 / 3 \rceil$, proving sharpness of Kneser's bound. -/
theorem minVanishingUnitSumLen_zpowers_four_seven :
    (Subgroup.zpowers (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7))).minVanishingUnitSumLen =
      3 :=
  (minVanishingUnitSumLen_zpowers_unitOfCoprime (by decide) (by decide)).trans
    ZMod.minPowerZeroSumLen_four_seven

/-- Positive non-vacuity witness for `Subgroup.HasUnitZeroSum` on a nontrivial finite ring. -/
theorem exists_hasUnitZeroSum_nontrivial :
    ∃ (A : Subgroup (ZMod 7)ˣ) (t : ℕ), 0 < t ∧ A.HasUnitZeroSum t :=
  ⟨Subgroup.zpowers (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7)), 3, by decide,
    hasUnitZeroSum_zpowers_four_seven_three⟩

/-- Negative non-tautology witness for `Subgroup.HasUnitZeroSum` on a nontrivial finite ring. -/
theorem exists_not_hasUnitZeroSum_nontrivial :
    ∃ (A : Subgroup (ZMod 7)ˣ) (t : ℕ), 0 < t ∧ ¬ A.HasUnitZeroSum t :=
  ⟨Subgroup.zpowers (ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7)), 2, by decide,
    not_hasUnitZeroSum_zpowers_four_seven_two⟩

/-- Exact sharpness of Kneser's ceiling upper bound on the nontrivial finite ring
$\mathbb{Z}/7\mathbb{Z}$ with the proper nontrivial unit subgroup $\langle 4 \rangle$ of order $3$:
$m(\langle 4 \rangle) = 3 = \lceil 7 / 3 \rceil$. -/
theorem exists_minVanishingUnitSumLen_eq_ceil_div_natCard :
    ∃ A : Subgroup (ZMod 7)ˣ, A ≠ ⊥ ∧ A ≠ ⊤ ∧
      A.minVanishingUnitSumLen = ⌈(Nat.card (ZMod 7) : ℚ) / Nat.card A⌉₊ := by
  classical
  let u : (ZMod 7)ˣ := ZMod.unitOfCoprime 4 (by decide : Nat.Coprime 4 7)
  have hord : orderOf u = 3 := by
    have h3 : u ^ 3 = 1 := Units.ext (by change ((4 : ℕ) : ZMod 7) ^ 3 = 1; decide)
    have h1 : u ≠ 1 := fun h ↦ by
      have : ((4 : ℕ) : ZMod 7) = 1 := by simpa [u] using congrArg Units.val h
      revert this; decide
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one h3
    have hne1 : orderOf u ≠ 1 := fun h ↦ h1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf u ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hpos : 0 < orderOf u := orderOf_pos u
    interval_cases h : orderOf u
    · exact (hne1 rfl).elim
    · exact absurd hdvd (by decide)
    · rfl
  have hcard : Nat.card (Subgroup.zpowers u) = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, hord]
  refine ⟨Subgroup.zpowers u, ?_, ?_, ?_⟩
  · intro hbot
    have hu1 : u = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers u)
    have h41 : ((4 : ℕ) : ZMod 7) = 1 := by
      simpa [u] using congrArg Units.val hu1
    revert h41
    decide
  · intro htop
    have htop_card : Nat.card (⊤ : Subgroup (ZMod 7)ˣ) = 6 := by
      rw [Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient]
      decide
    rw [htop] at hcard
    omega
  · rw [minVanishingUnitSumLen_zpowers_four_seven, Nat.ceil_div_eq_add_sub_one_div,
      Nat.card_zmod, hcard]

/-- Characteristic-zero separation on $\mathbb{Z}$: $(\bot : \mathrm{Subgroup}\, \mathbb{Z}^\times)$
has minimal vanishing unit-sum length $0$, while $(\top : \mathrm{Subgroup}\, \mathbb{Z}^\times)$
has minimal vanishing unit-sum length $2$ (showing both sharpness of $A = \bot$ in
`minVanishingUnitSumLen_bot_of_charZero` and necessity of the existence hypothesis in subgroup
antitonicity). -/
theorem minVanishingUnitSumLen_int_bot_and_top :
    (⊥ : Subgroup ℤˣ).minVanishingUnitSumLen = 0 ∧
      (⊤ : Subgroup ℤˣ).minVanishingUnitSumLen = 2 :=
  ⟨minVanishingUnitSumLen_bot_of_charZero,
    minVanishingUnitSumLen_eq_two_of_neg_one_mem (Subgroup.mem_top _)⟩

/-- Noncommutative finite-ring witness on $M_2(\mathbb{Z}/2\mathbb{Z})$: the ring is
noncommutative and its full unit group has minimal vanishing unit-sum length $2$. -/
theorem exists_noncomm_finite_ring_minVanishingUnitSumLen :
    (∃ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), X * Y ≠ Y * X) ∧
      (⊤ : Subgroup (Matrix (Fin 2) (Fin 2) (ZMod 2))ˣ).minVanishingUnitSumLen = 2 := by
  refine ⟨?_, minVanishingUnitSumLen_eq_two_of_neg_one_mem (Subgroup.mem_top _)⟩
  let X : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, fun h ↦ ?_⟩
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrFun (congrFun h 0) 0
  simp only [X, Y, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h00
  revert h00
  decide

end Witnesses

end Subgroup

end
