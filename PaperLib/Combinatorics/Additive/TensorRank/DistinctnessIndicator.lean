module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Block-Constancy Equality Indicators and Naslund's Distinctness Indicator

This module develops set-partition equality indicators and Naslund's modified distinctness
indicator on `t`-tuples over commutative semirings and commutative rings in the `Tensor`
namespace:

1. **Block-constancy equality indicators (`Tensor.eqIndicator`)**: For a partition `π` of
   `Fin t` (`Finpartition (Finset.univ : Finset (Fin t))`) and a tuple `x : Fin t → Y`,
   `Tensor.eqIndicator π x` takes the value `1` in a commutative semiring `F` when `x` is
   constant on every block `B ∈ π.parts` (equivalently when `π.part i = π.part j` implies
   `x i = x j`), and `0` otherwise, with boundary evaluations at `⊤` and `⊥`, idempotence,
   invariance under injective maps on `Y`, and the proper-partition block-count equivalence
   `π ≠ ⊤ ↔ 2 ≤ π.parts.card` for `2 ≤ t`.
2. **Naslund's partition-lattice coefficients and distinctness indicator (`Tensor.naslundCoeff`,
   `Tensor.naslundIndicator`)**: `Tensor.naslundCoeff π` is the integer coefficient
   `(-1) ^ (t - |π|) * ∏_{B ∈ π} (|B| - 1)!`, and `Tensor.naslundIndicator x` sums
   `sign σ` over permutations `σ : Equiv.Perm (Fin t)` with `TauCeti.orbitCount σ ≠ 1` that
   stabilize `x`. For `2 ≤ t`, `naslundIndicator` evaluates to `1` on injective tuples,
   `(-1) ^ t * (t - 1)!` on constant tuples, and `0` on partial diagonals, and expands over
   `Finset.univ.erase ⊤` as `∑ π ≠ ⊤, naslundCoeff π * eqIndicator π x`, yielding the classical
   partition-lattice Möbius sum `∑ π, naslundCoeff π = 0`.
3. **Boundary sharpness and concrete witnesses**: Evaluations at `t = 0` (`1`) and `t = 1` (`0`)
   demonstrate sharpness of `2 ≤ t`, and `Tensor.naslundIndicator_finThree_zmodFive` verifies
   distinct, constant, partial-diagonal, and partition-expansion evaluations on `Fin 3 → Fin 3`
   over `ZMod 5`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Tensor.forall_mem_parts_eq_iff_part_eq`, `Tensor.two_le_card_parts_of_ne_top`,
  `Tensor.ne_top_iff_two_le_card_parts`, `Tensor.eqIndicator`, `Tensor.eqIndicator_def`,
  `Tensor.eqIndicator_eq_ite_part_eq`, `Tensor.eqIndicator_eq_one_of`,
  `Tensor.eqIndicator_eq_zero_of`, `Tensor.eqIndicator_eq_one_or_zero`,
  `Tensor.eqIndicator_eq_one_iff`, `Tensor.eqIndicator_eq_zero_iff`,
  `Tensor.eqIndicator_ne_zero_iff`, `Tensor.eqIndicator_mul_self`,
  `Tensor.eqIndicator_comp_injective`, `Tensor.eqIndicator_top`, `Tensor.eqIndicator_bot`:
  block-constancy equality indicator API and proper-partition block counts.
* `Tensor.naslundCoeff`, `Tensor.naslundCoeff_def`, `Tensor.naslundCoeff_bot`,
  `Tensor.naslundCoeff_top`, `Tensor.naslundCoeff_ne_zero`: partition-lattice coefficients.
* `Tensor.naslundIndicator`, `Tensor.naslundIndicator_def`, `Tensor.naslundIndicator_finZero`,
  `Tensor.naslundIndicator_finOne`, `Tensor.naslundIndicator_comp_injective`,
  `Tensor.naslundIndicator_comp_perm`, `Tensor.naslundIndicator_of_injective`,
  `Tensor.naslundIndicator_of_const`, `Tensor.naslundIndicator_of_partial`,
  `Tensor.naslundIndicator_eq_sum_finpartition`, `Tensor.sum_naslundCoeff_erase_top`,
  `Tensor.sum_naslundCoeff_univ`: Naslund's distinctness indicator, tuple-type evaluations,
  partition-lattice expansion, and Möbius sum identities.
* `Tensor.naslundIndicator_finThree_zmodFive`: concrete evaluation and sharpness witness on
  `Fin 3 → Fin 3` and `Fin 1 → Fin 3` over `ZMod 5`.
-/

public section

open scoped Finset

namespace Tensor

/-! ### 1. Block-Constancy Equality Indicators and Proper Partitions -/

section EqIndicator

/-- A tuple `x : Fin t → Y` is constant on every block of a partition `π` of `Fin t` if and only
if `π.part i = π.part j` implies `x i = x j` for all `i, j : Fin t`. -/
theorem forall_mem_parts_eq_iff_part_eq {Y : Type*} {t : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin t))) (x : Fin t → Y) :
    (∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j) ↔
      ∀ i j : Fin t, π.part i = π.part j → x i = x j :=
  ⟨fun h i j hij ↦ h (π.part i) (π.part_mem.2 (Finset.mem_univ i)) i
      (π.mem_part (Finset.mem_univ i)) j (hij ▸ π.mem_part (Finset.mem_univ j)),
   fun h _ hB i hi j hj ↦ h i j ((π.part_eq_of_mem hB hi).trans (π.part_eq_of_mem hB hj).symm)⟩

/-- Any partition of `Fin t` (`2 ≤ t`) other than the indiscrete partition `⊤` has at least two
blocks. -/
theorem two_le_card_parts_of_ne_top {t : ℕ} (ht : 2 ≤ t)
    {π : Finpartition (Finset.univ : Finset (Fin t))} (hπ : π ≠ ⊤) : 2 ≤ π.parts.card := by
  have huniv_ne : (Finset.univ : Finset (Fin t)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hpos : 0 < π.parts.card := (π.parts_nonempty huniv_ne).card_pos
  have hne1 : π.parts.card ≠ 1 := fun h1 ↦
    hπ ((Finpartition.card_parts_eq_one_iff huniv_ne).mp h1)
  omega

/-- For `2 ≤ t`, a partition `π` of `Fin t` differs from `⊤` if and only if it has at least two
blocks. -/
theorem ne_top_iff_two_le_card_parts {t : ℕ} (ht : 2 ≤ t)
    {π : Finpartition (Finset.univ : Finset (Fin t))} : π ≠ ⊤ ↔ 2 ≤ π.parts.card := by
  refine ⟨two_le_card_parts_of_ne_top ht, fun h2 htop ↦ ?_⟩
  have huniv_ne : (Finset.univ : Finset (Fin t)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have h1 := (Finpartition.card_parts_eq_one_iff huniv_ne).mpr htop; omega

variable {Y F : Type*} [CommSemiring F] [DecidableEq Y] {t : ℕ}

/-- Equality indicator of a partition `π` of `Fin t`: `1` in `F` when `x` is constant on every
block of `π`, and `0` otherwise. -/
def eqIndicator (π : Finpartition (Finset.univ : Finset (Fin t))) (x : Fin t → Y) : F :=
  if ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j then 1 else 0

/-- Explicit unfolding formula for `Tensor.eqIndicator`. -/
theorem eqIndicator_def (π : Finpartition (Finset.univ : Finset (Fin t))) (x : Fin t → Y) :
    eqIndicator (F := F) π x =
      if ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j then 1 else 0 := by rfl

/-- Reformulation of `Tensor.eqIndicator` in terms of `Finpartition.part` equality. -/
theorem eqIndicator_eq_ite_part_eq (π : Finpartition (Finset.univ : Finset (Fin t)))
    (x : Fin t → Y) :
    eqIndicator (F := F) π x =
      if ∀ i j : Fin t, π.part i = π.part j → x i = x j then 1 else 0 := by
  rw [eqIndicator_def]
  by_cases h : ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh,
      ite_eq_left_iff.mpr fun nh ↦ absurd ((forall_mem_parts_eq_iff_part_eq π x).mp h) nh]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd ((forall_mem_parts_eq_iff_part_eq π x).mpr h') h]

/-- `Tensor.eqIndicator π x` equals `1` when `x` is constant on every block of `π`. -/
theorem eqIndicator_eq_one_of {π : Finpartition (Finset.univ : Finset (Fin t))} {x : Fin t → Y}
    (h : ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j) : eqIndicator (F := F) π x = 1 := by
  rw [eqIndicator_def, ite_eq_left_iff]; exact fun nh ↦ absurd h nh

/-- `Tensor.eqIndicator π x` equals `0` when `x` fails to be constant on some block of `π`. -/
theorem eqIndicator_eq_zero_of {π : Finpartition (Finset.univ : Finset (Fin t))} {x : Fin t → Y}
    (h : ¬ ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j) : eqIndicator (F := F) π x = 0 := by
  rw [eqIndicator_def, ite_eq_right_iff]; exact fun h' ↦ absurd h' h

/-- Every value of `Tensor.eqIndicator π x` is either `1` or `0`. -/
theorem eqIndicator_eq_one_or_zero (π : Finpartition (Finset.univ : Finset (Fin t)))
    (x : Fin t → Y) : eqIndicator (F := F) π x = 1 ∨ eqIndicator (F := F) π x = 0 := by
  rw [eqIndicator_def]; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over a nontrivial commutative semiring, `Tensor.eqIndicator π x = 1` if and only if `x` is
constant on every block of `π`. -/
theorem eqIndicator_eq_one_iff [Nontrivial F] (π : Finpartition (Finset.univ : Finset (Fin t)))
    (x : Fin t → Y) :
    eqIndicator (F := F) π x = 1 ↔ ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j := by
  rw [eqIndicator_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Over a nontrivial commutative semiring, `Tensor.eqIndicator π x = 0` if and only if `x` fails
to be constant on some block of `π`. -/
theorem eqIndicator_eq_zero_iff [Nontrivial F] (π : Finpartition (Finset.univ : Finset (Fin t)))
    (x : Fin t → Y) :
    eqIndicator (F := F) π x = 0 ↔ ¬ ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j := by
  rw [eqIndicator_def]; split_ifs with h
  · exact iff_of_false one_ne_zero (not_not.mpr h)
  · exact iff_of_true rfl h

/-- Over a nontrivial commutative semiring, `Tensor.eqIndicator π x ≠ 0` if and only if `x` is
constant on every block of `π`. -/
theorem eqIndicator_ne_zero_iff [Nontrivial F] (π : Finpartition (Finset.univ : Finset (Fin t)))
    (x : Fin t → Y) :
    eqIndicator (F := F) π x ≠ 0 ↔ ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, x i = x j := by
  rw [ne_eq, eqIndicator_eq_zero_iff, not_not]

/-- Multiplicative idempotence of `Tensor.eqIndicator`. -/
@[simp, grind =]
theorem eqIndicator_mul_self (π : Finpartition (Finset.univ : Finset (Fin t))) (x : Fin t → Y) :
    eqIndicator (F := F) π x * eqIndicator (F := F) π x = eqIndicator (F := F) π x := by
  rcases eqIndicator_eq_one_or_zero (F := F) π x with h | h <;> rw [h] <;> simp

/-- Invariance of `Tensor.eqIndicator` under postcomposition with an injective map `f : Y → Z`. -/
theorem eqIndicator_comp_injective {Z : Type*} [DecidableEq Z]
    (π : Finpartition (Finset.univ : Finset (Fin t))) (x : Fin t → Y) {f : Y → Z}
    (hf : Function.Injective f) :
    eqIndicator (F := F) π (f ∘ x) = eqIndicator (F := F) π x := by
  rw [eqIndicator_def, eqIndicator_def]
  by_cases h : ∀ B ∈ π.parts, ∀ i ∈ B, ∀ j ∈ B, (f ∘ x) i = (f ∘ x) j
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh,
      ite_eq_left_iff.mpr fun nh ↦ absurd (fun B hB i hi j hj ↦ hf (h B hB i hi j hj)) nh]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd (fun B hB i hi j hj ↦ congrArg f (h' B hB i hi j hj)) h]

/-- At the indiscrete partition `⊤`, `Tensor.eqIndicator` tests whether `x` is constant across all
coordinates in `Fin t`. -/
@[simp, grind =]
theorem eqIndicator_top (x : Fin t → Y) :
    eqIndicator (F := F) (⊤ : Finpartition (Finset.univ : Finset (Fin t))) x =
      if ∀ i j : Fin t, x i = x j then 1 else 0 := by
  rw [eqIndicator_def]
  by_cases ht : (Finset.univ : Finset (Fin t)) = ∅
  · have h1 : ∀ B ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin t))).parts,
        ∀ i ∈ B, ∀ j ∈ B, x i = x j := fun B hB ↦
      absurd ((Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hB)).trans ht)
        ((⊤ : Finpartition (Finset.univ : Finset (Fin t))).ne_empty hB)
    have h2 : ∀ i j : Fin t, x i = x j := fun i ↦
      False.elim (Finset.notMem_empty i (ht ▸ Finset.mem_univ i))
    rw [ite_eq_left_iff.mpr fun nh ↦ absurd h1 nh, ite_eq_left_iff.mpr fun nh ↦ absurd h2 nh]
  · rw [Finpartition.parts_top ht]; congr 1; simp [Finset.mem_singleton]

/-- At the discrete singleton partition `⊥`, `Tensor.eqIndicator` is identically `1`. -/
@[simp, grind =]
theorem eqIndicator_bot (x : Fin t → Y) :
    eqIndicator (F := F) (⊥ : Finpartition (Finset.univ : Finset (Fin t))) x = 1 := by
  refine eqIndicator_eq_one_of fun B hB i hi j hj ↦ ?_
  rw [Finpartition.parts_bot, Finset.mem_map] at hB; rcases hB with ⟨a, _, rfl⟩
  simp only [Function.Embedding.coeFn_mk, Finset.mem_singleton] at hi hj; rw [hi, hj]

end EqIndicator

/-! ### 2. Naslund's Partition-Lattice Coefficients and Distinctness Indicator -/

section NaslundIndicator

/-- Naslund's partition-lattice coefficient `(-1) ^ (t - |π|) * ∏_{B ∈ π} (|B| - 1)!` associated
to a set partition `π` of `Fin t`. -/
def naslundCoeff {t : ℕ} (π : Finpartition (Finset.univ : Finset (Fin t))) : ℤ :=
  (-1 : ℤ) ^ (t - π.parts.card) * ∏ B ∈ π.parts, ((B.card - 1).factorial : ℤ)

/-- Explicit unfolding formula for `Tensor.naslundCoeff`. -/
theorem naslundCoeff_def {t : ℕ} (π : Finpartition (Finset.univ : Finset (Fin t))) :
    naslundCoeff π =
      (-1 : ℤ) ^ (t - π.parts.card) * ∏ B ∈ π.parts, ((B.card - 1).factorial : ℤ) := by rfl

/-- At the discrete singleton partition `⊥`, `Tensor.naslundCoeff` evaluates to `1`. -/
@[simp, grind =]
theorem naslundCoeff_bot {t : ℕ} :
    naslundCoeff (⊥ : Finpartition (Finset.univ : Finset (Fin t))) = 1 := by
  rw [naslundCoeff_def, Finpartition.parts_bot, Finset.card_map, Finset.card_univ,
    Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
  refine Finset.prod_eq_one fun B hB ↦ ?_
  rw [Finset.mem_map] at hB; rcases hB with ⟨i, _, rfl⟩; simp

/-- For `1 ≤ t`, at the indiscrete single-block partition `⊤`, `Tensor.naslundCoeff` evaluates to
`(-1) ^ (t - 1) * (t - 1)!`. -/
theorem naslundCoeff_top {t : ℕ} (ht : 1 ≤ t) :
    naslundCoeff (⊤ : Finpartition (Finset.univ : Finset (Fin t))) =
      (-1 : ℤ) ^ (t - 1) * ((t - 1).factorial : ℤ) := by
  have huniv_ne : (Finset.univ : Finset (Fin t)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [naslundCoeff_def, Finpartition.parts_top huniv_ne, Finset.card_singleton,
    Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]

/-- Every Naslund partition-lattice coefficient is a nonzero integer. -/
theorem naslundCoeff_ne_zero {t : ℕ} (π : Finpartition (Finset.univ : Finset (Fin t))) :
    naslundCoeff π ≠ 0 := by
  rw [naslundCoeff_def]
  refine mul_ne_zero (pow_ne_zero _ (by decide)) (Finset.prod_ne_zero_iff.mpr fun B _ ↦ ?_)
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Naslund's modified distinctness indicator on `t`-tuples: sums `sign σ` over all permutations
`σ : Equiv.Perm (Fin t)` with `TauCeti.orbitCount σ ≠ 1` that fix `x : Fin t → Y`. -/
noncomputable def naslundIndicator {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (x : Fin t → Y) : F :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin t))).filter
      (fun σ ↦ TauCeti.orbitCount σ ≠ 1),
    ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0)

/-- Explicit permutation-sum formula for `Tensor.naslundIndicator`. -/
theorem naslundIndicator_def {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (x : Fin t → Y) :
    naslundIndicator (F := F) x =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin t))).filter
          (fun σ ↦ TauCeti.orbitCount σ ≠ 1),
        ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0) := by rfl

/-- At `t = 0`, `Tensor.naslundIndicator` evaluates to `1` since the unique permutation of `Fin 0`
has `0 ≠ 1` orbits. -/
@[simp, grind =]
theorem naslundIndicator_finZero {Y F : Type*} [CommRing F] [DecidableEq Y] (x : Fin 0 → Y) :
    naslundIndicator (F := F) x = 1 := by
  rw [naslundIndicator_def, Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
  · simp
  · intro σ _ hne; exact absurd (Subsingleton.elim σ 1) hne
  · intro hnot
    refine absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) hnot
    rw [TauCeti.orbitCount_one, Nat.card_fin]; decide

/-- At `t = 1`, `Tensor.naslundIndicator` vanishes identically because the unique permutation of
`Fin 1` has a single orbit, showing that `2 ≤ t` is sharp in the injective and constant
evaluation formulas. -/
@[simp, grind =]
theorem naslundIndicator_finOne {Y F : Type*} [CommRing F] [DecidableEq Y] (x : Fin 1 → Y) :
    naslundIndicator (F := F) x = 0 := by
  rw [naslundIndicator_def]; refine Finset.sum_eq_zero fun σ hσ ↦ ?_
  have h1 : σ = 1 := Subsingleton.elim σ 1
  exfalso; apply (Finset.mem_filter.mp hσ).2; rw [h1, TauCeti.orbitCount_one, Nat.card_fin]

/-- Invariance of `Tensor.naslundIndicator` under postcomposition with an injective map
`f : Y → Z`. -/
theorem naslundIndicator_comp_injective {Y Z F : Type*} [CommRing F] [DecidableEq Y]
    [DecidableEq Z] {t : ℕ} (x : Fin t → Y) {f : Y → Z} (hf : Function.Injective f) :
    naslundIndicator (F := F) (f ∘ x) = naslundIndicator (F := F) x := by
  rw [naslundIndicator_def, naslundIndicator_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; congr 1
  by_cases h : ∀ i, (f ∘ x) (σ i) = (f ∘ x) i
  · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh,
      ite_eq_left_iff.mpr fun nh ↦ absurd (fun i ↦ hf (h i)) nh]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
      ite_eq_right_iff.mpr fun h' ↦ absurd (fun i ↦ congrArg f (h' i)) h]

/-- Permutation symmetry of `Tensor.naslundIndicator` under precomposition with any coordinate
permutation `τ : Equiv.Perm (Fin t)`. -/
theorem naslundIndicator_comp_perm {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (x : Fin t → Y) (τ : Equiv.Perm (Fin t)) :
    naslundIndicator (F := F) (x ∘ τ) = naslundIndicator (F := F) x := by
  rw [naslundIndicator_def, naslundIndicator_def]
  refine Finset.sum_bij (fun σ _ ↦ τ * σ * τ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, by rw [TauCeti.orbitCount_conj]; exact hσ.2⟩
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel (mul_right_cancel h)
  · intro ρ hρ
    refine ⟨τ⁻¹ * ρ * τ, ?_, by simp [mul_assoc]⟩
    rw [Finset.mem_filter] at hρ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hconj := TauCeti.orbitCount_conj τ⁻¹ ρ
    rw [inv_inv] at hconj; rw [hconj]; exact hρ.2
  · intro σ _
    have hsign : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    rw [hsign]; congr 1
    by_cases h : ∀ i, (x ∘ τ) (σ i) = (x ∘ τ) i
    · rw [ite_eq_left_iff.mpr fun nh ↦ absurd h nh, ite_eq_left_iff.mpr fun nh ↦ absurd (fun j ↦
        by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using h (τ⁻¹ j)) nh]
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, ite_eq_right_iff.mpr fun h' ↦ absurd (fun i ↦
        by simpa [Function.comp_apply, Equiv.Perm.mul_apply] using h' (τ i)) h]

private lemma sum_sign_mul_ite_eq_zero_of_not_injective {Y F : Type*} [CommRing F] [DecidableEq Y]
    {t : ℕ} {x : Fin t → Y} (hx : ¬ Function.Injective x) :
    ∑ σ : Equiv.Perm (Fin t),
      ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0) = 0 := by
  rw [Function.Injective] at hx
  push Not at hx; obtain ⟨a, b, hab_eq, hab_ne⟩ := hx
  let τ : Equiv.Perm (Fin t) := Equiv.swap a b
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab_ne
  have hxτ : ∀ y, x (τ y) = x y := fun y ↦ by
    dsimp only [τ]; rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [h1, hab_eq]
    · rw [h2, hab_eq]
    · rfl
  let f : Equiv.Perm (Fin t) → F := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0)
  change ∑ σ : Equiv.Perm (Fin t), f σ = 0
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin t)))
    (fun σ ↦ Equiv.Perm.sign σ = 1)]
  have hneg : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ ¬ Equiv.Perm.sign σ = 1),
      f σ = - ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ Equiv.Perm.sign σ = 1),
        f σ := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun σ _ ↦ τ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_ ?_).symm
    · intro σ hσ; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.Perm.sign_mul, hτ_sign, (Finset.mem_filter.mp hσ).2, mul_one]; decide
    · intro σ hσ
      have hneg1 : Equiv.Perm.sign σ = -1 :=
        (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Equiv.Perm.sign_mul, hτ_sign, hneg1]; decide
      · rw [← mul_assoc, show τ * τ = 1 from Equiv.swap_mul_self a b, one_mul]
    · intro σ _
      simp only [f, Equiv.Perm.sign_mul, hτ_sign, Units.val_neg, Units.val_one,
        Units.val_mul, Int.cast_mul, Int.cast_neg, Int.cast_one, Equiv.Perm.mul_apply, hxτ]; ring
  rw [hneg, add_neg_cancel]

/-- On an injective `t`-tuple (`2 ≤ t`), `Tensor.naslundIndicator` evaluates to `1`. -/
theorem naslundIndicator_of_injective {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (ht : 2 ≤ t) {x : Fin t → Y} (hx : Function.Injective x) :
    naslundIndicator (F := F) x = 1 := by
  rw [naslundIndicator_def]
  have h1_mem : (1 : Equiv.Perm (Fin t)) ∈
      Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ TauCeti.orbitCount σ ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [TauCeti.orbitCount_one, Nat.card_fin]; omega⟩
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin t))]
  · simp
  · intro σ _ hσ1
    have hnot : ¬ ∀ i, x (σ i) = x i := fun hall ↦ hσ1 (Equiv.ext fun i ↦ hx (hall i))
    simp [hnot]
  · intro habs; exact absurd h1_mem habs

/-- On a constant `t`-tuple (`2 ≤ t`), `Tensor.naslundIndicator` evaluates to
`(-1) ^ t * (t - 1)!`. -/
theorem naslundIndicator_of_const {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (ht : 2 ≤ t) {x : Fin t → Y} (hx : ∀ i j, x i = x j) :
    naslundIndicator (F := F) x = (-1 : F) ^ t * ((t - 1).factorial : F) := by
  have hx_not_inj : ¬ Function.Injective x := fun hinj ↦ by
    have h01 : (⟨0, by omega⟩ : Fin t) = ⟨1, by omega⟩ := hinj (hx ⟨0, by omega⟩ ⟨1, by omega⟩)
    simp at h01
  have hsum_all := sum_sign_mul_ite_eq_zero_of_not_injective (F := F) hx_not_inj
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin t)))
    (fun σ ↦ TauCeti.orbitCount σ ≠ 1)] at hsum_all
  simp only [not_not, ← naslundIndicator_def] at hsum_all
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ TauCeti.orbitCount σ = 1),
      ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0) =
        (-1 : F) ^ (t - 1) := fun σ hσ ↦ by
    have horb : TauCeti.orbitCount σ = 1 := (Finset.mem_filter.mp hσ).2
    have hite : (if ∀ i, x (σ i) = x i then (1 : F) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (fun i ↦ hx (σ i) i) h
    rw [hite, mul_one, Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin, horb]
    simp [Units.val_pow_eq_pow_val]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_fin] at hsum_all
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  have hst : t.stirlingFirst 1 = (t - 1).factorial := by
    rw [hk, Nat.stirlingFirst_one_right, Nat.add_sub_cancel]
  have hpow : (-1 : F) ^ t = -((-1 : F) ^ (t - 1)) := by rw [hk, pow_succ, Nat.add_sub_cancel]; ring
  rw [hst] at hsum_all
  calc naslundIndicator (F := F) x
      = -(((t - 1).factorial : F) * (-1 : F) ^ (t - 1)) := eq_neg_of_add_eq_zero_left hsum_all
    _ = (-1 : F) ^ t * ((t - 1).factorial : F) := by rw [hpow]; ring

/-- On a partial diagonal (a tuple that is neither injective nor constant),
`Tensor.naslundIndicator` vanishes. -/
theorem naslundIndicator_of_partial {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    {x : Fin t → Y} (hx_inj : ¬ Function.Injective x)
    (hx_const : ¬ ∀ i j, x i = x j) :
    naslundIndicator (F := F) x = 0 := by
  have hsum_all := sum_sign_mul_ite_eq_zero_of_not_injective (F := F) hx_inj
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Equiv.Perm (Fin t)))
    (fun σ ↦ TauCeti.orbitCount σ ≠ 1)] at hsum_all
  simp only [not_not, ← naslundIndicator_def] at hsum_all
  have hone : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin t) ↦ TauCeti.orbitCount σ = 1),
      ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ by
      have hsc := TauCeti.orbitCount_le_one_iff.mp ((Finset.mem_filter.mp hσ).2.le)
      have hnot : ¬ ∀ i, x (σ i) = x i :=
        fun hall ↦ hx_const fun i j ↦ (hsc i j).apply_eq_of_apply_eq hall
      simp [hnot]
  rw [hone, add_zero] at hsum_all; exact hsum_all

private noncomputable def orbitFinpartition {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    Finpartition (Finset.univ : Finset (Fin t)) :=
  have : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := Classical.decRel _
  Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

private lemma mem_part_orbitFinpartition_iff {t : ℕ} (σ : Equiv.Perm (Fin t)) (i j : Fin t) :
    j ∈ (orbitFinpartition σ).part i ↔ σ.SameCycle i j := by
  have : DecidableRel (Equiv.Perm.SameCycle.setoid σ).r := Classical.decRel _
  rw [orbitFinpartition]; convert Finpartition.mem_part_ofSetoid_iff_rel

private lemma card_parts_orbitFinpartition {t : ℕ} (σ : Equiv.Perm (Fin t)) :
    (orbitFinpartition σ).parts.card = TauCeti.orbitCount σ := by
  classical
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) → (orbitFinpartition σ).parts :=
    Quotient.lift
      (fun i ↦
        ⟨(orbitFinpartition σ).part i, (orbitFinpartition σ).part_mem.2 (Finset.mem_univ i)⟩)
      (fun i j hij ↦ Subtype.ext (Finset.ext fun k ↦ by
        simp only [mem_part_orbitFinpartition_iff]
        exact ⟨fun hik ↦ hij.symm.trans hik, fun hjk ↦ hij.trans hjk⟩))
  have hf : Function.Bijective f := by
    refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
    · induction q₁ using Quotient.inductionOn with
      | _ i => induction q₂ using Quotient.inductionOn with
        | _ j =>
          have heq : (orbitFinpartition σ).part i = (orbitFinpartition σ).part j :=
            congrArg Subtype.val hq
          exact Quotient.sound ((mem_part_orbitFinpartition_iff σ i j).mp
            (heq ▸ (orbitFinpartition σ).mem_part (Finset.mem_univ j)))
    · obtain ⟨i, hi⟩ := (orbitFinpartition σ).nonempty_of_mem_parts hB
      exact ⟨Quotient.mk _ i, Subtype.ext ((orbitFinpartition σ).part_eq_of_mem hB hi)⟩
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_coe]

private lemma card_filter_orbitFinpartition_eq {t : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin t))) :
    #{σ : Equiv.Perm (Fin t) | orbitFinpartition σ = π} =
      ∏ B ∈ π.parts, (B.card - 1).factorial := by
  classical
  let eIdx : Fin t ≃ Σ B : π.parts, B.1 :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans π.equivSigmaParts
  have heIdx_fst (i : Fin t) : (eIdx i).1 = ⟨π.part i, π.part_mem.2 (Finset.mem_univ i)⟩ := rfl
  let e : {σ : Equiv.Perm (Fin t) // orbitFinpartition σ = π} ≃
      Π B : π.parts, {τ : Equiv.Perm B.1 // TauCeti.orbitCount τ = 1} := by
    refine { toFun := fun ⟨σ, hσ⟩ B ↦ ?_, invFun := fun f ↦ ?_, left_inv := ?_, right_inv := ?_ }
    · have hpres : ∀ i, σ i ∈ B.1 ↔ i ∈ B.1 := fun i ↦ by
        have hpart : ∀ j ∈ B.1, (orbitFinpartition σ).part j = B.1 := fun j hj ↦
          (orbitFinpartition σ).part_eq_of_mem (hσ ▸ B.2) hj
        exact ⟨fun hsi ↦ hpart (σ i) hsi ▸ (mem_part_orbitFinpartition_iff σ (σ i) i).mpr
            (σ.sameCycle_apply_right.mpr .rfl).symm,
          fun hi ↦ hpart i hi ▸ (mem_part_orbitFinpartition_iff σ i (σ i)).mpr
            (σ.sameCycle_apply_right.mpr .rfl)⟩
      have hne : Nonempty B.1 := (π.nonempty_of_mem_parts B.2).to_subtype
      refine ⟨σ.subtypePerm hpres, TauCeti.orbitCount_eq_one_of_forall_sameCycle fun i j ↦ ?_⟩
      rw [Equiv.Perm.sameCycle_subtypePerm]
      exact (mem_part_orbitFinpartition_iff σ i.1 j.1).mp
        (((orbitFinpartition σ).part_eq_of_mem (hσ ▸ B.2) i.2).symm ▸ j.2)
    · let g : Equiv.Perm (Σ B : π.parts, B.1) := Equiv.sigmaCongrRight fun B ↦ (f B).1
      have hg_pow : ∀ (m : ℤ) (B : π.parts) (u : B.1), (g ^ m) ⟨B, u⟩ = ⟨B, ((f B).1 ^ m) u⟩ := by
        intro m B u; induction m using Int.induction_on with
        | zero => simp
        | succ m ih =>
          rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
            Equiv.sigmaCongrRight_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        | pred m ih =>
          have hinv : g⁻¹ ⟨B, ((f B).1 ^ (-m : ℤ)) u⟩ =
              ⟨B, ((f B).1)⁻¹ (((f B).1 ^ (-m : ℤ)) u)⟩ := by
            change (Equiv.sigmaCongrRight fun B : π.parts ↦ (f B).1).symm _ = _
            rw [Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]; rfl
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hinv,
            zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      refine ⟨eIdx.symm.permCongr g, Finpartition.ext_of_part fun i _ ↦ Finset.ext fun j ↦ ?_⟩
      rw [mem_part_orbitFinpartition_iff, Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_symm]
      have hsc : g.SameCycle (eIdx i) (eIdx j) ↔ (eIdx i).1 = (eIdx j).1 := by
        constructor
        · rintro ⟨k, hk⟩; have hp := hg_pow k (eIdx i).1 (eIdx i).2
          rw [show (⟨(eIdx i).1, (eIdx i).2⟩ : Σ B : π.parts, B.1) = eIdx i from rfl, hk] at hp
          exact (congrArg Sigma.fst hp).symm
        · intro hB
          let v : (eIdx i).1.1 := ⟨j, (congrArg Subtype.val hB).symm ▸ (eIdx j).2.2⟩
          obtain ⟨k, hk⟩ := TauCeti.orbitCount_le_one_iff.mp ((f (eIdx i).1).2).le (eIdx i).2 v
          refine ⟨k, ?_⟩; have hp := hg_pow k (eIdx i).1 (eIdx i).2; rw [hk] at hp
          exact hp.trans (Sigma.ext hB ((Subtype.heq_iff_coe_eq fun _ ↦ by rw [hB]).mpr rfl))
      rw [hsc, heIdx_fst, heIdx_fst, Subtype.mk.injEq,
        π.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i), eq_comm]
    · rintro ⟨σ, _⟩; ext i; rfl
    · intro f; ext B x
      have hB1 : (eIdx x.1).1 = B := by rw [heIdx_fst]; exact Subtype.ext (π.part_eq_of_mem B.2 x.2)
      have heB : eIdx x.1 = ⟨B, x⟩ :=
        Sigma.ext hB1 ((Subtype.heq_iff_coe_eq fun _ ↦ by rw [congrArg Subtype.val hB1]).mpr rfl)
      dsimp only; simp only [Equiv.Perm.subtypePerm_apply, Equiv.permCongr_apply, Equiv.symm_symm]
      rw [heB, Equiv.sigmaCongrRight_apply]; rfl
  let gB : Finset (Fin t) → ℕ := fun B ↦
    Fintype.card {τ : Equiv.Perm B // TauCeti.orbitCount τ = 1}
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi,
    Finset.prod_coe_sort π.parts gB]
  refine Finset.prod_congr rfl fun B hB ↦ ?_
  dsimp only [gB]; rw [Fintype.card_subtype, Equiv.Perm.card_filter_orbitCount_eq, Fintype.card_coe]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (π.nonempty_of_mem_parts hB).card_pos
  rw [hk, Nat.stirlingFirst_one_right, Nat.add_sub_cancel]

/-- Expansion of `Tensor.naslundIndicator` over all proper set partitions `π ≠ ⊤` of `Fin t`
(`2 ≤ t`). -/
theorem naslundIndicator_eq_sum_finpartition {Y F : Type*} [CommRing F] [DecidableEq Y] {t : ℕ}
    (ht : 2 ≤ t) (x : Fin t → Y) :
    naslundIndicator (F := F) x =
      ∑ π ∈ Finset.univ.erase (⊤ : Finpartition (Finset.univ : Finset (Fin t))),
        (naslundCoeff π : F) * eqIndicator π x := by
  classical
  have huniv_ne : (Finset.univ : Finset (Fin t)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [naslundIndicator_def]
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin t))).filter
      (fun σ ↦ TauCeti.orbitCount σ ≠ 1),
      orbitFinpartition σ ∈
        Finset.univ.erase (⊤ : Finpartition (Finset.univ : Finset (Fin t))) := fun σ hσ ↦
    Finset.mem_erase.mpr ⟨fun htop ↦ (Finset.mem_filter.mp hσ).2
      (card_parts_orbitFinpartition σ ▸ (Finpartition.card_parts_eq_one_iff huniv_ne).mpr htop),
      Finset.mem_univ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun π hπ ↦ ?_
  have hπ_ne : π ≠ ⊤ := (Finset.mem_erase.mp hπ).1
  have hterm :
      ∀ σ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin t))).filter
          (fun σ ↦ TauCeti.orbitCount σ ≠ 1)).filter (fun σ ↦ orbitFinpartition σ = π),
        ((Equiv.Perm.sign σ : ℤ) : F) * (if ∀ i, x (σ i) = x i then 1 else 0) =
          (-1 : F) ^ (t - π.parts.card) * eqIndicator π x := fun σ hσ ↦ by
    have hσ_eq : orbitFinpartition σ = π := (Finset.mem_filter.mp hσ).2
    have hsign : ((Equiv.Perm.sign σ : ℤ) : F) = (-1 : F) ^ (t - π.parts.card) := by
      rw [Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount, Fintype.card_fin,
        ← card_parts_orbitFinpartition, hσ_eq]
      simp [Units.val_pow_eq_pow_val]
    have hind : (if ∀ i, x (σ i) = x i then (1 : F) else 0) = eqIndicator π x := by
      rw [eqIndicator_def]; congr 1; apply propext; rw [← hσ_eq]
      refine ⟨fun hall B hB i hi j hj ↦ ?_, fun hall i ↦ ?_⟩
      · exact ((mem_part_orbitFinpartition_iff σ i j).mp
          ((orbitFinpartition σ).part_eq_of_mem hB hi ▸ hj)).apply_eq_of_apply_eq hall
      · exact hall _ ((orbitFinpartition σ).part_mem.2 (Finset.mem_univ i)) (σ i)
          ((mem_part_orbitFinpartition_iff σ i (σ i)).mpr (σ.sameCycle_apply_right.mpr .rfl))
          i ((orbitFinpartition σ).mem_part (Finset.mem_univ i))
    rw [hsign, hind]
  have hfilt : ((Finset.univ : Finset (Equiv.Perm (Fin t))).filter
        (fun σ ↦ TauCeti.orbitCount σ ≠ 1)).filter (fun σ ↦ orbitFinpartition σ = π) =
      Finset.univ.filter (fun σ ↦ orbitFinpartition σ = π) := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hσ_eq horb ↦ hπ_ne (hσ_eq ▸ (Finpartition.card_parts_eq_one_iff huniv_ne).mp
      (card_parts_orbitFinpartition σ ▸ horb))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilt,
    card_filter_orbitFinpartition_eq π, naslundCoeff_def]; push_cast; ring

/-- For `2 ≤ t`, the sum of `Tensor.naslundCoeff π` over all proper set partitions `π ≠ ⊤` of
`Fin t` equals `(-1) ^ t * (t - 1)!`. -/
theorem sum_naslundCoeff_erase_top {t : ℕ} (ht : 2 ≤ t) :
    ∑ π ∈ Finset.univ.erase (⊤ : Finpartition (Finset.univ : Finset (Fin t))),
      naslundCoeff π = (-1 : ℤ) ^ t * ((t - 1).factorial : ℤ) := by
  have hconst := naslundIndicator_of_const (F := ℤ) ht (x := fun _ : Fin t ↦ ()) (fun _ _ ↦ rfl)
  have hexp := naslundIndicator_eq_sum_finpartition (F := ℤ) ht (fun _ : Fin t ↦ ())
  rw [hconst] at hexp; refine (Finset.sum_congr rfl fun π _ ↦ ?_).symm.trans hexp.symm
  rw [eqIndicator_eq_one_of (fun _ _ _ _ _ _ ↦ rfl), mul_one, Int.cast_id]

/-- Partition-lattice Möbius sum identity: for `2 ≤ t`, the sum of `Tensor.naslundCoeff π` over
all set partitions `π` of `Fin t` vanishes. -/
theorem sum_naslundCoeff_univ {t : ℕ} (ht : 2 ≤ t) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin t)), naslundCoeff π = 0 := by
  classical
  rw [← Finset.add_sum_erase _ _
    (Finset.mem_univ (⊤ : Finpartition (Finset.univ : Finset (Fin t)))),
    sum_naslundCoeff_erase_top ht, naslundCoeff_top (by omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  simp only [pow_succ, Nat.add_sub_cancel]; ring
end NaslundIndicator

/-! ### 3. Concrete Evaluation and Boundary Sharpness Witnesses -/

section Witnesses
/-- Concrete evaluation and boundary-sharpness witness for `Tensor.naslundIndicator` over
`ZMod 5`: verifies the distinct-tuple (`1`), constant-tuple (`3 = (-1)^3 * 2!`), and
partial-diagonal (`0`) evaluations on `Fin 3 → Fin 3`, the partition-lattice expansion over
`Finset.univ.erase ⊤`, and the `t = 1` boundary vanishing (`0`) showing sharpness of `2 ≤ t`. -/
theorem naslundIndicator_finThree_zmodFive :
    naslundIndicator (F := ZMod 5) (![0, 1, 2] : Fin 3 → Fin 3) = 1 ∧
      naslundIndicator (F := ZMod 5) (![2, 2, 2] : Fin 3 → Fin 3) = 3 ∧
      naslundIndicator (F := ZMod 5) (![1, 1, 2] : Fin 3 → Fin 3) = 0 ∧
      naslundIndicator (F := ZMod 5) (![0, 1, 2] : Fin 3 → Fin 3) =
        ∑ π ∈ Finset.univ.erase (⊤ : Finpartition (Finset.univ : Finset (Fin 3))),
          (naslundCoeff π : ZMod 5) * eqIndicator π (![0, 1, 2] : Fin 3 → Fin 3) ∧
      naslundIndicator (F := ZMod 5) (![0] : Fin 1 → Fin 3) = 0 := by
  have h1 : Function.Injective (![0, 1, 2] : Fin 3 → Fin 3) := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
  have h2 : ∀ i j : Fin 3, (![2, 2, 2] : Fin 3 → Fin 3) i = (![2, 2, 2] : Fin 3 → Fin 3) j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have h3a : ¬ Function.Injective (![1, 1, 2] : Fin 3 → Fin 3) := fun h ↦ by
    have h01 : (0 : Fin 3) = 1 := h (by decide); contradiction
  have h3b : ¬ ∀ i j : Fin 3, (![1, 1, 2] : Fin 3 → Fin 3) i = (![1, 1, 2] : Fin 3 → Fin 3) j :=
    fun h ↦ by have h02 : (1 : Fin 3) = 2 := h 0 2; contradiction
  refine ⟨naslundIndicator_of_injective (by decide) h1, ?_, naslundIndicator_of_partial h3a h3b,
    naslundIndicator_eq_sum_finpartition (by decide) _, naslundIndicator_finOne _⟩
  rw [naslundIndicator_of_const (by decide) h2]; decide
end Witnesses

end Tensor
