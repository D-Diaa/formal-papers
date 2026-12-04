module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Progression-Free Transfer, Mixed-Radix Extensions, and Behrend Bounds in `ZMod M`

This module develops the quantitative transfer between `3`-AP-free subsets of integer intervals
`{0, ..., N - 1}` and `3`-AP-free subsets of finite cyclic groups `ZMod M` (Behrend 1946,
Tao--Vu 2006, Section 10.2):

1. **Cyclic Roth numbers and universal half-modulus `2`-Freiman isomorphism**:
   `cyclicRothNumber`, `cyclicHalfBound`, and `natToZModSet` formalize `r(ZMod M)` and the
   reduction of `Finset.range ((M + 1) / 2)` into `ZMod M`, proving
   `isAddFreimanIso_natCast_halfRange` and `rothNumberNat_half_le_cyclicRothNumber`.
2. **Translational window averaging and even-modulus `2`-torsion halving**:
   `cyclicWindowSlice` yields `mul_cyclicRothNumber_le_mul_rothNumberNat`
   (`L * cyclicRothNumber M ≤ M * rothNumberNat L` for `L ≤ M`), `cyclicRothNumber_sandwich`,
   and `cyclicRothNumber_two_mul_le` (`cyclicRothNumber (2 * k) ≤ k`), determining exact values
   of `cyclicRothNumber M` for `1 ≤ M ≤ 9`.
3. **Non-split cyclic extension supermultiplicativity and prime-power Cantor lifts**:
   `cyclicExtensionLift` proves `rothNumberNat_mul_cyclicRothNumber_le` and iterated power bounds
   `rothNumberNat_half_pow_le_cyclicRothNumber_pow` and `two_pow_le_cyclicRothNumber_three_pow`.
4. **Quantitative cyclic Behrend theorem and sharpness**:
   `cyclicBehrendSphere` embeds `Behrend.sphere n d k` into `ZMod M`, proving
   `exists_cyclicBehrendSphere_lower_bound` and `behrend_cyclic_lower_bound`, alongside explicit
   wrap-around, window-overflow, base-carry, and modulus-overflow sharpness witnesses.

## Main declarations

* `cyclicRothNumber`, `cyclicRothNumber_def`, `cyclicRothNumber_spec`,
  `card_le_cyclicRothNumber_of_threeAPFree`, `cyclicRothNumber_pos`, `cyclicRothNumber_le`,
  `cyclicRothNumber_one`, `threeAPFree_image_add_left_zmod`, `threeAPFree_image_add_right_zmod`,
  `threeAPFree_image_neg_zmod`, `threeAPFree_image_units_mul_zmod`.
* `cyclicHalfBound`, `cyclicHalfBound_def`, `cyclicHalfBound_zero`, `cyclicHalfBound_one`,
  `cyclicHalfBound_two_mul`, `cyclicHalfBound_two_mul_add_one`, `cyclicHalfBound_pos`,
  `cyclicHalfBound_le`, `cyclicHalfBound_mono`, `add_lt_of_lt_cyclicHalfBound`,
  `forall_add_lt_iff_le_cyclicHalfBound`, `exists_add_ge_of_cyclicHalfBound_lt`.
* `natToZModSet`, `natToZModSet_def`, `natToZModSet_empty`, `natToZModSet_singleton`,
  `natToZModSet_insert`, `mem_natToZModSet`, `coe_natToZModSet`, `injOn_natCast_halfRange`,
  `natCast_add_eq_iff_of_lt_cyclicHalfBound`, `isAddFreimanIso_natCast_halfRange`,
  `card_natToZModSet_of_subset_halfRange`, `threeAPFree_natToZModSet_iff`,
  `addRothNumber_natToZModSet_halfRange`, `rothNumberNat_half_le_cyclicRothNumber`.
* `cyclicWindowSlice`, `cyclicWindowSlice_def`, `mem_cyclicWindowSlice`, `cyclicWindowSlice_zero`,
  `cyclicWindowSlice_empty`, `cyclicWindowSlice_subset_range`, `threeAPFree_cyclicWindowSlice`,
  `card_cyclicWindowSlice_le_rothNumberNat`, `sum_card_cyclicWindowSlice`,
  `mul_card_le_mul_rothNumberNat_of_threeAPFree`, `mul_cyclicRothNumber_le_mul_rothNumberNat`,
  `cyclicRothNumber_le_rothNumberNat`, `cyclicRothNumber_sandwich`,
  `not_mem_add_half_of_threeAPFree`, `card_le_half_of_threeAPFree_two_mul`,
  `cyclicRothNumber_two_mul_le`.
* `threeAPFree_zero_one_three_nat`, `rothNumberNat_one_eq`, `rothNumberNat_two_eq`,
  `rothNumberNat_three_eq`, `rothNumberNat_four_eq`, `rothNumberNat_five_eq`,
  `rothNumberNat_eight_eq`, `cyclicRothNumber_two`, `cyclicRothNumber_three`,
  `cyclicRothNumber_four`, `cyclicRothNumber_five`, `cyclicRothNumber_six`,
  `cyclicRothNumber_seven`, `cyclicRothNumber_eight`, `cyclicRothNumber_nine`,
  `threeAPFree_natToZModSet_zero_one_three_seven`,
  `threeAPFree_natToZModSet_zero_one_three_four_nine`,
  `not_threeAPFree_natToZModSet_zero_one_three_five`,
  `not_isAddFreimanIso_natCast_range_four_five`,
  `threeAPFree_cyclicWindowSlice_zero_one_five`,
  `threeAPFree_cyclicWindowSlice_zero_one_three_seven`,
  `not_threeAPFree_cyclicWindowSlice_five_two`,
  `cyclicRothNumber_five_lt_rothNumberNat_five`, `cyclicRothNumber_eight_lt_four`.
* `cyclicExtensionLift`, `cyclicExtensionLift_def`, `cyclicExtensionLift_empty_left`,
  `cyclicExtensionLift_empty_right`, `cyclicExtensionLift_singleton`, `mem_cyclicExtensionLift`,
  `card_cyclicExtensionLift_of_lt`, `card_cyclicExtensionLift`, `threeAPFree_cyclicExtensionLift`,
  `rothNumberNat_mul_cyclicRothNumber_le`, `rothNumberNat_half_pow_le_cyclicRothNumber_pow`,
  `two_pow_le_cyclicRothNumber_pow_of_three_le`, `two_pow_le_cyclicRothNumber_three_pow`,
  `threeAPFree_cyclicExtensionLift_three_three`, `threeAPFree_cyclicExtensionLift_seven_three`,
  `not_threeAPFree_cyclicExtensionLift_five_three`.
* `cyclicBehrendSphere`, `cyclicBehrendSphere_def`, `cyclicBehrendSphere_eq_image_comp`,
  `cyclicBehrendSphere_zero_right`, `image_map_sphere_subset_halfRange`,
  `card_cyclicBehrendSphere`, `threeAPFree_cyclicBehrendSphere`,
  `card_cyclicBehrendSphere_le_cyclicRothNumber`, `exists_cyclicBehrendSphere_lower_bound`,
  `behrend_cyclic_lower_bound`, `threeAPFree_cyclicBehrendSphere_two_one_one_zero`,
  `threeAPFree_cyclicBehrendSphere_nineteen_two_two_one`,
  `not_threeAPFree_cyclicBehrendSphere_seven_three_two_one`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace Additive.ResidueRoth

/-! ### Cyclic Roth Numbers, Half-Modulus Threshold, and Modular Projection -/

section CyclicRothAndHalfBound

/-- The cyclic Roth number `cyclicRothNumber M` of a positive modulus `M` (`[NeZero M]`) is the
maximum cardinality of a `3`-AP-free subset of the cyclic group `ZMod M`. -/
def cyclicRothNumber (M : ℕ) [NeZero M] : ℕ := addRothNumber (Finset.univ : Finset (ZMod M))

/-- Definitional unfolding of `cyclicRothNumber`. -/
theorem cyclicRothNumber_def (M : ℕ) [NeZero M] :
    cyclicRothNumber M = addRothNumber (Finset.univ : Finset (ZMod M)) := rfl

/-- Existence of an extremal `3`-AP-free subset of `ZMod M` realizing `cyclicRothNumber M`. -/
theorem cyclicRothNumber_spec (M : ℕ) [NeZero M] :
    ∃ A : Finset (ZMod M), #A = cyclicRothNumber M ∧ ThreeAPFree (A : Set (ZMod M)) := by
  obtain ⟨A, _, hcard, hfree⟩ := addRothNumber_spec (Finset.univ : Finset (ZMod M))
  exact ⟨A, hcard, hfree⟩

/-- Every `3`-AP-free subset of `ZMod M` has cardinality at most `cyclicRothNumber M`. -/
theorem card_le_cyclicRothNumber_of_threeAPFree {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) : #A ≤ cyclicRothNumber M :=
  hA.le_addRothNumber (Finset.subset_univ A)

/-- For every nonzero modulus `M`, `cyclicRothNumber M` is at least `1`, witnessed by `{0}`. -/
theorem cyclicRothNumber_pos (M : ℕ) [NeZero M] : 1 ≤ cyclicRothNumber M := by
  have hfree : ThreeAPFree (({(0 : ZMod M)} : Finset (ZMod M)) : Set (ZMod M)) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton (0 : ZMod M)
  simpa only [Finset.card_singleton] using card_le_cyclicRothNumber_of_threeAPFree hfree

/-- For every nonzero modulus `M`, `cyclicRothNumber M` is bounded above by `M`. -/
theorem cyclicRothNumber_le (M : ℕ) [NeZero M] : cyclicRothNumber M ≤ M :=
  (addRothNumber_le _).trans_eq (Finset.card_univ.trans (ZMod.card M))

/-- In the trivial cyclic group `ZMod 1`, the cyclic Roth number equals `1`. -/
@[simp] theorem cyclicRothNumber_one : cyclicRothNumber 1 = 1 :=
  Nat.le_antisymm (cyclicRothNumber_le 1) (cyclicRothNumber_pos 1)

/-- Left translation by `t : ZMod M` preserves `ThreeAPFree` on `Finset (ZMod M)`. -/
theorem threeAPFree_image_add_left_zmod {M : ℕ} (t : ZMod M) {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    ThreeAPFree ((A.image (fun x ↦ t + x)) : Set (ZMod M)) := by
  intro x hx y hy z hz hxyz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
  have hlin : (t + t) + (a + c) = (t + t) + (b + b) := by
    calc
      (t + t) + (a + c) = (t + a) + (t + c) := by ring
      _ = (t + b) + (t + b) := hxyz
      _ = (t + t) + (b + b) := by ring
  rw [hA ha hb hc (add_left_cancel hlin)]

/-- Right translation by `t : ZMod M` preserves `ThreeAPFree` on `Finset (ZMod M)`. -/
theorem threeAPFree_image_add_right_zmod {M : ℕ} (t : ZMod M) {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    ThreeAPFree ((A.image (fun x ↦ x + t)) : Set (ZMod M)) := by
  rw [Finset.image_congr fun x _ ↦ add_comm x t]
  exact threeAPFree_image_add_left_zmod t hA

/-- Negation `x ↦ -x` preserves `ThreeAPFree` on `Finset (ZMod M)`. -/
theorem threeAPFree_image_neg_zmod {M : ℕ} {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    ThreeAPFree ((A.image (fun x ↦ -x)) : Set (ZMod M)) := by
  intro x hx y hy z hz hxyz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
  have hneg : -(a + c) = -(b + b) := by
    calc
      -(a + c) = (-a) + (-c) := by ring
      _ = (-b) + (-b) := hxyz
      _ = -(b + b) := by ring
  rw [hA ha hb hc (neg_injective hneg)]

/-- Scaling by any multiplicative unit `u : (ZMod M)ˣ` preserves `ThreeAPFree` on `ZMod M`. -/
theorem threeAPFree_image_units_mul_zmod {M : ℕ} (u : (ZMod M)ˣ) {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) :
    ThreeAPFree ((A.image (fun x ↦ (u : ZMod M) * x)) : Set (ZMod M)) := by
  intro x hx y hy z hz hxyz
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
  have hmul : (u : ZMod M) * (a + c) = (u : ZMod M) * (b + b) := by
    rw [mul_add, hxyz, ← mul_add]
  rw [hA ha hb hc (u.mul_right_inj.mp hmul)]

/-- The half-modulus wrap-around-free threshold `cyclicHalfBound M = (M + 1) / 2`. -/
def cyclicHalfBound (M : ℕ) : ℕ := (M + 1) / 2

/-- Definitional unfolding of `cyclicHalfBound`. -/
theorem cyclicHalfBound_def (M : ℕ) : cyclicHalfBound M = (M + 1) / 2 := rfl

/-- `cyclicHalfBound` at `0` vanishes. -/
@[simp] theorem cyclicHalfBound_zero : cyclicHalfBound 0 = 0 := rfl

/-- `cyclicHalfBound` at `1` equals `1`. -/
@[simp] theorem cyclicHalfBound_one : cyclicHalfBound 1 = 1 := rfl

/-- On even moduli `2 * k`, `cyclicHalfBound (2 * k) = k`. -/
@[simp] theorem cyclicHalfBound_two_mul (k : ℕ) : cyclicHalfBound (2 * k) = k := by
  rw [cyclicHalfBound_def]
  omega

/-- On odd moduli `2 * k + 1`, `cyclicHalfBound (2 * k + 1) = k + 1`. -/
@[simp] theorem cyclicHalfBound_two_mul_add_one (k : ℕ) : cyclicHalfBound (2 * k + 1) = k + 1 := by
  rw [cyclicHalfBound_def]
  omega

/-- Positivity of `cyclicHalfBound M` whenever `1 ≤ M`. -/
theorem cyclicHalfBound_pos {M : ℕ} (hM : 1 ≤ M) : 1 ≤ cyclicHalfBound M := by
  rw [cyclicHalfBound_def]
  omega

/-- For every `M : ℕ`, `cyclicHalfBound M ≤ M`. -/
theorem cyclicHalfBound_le (M : ℕ) : cyclicHalfBound M ≤ M := by
  rw [cyclicHalfBound_def]
  omega

/-- `cyclicHalfBound` is monotone on `ℕ`. -/
theorem cyclicHalfBound_mono : Monotone cyclicHalfBound := by
  intro M₁ M₂ hle
  rw [cyclicHalfBound_def, cyclicHalfBound_def]
  omega

/-- **Universal carry-free pairwise sum bound**: for every modulus `M` (both odd and even), any two
natural numbers strictly below `cyclicHalfBound M` have sum strictly below `M`. -/
theorem add_lt_of_lt_cyclicHalfBound {M a b : ℕ}
    (ha : a < cyclicHalfBound M) (hb : b < cyclicHalfBound M) : a + b < M := by
  rw [cyclicHalfBound_def] at ha hb
  omega

/-- **Exact optimality of `cyclicHalfBound M`**: for `1 ≤ M`, `{0, ..., B - 1}` has all pairwise
sums strictly below `M` if and only if `B ≤ cyclicHalfBound M`. -/
theorem forall_add_lt_iff_le_cyclicHalfBound {M B : ℕ} (hM : 1 ≤ M) :
    (∀ a < B, ∀ b < B, a + b < M) ↔ B ≤ cyclicHalfBound M := by
  rw [cyclicHalfBound_def]
  refine ⟨fun hsum ↦ ?_, fun hle a ha b hb ↦ by omega⟩
  by_contra hgt
  have hlt : (B - 1) + (B - 1) < M := hsum (B - 1) (by omega) (B - 1) (by omega)
  omega

/-- **Sharpness witness for `cyclicHalfBound M`**: enlarging width by `1` to `cyclicHalfBound M + 1`
always produces `a, b < cyclicHalfBound M + 1` with `M ≤ a + b`. -/
theorem exists_add_ge_of_cyclicHalfBound_lt (M : ℕ) :
    ∃ a < cyclicHalfBound M + 1, ∃ b < cyclicHalfBound M + 1, M ≤ a + b := by
  refine ⟨cyclicHalfBound M, Nat.lt_succ_self _, cyclicHalfBound M, Nat.lt_succ_self _, ?_⟩
  rw [cyclicHalfBound_def]
  omega

/-- Canonical modular projection of a finite subset `S : Finset ℕ` into `ZMod M` via `Nat.cast`. -/
def natToZModSet (M : ℕ) (S : Finset ℕ) : Finset (ZMod M) := S.image (Nat.cast : ℕ → ZMod M)

/-- Definitional unfolding of `natToZModSet`. -/
theorem natToZModSet_def (M : ℕ) (S : Finset ℕ) :
    natToZModSet M S = S.image (Nat.cast : ℕ → ZMod M) := rfl

/-- `natToZModSet` sends the empty finset to the empty finset. -/
@[simp] theorem natToZModSet_empty (M : ℕ) : natToZModSet M ∅ = ∅ := Finset.image_empty _

/-- `natToZModSet` sends `{a}` to `{(a : ZMod M)}`. -/
@[simp] theorem natToZModSet_singleton (M a : ℕ) :
    natToZModSet M {a} = {(a : ZMod M)} := Finset.image_singleton _ _

/-- `natToZModSet` commutes with `Finset.insert`. -/
@[simp] theorem natToZModSet_insert (M a : ℕ) (S : Finset ℕ) :
    natToZModSet M (insert a S) = insert (a : ZMod M) (natToZModSet M S) :=
  Finset.image_insert _ _ _

/-- Membership characterization for `natToZModSet`. -/
@[simp] theorem mem_natToZModSet {M : ℕ} {S : Finset ℕ} {x : ZMod M} :
    x ∈ natToZModSet M S ↔ ∃ a ∈ S, (a : ZMod M) = x := Finset.mem_image

/-- Coercion of `natToZModSet M S` to `Set (ZMod M)` agrees with the set image of `Nat.cast`. -/
theorem coe_natToZModSet (M : ℕ) (S : Finset ℕ) :
    (natToZModSet M S : Set (ZMod M)) = (Nat.cast : ℕ → ZMod M) '' (S : Set ℕ) := Finset.coe_image

end CyclicRothAndHalfBound

/-! ### Universal Half-Modulus `2`-Freiman Isomorphism and Lower Bound -/

section HalfIntervalFreimanIso

private lemma natCast_eq_iff_of_lt {M u v : ℕ} (hu : u < M) (hv : v < M) :
    ((u : ZMod M) = (v : ZMod M)) ↔ u = v := by
  refine ⟨fun heq ↦ ?_, fun huv ↦ by rw [huv]⟩
  have hval : (u : ZMod M).val = (v : ZMod M).val := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval

/-- `Nat.cast : ℕ → ZMod M` is injective on `Finset.range (cyclicHalfBound M)` for every `M : ℕ`. -/
theorem injOn_natCast_halfRange (M : ℕ) :
    Set.InjOn (Nat.cast : ℕ → ZMod M) (Finset.range (cyclicHalfBound M) : Set ℕ) := by
  intro a ha b hb heq
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hle : cyclicHalfBound M ≤ M := cyclicHalfBound_le M
  exact (natCast_eq_iff_of_lt (lt_of_lt_of_le ha hle) (lt_of_lt_of_le hb hle)).mp heq

/-- **Universal half-modulus wrap-around-free sum equivalence**: for every `M : ℕ` (both odd and
even) and all `a, b, c, d < cyclicHalfBound M`, equality of two-term sums in `ZMod M` is equivalent
to exact integer equality `a + b = c + d` in `ℕ`. -/
theorem natCast_add_eq_iff_of_lt_cyclicHalfBound {M a b c d : ℕ}
    (ha : a < cyclicHalfBound M) (hb : b < cyclicHalfBound M)
    (hc : c < cyclicHalfBound M) (hd : d < cyclicHalfBound M) :
    ((a : ZMod M) + (b : ZMod M) = (c : ZMod M) + (d : ZMod M)) ↔ a + b = c + d := by
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact natCast_eq_iff_of_lt
    (add_lt_of_lt_cyclicHalfBound ha hb) (add_lt_of_lt_cyclicHalfBound hc hd)

/-- **Universal half-modulus `2`-Freiman isomorphism**: for every `M : ℕ`, `Nat.cast : ℕ → ZMod M`
restricts to an additive `2`-Freiman isomorphism from `Finset.range (cyclicHalfBound M)` onto its
modular image `natToZModSet M (Finset.range (cyclicHalfBound M))`. -/
theorem isAddFreimanIso_natCast_halfRange (M : ℕ) :
    IsAddFreimanIso 2 (Finset.range (cyclicHalfBound M) : Set ℕ)
      (natToZModSet M (Finset.range (cyclicHalfBound M)) : Set (ZMod M))
      (Nat.cast : ℕ → ZMod M) := by
  rw [coe_natToZModSet, isAddFreimanIso_two]
  refine ⟨(injOn_natCast_halfRange M).bijOn_image, fun a ha b hb c hc d hd ↦ ?_⟩
  rw [Finset.mem_coe, Finset.mem_range] at ha hb hc hd
  exact natCast_add_eq_iff_of_lt_cyclicHalfBound ha hb hc hd

/-- Any subset `S ⊆ Finset.range (cyclicHalfBound M)` embeds into `ZMod M` without collisions. -/
theorem card_natToZModSet_of_subset_halfRange {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (cyclicHalfBound M)) : #(natToZModSet M S) = #S :=
  Finset.card_image_of_injOn ((injOn_natCast_halfRange M).mono (Finset.coe_subset.mpr hS))

/-- For any subset `S ⊆ Finset.range (cyclicHalfBound M)`, `natToZModSet M S` is `3`-AP-free in
`ZMod M` if and only if `S` is `3`-AP-free in `ℕ`. -/
theorem threeAPFree_natToZModSet_iff {M : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range (cyclicHalfBound M)) :
    ThreeAPFree (natToZModSet M S : Set (ZMod M)) ↔ ThreeAPFree (S : Set ℕ) := by
  rw [coe_natToZModSet]
  exact threeAPFree_image (isAddFreimanIso_natCast_halfRange M) (Finset.coe_subset.mpr hS)

/-- The additive Roth number of the half-modulus image in `ZMod M` equals
`rothNumberNat ((M + 1) / 2)`. -/
theorem addRothNumber_natToZModSet_halfRange (M : ℕ) :
    addRothNumber (natToZModSet M (Finset.range (cyclicHalfBound M))) =
      rothNumberNat ((M + 1) / 2) :=
  (IsAddFreimanIso.addRothNumber_congr (isAddFreimanIso_natCast_halfRange M)).symm

/-- **Universal half-modulus cyclic Roth lower bound**: for every nonzero modulus `M`,
`rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M`. -/
theorem rothNumberNat_half_le_cyclicRothNumber (M : ℕ) [NeZero M] :
    rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M := by
  rw [← addRothNumber_natToZModSet_halfRange M, cyclicRothNumber_def]
  exact addRothNumber.mono (Finset.subset_univ _)

end HalfIntervalFreimanIso

/-! ### Translational Window Averaging and Even-Modulus `2`-Torsion Halving -/

section WindowAveragingAndTorsion

/-- The window pullback `cyclicWindowSlice L A x` of `A : Finset (ZMod M)` at basepoint `x : ZMod M`
consists of all indices `j < L` whose cyclic translate `x + j` lies in `A`. -/
def cyclicWindowSlice {M : ℕ} (L : ℕ) (A : Finset (ZMod M)) (x : ZMod M) : Finset ℕ :=
  (Finset.range L).filter (fun j : ℕ ↦ x + (j : ZMod M) ∈ A)

/-- Definitional unfolding of `cyclicWindowSlice`. -/
theorem cyclicWindowSlice_def {M : ℕ} (L : ℕ) (A : Finset (ZMod M)) (x : ZMod M) :
    cyclicWindowSlice L A x = (Finset.range L).filter (fun j : ℕ ↦ x + (j : ZMod M) ∈ A) := rfl

/-- Membership characterization for `cyclicWindowSlice`. -/
@[simp] theorem mem_cyclicWindowSlice {M L j : ℕ} {A : Finset (ZMod M)} {x : ZMod M} :
    j ∈ cyclicWindowSlice L A x ↔ j < L ∧ x + (j : ZMod M) ∈ A := by
  rw [cyclicWindowSlice_def, Finset.mem_filter, Finset.mem_range]

/-- At window length `0`, `cyclicWindowSlice` is empty. -/
@[simp] theorem cyclicWindowSlice_zero {M : ℕ} (A : Finset (ZMod M)) (x : ZMod M) :
    cyclicWindowSlice 0 A x = ∅ := by
  ext j
  simp

/-- Pulling back the empty subset of `ZMod M` yields the empty window slice. -/
@[simp] theorem cyclicWindowSlice_empty {M : ℕ} (L : ℕ) (x : ZMod M) :
    cyclicWindowSlice L (∅ : Finset (ZMod M)) x = ∅ := by
  ext j
  simp

/-- Every `cyclicWindowSlice L A x` is contained in `Finset.range L`. -/
theorem cyclicWindowSlice_subset_range {M : ℕ} (L : ℕ) (A : Finset (ZMod M)) (x : ZMod M) :
    cyclicWindowSlice L A x ⊆ Finset.range L := Finset.filter_subset _ _

/-- **Window pullback preserves `ThreeAPFree`**: whenever `L ≤ M` and `A ⊆ ZMod M` is `3`-AP-free,
every translational window slice `cyclicWindowSlice L A x` is `3`-AP-free in `ℕ`. -/
theorem threeAPFree_cyclicWindowSlice {M L : ℕ} (hL : L ≤ M) {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) (x : ZMod M) :
    ThreeAPFree (cyclicWindowSlice L A x : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ j₃ hj₃ hj
  rw [Finset.mem_coe, mem_cyclicWindowSlice] at hj₁ hj₂ hj₃
  have hrel : (x + (j₁ : ZMod M)) + (x + (j₃ : ZMod M)) =
      (x + (j₂ : ZMod M)) + (x + (j₂ : ZMod M)) := by
    have hcast : ((j₁ + j₃ : ℕ) : ZMod M) = ((j₂ + j₂ : ℕ) : ZMod M) :=
      congrArg (Nat.cast : ℕ → ZMod M) hj
    rw [Nat.cast_add, Nat.cast_add] at hcast
    calc
      (x + (j₁ : ZMod M)) + (x + (j₃ : ZMod M))
        = (x + x) + ((j₁ : ZMod M) + (j₃ : ZMod M)) := by ring
      _ = (x + x) + ((j₂ : ZMod M) + (j₂ : ZMod M)) := by rw [hcast]
      _ = (x + (j₂ : ZMod M)) + (x + (j₂ : ZMod M)) := by ring
  have hcast_eq : (j₁ : ZMod M) = (j₂ : ZMod M) :=
    add_left_cancel (hA hj₁.2 hj₂.2 hj₃.2 hrel)
  exact (natCast_eq_iff_of_lt (lt_of_lt_of_le hj₁.1 hL) (lt_of_lt_of_le hj₂.1 hL)).mp hcast_eq

/-- Each window slice of length `L ≤ M` of a `3`-AP-free set `A ⊆ ZMod M` has cardinality at most
`rothNumberNat L`. -/
theorem card_cyclicWindowSlice_le_rothNumberNat {M L : ℕ} (hL : L ≤ M) {A : Finset (ZMod M)}
    (hA : ThreeAPFree (A : Set (ZMod M))) (x : ZMod M) :
    #(cyclicWindowSlice L A x) ≤ rothNumberNat L :=
  (threeAPFree_cyclicWindowSlice hL hA x).le_addRothNumber (cyclicWindowSlice_subset_range L A x)

/-- **Double-counting identity for cyclic window slices**: summing `#(cyclicWindowSlice L A x)`
over all basepoints `x : ZMod M` yields `L * #A`. -/
theorem sum_card_cyclicWindowSlice (M : ℕ) [NeZero M] (L : ℕ) (A : Finset (ZMod M)) :
    ∑ x : ZMod M, #(cyclicWindowSlice L A x) = L * #A := by
  have hfiber : ∀ j : ℕ,
      (∑ x : ZMod M, if x + (j : ZMod M) ∈ A then (1 : ℕ) else 0) = #A := by
    intro j
    have hequiv := Fintype.sum_equiv (Equiv.addRight (j : ZMod M))
      (fun x ↦ if x + (j : ZMod M) ∈ A then (1 : ℕ) else 0)
      (fun y ↦ if y ∈ A then (1 : ℕ) else 0) (fun _ ↦ rfl)
    rw [hequiv, ← Finset.card_filter]
    congr 1
    ext y
    simp
  calc
    ∑ x : ZMod M, #(cyclicWindowSlice L A x)
      = ∑ x : ZMod M, ∑ j ∈ Finset.range L, if x + (j : ZMod M) ∈ A then (1 : ℕ) else 0 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
    _ = ∑ j ∈ Finset.range L, ∑ x : ZMod M, if x + (j : ZMod M) ∈ A then (1 : ℕ) else 0 :=
          Finset.sum_comm
    _ = ∑ _j ∈ Finset.range L, #A := Finset.sum_congr rfl fun j _ ↦ hfiber j
    _ = L * #A := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Averaging bound for any `3`-AP-free subset `A ⊆ ZMod M`: for `L ≤ M`,
`L * #A ≤ M * rothNumberNat L`. -/
theorem mul_card_le_mul_rothNumberNat_of_threeAPFree (M : ℕ) [NeZero M] {L : ℕ} (hL : L ≤ M)
    {A : Finset (ZMod M)} (hA : ThreeAPFree (A : Set (ZMod M))) :
    L * #A ≤ M * rothNumberNat L := by
  rw [← sum_card_cyclicWindowSlice M L A]
  calc
    ∑ x : ZMod M, #(cyclicWindowSlice L A x)
      ≤ ∑ _x : ZMod M, rothNumberNat L :=
        Finset.sum_le_sum fun x _ ↦ card_cyclicWindowSlice_le_rothNumberNat hL hA x
    _ = M * rothNumberNat L := by rw [Finset.sum_const, Finset.card_univ, ZMod.card M, smul_eq_mul]

/-- **Translational window-averaging inequality**: for every nonzero modulus `M` and every window
length `L ≤ M`, `L * cyclicRothNumber M ≤ M * rothNumberNat L`. -/
theorem mul_cyclicRothNumber_le_mul_rothNumberNat (M : ℕ) [NeZero M] {L : ℕ} (hL : L ≤ M) :
    L * cyclicRothNumber M ≤ M * rothNumberNat L := by
  obtain ⟨A, hcard, hA⟩ := cyclicRothNumber_spec M
  rw [← hcard]
  exact mul_card_le_mul_rothNumberNat_of_threeAPFree M hL hA

/-- **Universal cyclic Roth upper bound**: for every nonzero modulus `M`,
`cyclicRothNumber M ≤ rothNumberNat M`. -/
theorem cyclicRothNumber_le_rothNumberNat (M : ℕ) [NeZero M] :
    cyclicRothNumber M ≤ rothNumberNat M :=
  Nat.le_of_mul_le_mul_left (mul_cyclicRothNumber_le_mul_rothNumberNat M le_rfl) (NeZero.pos M)

/-- **Two-sided interval-to-cyclic Roth sandwich**: for every nonzero modulus `M`,
`rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M ∧ cyclicRothNumber M ≤ rothNumberNat M`. -/
theorem cyclicRothNumber_sandwich (M : ℕ) [NeZero M] :
    rothNumberNat ((M + 1) / 2) ≤ cyclicRothNumber M ∧ cyclicRothNumber M ≤ rothNumberNat M :=
  ⟨rothNumberNat_half_le_cyclicRothNumber M, cyclicRothNumber_le_rothNumberNat M⟩

/-- **Even-modulus `2`-torsion exclusion**: for `k ≥ 1` (`[NeZero k]`), no `3`-AP-free subset
`A ⊆ ZMod (2 * k)` contains both `x` and `x + k`, since `x + x = (x + k) + (x + k)`. -/
theorem not_mem_add_half_of_threeAPFree {k : ℕ} [NeZero k] {A : Finset (ZMod (2 * k))}
    (hA : ThreeAPFree (A : Set (ZMod (2 * k)))) {x : ZMod (2 * k)} (hx : x ∈ A) :
    x + (k : ZMod (2 * k)) ∉ A := by
  intro hxk
  have hdouble : (k : ZMod (2 * k)) + (k : ZMod (2 * k)) = 0 := by
    rw [← Nat.cast_add, ← two_mul]
    exact ZMod.natCast_self (2 * k)
  have hrel : x + x = (x + (k : ZMod (2 * k))) + (x + (k : ZMod (2 * k))) := by
    calc
      x + x = (x + x) + 0 := (add_zero _).symm
      _ = (x + x) + ((k : ZMod (2 * k)) + (k : ZMod (2 * k))) := by rw [hdouble]
      _ = (x + (k : ZMod (2 * k))) + (x + (k : ZMod (2 * k))) := by ring
  have hk_zero : (k : ZMod (2 * k)) = 0 := by
    have hzero : x + (0 : ZMod (2 * k)) = x + (k : ZMod (2 * k)) := by
      simpa only [add_zero] using hA hx hxk hx hrel
    exact (add_left_cancel hzero).symm
  have hk_pos : 0 < k := NeZero.pos k
  have hval : (k : ZMod (2 * k)).val = (0 : ZMod (2 * k)).val := congrArg ZMod.val hk_zero
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  exact (NeZero.ne k) hval

/-- Any `3`-AP-free subset of `ZMod (2 * k)` (`[NeZero k]`) has cardinality at most `k`. -/
theorem card_le_half_of_threeAPFree_two_mul {k : ℕ} [NeZero k] {A : Finset (ZMod (2 * k))}
    (hA : ThreeAPFree (A : Set (ZMod (2 * k)))) : #A ≤ k := by
  let shift : ZMod (2 * k) → ZMod (2 * k) := fun x ↦ x + (k : ZMod (2 * k))
  have hinj : Function.Injective shift := fun _ _ hxy ↦ add_right_cancel hxy
  have hdisj : Disjoint A (A.image shift) := by
    rw [Finset.disjoint_left]
    intro y hyA hyImg
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hyImg
    exact not_mem_add_half_of_threeAPFree hA hxA hyA
  have hcard_union : #A + #A ≤ 2 * k := by
    calc
      #A + #A = #A + #(A.image shift) := by rw [Finset.card_image_of_injective A hinj]
      _ = #(A ∪ A.image shift) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #(Finset.univ : Finset (ZMod (2 * k))) := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * k := by rw [Finset.card_univ, ZMod.card (2 * k)]
  omega

/-- **Even-modulus `2`-torsion halving bound**: for every `k ≥ 1` (`[NeZero k]`),
`cyclicRothNumber (2 * k) ≤ k`. -/
theorem cyclicRothNumber_two_mul_le (k : ℕ) [NeZero k] : cyclicRothNumber (2 * k) ≤ k := by
  obtain ⟨A, hcard, hA⟩ := cyclicRothNumber_spec (2 * k)
  rw [← hcard]
  exact card_le_half_of_threeAPFree_two_mul hA

end WindowAveragingAndTorsion

/-! ### Exact Small-Modulus Values (`M = 1..9`) and Wrap-Around Sharpness -/

section SmallModuliAndWrapAround

/-- `{0, 1, 3}` is `3`-AP-free in `ℕ`. -/
theorem threeAPFree_zero_one_three_nat :
    ThreeAPFree (({0, 1, 3} : Finset ℕ) : Set ℕ) := by decide

private lemma threeAPFree_zero_one_two_nat_false :
    ¬ ThreeAPFree (({0, 1, 2} : Finset ℕ) : Set ℕ) := by decide

private lemma threeAPFree_zero_one_three_four_nat :
    ThreeAPFree (({0, 1, 3, 4} : Finset ℕ) : Set ℕ) := by decide

/-- Exact integer Roth number `rothNumberNat 1 = 1`. -/
theorem rothNumberNat_one_eq : rothNumberNat 1 = 1 := by
  have hfree : ThreeAPFree (({0} : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_singleton]
    exact threeAPFree_singleton 0
  exact Nat.le_antisymm (rothNumberNat_le 1) (hfree.le_rothNumberNat {0} (by decide) rfl)

/-- Exact integer Roth number `rothNumberNat 2 = 2`. -/
theorem rothNumberNat_two_eq : rothNumberNat 2 = 2 := by
  have hfree : ThreeAPFree (({0, 1} : Finset ℕ) : Set ℕ) := by decide
  exact Nat.le_antisymm (rothNumberNat_le 2)
    (hfree.le_rothNumberNat {0, 1} (by decide) (by decide))

/-- Exact integer Roth number `rothNumberNat 3 = 2`. -/
theorem rothNumberNat_three_eq : rothNumberNat 3 = 2 := by
  have hge : 2 ≤ rothNumberNat 3 := by
    have hmono : rothNumberNat 2 ≤ rothNumberNat 3 := rothNumberNat.mono (by omega)
    rwa [rothNumberNat_two_eq] at hmono
  have hlt : rothNumberNat 3 < 3 := by
    rw [rothNumberNat_def]
    refine addRothNumber_lt_of_forall_not_threeAPFree fun t ht ↦ ?_
    rw [Finset.mem_powersetCard] at ht
    have heq : t = Finset.range 3 := Finset.eq_of_subset_of_card_le ht.1 (by simp [ht.2])
    have hrange : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
    rw [heq, hrange]
    exact threeAPFree_zero_one_two_nat_false
  omega

/-- Exact integer Roth number `rothNumberNat 4 = 3`, witnessed by `{0, 1, 3}`. -/
theorem rothNumberNat_four_eq : rothNumberNat 4 = 3 := by
  have hge : 3 ≤ rothNumberNat 4 :=
    threeAPFree_zero_one_three_nat.le_rothNumberNat {0, 1, 3} (by decide) (by decide)
  have hlt : rothNumberNat 4 < 4 := by
    rw [rothNumberNat_def]
    refine addRothNumber_lt_of_forall_not_threeAPFree fun t ht hfree ↦ ?_
    rw [Finset.mem_powersetCard] at ht
    have heq : t = Finset.range 4 := Finset.eq_of_subset_of_card_le ht.1 (by simp [ht.2])
    rw [heq] at hfree
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range 4 := by decide
    exact threeAPFree_zero_one_two_nat_false (hfree.mono (Finset.coe_subset.mpr hsub))
  omega

/-- Exact integer Roth number `rothNumberNat 5 = 4`, witnessed by `{0, 1, 3, 4}`. -/
theorem rothNumberNat_five_eq : rothNumberNat 5 = 4 := by
  have hge : 4 ≤ rothNumberNat 5 :=
    threeAPFree_zero_one_three_four_nat.le_rothNumberNat {0, 1, 3, 4} (by decide) (by decide)
  have hle : rothNumberNat 5 ≤ 4 := by
    have hadd := rothNumberNat_add_le 4 1
    rw [rothNumberNat_four_eq, rothNumberNat_one_eq] at hadd
    exact hadd
  exact Nat.le_antisymm hle hge

/-- Exact integer Roth number `rothNumberNat 8 = 4` (Erdős--Turán 1936). -/
theorem rothNumberNat_eight_eq : rothNumberNat 8 = 4 := by
  have hge : 4 ≤ rothNumberNat 8 := by
    have hmono : rothNumberNat 5 ≤ rothNumberNat 8 := rothNumberNat.mono (by omega)
    rwa [rothNumberNat_five_eq] at hmono
  have hlt : rothNumberNat 8 < 5 := by
    rw [rothNumberNat_def]
    exact addRothNumber_lt_of_forall_not_threeAPFree (by decide)
  omega

/-- Exact cyclic Roth number `cyclicRothNumber 2 = 1` via `2`-torsion halving. -/
@[simp] theorem cyclicRothNumber_two : cyclicRothNumber 2 = 1 :=
  Nat.le_antisymm (cyclicRothNumber_two_mul_le 1) (cyclicRothNumber_pos 2)

/-- Exact cyclic Roth number `cyclicRothNumber 3 = 2`. -/
@[simp] theorem cyclicRothNumber_three : cyclicRothNumber 3 = 2 := by
  have hge : 2 ≤ cyclicRothNumber 3 := by
    simpa [rothNumberNat_two_eq] using rothNumberNat_half_le_cyclicRothNumber 3
  exact Nat.le_antisymm ((cyclicRothNumber_le_rothNumberNat 3).trans_eq rothNumberNat_three_eq) hge

/-- Exact cyclic Roth number `cyclicRothNumber 4 = 2` via half-modulus transfer and `2`-torsion
halving. -/
@[simp] theorem cyclicRothNumber_four : cyclicRothNumber 4 = 2 := by
  have hge : 2 ≤ cyclicRothNumber 4 := by
    simpa [rothNumberNat_two_eq] using rothNumberNat_half_le_cyclicRothNumber 4
  exact Nat.le_antisymm (cyclicRothNumber_two_mul_le 2) hge

/-- Exact cyclic Roth number `cyclicRothNumber 5 = 2`. -/
@[simp] theorem cyclicRothNumber_five : cyclicRothNumber 5 = 2 := by
  have hge : 2 ≤ cyclicRothNumber 5 := by
    simpa [rothNumberNat_three_eq] using rothNumberNat_half_le_cyclicRothNumber 5
  have hlt : cyclicRothNumber 5 < 3 := by
    rw [cyclicRothNumber_def]
    exact addRothNumber_lt_of_forall_not_threeAPFree (by decide)
  omega

/-- Exact cyclic Roth number `cyclicRothNumber 6 = 2`. -/
@[simp] theorem cyclicRothNumber_six : cyclicRothNumber 6 = 2 := by
  have hge : 2 ≤ cyclicRothNumber 6 := by
    simpa [rothNumberNat_three_eq] using rothNumberNat_half_le_cyclicRothNumber 6
  have hlt : cyclicRothNumber 6 < 3 := by
    rw [cyclicRothNumber_def]
    exact addRothNumber_lt_of_forall_not_threeAPFree (by decide)
  omega

private lemma exists_unit_inv_zmod_seven {d : ZMod 7} (hd : d ≠ 0) :
    ∃ u : (ZMod 7)ˣ, (u : ZMod 7) * d = 1 := by
  fin_cases d
  · exact (hd rfl).elim
  · exact ⟨⟨1, 1, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨4, 2, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨5, 3, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨2, 4, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨3, 5, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨6, 6, by decide, by decide⟩, by decide⟩

/-- Exact cyclic Roth number `cyclicRothNumber 7 = 3`, proved by affine normalization to `{0, 1}`.
-/
@[simp] theorem cyclicRothNumber_seven : cyclicRothNumber 7 = 3 := by
  have hge : 3 ≤ cyclicRothNumber 7 := by
    simpa [rothNumberNat_four_eq] using rothNumberNat_half_le_cyclicRothNumber 7
  obtain ⟨A, hcard, hA⟩ := cyclicRothNumber_spec 7
  suffices hle : #A ≤ 3 by exact Nat.le_antisymm (hcard ▸ hle) hge
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A)
  have herase_pos : 0 < #(A.erase a) := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨b, hb_erase⟩ := Finset.card_pos.mp herase_pos
  have hb : b ∈ A := Finset.mem_of_mem_erase hb_erase
  have hba_ne : -a + b ≠ 0 := fun hz ↦
    (Finset.ne_of_mem_erase hb_erase) (neg_add_eq_zero.mp hz).symm
  obtain ⟨u, hu⟩ := exists_unit_inv_zmod_seven hba_ne
  let C : Finset (ZMod 7) := (A.image (fun x ↦ -a + x)).image (fun x ↦ (u : ZMod 7) * x)
  have hC_free : ThreeAPFree (C : Set (ZMod 7)) :=
    threeAPFree_image_units_mul_zmod u (threeAPFree_image_add_left_zmod (-a) hA)
  have hC_card : #C = #A := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ u.mul_right_inj.mp h),
      Finset.card_image_of_injective A (fun _ _ h ↦ add_left_cancel h)]
  have h0C : (0 : ZMod 7) ∈ C :=
    Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨a, ha, neg_add_cancel a⟩, mul_zero _⟩
  have h1C : (1 : ZMod 7) ∈ C :=
    Finset.mem_image.mpr ⟨-a + b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hu⟩
  have hn2 : (2 : ZMod 7) ∉ C := fun h2 ↦ absurd (hC_free h0C h1C h2 (by decide)) (by decide)
  have hn4 : (4 : ZMod 7) ∉ C := fun h4 ↦ absurd (hC_free h1C h4 h0C (by decide)) (by decide)
  have hn6 : (6 : ZMod 7) ∉ C := fun h6 ↦ absurd (hC_free h6 h0C h1C (by decide)) (by decide)
  have hmem_sub : ∀ x : ZMod 7, x ≠ 2 → x ≠ 4 → x ≠ 6 → x ∈ ({0, 1, 3, 5} : Finset (ZMod 7)) := by
    decide
  have hsub : C ⊆ {0, 1, 3, 5} := fun x hx ↦
    hmem_sub x (fun h ↦ hn2 (h ▸ hx)) (fun h ↦ hn4 (h ▸ hx)) (fun h ↦ hn6 (h ▸ hx))
  have hcard0135 : #({0, 1, 3, 5} : Finset (ZMod 7)) = 4 := by decide
  have hC_eq : C = {0, 1, 3, 5} := Finset.eq_of_subset_of_card_le hsub (by omega)
  have h3C : (3 : ZMod 7) ∈ C := by
    rw [hC_eq]
    decide
  have h5C : (5 : ZMod 7) ∈ C := by
    rw [hC_eq]
    decide
  exact absurd (hC_free h1C h3C h5C (by decide)) (by decide)

/-- Exact cyclic Roth number `cyclicRothNumber 8 = 3` via `2`-torsion pairing and sign symmetry. -/
@[simp] theorem cyclicRothNumber_eight : cyclicRothNumber 8 = 3 := by
  have hge : 3 ≤ cyclicRothNumber 8 := by
    simpa [rothNumberNat_four_eq] using rothNumberNat_half_le_cyclicRothNumber 8
  obtain ⟨A, hcard, hA⟩ := cyclicRothNumber_spec 8
  suffices hle : #A ≤ 3 by exact Nat.le_antisymm (hcard ▸ hle) hge
  have hle4 : #A ≤ 4 := card_le_half_of_threeAPFree_two_mul (k := 4) hA
  by_contra hgt
  have hcard4 : #A = 4 := by omega
  let B : Finset (ZMod 8) := if (0 : ZMod 8) ∈ A then A else A.image (fun x ↦ x + 4)
  have hB_free : ThreeAPFree (B : Set (ZMod 8)) := by
    dsimp only [B]
    split_ifs
    · exact hA
    · exact threeAPFree_image_add_right_zmod 4 hA
  have hB_card : #B = 4 := by
    dsimp only [B]
    split_ifs
    · exact hcard4
    · rw [Finset.card_image_of_injective A (fun _ _ h ↦ add_right_cancel h)]
      exact hcard4
  have hpair : ∀ x : ZMod 8, x ∈ B ∨ x + 4 ∈ B := by
    intro x
    by_contra hneither
    rw [not_or] at hneither
    have hinj : Function.Injective (fun z : ZMod 8 ↦ z + 4) := fun _ _ h ↦ add_right_cancel h
    have hdisj : Disjoint B (B.image (fun z : ZMod 8 ↦ z + 4)) := by
      rw [Finset.disjoint_left]
      intro y hyB hyImg
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hyImg
      exact not_mem_add_half_of_threeAPFree (k := 4) hB_free hzB hyB
    have hunion_sub : B ∪ B.image (fun z : ZMod 8 ↦ z + 4) ⊆ Finset.univ.erase x := by
      intro y hy
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ y⟩
      rintro rfl
      rcases Finset.mem_union.mp hy with hxB | hxImg
      · exact hneither.1 hxB
      · obtain ⟨z, hzB, hzx⟩ := Finset.mem_image.mp hxImg
        have hzero : (4 + 4 : ZMod 8) = 0 := by decide
        have hz_eq : z = y + 4 := by
          calc
            z = z + (4 + 4 : ZMod 8) := by rw [hzero, add_zero]
            _ = (z + 4) + 4 := by ring
            _ = y + 4 := by rw [hzx]
        exact hneither.2 (hz_eq ▸ hzB)
    have hcard_u : #(B ∪ B.image (fun z : ZMod 8 ↦ z + 4)) = 8 := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective B hinj, hB_card]
    have hle_u : #(B ∪ B.image (fun z : ZMod 8 ↦ z + 4)) ≤ #(Finset.univ.erase x) :=
      Finset.card_le_card hunion_sub
    rw [hcard_u, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      ZMod.card 8] at hle_u
    omega
  have h0B : (0 : ZMod 8) ∈ B := by
    rcases hpair 0 with h0 | h4
    · exact h0
    · dsimp only [B] at h4 ⊢
      split_ifs at h4 ⊢ with h0A
      · exact h0A
      · obtain ⟨z, hzA, hz4⟩ := Finset.mem_image.mp h4
        exact (h0A (add_right_cancel hz4 ▸ hzA)).elim
  let C : Finset (ZMod 8) := if (2 : ZMod 8) ∈ B then B else B.image (fun x ↦ -x)
  have hC_free : ThreeAPFree (C : Set (ZMod 8)) := by
    dsimp only [C]
    split_ifs
    · exact hB_free
    · exact threeAPFree_image_neg_zmod hB_free
  have h0C : (0 : ZMod 8) ∈ C := by
    dsimp only [C]
    split_ifs
    · exact h0B
    · exact Finset.mem_image.mpr ⟨0, h0B, neg_zero⟩
  have h2C : (2 : ZMod 8) ∈ C := by
    dsimp only [C]
    split_ifs with h2B
    · exact h2B
    · rcases hpair 2 with h2 | h6
      · exact (h2B h2).elim
      · exact Finset.mem_image.mpr ⟨2 + 4, h6, by decide⟩
  have h14 : (1 + 4 : ZMod 8) = 5 := by decide
  have h34 : (3 + 4 : ZMod 8) = 7 := by decide
  have h15C : (1 : ZMod 8) ∈ C ∨ (5 : ZMod 8) ∈ C := by
    dsimp only [C]
    split_ifs
    · have hp1 := hpair 1
      rwa [h14] at hp1
    · rcases hpair 3 with h3 | h7
      · exact Or.inr (Finset.mem_image.mpr ⟨3, h3, by decide⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨3 + 4, h7, by decide⟩)
  have h37C : (3 : ZMod 8) ∈ C ∨ (7 : ZMod 8) ∈ C := by
    dsimp only [C]
    split_ifs
    · have hp3 := hpair 3
      rwa [h34] at hp3
    · rcases hpair 1 with h1 | h5
      · exact Or.inr (Finset.mem_image.mpr ⟨1, h1, by decide⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨1 + 4, h5, by decide⟩)
  rcases h15C with h1C | h5C
  · rcases h37C with h3C | h7C
    · exact absurd (hC_free h1C h2C h3C (by decide)) (by decide)
    · exact absurd (hC_free h1C h0C h7C (by decide)) (by decide)
  · rcases h37C with h3C | h7C
    · exact absurd (hC_free h5C h0C h3C (by decide)) (by decide)
    · exact absurd (hC_free h5C h2C h7C (by decide)) (by decide)

/-- **Exact cyclic Roth number `cyclicRothNumber 9 = 4`** via half-modulus transfer and window
averaging (`8 * cyclicRothNumber 9 ≤ 9 * rothNumberNat 8 = 36`). -/
@[simp] theorem cyclicRothNumber_nine : cyclicRothNumber 9 = 4 := by
  have hge : 4 ≤ cyclicRothNumber 9 := by
    simpa [rothNumberNat_five_eq] using rothNumberNat_half_le_cyclicRothNumber 9
  have hmul : 8 * cyclicRothNumber 9 ≤ 9 * rothNumberNat 8 :=
    mul_cyclicRothNumber_le_mul_rothNumberNat 9 (L := 8) (by omega)
  rw [rothNumberNat_eight_eq] at hmul
  omega

/-- Positive witness for `natToZModSet`: `{0, 1, 3}` projects to a `3`-AP-free subset of `ZMod 7`.
-/
theorem threeAPFree_natToZModSet_zero_one_three_seven :
    ThreeAPFree (natToZModSet 7 {0, 1, 3} : Set (ZMod 7)) :=
  (threeAPFree_natToZModSet_iff (by decide)).mpr threeAPFree_zero_one_three_nat

/-- Positive witness for `natToZModSet`: `{0, 1, 3, 4}` projects to a `3`-AP-free subset of
`ZMod 9`. -/
theorem threeAPFree_natToZModSet_zero_one_three_four_nine :
    ThreeAPFree (natToZModSet 9 {0, 1, 3, 4} : Set (ZMod 9)) :=
  (threeAPFree_natToZModSet_iff (by decide)).mpr threeAPFree_zero_one_three_four_nat

/-- **Wrap-around sharpness at `M = 5`**: `{0, 1, 3} ⊆ Finset.range 4` is `3`-AP-free in `ℕ`, yet
`natToZModSet 5 {0, 1, 3}` has `1 + 0 = 1 ≡ 6 = 3 + 3 (mod 5)` in `ZMod 5`. -/
theorem not_threeAPFree_natToZModSet_zero_one_three_five :
    ¬ ThreeAPFree (natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) := by
  intro hfree
  have h1 : (1 : ZMod 5) ∈ (natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) := by decide
  have h3 : (3 : ZMod 5) ∈ (natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) := by decide
  have h0 : (0 : ZMod 5) ∈ (natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) := by decide
  exact absurd (hfree h1 h3 h0 (by decide)) (by decide)

/-- **Sharpness of `isAddFreimanIso_natCast_halfRange`**: at `M = 5`, enlarging `Finset.range 3`
to `Finset.range 4` destroys the `2`-Freiman isomorphism property of `Nat.cast : ℕ → ZMod 5`. -/
theorem not_isAddFreimanIso_natCast_range_four_five :
    ¬ IsAddFreimanIso 2 (Finset.range 4 : Set ℕ)
      (natToZModSet 5 (Finset.range 4) : Set (ZMod 5)) (Nat.cast : ℕ → ZMod 5) := by
  intro hiso
  have hsub : ({0, 1, 3} : Finset ℕ) ⊆ Finset.range 4 := by decide
  have hiff : ThreeAPFree (natToZModSet 5 {0, 1, 3} : Set (ZMod 5)) ↔
      ThreeAPFree (({0, 1, 3} : Finset ℕ) : Set ℕ) := by
    rw [coe_natToZModSet]
    exact threeAPFree_image hiso (Finset.coe_subset.mpr hsub)
  exact not_threeAPFree_natToZModSet_zero_one_three_five
    (hiff.mpr threeAPFree_zero_one_three_nat)

/-- Positive witness for `cyclicWindowSlice`: `cyclicWindowSlice 3 {0, 1} 0` in `ZMod 5` is
`3`-AP-free in `ℕ`. -/
theorem threeAPFree_cyclicWindowSlice_zero_one_five :
    ThreeAPFree (cyclicWindowSlice 3 ({0, 1} : Finset (ZMod 5)) 0 : Set ℕ) :=
  threeAPFree_cyclicWindowSlice (by omega) (by decide) 0

/-- Positive witness for `cyclicWindowSlice`: `cyclicWindowSlice 4 {0, 1, 3} 0` in `ZMod 7` is
`3`-AP-free in `ℕ`. -/
theorem threeAPFree_cyclicWindowSlice_zero_one_three_seven :
    ThreeAPFree (cyclicWindowSlice 4 ({0, 1, 3} : Finset (ZMod 7)) 0 : Set ℕ) :=
  threeAPFree_cyclicWindowSlice (by omega) threeAPFree_natToZModSet_zero_one_three_seven 0

/-- **Window-length sharpness for `cyclicWindowSlice`**: when `L > M` (`M = 2`, `L = 5`),
`{0} ⊆ ZMod 2` is `3`-AP-free, yet `cyclicWindowSlice 5 {0} 0 = {0, 2, 4}` has `0 + 4 = 2 + 2`. -/
theorem not_threeAPFree_cyclicWindowSlice_five_two :
    ¬ ThreeAPFree (cyclicWindowSlice 5 ({(0 : ZMod 2)} : Finset (ZMod 2)) 0 : Set ℕ) := by
  intro hfree
  have h0 : 0 ∈ (cyclicWindowSlice 5 ({(0 : ZMod 2)} : Finset (ZMod 2)) 0 : Set ℕ) := by decide
  have h2 : 2 ∈ (cyclicWindowSlice 5 ({(0 : ZMod 2)} : Finset (ZMod 2)) 0 : Set ℕ) := by decide
  have h4 : 4 ∈ (cyclicWindowSlice 5 ({(0 : ZMod 2)} : Finset (ZMod 2)) 0 : Set ℕ) := by decide
  exact absurd (hfree h0 h2 h4 rfl) (by decide)

/-- Strict separation in `cyclicRothNumber_sandwich`:
`cyclicRothNumber 5 = 2 < 4 = rothNumberNat 5`. -/
theorem cyclicRothNumber_five_lt_rothNumberNat_five :
    cyclicRothNumber 5 < rothNumberNat 5 := by
  rw [cyclicRothNumber_five, rothNumberNat_five_eq]
  omega

/-- Strictness of even `2`-torsion halving at `k = 4`: `cyclicRothNumber 8 = 3 < 4`. -/
theorem cyclicRothNumber_eight_lt_four : cyclicRothNumber 8 < 4 := by
  rw [cyclicRothNumber_eight]
  omega

end SmallModuliAndWrapAround

/-! ### Non-Split Cyclic Extension Supermultiplicativity and Prime-Power Cantor Lift -/

section CyclicExtensionLift

/-- **Non-split mixed-radix cyclic extension lift**: combines a carry-free integer fiber
`A₁ : Finset ℕ` with a cyclic base set `A₂ : Finset (ZMod m₂)` inside `ZMod (m₁ * m₂)`. -/
def cyclicExtensionLift (m₁ m₂ : ℕ) (A₁ : Finset ℕ) (A₂ : Finset (ZMod m₂)) :
    Finset (ZMod (m₁ * m₂)) :=
  (A₁ ×ˢ A₂).image (fun p ↦ ((p.1 + m₁ * ZMod.val p.2 : ℕ) : ZMod (m₁ * m₂)))

/-- Definitional unfolding of `cyclicExtensionLift`. -/
theorem cyclicExtensionLift_def (m₁ m₂ : ℕ) (A₁ : Finset ℕ) (A₂ : Finset (ZMod m₂)) :
    cyclicExtensionLift m₁ m₂ A₁ A₂ =
      (A₁ ×ˢ A₂).image (fun p ↦ ((p.1 + m₁ * ZMod.val p.2 : ℕ) : ZMod (m₁ * m₂))) := rfl

/-- `cyclicExtensionLift` with an empty left fiber is empty. -/
@[simp] theorem cyclicExtensionLift_empty_left (m₁ m₂ : ℕ) (A₂ : Finset (ZMod m₂)) :
    cyclicExtensionLift m₁ m₂ ∅ A₂ = ∅ := by simp [cyclicExtensionLift_def]

/-- `cyclicExtensionLift` with an empty right base is empty. -/
@[simp] theorem cyclicExtensionLift_empty_right (m₁ m₂ : ℕ) (A₁ : Finset ℕ) :
    cyclicExtensionLift m₁ m₂ A₁ ∅ = ∅ := by simp [cyclicExtensionLift_def]

/-- `cyclicExtensionLift` on two singletons `{a₁}` and `{a₂}` evaluates to a singleton. -/
@[simp] theorem cyclicExtensionLift_singleton (m₁ m₂ a₁ : ℕ) (a₂ : ZMod m₂) :
    cyclicExtensionLift m₁ m₂ {a₁} {a₂} =
      {((a₁ + m₁ * ZMod.val a₂ : ℕ) : ZMod (m₁ * m₂))} := by simp [cyclicExtensionLift_def]

/-- Membership characterization for `cyclicExtensionLift`. -/
theorem mem_cyclicExtensionLift {m₁ m₂ : ℕ} {A₁ : Finset ℕ} {A₂ : Finset (ZMod m₂)}
    {z : ZMod (m₁ * m₂)} :
    z ∈ cyclicExtensionLift m₁ m₂ A₁ A₂ ↔
      ∃ a₁ ∈ A₁, ∃ a₂ ∈ A₂, ((a₁ + m₁ * ZMod.val a₂ : ℕ) : ZMod (m₁ * m₂)) = z := by
  rw [cyclicExtensionLift_def, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a₁, a₂⟩, hp, rfl⟩
    exact ⟨a₁, (Finset.mem_product.mp hp).1, a₂, (Finset.mem_product.mp hp).2, rfl⟩
  · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    exact ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, rfl⟩

private lemma add_mul_val_lt_mul {m₁ m₂ a₁ : ℕ} [NeZero m₂] (ha₁ : a₁ < m₁) (a₂ : ZMod m₂) :
    a₁ + m₁ * ZMod.val a₂ < m₁ * m₂ := by
  have hval : ZMod.val a₂ + 1 ≤ m₂ := Nat.succ_le_of_lt (ZMod.val_lt a₂)
  calc
    a₁ + m₁ * ZMod.val a₂ < m₁ + m₁ * ZMod.val a₂ := Nat.add_lt_add_right ha₁ _
    _ = m₁ * (ZMod.val a₂ + 1) := by ring
    _ ≤ m₁ * m₂ := Nat.mul_le_mul_left m₁ hval

private lemma injOn_cyclicExtensionLift_map {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A₁ : Finset ℕ} (hA₁ : ∀ a ∈ A₁, a < m₁) (A₂ : Finset (ZMod m₂)) :
    Set.InjOn
      (fun p : ℕ × ZMod m₂ ↦ ((p.1 + m₁ * ZMod.val p.2 : ℕ) : ZMod (m₁ * m₂)))
      (((A₁ ×ˢ A₂ : Finset (ℕ × ZMod m₂)) : Set (ℕ × ZMod m₂))) := by
  intro p hp q hq heq
  rw [Finset.mem_coe, Finset.mem_product] at hp hq
  have hnat : p.1 + m₁ * ZMod.val p.2 = q.1 + m₁ * ZMod.val q.2 :=
    (natCast_eq_iff_of_lt (add_mul_val_lt_mul (hA₁ p.1 hp.1) p.2)
      (add_mul_val_lt_mul (hA₁ q.1 hq.1) q.2)).mp heq
  have hp1_eq_q1 : p.1 = q.1 := by
    have hmod := congrArg (fun n ↦ n % m₁) hnat
    rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hA₁ p.1 hp.1), Nat.mod_eq_of_lt (hA₁ q.1 hq.1)] at hmod
  have hmul_eq : m₁ * ZMod.val p.2 = m₁ * ZMod.val q.2 := by
    rw [hp1_eq_q1] at hnat
    exact add_left_cancel hnat
  have hval_eq : ZMod.val p.2 = ZMod.val q.2 :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos m₁) hmul_eq
  have hp2_eq_q2 : p.2 = q.2 := by
    rw [← ZMod.natCast_zmod_val p.2, ← ZMod.natCast_zmod_val q.2, hval_eq]
  exact Prod.ext hp1_eq_q1 hp2_eq_q2

/-- Whenever every `a ∈ A₁` satisfies `a < m₁`, `#(cyclicExtensionLift m₁ m₂ A₁ A₂) = #A₁ * #A₂`.
-/
theorem card_cyclicExtensionLift_of_lt (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂]
    {A₁ : Finset ℕ} (hA₁ : ∀ a ∈ A₁, a < m₁) (A₂ : Finset (ZMod m₂)) :
    #(cyclicExtensionLift m₁ m₂ A₁ A₂) = #A₁ * #A₂ := by
  rw [cyclicExtensionLift_def,
    Finset.card_image_of_injOn (injOn_cyclicExtensionLift_map hA₁ A₂), Finset.card_product]

/-- Whenever `A₁ ⊆ Finset.range ((m₁ + 1) / 2)`, `#(cyclicExtensionLift m₁ m₂ A₁ A₂) = #A₁ * #A₂`.
-/
theorem card_cyclicExtensionLift (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂]
    {A₁ : Finset ℕ} (hA₁ : A₁ ⊆ Finset.range ((m₁ + 1) / 2)) (A₂ : Finset (ZMod m₂)) :
    #(cyclicExtensionLift m₁ m₂ A₁ A₂) = #A₁ * #A₂ := by
  refine card_cyclicExtensionLift_of_lt m₁ m₂ (fun a ha ↦ ?_) A₂
  have ha_lt : a < (m₁ + 1) / 2 := Finset.mem_range.mp (hA₁ ha)
  have hm₁ : 1 ≤ m₁ := NeZero.one_le
  omega

/-- **Non-split cyclic extension `ThreeAPFree` lifting theorem**: if
`A₁ ⊆ Finset.range ((m₁ + 1) / 2)` is `3`-AP-free in `ℕ` and `A₂ ⊆ ZMod m₂` is `3`-AP-free in
`ZMod m₂`, then `cyclicExtensionLift m₁ m₂ A₁ A₂` is `3`-AP-free in `ZMod (m₁ * m₂)`. -/
theorem threeAPFree_cyclicExtensionLift (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂]
    {A₁ : Finset ℕ} (hA₁_sub : A₁ ⊆ Finset.range ((m₁ + 1) / 2)) (hA₁ : ThreeAPFree (A₁ : Set ℕ))
    {A₂ : Finset (ZMod m₂)} (hA₂ : ThreeAPFree (A₂ : Set (ZMod m₂))) :
    ThreeAPFree (cyclicExtensionLift m₁ m₂ A₁ A₂ : Set (ZMod (m₁ * m₂))) := by
  intro x hx y hy z hz hxyz
  rw [Finset.mem_coe, mem_cyclicExtensionLift] at hx hy hz
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := hx
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hy
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hz
  have ha₁_lt : a₁ < cyclicHalfBound m₁ := Finset.mem_range.mp (hA₁_sub ha₁)
  have hb₁_lt : b₁ < cyclicHalfBound m₁ := Finset.mem_range.mp (hA₁_sub hb₁)
  have hc₁_lt : c₁ < cyclicHalfBound m₁ := Finset.mem_range.mp (hA₁_sub hc₁)
  let proj : ZMod (m₁ * m₂) →+* ZMod m₁ := ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁)
  have hmod_m₁ : ((a₁ + c₁ : ℕ) : ZMod m₁) = ((b₁ + b₁ : ℕ) : ZMod m₁) := by
    have hproj := congrArg proj hxyz
    simp only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero] at hproj
    rwa [← Nat.cast_add, ← Nat.cast_add] at hproj
  have habc₁ : a₁ + c₁ = b₁ + b₁ :=
    (natCast_eq_iff_of_lt (add_lt_of_lt_cyclicHalfBound ha₁_lt hc₁_lt)
      (add_lt_of_lt_cyclicHalfBound hb₁_lt hb₁_lt)).mp hmod_m₁
  have ha₁_eq : a₁ = b₁ := hA₁ ha₁ hb₁ hc₁ habc₁
  have hc₁_eq : c₁ = b₁ := by omega
  rw [ha₁_eq, hc₁_eq] at hxyz
  have hquot_zmod :
      ((m₁ * (ZMod.val a₂ + ZMod.val c₂) : ℕ) : ZMod (m₁ * m₂)) =
        ((m₁ * (ZMod.val b₂ + ZMod.val b₂) : ℕ) : ZMod (m₁ * m₂)) := by
    have hrearr :
        ((b₁ + b₁ : ℕ) : ZMod (m₁ * m₂)) +
            ((m₁ * (ZMod.val a₂ + ZMod.val c₂) : ℕ) : ZMod (m₁ * m₂)) =
          ((b₁ + b₁ : ℕ) : ZMod (m₁ * m₂)) +
            ((m₁ * (ZMod.val b₂ + ZMod.val b₂) : ℕ) : ZMod (m₁ * m₂)) := by
      calc
        ((b₁ + b₁ : ℕ) : ZMod (m₁ * m₂)) +
            ((m₁ * (ZMod.val a₂ + ZMod.val c₂) : ℕ) : ZMod (m₁ * m₂))
          = ((b₁ + m₁ * ZMod.val a₂ : ℕ) : ZMod (m₁ * m₂)) +
              ((b₁ + m₁ * ZMod.val c₂ : ℕ) : ZMod (m₁ * m₂)) := by
              push_cast
              ring
        _ = ((b₁ + m₁ * ZMod.val b₂ : ℕ) : ZMod (m₁ * m₂)) +
              ((b₁ + m₁ * ZMod.val b₂ : ℕ) : ZMod (m₁ * m₂)) := hxyz
        _ = ((b₁ + b₁ : ℕ) : ZMod (m₁ * m₂)) +
              ((m₁ * (ZMod.val b₂ + ZMod.val b₂) : ℕ) : ZMod (m₁ * m₂)) := by
              push_cast
              ring
    exact add_left_cancel hrearr
  have hmod_m₂ : (ZMod.val a₂ + ZMod.val c₂) % m₂ = (ZMod.val b₂ + ZMod.val b₂) % m₂ := by
    have hval := congrArg ZMod.val hquot_zmod
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hval
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m₁) hval
  have habc₂ : a₂ + c₂ = b₂ + b₂ := by
    have hcast₂ := congrArg (Nat.cast : ℕ → ZMod m₂) hmod_m₂
    rw [← ZMod.val_natCast m₂ (ZMod.val a₂ + ZMod.val c₂),
      ← ZMod.val_natCast m₂ (ZMod.val b₂ + ZMod.val b₂),
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_add,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast₂
    exact hcast₂
  rw [ha₁_eq, hA₂ ha₂ hb₂ hc₂ habc₂]

/-- **Non-split cyclic extension supermultiplicativity**: for all nonzero moduli `m₁, m₂ : ℕ`,
`rothNumberNat ((m₁ + 1) / 2) * cyclicRothNumber m₂ ≤ cyclicRothNumber (m₁ * m₂)`. -/
theorem rothNumberNat_mul_cyclicRothNumber_le (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] :
    rothNumberNat ((m₁ + 1) / 2) * cyclicRothNumber m₂ ≤ cyclicRothNumber (m₁ * m₂) := by
  obtain ⟨A₁, hA₁_sub, hA₁_card, hA₁_free⟩ := rothNumberNat_spec ((m₁ + 1) / 2)
  obtain ⟨A₂, hA₂_card, hA₂_free⟩ := cyclicRothNumber_spec m₂
  rw [← hA₁_card, ← hA₂_card, ← card_cyclicExtensionLift m₁ m₂ hA₁_sub A₂]
  exact card_le_cyclicRothNumber_of_threeAPFree
    (threeAPFree_cyclicExtensionLift m₁ m₂ hA₁_sub hA₁_free hA₂_free)

/-- **Iterated prime-power / modulus-power supermultiplicativity**: for every nonzero modulus `m`
and every `k : ℕ`, `(rothNumberNat ((m + 1) / 2)) ^ k ≤ cyclicRothNumber (m ^ k)`. -/
theorem rothNumberNat_half_pow_le_cyclicRothNumber_pow (m : ℕ) [NeZero m] (k : ℕ) :
    (rothNumberNat ((m + 1) / 2)) ^ k ≤ cyclicRothNumber (m ^ k) := by
  induction k with
  | zero => simp [cyclicRothNumber_one]
  | succ k ih =>
    calc
      (rothNumberNat ((m + 1) / 2)) ^ (k + 1)
        = rothNumberNat ((m + 1) / 2) * (rothNumberNat ((m + 1) / 2)) ^ k := pow_succ' _ k
      _ ≤ rothNumberNat ((m + 1) / 2) * cyclicRothNumber (m ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ cyclicRothNumber (m * m ^ k) := rothNumberNat_mul_cyclicRothNumber_le m (m ^ k)
      _ = cyclicRothNumber (m ^ (k + 1)) := by
          have hpow : m * m ^ k = m ^ (k + 1) := (pow_succ' m k).symm
          congr 1

/-- For every modulus `m ≥ 3` (including every odd prime `p ≥ 3`) and every `k : ℕ`,
`2 ^ k ≤ cyclicRothNumber (m ^ k)`. -/
theorem two_pow_le_cyclicRothNumber_pow_of_three_le (m : ℕ) [NeZero m] (hm : 3 ≤ m) (k : ℕ) :
    2 ^ k ≤ cyclicRothNumber (m ^ k) := by
  have htwo : 2 ≤ rothNumberNat ((m + 1) / 2) := by
    have hmono : rothNumberNat 2 ≤ rothNumberNat ((m + 1) / 2) := rothNumberNat.mono (by omega)
    rwa [rothNumberNat_two_eq] at hmono
  exact (Nat.pow_le_pow_left htwo k).trans (rothNumberNat_half_pow_le_cyclicRothNumber_pow m k)

/-- **Cantor ternary prime-power lower bound in `ZMod (3 ^ k)`**:
`2 ^ k ≤ cyclicRothNumber (3 ^ k)`. -/
theorem two_pow_le_cyclicRothNumber_three_pow (k : ℕ) : 2 ^ k ≤ cyclicRothNumber (3 ^ k) :=
  two_pow_le_cyclicRothNumber_pow_of_three_le 3 (by omega) k

/-- Positive witness for `cyclicExtensionLift`: `cyclicExtensionLift 3 3 {0, 1} {0, 1}` in
`ZMod (3 * 3)` is `3`-AP-free of cardinality `4`. -/
theorem threeAPFree_cyclicExtensionLift_three_three :
    ThreeAPFree (cyclicExtensionLift 3 3 {0, 1} {0, 1} : Set (ZMod (3 * 3))) ∧
      #(cyclicExtensionLift 3 3 {0, 1} {0, 1}) = 4 := by
  refine ⟨threeAPFree_cyclicExtensionLift 3 3 (by decide) (by decide) (by decide), ?_⟩
  rw [card_cyclicExtensionLift 3 3 (by decide)]
  decide

/-- Positive witness for `cyclicExtensionLift`: `cyclicExtensionLift 7 3 {0, 1, 3} {0, 1}` in
`ZMod (7 * 3)` is `3`-AP-free of cardinality `6`. -/
theorem threeAPFree_cyclicExtensionLift_seven_three :
    ThreeAPFree (cyclicExtensionLift 7 3 {0, 1, 3} {0, 1} : Set (ZMod (7 * 3))) ∧
      #(cyclicExtensionLift 7 3 {0, 1, 3} {0, 1}) = 6 := by
  refine ⟨threeAPFree_cyclicExtensionLift 7 3 (by decide)
    threeAPFree_zero_one_three_nat (by decide), ?_⟩
  rw [card_cyclicExtensionLift 7 3 (by decide)]
  decide

/-- **Carry sharpness for `cyclicExtensionLift`**: `{0, 1, 3} ⊆ Finset.range 4` and `{0, 1}` are
`3`-AP-free, yet `cyclicExtensionLift 5 3 {0, 1, 3} {0, 1}` has `0 + 6 = 3 + 3` in `ZMod 15` via
the base-`5` carry `3 + 3 = 1 + 5 * 1`. -/
theorem not_threeAPFree_cyclicExtensionLift_five_three :
    ¬ ThreeAPFree (cyclicExtensionLift 5 3 {0, 1, 3} {0, 1} : Set (ZMod (5 * 3))) := by
  intro hfree
  have h0 : (0 : ZMod (5 * 3)) ∈
      (cyclicExtensionLift 5 3 {0, 1, 3} {0, 1} : Set (ZMod (5 * 3))) :=
    mem_cyclicExtensionLift.mpr ⟨0, by decide, 0, by decide, by decide⟩
  have h3 : (3 : ZMod (5 * 3)) ∈
      (cyclicExtensionLift 5 3 {0, 1, 3} {0, 1} : Set (ZMod (5 * 3))) :=
    mem_cyclicExtensionLift.mpr ⟨3, by decide, 0, by decide, by decide⟩
  have h6 : (6 : ZMod (5 * 3)) ∈
      (cyclicExtensionLift 5 3 {0, 1, 3} {0, 1} : Set (ZMod (5 * 3))) :=
    mem_cyclicExtensionLift.mpr ⟨1, by decide, 1, by decide, by decide⟩
  exact absurd (hfree h0 h3 h6 (by decide)) (by decide)

end CyclicExtensionLift

/-! ### Quantitative Cyclic Behrend Theorem and Constructive Sphere Embedding -/

section CyclicBehrendBound

/-- **Constructive cyclic Behrend sphere**: maps `Behrend.sphere n d k ⊆ {0, ..., d - 1} ^ n` via
`Nat.cast ∘ Behrend.map (2 * d - 1)` into `ZMod M`. -/
def cyclicBehrendSphere (M n d k : ℕ) : Finset (ZMod M) :=
  natToZModSet M ((Behrend.sphere n d k).image (Behrend.map (2 * d - 1)))

/-- Definitional unfolding of `cyclicBehrendSphere`. -/
theorem cyclicBehrendSphere_def (M n d k : ℕ) :
    cyclicBehrendSphere M n d k =
      natToZModSet M ((Behrend.sphere n d k).image (Behrend.map (2 * d - 1))) := rfl

/-- `cyclicBehrendSphere` equals the direct image under `Nat.cast ∘ Behrend.map (2 * d - 1)`. -/
@[simp] theorem cyclicBehrendSphere_eq_image_comp (M n d k : ℕ) :
    cyclicBehrendSphere M n d k =
      (Behrend.sphere n d k).image ((Nat.cast : ℕ → ZMod M) ∘ Behrend.map (2 * d - 1)) := by
  rw [cyclicBehrendSphere_def, natToZModSet_def, Finset.image_image]

/-- In positive dimension `n + 1` with box width `d = 0`, `cyclicBehrendSphere` is empty. -/
theorem cyclicBehrendSphere_zero_right (M n k : ℕ) :
    cyclicBehrendSphere M (n + 1) 0 k = ∅ := by simp

/-- Whenever `1 ≤ d` and `(2 * d - 1) ^ n ≤ (M + 1) / 2`, the integer Behrend sphere encoding
lands strictly inside `Finset.range (cyclicHalfBound M)`. -/
theorem image_map_sphere_subset_halfRange {M n d k : ℕ} (hd : 1 ≤ d)
    (hbound : (2 * d - 1) ^ n ≤ (M + 1) / 2) :
    (Behrend.sphere n d k).image (Behrend.map (2 * d - 1)) ⊆
      Finset.range (cyclicHalfBound M) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range, cyclicHalfBound_def]
  obtain ⟨d₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hbase : 2 * (d₀ + 1) - 1 = 2 * d₀ + 1 := by omega
  have hlt_pow : Behrend.map (2 * (d₀ + 1) - 1) x < (2 * (d₀ + 1) - 1) ^ n := by
    have hle_sum := Behrend.map_le_of_mem_box (Behrend.sphere_subset_box hx)
    rw [hbase] at hle_sum ⊢
    have hsub : d₀ + 1 - 1 = d₀ := by omega
    rw [hsub] at hle_sum
    exact lt_of_le_of_lt hle_sum Behrend.sum_lt
  exact lt_of_lt_of_le hlt_pow hbound

/-- Under `(2 * d - 1) ^ n ≤ (M + 1) / 2` (`1 ≤ d`), `cyclicBehrendSphere M n d k` has exact
cardinality `#(Behrend.sphere n d k)`. -/
theorem card_cyclicBehrendSphere {M n d k : ℕ} (hd : 1 ≤ d)
    (hbound : (2 * d - 1) ^ n ≤ (M + 1) / 2) :
    #(cyclicBehrendSphere M n d k) = #(Behrend.sphere n d k) := by
  rw [cyclicBehrendSphere_def,
    card_natToZModSet_of_subset_halfRange (image_map_sphere_subset_halfRange hd hbound)]
  refine Finset.card_image_of_injOn ((Behrend.map_injOn (n := n) (d := 2 * d - 1)).mono ?_)
  intro x hx i
  have hxi : x i < d := Behrend.mem_box.mp (Behrend.sphere_subset_box (Finset.mem_coe.mp hx)) i
  omega

/-- Under `(2 * d - 1) ^ n ≤ (M + 1) / 2` (`1 ≤ d`), `cyclicBehrendSphere M n d k` is `3`-AP-free
in `ZMod M`. -/
theorem threeAPFree_cyclicBehrendSphere {M n d k : ℕ} (hd : 1 ≤ d)
    (hbound : (2 * d - 1) ^ n ≤ (M + 1) / 2) :
    ThreeAPFree (cyclicBehrendSphere M n d k : Set (ZMod M)) := by
  rw [cyclicBehrendSphere_def,
    threeAPFree_natToZModSet_iff (image_map_sphere_subset_halfRange hd hbound)]
  exact Behrend.threeAPFree_image_sphere

/-- Under `(2 * d - 1) ^ n ≤ (M + 1) / 2` (`[NeZero M]`, `1 ≤ d`),
`#(cyclicBehrendSphere M n d k) ≤ cyclicRothNumber M`. -/
theorem card_cyclicBehrendSphere_le_cyclicRothNumber (M : ℕ) [NeZero M] {n d k : ℕ}
    (hd : 1 ≤ d) (hbound : (2 * d - 1) ^ n ≤ (M + 1) / 2) :
    #(cyclicBehrendSphere M n d k) ≤ cyclicRothNumber M :=
  card_le_cyclicRothNumber_of_threeAPFree (threeAPFree_cyclicBehrendSphere hd hbound)

private lemma card_sphere_one_one_zero : #(Behrend.sphere 1 1 0) = 1 := by
  have heq : Behrend.sphere 1 1 0 = {0} := by
    ext x
    simp only [Behrend.sphere, Finset.mem_filter, Behrend.mem_box, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ Nat.zero_lt_one, by simp⟩⟩
    ext i
    have hi : x i < 1 := hx.1 i
    change x i = 0
    omega
  rw [heq, Finset.card_singleton]

/-- **Constructive cyclic Behrend sphere existence theorem**: for every modulus `M ≥ 2`, there
exist `n, d ≥ 1` and `k : ℕ` with `(2 * d - 1) ^ n ≤ (M + 1) / 2` such that
`cyclicBehrendSphere M n d k` is `3`-AP-free in `ZMod M` and satisfies Behrend's lower bound. -/
theorem exists_cyclicBehrendSphere_lower_bound {M : ℕ} (hM : 2 ≤ M) :
    ∃ n d k : ℕ, 1 ≤ n ∧ 1 ≤ d ∧ (2 * d - 1) ^ n ≤ (M + 1) / 2 ∧
      ThreeAPFree (cyclicBehrendSphere M n d k : Set (ZMod M)) ∧
      (((M + 1) / 2 : ℕ) : ℝ) *
        Real.exp (-4 * Real.sqrt (Real.log ((M + 1) / 2 : ℕ))) ≤
        (#(cyclicBehrendSphere M n d k) : ℝ) := by
  set N : ℕ := (M + 1) / 2
  have hN_pos : 1 ≤ N := by omega
  by_cases hlarge : 4096 ≤ N
  · let n : ℕ := Behrend.nValue N
    let d : ℕ := Behrend.dValue N
    have hn3 : 3 ≤ n := Behrend.three_le_nValue (by omega)
    have hn2 : 2 < n := by omega
    have hd_pos : 0 < d := Behrend.dValue_pos (by omega)
    have hpow_le : (2 * d - 1) ^ n ≤ N := Behrend.le_N (by omega)
    obtain ⟨k, hk_card⟩ := Behrend.exists_large_sphere n d
    refine ⟨n, d, k, by omega, hd_pos, hpow_le,
      threeAPFree_cyclicBehrendSphere hd_pos hpow_le, ?_⟩
    rw [card_cyclicBehrendSphere hd_pos hpow_le]
    have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_real_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hstep1 :
        (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤
          ((N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / n := by
      rw [← Real.rpow_natCast,
        Real.div_rpow (Real.rpow_nonneg hN₀.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul hN₀.le, inv_mul_eq_div, Nat.cast_sub hn2.le, Nat.cast_two,
        same_sub_div hn_real.ne', Real.exp_one_rpow, div_div, Real.rpow_sub hN₀,
        Real.rpow_one, div_div, div_eq_mul_inv]
      gcongr _ * ?_
      rw [mul_inv, mul_inv, ← Real.exp_neg, ← Real.rpow_neg (Nat.cast_nonneg _),
        neg_sub, ← div_eq_mul_inv]
      have hexp_split :
          Real.exp (-4 * Real.sqrt (Real.log N)) =
            Real.exp (-2 * Real.sqrt (Real.log N)) *
              Real.exp (-2 * Real.sqrt (Real.log N)) := by
        rw [← Real.exp_add, ← add_mul]
        norm_num
      rw [hexp_split]
      have hlog_pos : 0 < Real.sqrt (Real.log N) :=
        Real.sqrt_pos.mpr (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))
      gcongr
      · rw [← Real.le_log_iff_exp_le (Real.rpow_pos_of_pos hN₀ _), Real.log_rpow hN₀,
          ← le_div_iff₀ hlog_pos, mul_div_assoc, Real.div_sqrt, neg_mul, neg_le_neg_iff,
          div_mul_eq_mul_div, div_le_iff₀ hn_real]
        gcongr
        exact Nat.le_ceil _
      · exact (Behrend.exp_neg_two_mul_le hlog_pos).le
    have hstep2 :
        ((N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1) ^ (n - 2) / n ≤
          ((d : ℝ) ^ (n - 2) / n : ℝ) := by
      have hbound_d : (N : ℝ) ^ (Behrend.nValue N : ℝ)⁻¹ / Real.exp 1 ≤ d :=
        (Behrend.bound hlarge).le
      gcongr
    have hstep3 :
        ((d : ℝ) ^ (n - 2) / n : ℝ) = ((d ^ n : ℕ) / (n * d ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, mul_comm (n : ℝ), ← div_div,
        pow_sub₀ (d : ℝ) hd_real_ne hn2.le, ← div_eq_mul_inv, Nat.cast_pow]
    exact (hstep1.trans hstep2).trans (hstep3.trans_le hk_card)
  · refine ⟨1, 1, 0, le_rfl, le_rfl, by omega,
      threeAPFree_cyclicBehrendSphere le_rfl (by omega), ?_⟩
    rw [card_cyclicBehrendSphere le_rfl (by omega), card_sphere_one_one_zero, Nat.cast_one]
    exact Behrend.lower_bound_le_one hN_pos (by omega)

/-- **Quantitative Cyclic Behrend Theorem** (Behrend 1946, Tao--Vu 2006, Section 10.2): for every
modulus `M ≥ 2` (`[NeZero M]`),
`(((M + 1) / 2 : ℕ) : ℝ) * Real.exp (-4 * Real.sqrt (Real.log ((M + 1) / 2 : ℕ))) ≤
  (cyclicRothNumber M : ℝ)`. -/
theorem behrend_cyclic_lower_bound (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    (((M + 1) / 2 : ℕ) : ℝ) *
      Real.exp (-4 * Real.sqrt (Real.log ((M + 1) / 2 : ℕ))) ≤ (cyclicRothNumber M : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hfree, hcard⟩ := exists_cyclicBehrendSphere_lower_bound hM
  exact hcard.trans (Nat.cast_le.mpr (card_le_cyclicRothNumber_of_threeAPFree hfree))

/-- Positive witness for `cyclicBehrendSphere` at `(2, 1, 1, 0)` in `ZMod 2`. -/
theorem threeAPFree_cyclicBehrendSphere_two_one_one_zero :
    ThreeAPFree (cyclicBehrendSphere 2 1 1 0 : Set (ZMod 2)) ∧
      #(cyclicBehrendSphere 2 1 1 0) = 1 := by
  refine ⟨threeAPFree_cyclicBehrendSphere le_rfl (by omega), ?_⟩
  rw [card_cyclicBehrendSphere le_rfl (by omega), card_sphere_one_one_zero]

/-- Positive witness for `cyclicBehrendSphere` at `(19, 2, 2, 1)` in `ZMod 19`. -/
theorem threeAPFree_cyclicBehrendSphere_nineteen_two_two_one :
    ThreeAPFree (cyclicBehrendSphere 19 2 2 1 : Set (ZMod 19)) ∧
      #(cyclicBehrendSphere 19 2 2 1) = 2 := by
  have hbound : (2 * 2 - 1) ^ 2 ≤ (19 + 1) / 2 := by omega
  refine ⟨threeAPFree_cyclicBehrendSphere (by omega) hbound, ?_⟩
  rw [card_cyclicBehrendSphere (by omega) hbound]
  decide

/-- **Modulus-overflow sharpness for `cyclicBehrendSphere`**: at `(M, n, d, k) = (7, 3, 2, 1)`
(`3 ^ 3 = 27 > 4 = (7 + 1) / 2`), the unit vectors in `Behrend.sphere 3 2 1` map via `Behrend.map 3`
to `{1, 3, 9}` and wrap modulo `7` onto `{1, 3, 2}`, creating `1 + 3 = 2 + 2` in `ZMod 7`. -/
theorem not_threeAPFree_cyclicBehrendSphere_seven_three_two_one :
    ¬ ThreeAPFree (cyclicBehrendSphere 7 3 2 1 : Set (ZMod 7)) := by
  intro hfree
  let e₀ : Fin 3 → ℕ := ![1, 0, 0]
  let e₁ : Fin 3 → ℕ := ![0, 1, 0]
  let e₂ : Fin 3 → ℕ := ![0, 0, 1]
  have he₀ : e₀ ∈ Behrend.sphere 3 2 1 := by decide
  have he₁ : e₁ ∈ Behrend.sphere 3 2 1 := by decide
  have he₂ : e₂ ∈ Behrend.sphere 3 2 1 := by decide
  have h1 : (1 : ZMod 7) ∈ (cyclicBehrendSphere 7 3 2 1 : Set (ZMod 7)) := by
    rw [cyclicBehrendSphere_eq_image_comp, Finset.mem_coe, Finset.mem_image]
    exact ⟨e₀, he₀, by decide⟩
  have h3 : (3 : ZMod 7) ∈ (cyclicBehrendSphere 7 3 2 1 : Set (ZMod 7)) := by
    rw [cyclicBehrendSphere_eq_image_comp, Finset.mem_coe, Finset.mem_image]
    exact ⟨e₁, he₁, by decide⟩
  have h2 : (2 : ZMod 7) ∈ (cyclicBehrendSphere 7 3 2 1 : Set (ZMod 7)) := by
    rw [cyclicBehrendSphere_eq_image_comp, Finset.mem_coe, Finset.mem_image]
    exact ⟨e₂, he₂, by decide⟩
  exact absurd (hfree h1 h2 h3 (by decide)) (by decide)

end CyclicBehrendBound

end Additive.ResidueRoth
