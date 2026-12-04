module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# The $\mathbb{Z}/2\mathbb{Z}$ Sign Character and Real Sign Indicator

This module develops the integer and real multiplicative sign characters on
`Multiplicative (ZMod 2)` (`SignCharacter.zmod2SignInt`, `zmod2Sign`) together with the real sign
indicator map $\mathbb{R} \to \mathbb{Z}/2\mathbb{Z}$ (`realSignToZMod2`). We establish
nontriviality and two-element classification of `Multiplicative (ZMod 2)`, multiplicativity,
involution, norm recovery, injectivity, continuity away from $0$, and
$\mathbb{Z}/2\mathbb{Z}$-equivariance.

## Main declarations

* `nontrivial_zmod2` and `eq_ofAdd_one_of_ne_one`: nontriviality and generator characterization of
  non-identity elements in `Multiplicative (ZMod 2)`.
* `SignCharacter.zmod2SignInt` and `zmod2Sign`: integer and real sign characters on
  `Multiplicative (ZMod 2)` sending `1` to `1` and the generator to `-1`.
* `realSignToZMod2`: real sign indicator `ℝ → Multiplicative (ZMod 2)` sending nonnegative reals
  to `1` and negative reals to `Multiplicative.ofAdd 1`.
* `SignCharacter.zmod2SignInt_mul`, `zmod2Sign_mul`, `SignCharacter.zmod2Sign_realSignToZMod2`,
  `realSignToZMod2_zmod2Sign`, `SignCharacter.continuousAt_realSignToZMod2`, and
  `realSignToZMod2_zmod2Sign_mul`: multiplicativity, absolute-value recovery, left-inverse
  retraction, continuity away from zero, and $\mathbb{Z}/2\mathbb{Z}$-equivariance.
-/

@[expose] public section

section ZMod2SignCharacter

/-- The multiplicative group `Multiplicative (ZMod 2)` of order two is nontrivial. -/
lemma nontrivial_zmod2 : Nontrivial (Multiplicative (ZMod 2)) :=
  inferInstance

/-- Every non-identity element of `Multiplicative (ZMod 2)` equals the generator
`Multiplicative.ofAdd 1`. -/
lemma eq_ofAdd_one_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    g = Multiplicative.ofAdd (1 : ZMod 2) := by
  revert g hg
  decide

namespace SignCharacter

/-- The integer sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and any
non-identity element to `-1`. -/
def zmod2SignInt (g : Multiplicative (ZMod 2)) : ℤ :=
  if g = 1 then 1 else -1

/-- Definitional formula for `SignCharacter.zmod2SignInt`. -/
lemma zmod2SignInt_def (g : Multiplicative (ZMod 2)) :
    zmod2SignInt g = if g = 1 then 1 else -1 :=
  rfl

/-- Evaluating `SignCharacter.zmod2SignInt` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2SignInt_one : zmod2SignInt 1 = 1 :=
  rfl

/-- Evaluating `SignCharacter.zmod2SignInt` at any non-identity element gives `-1`. -/
lemma zmod2SignInt_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2SignInt g = -1 := by
  simp [zmod2SignInt, hg]

/-- Evaluating `SignCharacter.zmod2SignInt` at `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2SignInt_gen : zmod2SignInt (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  rfl

/-- The integer sign character `SignCharacter.zmod2SignInt` is multiplicative. -/
lemma zmod2SignInt_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2SignInt (g₁ * g₂) = zmod2SignInt g₁ * zmod2SignInt g₂ := by
  revert g₁ g₂
  decide

/-- The square of `SignCharacter.zmod2SignInt g` equals `1` for every `g`. -/
@[simp, grind =]
lemma zmod2SignInt_sq (g : Multiplicative (ZMod 2)) :
    zmod2SignInt g ^ 2 = 1 := by
  revert g
  decide

/-- The integer absolute value of `SignCharacter.zmod2SignInt g` equals `1` for every `g`. -/
@[simp, grind =]
lemma abs_zmod2SignInt (g : Multiplicative (ZMod 2)) :
    |zmod2SignInt g| = 1 := by
  revert g
  decide

/-- The integer sign character `SignCharacter.zmod2SignInt` is injective. -/
lemma zmod2SignInt_injective : Function.Injective zmod2SignInt := by
  intro g₁ g₂
  revert g₁ g₂
  decide

end SignCharacter

/-- The real sign character on `Multiplicative (ZMod 2)` sending `1` to `1` and the generator to
`-1`. -/
def zmod2Sign (g : Multiplicative (ZMod 2)) : ℝ :=
  (SignCharacter.zmod2SignInt g : ℝ)

namespace SignCharacter

/-- Definitional coercion formula for `zmod2Sign` in terms of `SignCharacter.zmod2SignInt`. -/
lemma zmod2Sign_def (g : Multiplicative (ZMod 2)) :
    zmod2Sign g = (zmod2SignInt g : ℝ) :=
  rfl

/-- Evaluating `zmod2Sign` at the identity element `1` gives `1`. -/
@[simp, grind =]
lemma zmod2Sign_one : zmod2Sign 1 = 1 := by
  simp [zmod2Sign]

/-- Evaluating `zmod2Sign` at any non-identity element gives `-1`. -/
lemma zmod2Sign_of_ne_one {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    zmod2Sign g = -1 := by
  simp [zmod2Sign, zmod2SignInt_of_ne_one hg]

end SignCharacter

/-- Evaluating `zmod2Sign` at the generator `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp, grind =]
lemma zmod2Sign_gen : zmod2Sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 :=
  SignCharacter.zmod2Sign_of_ne_one (by decide)

/-- The real sign character `zmod2Sign` is multiplicative. -/
lemma zmod2Sign_mul (g₁ g₂ : Multiplicative (ZMod 2)) :
    zmod2Sign (g₁ * g₂) = zmod2Sign g₁ * zmod2Sign g₂ := by
  simp [zmod2Sign, SignCharacter.zmod2SignInt_mul]

/-- The square of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma zmod2Sign_sq (g : Multiplicative (ZMod 2)) :
    zmod2Sign g ^ 2 = 1 := by
  simp [zmod2Sign, ← Int.cast_pow]

/-- The absolute value of `zmod2Sign g` equals `1` for every `g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma abs_zmod2Sign (g : Multiplicative (ZMod 2)) :
    |zmod2Sign g| = 1 := by
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · simp [SignCharacter.zmod2Sign_of_ne_one hg]

/-- The sign indicator map `ℝ → Multiplicative (ZMod 2)` sending nonnegative reals `0 ≤ z` to `1`
and negative reals `z < 0` to the generator `Multiplicative.ofAdd 1`. -/
noncomputable def realSignToZMod2 (z : ℝ) : Multiplicative (ZMod 2) :=
  if 0 ≤ z then 1 else Multiplicative.ofAdd (1 : ZMod 2)

namespace SignCharacter

/-- Definitional formula for `realSignToZMod2`. -/
lemma realSignToZMod2_def (z : ℝ) :
    realSignToZMod2 z = if 0 ≤ z then 1 else Multiplicative.ofAdd (1 : ZMod 2) :=
  rfl

/-- Every value `zmod2Sign g` is nonzero. -/
lemma zmod2Sign_ne_zero (g : Multiplicative (ZMod 2)) :
    zmod2Sign g ≠ 0 :=
  abs_ne_zero.mp (by simp)

/-- For `0 ≤ z`, the real sign indicator `realSignToZMod2 z` equals `1`. -/
@[simp low, grind =]
lemma realSignToZMod2_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    realSignToZMod2 z = 1 := by
  simp [realSignToZMod2, hz]

/-- Evaluating `realSignToZMod2` at `0` gives `1`. -/
@[simp, grind =]
lemma realSignToZMod2_zero : realSignToZMod2 0 = 1 :=
  realSignToZMod2_of_nonneg le_rfl

/-- For `0 < z`, the real sign indicator `realSignToZMod2 z` equals `1`. -/
lemma realSignToZMod2_of_pos {z : ℝ} (hz : 0 < z) :
    realSignToZMod2 z = 1 :=
  realSignToZMod2_of_nonneg hz.le

/-- For `z < 0`, the real sign indicator `realSignToZMod2 z` equals `Multiplicative.ofAdd 1`. -/
@[simp low, grind =]
lemma realSignToZMod2_of_neg {z : ℝ} (hz : z < 0) :
    realSignToZMod2 z = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [realSignToZMod2, hz.not_ge]

/-- When `z ≠ 0`, negating `z` multiplies `realSignToZMod2 z` by `Multiplicative.ofAdd 1`. -/
lemma realSignToZMod2_neg {z : ℝ} (hz : z ≠ 0) :
    realSignToZMod2 (-z) = Multiplicative.ofAdd (1 : ZMod 2) * realSignToZMod2 z := by
  rcases hz.lt_or_gt with hlt | hgt
  · rw [realSignToZMod2_of_neg hlt, realSignToZMod2_of_pos (neg_pos.mpr hlt)]
    decide
  · rw [realSignToZMod2_of_pos hgt, realSignToZMod2_of_neg (neg_neg_of_pos hgt), mul_one]

/-- Multiplying any real number `z` by `zmod2Sign (realSignToZMod2 z)` recovers `|z|`. -/
@[simp, grind =]
lemma zmod2Sign_realSignToZMod2 (z : ℝ) :
    zmod2Sign (realSignToZMod2 z) * z = |z| := by
  rcases le_or_gt 0 z with hz | hz
  · simp [realSignToZMod2_of_nonneg hz, abs_of_nonneg hz]
  · simp [realSignToZMod2_of_neg hz, abs_of_neg hz]

/-- The real sign indicator `realSignToZMod2` is continuous at every nonzero real number `z ≠ 0`. -/
lemma continuousAt_realSignToZMod2 {z : ℝ} (hz : z ≠ 0) :
    ContinuousAt realSignToZMod2 z := by
  rcases hz.lt_or_gt with hneg | hpos
  · refine (continuousAt_const
      (y := Multiplicative.ofAdd (1 : ZMod 2))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hneg] with w hw
    exact realSignToZMod2_of_neg hw
  · refine (continuousAt_const
      (y := (1 : Multiplicative (ZMod 2)))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with w hw
    exact realSignToZMod2_of_pos hw

end SignCharacter

/-- Applying `realSignToZMod2` to `zmod2Sign g` recovers `g` for every
`g : Multiplicative (ZMod 2)`. -/
@[simp, grind =]
lemma realSignToZMod2_zmod2Sign (g : Multiplicative (ZMod 2)) :
    realSignToZMod2 (zmod2Sign g) = g := by
  rcases eq_or_ne g 1 with rfl | hg
  · rw [SignCharacter.zmod2Sign_one]
    exact SignCharacter.realSignToZMod2_of_nonneg zero_le_one
  · rw [eq_ofAdd_one_of_ne_one hg, zmod2Sign_gen]
    exact SignCharacter.realSignToZMod2_of_neg neg_one_lt_zero

/-- The real sign character `zmod2Sign` is injective. -/
lemma zmod2Sign_injective : Function.Injective zmod2Sign :=
  Function.LeftInverse.injective realSignToZMod2_zmod2Sign

/-- For `z ≠ 0`, `realSignToZMod2` is equivariant with respect to real multiplication by
`zmod2Sign g` and left translation on `Multiplicative (ZMod 2)`. -/
lemma realSignToZMod2_zmod2Sign_mul (g : Multiplicative (ZMod 2)) {z : ℝ} (hz : z ≠ 0) :
    realSignToZMod2 (zmod2Sign g * z) = g • realSignToZMod2 z := by
  rcases eq_or_ne g 1 with rfl | hg
  · simp
  · rw [SignCharacter.zmod2Sign_of_ne_one hg, eq_ofAdd_one_of_ne_one hg, neg_one_mul]
    exact SignCharacter.realSignToZMod2_neg hz

export SignCharacter (
  zmod2SignInt
  zmod2SignInt_def
  zmod2SignInt_one
  zmod2SignInt_of_ne_one
  zmod2SignInt_gen
  zmod2SignInt_mul
  zmod2SignInt_sq
  abs_zmod2SignInt
  zmod2SignInt_injective
  zmod2Sign_def
  zmod2Sign_one
  zmod2Sign_of_ne_one
  zmod2Sign_ne_zero
  realSignToZMod2_def
  realSignToZMod2_of_nonneg
  realSignToZMod2_zero
  realSignToZMod2_of_pos
  realSignToZMod2_of_neg
  realSignToZMod2_neg
  zmod2Sign_realSignToZMod2
  continuousAt_realSignToZMod2
)

end ZMod2SignCharacter
