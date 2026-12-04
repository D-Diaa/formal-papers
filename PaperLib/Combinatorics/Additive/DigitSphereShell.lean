module

public import PaperLib.Combinatorics.Additive.ConvexShell.RadixDigitBox
public import PaperLib.Combinatorics.Additive.ConvexShell.EuclideanShellSlice
public import PaperLib.Combinatorics.Additive.ConvexShell.BarycenterVariance
public import PaperLib.Combinatorics.Additive.ConvexShell.CauchyNormExclusion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Base-`B` Digit Sphere Shells, Pigeonhole Radius Selection, and Linear Relation Exclusion

This module synthesizes the four `ConvexShell` pillars—carry-free base-`B` digit boxes
(`RadixDigitBox`), discrete Euclidean sphere foliations and deterministic pigeonhole radius
selection (`EuclideanShellSlice`), division-free barycenter variance rigidity
(`BarycenterVariance`), and discrete Lagrange–Cauchy–Schwarz linear-relation exclusion
(`CauchyNormExclusion`)—into a unified graduate-textbook treatment of Behrend's progression-free
sphere shells (1946) and Ruzsa's convex linear-relation exclusion theory (1993).

## Mathematical overview

1. **Base-`B` digit sphere shells and coordinate bridges (`digitSphereImage`,
   `digitSphereImageNat`, `optimalDigitSphereImage`, `fullBaseSphereImage`,
   `optimalFullBaseSphereImage`)**:
   explicit definitional and cast bridges unifying `rdxDigitBox` with `shellBox`, `rdxNormSq` with
   `shellNormSq`, `baryNormSq`, and `csNormSqInt`, and `csBaseEvalNat` with `rdxEval`; membership
   characterizations; interval enclosures into `Finset.Icc 1 (B ^ d)` and Ruzsa's tightened prefix
   interval `Finset.Icc 1 (m * B ^ (d - 1))`; injectivity and exact shell-cardinality preservation
   for `m ≤ B`; empty shells above `d * (m - 1) ^ 2`; and the pairwise disjoint spherical
   partition of `(rdxDigitBox d m).image (rdxEval B)` of total cardinality `m ^ d`.
2. **Pigeonhole radius selection on `{0, ..., m - 1} ^ d` and `{0, ..., B - 1} ^ d`
   (`subRadixDigitBound`)**:
   integer and real pigeonhole lower bounds on `optimalDigitSphereImage d m B` and
   `optimalFullBaseSphereImage d B`, together with quantitative sub-radix digit selection
   `m = (B - 1) / W + 1` inside `{0, ..., B - 1} ^ d` ensuring `1 ≤ m ≤ B`, `W * (m - 1) < B`,
   `B ≤ W * m`, and `digitSphereImage d m R B ⊆ fullBaseSphereImage d B R`.
3. **Carry-free lifting and strict Cauchy–Schwarz / barycenter exclusion of weighted zero-sum
   linear relations (`IsWeightedZeroSumRel`, `AvoidsDominantZeroSum`, `AvoidsPositiveStar`,
   `IsThreeAPFree`)**:
   master exclusion of `a₁ s₁ + ⋯ + aₖ sₖ = 0` on `digitSphereImage d m R B` for every dimension
   `d` and radius `R` whenever `∑ i, a i = 0`, `rdxPosWeightSum a * (m - 1) < B`, and `a` has a
   single negative or single positive pivot; positive-star exclusion via barycenter sphere
   rigidity; Behrend's three-term arithmetic progression exclusion at `2 * m - 1 ≤ B`; Ruzsa's
   bounded-coefficient star exclusion for `1 ≤ c₁, c₂ ≤ L` under `2 * L * (m - 1) < B`; and
   explicit existential theorems producing rich relation-free subsets of `Finset.Icc 1 (B ^ d)`.
4. **Explicit small-parameter shells and sharpness counterexamples (`l1DigitSphereImage`,
   `lInfDigitSphereImage`)**:
   verified shell enumerations at `(d, m, B) = (2, 3, 5)` and `(3, 3, 5)` (including the six-point
   3-AP-free shell `{8, 12, 28, 36, 52, 56} ⊆ Finset.Icc 1 125`), carry-headroom failure witnesses
   at `(d, m, R, B) = (3, 3, 5, 2)` and `(3, 3, 5, 5)`, non-strictly-convex `ℓ¹` and `ℓ^∞`
   three-term progression counterexamples at carry-free base `B = 5`, and a carry-free balanced
   indefinite four-term Sidon counterexample `s₁ + s₂ - s₃ - s₄ = 0` on `digitSphereImage 4 2 2 B`
   for every `B ≥ 3` demonstrating the necessity of single-pivot sign dominance.

## Main declarations

* `Additive.DigitSphereShell.digitSphereImage`,
  `Additive.DigitSphereShell.digitSphereImageNat`,
  `Additive.DigitSphereShell.optimalDigitSphereImage`,
  `Additive.DigitSphereShell.fullBaseSphereImage`,
  `Additive.DigitSphereShell.optimalFullBaseSphereImage`.
* `Additive.DigitSphereShell.rdxDigitBox_eq_shellBox`,
  `Additive.DigitSphereShell.rdxNormSq_eq_shellNormSq`,
  `Additive.DigitSphereShell.shellNormSq_cast_eq_baryNormSq`,
  `Additive.DigitSphereShell.shellNormSq_cast_eq_csNormSqInt`,
  `Additive.DigitSphereShell.csBaseEvalNat_cast_eq_rdxEval`,
  `Additive.DigitSphereShell.image_cast_digitSphereImageNat`,
  `Additive.DigitSphereShell.digitSphereImage_subset_Icc`,
  `Additive.DigitSphereShell.digitSphereImage_subset_Icc_mul_pow_pred`,
  `Additive.DigitSphereShell.card_digitSphereImage`,
  `Additive.DigitSphereShell.biUnion_digitSphereImage_eq_image_rdxDigitBox`,
  `Additive.DigitSphereShell.sum_card_digitSphereImage`.
* `Additive.DigitSphereShell.pow_le_mul_card_optimalDigitSphereImage`,
  `Additive.DigitSphereShell.real_pigeonhole_card_optimalDigitSphereImage`,
  `Additive.DigitSphereShell.real_pigeonhole_simplified_card_optimalDigitSphereImage`,
  `Additive.DigitSphereShell.pow_le_mul_card_optimalFullBaseSphereImage`,
  `Additive.DigitSphereShell.real_pigeonhole_card_optimalFullBaseSphereImage`,
  `Additive.DigitSphereShell.subRadixDigitBound`,
  `Additive.DigitSphereShell.subRadixDigitBound_properties`.
* `Additive.DigitSphereShell.IsWeightedZeroSumRel`,
  `Additive.DigitSphereShell.AvoidsDominantZeroSum`,
  `Additive.DigitSphereShell.AvoidsPositiveStar`,
  `Additive.DigitSphereShell.IsThreeAPFree`,
  `Additive.DigitSphereShell.avoidsDominantZeroSum_digitSphereImage`,
  `Additive.DigitSphereShell.avoidsPositiveStar_digitSphereImage`,
  `Additive.DigitSphereShell.eq_of_mem_digitSphereImage_three_ap`,
  `Additive.DigitSphereShell.eq_of_mem_digitSphereImage_ruzsa_star`,
  `Additive.DigitSphereShell.exists_rich_zeroSumFree_sphereShell`,
  `Additive.DigitSphereShell.exists_subRadix_ruzsaStarFree_sphereShell`.
* `Additive.DigitSphereShell.digitSphereImage_three_three_five_five_eq`,
  `Additive.DigitSphereShell.carry_headroom_failure_digitSphereImage_two`,
  `Additive.DigitSphereShell.l1DigitSphereImage_two_three_two_five_fails_three_ap`,
  `Additive.DigitSphereShell.lInfDigitSphereImage_two_three_two_five_fails_three_ap`,
  `Additive.DigitSphereShell.indefinite_four_term_rel_on_digitSphereImage`.
-/

@[expose] public section

open Finset
open scoped BigOperators
open Additive.ConvexShell.RadixDigitBox
open Additive.ConvexShell.EuclideanShellSlice
open Additive.ConvexShell.BarycenterVariance
open Additive.ConvexShell.CauchyNormExclusion

namespace Additive.DigitSphereShell

/-! ### 1. Base-`B` Digit Sphere Shells and Coordinate Bridges -/

section CoordinateBridgesAndShells

/-- Exact equality identifying `rdxDigitBox d m` from `RadixDigitBox` with `shellBox d m` from
`EuclideanShellSlice`. -/
theorem rdxDigitBox_eq_shellBox (d m : ℕ) :
    rdxDigitBox d m = shellBox d m := rfl

/-- Exact equality identifying `rdxNormSq v` from `RadixDigitBox` with `shellNormSq v` from
`EuclideanShellSlice`. -/
theorem rdxNormSq_eq_shellNormSq {d : ℕ} (v : Fin d → ℕ) :
    rdxNormSq v = shellNormSq v := rfl

/-- Integer cast bridge identifying `(shellNormSq v : ℤ)` with `baryNormSq (natToIntVec v)` from
`BarycenterVariance`. -/
theorem shellNormSq_cast_eq_baryNormSq {d : ℕ} (v : Fin d → ℕ) :
    (shellNormSq v : ℤ) = baryNormSq (natToIntVec v) := by
  rw [baryNormSq_natToIntVec, shellNormSq_def]

/-- Integer cast bridge identifying `(shellNormSq v : ℤ)` with `csNormSqInt (natToIntVec v)` from
`CauchyNormExclusion`. -/
theorem shellNormSq_cast_eq_csNormSqInt {d : ℕ} (v : Fin d → ℕ) :
    (shellNormSq v : ℤ) = csNormSqInt (natToIntVec v) := by
  rw [shellNormSq_def, csNormSqInt_def]
  simp [natToIntVec_apply]

/-- Quadratic-form bridge identifying `baryNormSq` and `csNormSqInt` on every integer lattice
vector `x : Fin d → ℤ`. -/
theorem baryNormSq_eq_csNormSqInt {d : ℕ} (x : Fin d → ℤ) :
    baryNormSq x = csNormSqInt x := rfl

/-- Inner-product bridge identifying `baryInner` and `csDotInt` on `Fin d → ℤ`. -/
theorem baryInner_eq_csDotInt {d : ℕ} (x y : Fin d → ℤ) :
    baryInner x y = csDotInt x y := rfl

/-- Base-`B` evaluation bridge identifying the integer cast of `csBaseEvalNat B v` from
`CauchyNormExclusion` with `rdxEval B v` from `RadixDigitBox`. -/
@[scoped simp]
theorem csBaseEvalNat_cast_eq_rdxEval {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    (csBaseEvalNat B v : ℤ) = rdxEval B v := by
  rw [csBaseEvalNat_def, rdxEval_def, rdxEvalHom_def]
  push_cast
  rfl

/-- Natural-number evaluation bridge expressing `csBaseEvalNat B v` as `1 + rdxEvalNat B v`. -/
theorem csBaseEvalNat_eq_one_add_rdxEvalNat {d : ℕ} (B : ℕ) (v : Fin d → ℕ) :
    csBaseEvalNat B v = 1 + rdxEvalNat B v := by
  rw [csBaseEvalNat_def, rdxEvalNat_def]

/-- The `ℤ`-valued base-`B` digit sphere shell `(shellSlice d m R).image (rdxEval B)` inside
`{1, ..., B ^ d}` associated with dimension `d`, digit bound `m`, squared radius `R`, and base
`B`. -/
def digitSphereImage (d m R B : ℕ) : Finset ℤ :=
  (shellSlice d m R).image (rdxEval B)

/-- The `ℕ`-valued base-`B` digit sphere shell `(shellSlice d m R).image (csBaseEvalNat B)`. -/
def digitSphereImageNat (d m R B : ℕ) : Finset ℕ :=
  (shellSlice d m R).image (csBaseEvalNat B)

/-- The base-`B` digit sphere shell `digitSphereImage d m (optimalShellRadius d m) B` at the
canonical pigeonhole-optimal squared radius `optimalShellRadius d m`. -/
def optimalDigitSphereImage (d m B : ℕ) : Finset ℤ :=
  digitSphereImage d m (optimalShellRadius d m) B

/-- The full-radix base-`B` digit sphere shell `digitSphereImage d B R B` cut out from the full
base-`B` digit cube `{0, ..., B - 1} ^ d` (`m = B`). -/
def fullBaseSphereImage (d B R : ℕ) : Finset ℤ :=
  digitSphereImage d B R B

/-- The optimal full-radix base-`B` digit sphere shell `optimalDigitSphereImage d B B` on
`{0, ..., B - 1} ^ d`. -/
def optimalFullBaseSphereImage (d B : ℕ) : Finset ℤ :=
  optimalDigitSphereImage d B B

/-- Definitional unfolding of `digitSphereImage`. -/
theorem digitSphereImage_def (d m R B : ℕ) :
    digitSphereImage d m R B = (shellSlice d m R).image (rdxEval B) := rfl

/-- Definitional unfolding of `digitSphereImageNat`. -/
theorem digitSphereImageNat_def (d m R B : ℕ) :
    digitSphereImageNat d m R B = (shellSlice d m R).image (csBaseEvalNat B) := rfl

/-- Definitional unfolding of `optimalDigitSphereImage`. -/
theorem optimalDigitSphereImage_def (d m B : ℕ) :
    optimalDigitSphereImage d m B = digitSphereImage d m (optimalShellRadius d m) B := rfl

/-- Definitional unfolding of `fullBaseSphereImage`. -/
theorem fullBaseSphereImage_def (d B R : ℕ) :
    fullBaseSphereImage d B R = digitSphereImage d B R B := rfl

/-- Definitional unfolding of `optimalFullBaseSphereImage`. -/
theorem optimalFullBaseSphereImage_def (d B : ℕ) :
    optimalFullBaseSphereImage d B = optimalDigitSphereImage d B B := rfl

/-- Membership characterization of `digitSphereImage d m R B`. -/
@[scoped simp] theorem mem_digitSphereImage {d m R B : ℕ} {s : ℤ} :
    s ∈ digitSphereImage d m R B ↔ ∃ v ∈ shellSlice d m R, rdxEval B v = s := Finset.mem_image

/-- Membership characterization of `digitSphereImageNat d m R B`. -/
@[scoped simp] theorem mem_digitSphereImageNat {d m R B : ℕ} {n : ℕ} :
    n ∈ digitSphereImageNat d m R B ↔ ∃ v ∈ shellSlice d m R, csBaseEvalNat B v = n :=
  Finset.mem_image

/-- Membership characterization of `optimalDigitSphereImage d m B` via `optimalShellSlice d m`. -/
@[scoped simp] theorem mem_optimalDigitSphereImage {d m B : ℕ} {s : ℤ} :
    s ∈ optimalDigitSphereImage d m B ↔ ∃ v ∈ optimalShellSlice d m, rdxEval B v = s := by
  rw [optimalDigitSphereImage_def, optimalShellSlice_def, mem_digitSphereImage]

/-- Membership characterization of `fullBaseSphereImage d B R`. -/
@[scoped simp] theorem mem_fullBaseSphereImage {d B R : ℕ} {s : ℤ} :
    s ∈ fullBaseSphereImage d B R ↔ ∃ v ∈ shellSlice d B R, rdxEval B v = s := Finset.mem_image

/-- Membership characterization of `optimalFullBaseSphereImage d B`. -/
@[scoped simp] theorem mem_optimalFullBaseSphereImage {d B : ℕ} {s : ℤ} :
    s ∈ optimalFullBaseSphereImage d B ↔ ∃ v ∈ optimalShellSlice d B, rdxEval B v = s := by
  rw [optimalFullBaseSphereImage_def, mem_optimalDigitSphereImage]

/-- Casting `digitSphereImageNat d m R B` from `ℕ` to `ℤ` recovers `digitSphereImage d m R B`. -/
@[scoped simp]
theorem image_cast_digitSphereImageNat (d m R B : ℕ) :
    (digitSphereImageNat d m R B).image Nat.cast = digitSphereImage d m R B := by
  rw [digitSphereImageNat_def, digitSphereImage_def, Finset.image_image]
  exact Finset.image_congr fun v _ ↦ csBaseEvalNat_cast_eq_rdxEval B v

/-- `digitSphereImageNat d m R B` and `digitSphereImage d m R B` always have equal cardinality. -/
theorem card_digitSphereImageNat_eq (d m R B : ℕ) :
    #(digitSphereImageNat d m R B) = #(digitSphereImage d m R B) := by
  rw [← image_cast_digitSphereImageNat, Finset.card_image_of_injective _ Nat.cast_injective]

/-- Monotonicity of `digitSphereImage d m R B` with respect to the digit bound `m`. -/
theorem digitSphereImage_mono_digit {d m₁ m₂ R B : ℕ} (hm : m₁ ≤ m₂) :
    digitSphereImage d m₁ R B ⊆ digitSphereImage d m₂ R B :=
  Finset.image_subset_image (shellSlice_mono hm)

/-- Monotonicity of `digitSphereImageNat d m R B` with respect to the digit bound `m`. -/
theorem digitSphereImageNat_mono_digit {d m₁ m₂ R B : ℕ} (hm : m₁ ≤ m₂) :
    digitSphereImageNat d m₁ R B ⊆ digitSphereImageNat d m₂ R B :=
  Finset.image_subset_image (shellSlice_mono hm)

/-- Whenever `m ≤ B`, the sub-radix sphere shell `digitSphereImage d m R B` is contained in the
full-radix sphere shell `fullBaseSphereImage d B R` at the same squared radius `R`. -/
theorem digitSphereImage_subset_fullBaseSphereImage {d m R B : ℕ} (hmB : m ≤ B) :
    digitSphereImage d m R B ⊆ fullBaseSphereImage d B R :=
  digitSphereImage_mono_digit hmB

/-- Every `digitSphereImage d m R B` is contained in `(rdxDigitBox d m).image (rdxEval B)`. -/
theorem digitSphereImage_subset_image_rdxDigitBox (d m R B : ℕ) :
    digitSphereImage d m R B ⊆ (rdxDigitBox d m).image (rdxEval B) := by
  rw [digitSphereImage_def, rdxDigitBox_eq_shellBox]
  exact Finset.image_subset_image (shellSlice_subset_shellBox d m R)

/-- **Interval Enclosure in `ℤ`**: whenever `m ≤ B`, `digitSphereImage d m R B` lies inside
`Finset.Icc 1 ((B : ℤ) ^ d)`. -/
theorem digitSphereImage_subset_Icc {d m R B : ℕ} (hmB : m ≤ B) :
    digitSphereImage d m R B ⊆ Finset.Icc 1 ((B : ℤ) ^ d) := by
  have hsub : shellSlice d m R ⊆ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R
  exact (image_rdxEval_subset_Icc_and_card hmB hsub).1

/-- **Interval Enclosure in `ℕ`**: whenever `m ≤ B`, `digitSphereImageNat d m R B` lies inside
`Finset.Icc 1 (B ^ d)`. -/
theorem digitSphereImageNat_subset_Icc {d m R B : ℕ} (hmB : m ≤ B) :
    digitSphereImageNat d m R B ⊆ Finset.Icc 1 (B ^ d) := by
  intro n hn
  obtain ⟨v, hv, rfl⟩ := mem_digitSphereImageNat.mp hn
  have hv_box : v ∈ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R hv
  have hmemZ := rdxEval_mem_Icc hmB hv_box
  rw [← csBaseEvalNat_cast_eq_rdxEval, Finset.mem_Icc] at hmemZ
  have h1 : 1 ≤ csBaseEvalNat B v := by exact_mod_cast hmemZ.1
  have h2 : csBaseEvalNat B v ≤ B ^ d := by
    have hpow : ((B : ℤ) ^ d) = ((B ^ d : ℕ) : ℤ) := by
      push_cast
      rfl
    exact Nat.cast_le.mp (hmemZ.2.trans_eq hpow)
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

/-- **Tightened Ruzsa Interval Enclosure in `ℤ`**: for `1 ≤ d` and `m ≤ B`,
`digitSphereImage d m R B ⊆ Finset.Icc 1 ((m : ℤ) * (B : ℤ) ^ (d - 1))`. -/
theorem digitSphereImage_subset_Icc_mul_pow_pred {d m R B : ℕ} (hd : 1 ≤ d) (hmB : m ≤ B) :
    digitSphereImage d m R B ⊆ Finset.Icc 1 ((m : ℤ) * (B : ℤ) ^ (d - 1)) := by
  intro s hs
  obtain ⟨v, hv, rfl⟩ := mem_digitSphereImage.mp hs
  have hv_box : v ∈ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R hv
  exact Finset.mem_Icc.mpr ⟨one_le_rdxEval B v, rdxEval_le_mul_pow_pred hd hmB hv_box⟩

/-- **Tightened Ruzsa Interval Enclosure in `ℕ`**: for `1 ≤ d` and `m ≤ B`,
`digitSphereImageNat d m R B ⊆ Finset.Icc 1 (m * B ^ (d - 1))`. -/
theorem digitSphereImageNat_subset_Icc_mul_pow_pred {d m R B : ℕ} (hd : 1 ≤ d) (hmB : m ≤ B) :
    digitSphereImageNat d m R B ⊆ Finset.Icc 1 (m * B ^ (d - 1)) := by
  intro n hn
  obtain ⟨v, hv, rfl⟩ := mem_digitSphereImageNat.mp hn
  have hv_box : v ∈ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R hv
  have hupZ : (csBaseEvalNat B v : ℤ) ≤ ((m * B ^ (d - 1) : ℕ) : ℤ) := by
    rw [csBaseEvalNat_cast_eq_rdxEval]
    refine (rdxEval_le_mul_pow_pred hd hmB hv_box).trans_eq ?_
    push_cast
    rfl
  exact Finset.mem_Icc.mpr ⟨one_le_csBaseEvalNat B v, Nat.cast_le.mp hupZ⟩

/-- **Shell Cardinality Preservation (`ℤ`)**: when `m ≤ B`, carry-free base-`B` evaluation is
injective on `shellSlice d m R`, so `#(digitSphereImage d m R B) = #(shellSlice d m R)`. -/
theorem card_digitSphereImage {d m R B : ℕ} (hmB : m ≤ B) :
    #(digitSphereImage d m R B) = #(shellSlice d m R) := by
  have hsub : shellSlice d m R ⊆ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R
  exact (image_rdxEval_subset_Icc_and_card hmB hsub).2

/-- **Shell Cardinality Preservation (`ℕ`)**: when `m ≤ B`,
`#(digitSphereImageNat d m R B) = #(shellSlice d m R)`. -/
theorem card_digitSphereImageNat {d m R B : ℕ} (hmB : m ≤ B) :
    #(digitSphereImageNat d m R B) = #(shellSlice d m R) := by
  rw [card_digitSphereImageNat_eq, card_digitSphereImage hmB]

/-- **Optimal Shell Cardinality Preservation**: when `m ≤ B`,
`#(optimalDigitSphereImage d m B) = #(optimalShellSlice d m)`. -/
theorem card_optimalDigitSphereImage {d m B : ℕ} (hmB : m ≤ B) :
    #(optimalDigitSphereImage d m B) = #(optimalShellSlice d m) := by
  rw [optimalDigitSphereImage_def, optimalShellSlice_def, card_digitSphereImage hmB]

/-- Full-radix sphere shells preserve cardinality unconditionally (`m = B`). -/
@[scoped simp]
theorem card_fullBaseSphereImage (d B R : ℕ) :
    #(fullBaseSphereImage d B R) = #(shellSlice d B R) :=
  card_digitSphereImage le_rfl

/-- Optimal full-radix sphere shells preserve cardinality unconditionally (`m = B`). -/
@[scoped simp]
theorem card_optimalFullBaseSphereImage (d B : ℕ) :
    #(optimalFullBaseSphereImage d B) = #(optimalShellSlice d B) :=
  card_optimalDigitSphereImage le_rfl

/-- Above `d * (m - 1) ^ 2`, every digit sphere shell `digitSphereImage d m R B` is empty. -/
theorem digitSphereImage_eq_empty_of_gt {d m R B : ℕ} (hR : d * (m - 1) ^ 2 < R) :
    digitSphereImage d m R B = ∅ := by
  have hmax : maxShellRadius d m < R := by
    rwa [maxShellRadius_def]
  rw [digitSphereImage_def, shellSlice_eq_empty_of_gt hmax, Finset.image_empty]

/-- At squared radius `R = 0` with `1 ≤ m`, `digitSphereImage d m 0 B` is the singleton `{1}`. -/
@[scoped simp]
theorem digitSphereImage_zero_radius {d m B : ℕ} (hm : 1 ≤ m) :
    digitSphereImage d m 0 B = {1} := by
  rw [digitSphereImage_def, shellSlice_zero_radius hm, Finset.image_singleton, rdxEval_zero_vec]

/-- At `R = maxShellRadius d m` with `1 ≤ m`, `digitSphereImage d m (maxShellRadius d m) B` is the
singleton `{rdxEval B (rdxMaxCorner d m)}`. -/
theorem digitSphereImage_maxShellRadius {d m B : ℕ} (hm : 1 ≤ m) :
    digitSphereImage d m (maxShellRadius d m) B = {rdxEval B (rdxMaxCorner d m)} := by
  have hcorner : (fun _ : Fin d ↦ m - 1) = rdxMaxCorner d m :=
    funext fun j ↦ (rdxMaxCorner_apply d m j).symm
  rw [digitSphereImage_def, shellSlice_maxShellRadius hm, hcorner, Finset.image_singleton]

/-- **Spherical Foliation of the Base-`B` Digit Box Image**: the union of `digitSphereImage d m R B`
over `R ∈ Finset.range (maxShellRadius d m + 1)` equals `(rdxDigitBox d m).image (rdxEval B)`. -/
theorem biUnion_digitSphereImage_eq_image_rdxDigitBox (d m B : ℕ) :
    (Finset.range (maxShellRadius d m + 1)).biUnion (fun R ↦ digitSphereImage d m R B) =
      (rdxDigitBox d m).image (rdxEval B) := by
  ext s
  simp only [Finset.mem_biUnion, mem_digitSphereImage, Finset.mem_image,
    ← biUnion_shellSlice_eq_shellBox, rdxDigitBox_eq_shellBox]
  exact ⟨fun ⟨R, hR, v, hv, hvs⟩ ↦ ⟨v, ⟨R, hR, hv⟩, hvs⟩,
    fun ⟨v, ⟨R, hR, hv⟩, hvs⟩ ↦ ⟨R, hR, v, hv, hvs⟩⟩

/-- **Disjointness of Base-`B` Digit Sphere Shells**: when `m ≤ B`, distinct squared radii
`R₁ ≠ R₂` produce disjoint integer subsets `digitSphereImage d m R₁ B` and
`digitSphereImage d m R₂ B`. -/
theorem disjoint_digitSphereImage {d m R₁ R₂ B : ℕ} (hmB : m ≤ B) (hR : R₁ ≠ R₂) :
    Disjoint (digitSphereImage d m R₁ B) (digitSphereImage d m R₂ B) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  obtain ⟨u, hu, rfl⟩ := mem_digitSphereImage.mp hs₁
  obtain ⟨v, hv, hv_eq⟩ := mem_digitSphereImage.mp hs₂
  have hu_box : u ∈ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R₁ hu
  have hv_box : v ∈ rdxDigitBox d m := by
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R₂ hv
  have huv : u = v := injOn_rdxEval hmB hu_box hv_box hv_eq.symm
  exact Finset.disjoint_left.mp (disjoint_shellSlice hR) hu (huv ▸ hv)

/-- Pairwise disjointness of `R ↦ digitSphereImage d m R B` on any index set `I : Set ℕ` when
`m ≤ B`. -/
theorem pairwiseDisjoint_digitSphereImage {d m B : ℕ} (hmB : m ≤ B) (I : Set ℕ) :
    I.PairwiseDisjoint (fun R ↦ digitSphereImage d m R B) :=
  fun _ _ _ _ hne ↦ disjoint_digitSphereImage hmB hne

/-- **Exact Cardinality Partition Identity**: when `m ≤ B`, the cardinalities of
`digitSphereImage d m R B` over `0 ≤ R ≤ maxShellRadius d m` sum to `m ^ d`. -/
theorem sum_card_digitSphereImage {d m B : ℕ} (hmB : m ≤ B) :
    ∑ R ∈ Finset.range (maxShellRadius d m + 1), #(digitSphereImage d m R B) = m ^ d := by
  calc
    ∑ R ∈ Finset.range (maxShellRadius d m + 1), #(digitSphereImage d m R B)
      = ∑ R ∈ Finset.range (maxShellRadius d m + 1), #(shellSlice d m R) :=
        Finset.sum_congr rfl fun R _ ↦ card_digitSphereImage hmB
    _ = m ^ d := sum_card_shellSlice d m

end CoordinateBridgesAndShells

/-! ### 2. Pigeonhole Radius Selection on `{0, ..., m - 1} ^ d` and `{0, ..., B - 1} ^ d` -/

section PigeonholeRadiusSelection

/-- Explicit bound `optimalShellRadius d m ≤ d * (m - 1) ^ 2` on the canonical optimal squared
radius. -/
theorem optimalShellRadius_le_mul_sq_sub_one (d m : ℕ) :
    optimalShellRadius d m ≤ d * (m - 1) ^ 2 := by
  rw [← maxShellRadius_def]
  exact optimalShellRadius_le_maxShellRadius d m

/-- Global optimality of `optimalDigitSphereImage d m B` among all radii `R : ℕ` when `m ≤ B`. -/
theorem card_digitSphereImage_le_optimal {d m R B : ℕ} (hmB : m ≤ B) :
    #(digitSphereImage d m R B) ≤ #(optimalDigitSphereImage d m B) := by
  rw [card_digitSphereImage hmB, card_optimalDigitSphereImage hmB]
  exact card_shellSlice_le_optimal d m R

/-- Interval enclosure `optimalDigitSphereImage d m B ⊆ Finset.Icc 1 ((B : ℤ) ^ d)` when
`m ≤ B`. -/
theorem optimalDigitSphereImage_subset_Icc {d m B : ℕ} (hmB : m ≤ B) :
    optimalDigitSphereImage d m B ⊆ Finset.Icc 1 ((B : ℤ) ^ d) :=
  digitSphereImage_subset_Icc hmB

/-- Tightened Ruzsa interval enclosure for `optimalDigitSphereImage d m B` when `1 ≤ d` and
`m ≤ B`. -/
theorem optimalDigitSphereImage_subset_Icc_mul_pow_pred {d m B : ℕ} (hd : 1 ≤ d) (hmB : m ≤ B) :
    optimalDigitSphereImage d m B ⊆ Finset.Icc 1 ((m : ℤ) * (B : ℤ) ^ (d - 1)) :=
  digitSphereImage_subset_Icc_mul_pow_pred hd hmB

/-- Whenever `1 ≤ m`, `optimalDigitSphereImage d m B` is nonempty. -/
theorem optimalDigitSphereImage_nonempty {d m B : ℕ} (hm : 1 ≤ m) :
    (optimalDigitSphereImage d m B).Nonempty := by
  rw [optimalDigitSphereImage_def, digitSphereImage_def, ← optimalShellSlice_def]
  exact (optimalShellSlice_nonempty hm).image (rdxEval B)

/-- Whenever `1 ≤ m`, `1 ≤ #(optimalDigitSphereImage d m B)`. -/
theorem one_le_card_optimalDigitSphereImage {d m B : ℕ} (hm : 1 ≤ m) :
    1 ≤ #(optimalDigitSphereImage d m B) :=
  Finset.card_pos.mpr (optimalDigitSphereImage_nonempty hm)

/-- Whenever `2 ≤ d`, `2 ≤ m`, and `m ≤ B`, `optimalDigitSphereImage d m B` contains at least two
distinct integers. -/
theorem two_le_card_optimalDigitSphereImage {d m B : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) (hmB : m ≤ B) :
    2 ≤ #(optimalDigitSphereImage d m B) := by
  rw [card_optimalDigitSphereImage hmB]
  exact two_le_card_optimalShellSlice hd hm

/-- **Integer Pigeonhole Lower Bound on `optimalDigitSphereImage`**: whenever `m ≤ B`,
`m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #(optimalDigitSphereImage d m B)`. -/
theorem pow_le_mul_card_optimalDigitSphereImage {d m B : ℕ} (hmB : m ≤ B) :
    m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #(optimalDigitSphereImage d m B) := by
  rw [← maxShellRadius_def, card_optimalDigitSphereImage hmB]
  exact pow_le_succ_maxShellRadius_mul_card_optimalShellSlice d m

/-- **Exact Real Pigeonhole Lower Bound on `optimalDigitSphereImage`**: for `1 ≤ m` and `m ≤ B`,
`(m : ℝ) ^ d / ((d : ℝ) * ((m : ℝ) - 1) ^ 2 + 1) ≤ (#(optimalDigitSphereImage d m B) : ℝ)`. -/
theorem real_pigeonhole_card_optimalDigitSphereImage {d m B : ℕ} (hm : 1 ≤ m) (hmB : m ≤ B) :
    (m : ℝ) ^ d / ((d : ℝ) * ((m : ℝ) - 1) ^ 2 + 1) ≤
      (#(optimalDigitSphereImage d m B) : ℝ) := by
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  have hmax_cast : (maxShellRadius d m : ℝ) = (d : ℝ) * ((m : ℝ) - 1) ^ 2 := by
    rw [maxShellRadius_def]
    push_cast
    rw [hm_cast]
  rw [← hmax_cast, card_optimalDigitSphereImage hmB]
  exact div_succ_maxShellRadius_le_card_optimalShellSlice d m

/-- **Simplified Real Pigeonhole Bound on `optimalDigitSphereImage`**: whenever `m ≤ B`,
`(m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2 + 1) ≤ (#(optimalDigitSphereImage d m B) : ℝ)`. -/
theorem real_pigeonhole_simplified_card_optimalDigitSphereImage {d m B : ℕ} (hmB : m ≤ B) :
    (m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2 + 1) ≤ (#(optimalDigitSphereImage d m B) : ℝ) := by
  have hmax_le_nat : maxShellRadius d m ≤ d * m ^ 2 := by
    rw [maxShellRadius_def]
    exact Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)
  have hmax_le_real : (maxShellRadius d m : ℝ) + 1 ≤ (d : ℝ) * (m : ℝ) ^ 2 + 1 := by
    have hcast : (maxShellRadius d m : ℝ) ≤ ((d * m ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hmax_le_nat
    push_cast at hcast
    linarith
  have hpos : (0 : ℝ) < (maxShellRadius d m : ℝ) + 1 := by positivity
  have hpow_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ d := by positivity
  calc
    (m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2 + 1)
      ≤ (m : ℝ) ^ d / ((maxShellRadius d m : ℝ) + 1) :=
        div_le_div_of_nonneg_left hpow_nonneg hpos hmax_le_real
    _ ≤ (#(optimalShellSlice d m) : ℝ) :=
        div_succ_maxShellRadius_le_card_optimalShellSlice d m
    _ = (#(optimalDigitSphereImage d m B) : ℝ) := by
        rw [card_optimalDigitSphereImage hmB]

/-- Strict cancelled Behrend lower bound on `optimalDigitSphereImage` when `2 ≤ d`, `2 ≤ m`, and
`m ≤ B`: `((m : ℝ) ^ (d - 2)) / (d : ℝ) < (#(optimalDigitSphereImage d m B) : ℝ)`. -/
theorem pow_sub_two_div_lt_card_optimalDigitSphereImage {d m B : ℕ}
    (hd : 2 ≤ d) (hm : 2 ≤ m) (hmB : m ≤ B) :
    ((m : ℝ) ^ (d - 2)) / (d : ℝ) < (#(optimalDigitSphereImage d m B) : ℝ) := by
  rw [card_optimalDigitSphereImage hmB]
  exact pow_sub_two_div_lt_card_optimalShellSlice hd hm

/-- Interval enclosure `optimalFullBaseSphereImage d B ⊆ Finset.Icc 1 ((B : ℤ) ^ d)` for the full
base-`B` digit cube `{0, ..., B - 1} ^ d`. -/
theorem optimalFullBaseSphereImage_subset_Icc (d B : ℕ) :
    optimalFullBaseSphereImage d B ⊆ Finset.Icc 1 ((B : ℤ) ^ d) :=
  optimalDigitSphereImage_subset_Icc le_rfl

/-- Whenever `1 ≤ B`, `optimalFullBaseSphereImage d B` is nonempty. -/
theorem optimalFullBaseSphereImage_nonempty {d B : ℕ} (hB : 1 ≤ B) :
    (optimalFullBaseSphereImage d B).Nonempty :=
  optimalDigitSphereImage_nonempty hB

/-- **Full-Radix Integer Pigeonhole Bound**: for all `d, B : ℕ`,
`B ^ d ≤ (d * (B - 1) ^ 2 + 1) * #(optimalFullBaseSphereImage d B)`. -/
theorem pow_le_mul_card_optimalFullBaseSphereImage (d B : ℕ) :
    B ^ d ≤ (d * (B - 1) ^ 2 + 1) * #(optimalFullBaseSphereImage d B) :=
  pow_le_mul_card_optimalDigitSphereImage le_rfl

/-- **Full-Radix Exact Real Pigeonhole Bound**: whenever `1 ≤ B`,
`(B : ℝ) ^ d / ((d : ℝ) * ((B : ℝ) - 1) ^ 2 + 1) ≤ (#(optimalFullBaseSphereImage d B) : ℝ)`. -/
theorem real_pigeonhole_card_optimalFullBaseSphereImage {d B : ℕ} (hB : 1 ≤ B) :
    (B : ℝ) ^ d / ((d : ℝ) * ((B : ℝ) - 1) ^ 2 + 1) ≤
      (#(optimalFullBaseSphereImage d B) : ℝ) :=
  real_pigeonhole_card_optimalDigitSphereImage hB le_rfl

/-- **Full-Radix Simplified Real Pigeonhole Bound**: for all `d, B : ℕ`,
`(B : ℝ) ^ d / ((d : ℝ) * (B : ℝ) ^ 2 + 1) ≤ (#(optimalFullBaseSphereImage d B) : ℝ)`. -/
theorem real_pigeonhole_simplified_card_optimalFullBaseSphereImage (d B : ℕ) :
    (B : ℝ) ^ d / ((d : ℝ) * (B : ℝ) ^ 2 + 1) ≤ (#(optimalFullBaseSphereImage d B) : ℝ) :=
  real_pigeonhole_simplified_card_optimalDigitSphereImage le_rfl

/-- Maximal carry-free sub-radix digit bound `m = (B - 1) / W + 1` inside `{0, ..., B - 1}`
associated with a positive weight multiplier `W`. -/
def subRadixDigitBound (B W : ℕ) : ℕ :=
  (B - 1) / W + 1

/-- Definitional unfolding of `subRadixDigitBound`. -/
theorem subRadixDigitBound_def (B W : ℕ) :
    subRadixDigitBound B W = (B - 1) / W + 1 := rfl

/-- Fundamental arithmetic properties of `subRadixDigitBound B W`: for `1 ≤ W` and `W + 1 ≤ B`,
`m = subRadixDigitBound B W` satisfies `2 ≤ m`, `m ≤ B`, `W * (m - 1) < B`, and `B ≤ W * m`. -/
theorem subRadixDigitBound_properties {B W : ℕ} (hW : 1 ≤ W) (hBW : W + 1 ≤ B) :
    2 ≤ subRadixDigitBound B W ∧
      subRadixDigitBound B W ≤ B ∧
      W * (subRadixDigitBound B W - 1) < B ∧
      B ≤ W * subRadixDigitBound B W := by
  rw [subRadixDigitBound_def, Nat.add_sub_cancel]
  have hdiv_ge_one : 1 ≤ (B - 1) / W := (Nat.le_div_iff_mul_le hW).mpr (by omega)
  have hdiv_le : (B - 1) / W ≤ B - 1 := Nat.div_le_self (B - 1) W
  have hmul_le : W * ((B - 1) / W) ≤ B - 1 := Nat.mul_div_le (B - 1) W
  have hlt_succ : B - 1 < W * ((B - 1) / W + 1) := Nat.lt_mul_div_succ (B - 1) hW
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Sub-radix inclusion and pigeonhole lower bound inside `fullBaseSphereImage`: for `1 ≤ W` and
`W + 1 ≤ B`, setting `m = subRadixDigitBound B W` embeds `optimalDigitSphereImage d m B` into
`fullBaseSphereImage d B (optimalShellRadius d m) ⊆ Finset.Icc 1 ((B : ℤ) ^ d)` with
`B ^ d ≤ W ^ d * ((d * (m - 1) ^ 2 + 1) * #(optimalDigitSphereImage d m B))`. -/
theorem subRadix_optimalDigitSphereImage_in_fullBase {d B W : ℕ}
    (hW : 1 ≤ W) (hBW : W + 1 ≤ B) :
    optimalDigitSphereImage d (subRadixDigitBound B W) B ⊆
        fullBaseSphereImage d B (optimalShellRadius d (subRadixDigitBound B W)) ∧
      fullBaseSphereImage d B (optimalShellRadius d (subRadixDigitBound B W)) ⊆
        Finset.Icc 1 ((B : ℤ) ^ d) ∧
      B ^ d ≤
        W ^ d * ((d * (subRadixDigitBound B W - 1) ^ 2 + 1) *
          #(optimalDigitSphereImage d (subRadixDigitBound B W) B)) := by
  obtain ⟨_, hmB, _, hB_le⟩ := subRadixDigitBound_properties hW hBW
  refine ⟨digitSphereImage_subset_fullBaseSphereImage hmB, digitSphereImage_subset_Icc le_rfl, ?_⟩
  calc
    B ^ d ≤ (W * subRadixDigitBound B W) ^ d := Nat.pow_le_pow_left hB_le d
    _ = W ^ d * (subRadixDigitBound B W) ^ d := Nat.mul_pow W (subRadixDigitBound B W) d
    _ ≤ W ^ d * ((d * (subRadixDigitBound B W - 1) ^ 2 + 1) *
          #(optimalDigitSphereImage d (subRadixDigitBound B W) B)) :=
        Nat.mul_le_mul_left (W ^ d) (pow_le_mul_card_optimalDigitSphereImage hmB)

end PigeonholeRadiusSelection

/-! ### 3. Carry-Free Lifting and Strict Cauchy–Schwarz / Parallelogram Exclusion -/

section WeightedLinearExclusion

/-- Scalar homogeneous weighted linear relation `∑ i : Fin k, a i * s i = 0` over `ℤ`. -/
def IsWeightedZeroSumRel {k : ℕ} (a : Fin k → ℤ) (s : Fin k → ℤ) : Prop :=
  ∑ i : Fin k, a i * s i = 0

/-- Exclusion predicate asserting that every tuple `s : Fin k → ℤ` in `S` satisfying
`IsWeightedZeroSumRel a s` collapses on the support of `a` to the pivot entry `s i₀`
(`∀ i, a i ≠ 0 → s i = s i₀`). -/
def AvoidsDominantZeroSum {k : ℕ} (a : Fin k → ℤ) (i₀ : Fin k) (S : Finset ℤ) : Prop :=
  ∀ s : Fin k → ℤ, (∀ i, s i ∈ S) → IsWeightedZeroSumRel a s → ∀ i, a i ≠ 0 → s i = s i₀

/-- Positive-star exclusion predicate asserting that every `c`-weighted convex relation
`∑ i : Fin r, c i * s i = (∑ i : Fin r, c i) * s₀` among elements `s i, s₀ ∈ S` is trivial
(`∀ i, s i = s₀`). -/
def AvoidsPositiveStar {r : ℕ} (c : Fin r → ℤ) (S : Finset ℤ) : Prop :=
  ∀ (s : Fin r → ℤ) (s₀ : ℤ), (∀ i, s i ∈ S) → s₀ ∈ S →
    ∑ i : Fin r, c i * s i = (∑ i : Fin r, c i) * s₀ → ∀ i, s i = s₀

/-- Classical progression-freeness predicate asserting that `S : Finset ℤ` contains no nontrivial
three-term arithmetic progressions (`s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃`). -/
def IsThreeAPFree (S : Finset ℤ) : Prop :=
  ∀ s₁ s₂ s₃ : ℤ, s₁ ∈ S → s₂ ∈ S → s₃ ∈ S → s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃

/-- Definitional unfolding of `IsWeightedZeroSumRel`. -/
theorem isWeightedZeroSumRel_def {k : ℕ} (a s : Fin k → ℤ) :
    IsWeightedZeroSumRel a s = (∑ i : Fin k, a i * s i = 0) := rfl

/-- Definitional unfolding of `AvoidsDominantZeroSum`. -/
theorem avoidsDominantZeroSum_def {k : ℕ} (a : Fin k → ℤ) (i₀ : Fin k) (S : Finset ℤ) :
    AvoidsDominantZeroSum a i₀ S =
      (∀ s : Fin k → ℤ, (∀ i, s i ∈ S) → IsWeightedZeroSumRel a s →
        ∀ i, a i ≠ 0 → s i = s i₀) := rfl

/-- Definitional unfolding of `AvoidsPositiveStar`. -/
theorem avoidsPositiveStar_def {r : ℕ} (c : Fin r → ℤ) (S : Finset ℤ) :
    AvoidsPositiveStar c S =
      (∀ (s : Fin r → ℤ) (s₀ : ℤ), (∀ i, s i ∈ S) → s₀ ∈ S →
        ∑ i : Fin r, c i * s i = (∑ i : Fin r, c i) * s₀ → ∀ i, s i = s₀) := rfl

/-- Definitional unfolding of `IsThreeAPFree`. -/
theorem isThreeAPFree_def (S : Finset ℤ) :
    IsThreeAPFree S =
      (∀ s₁ s₂ s₃ : ℤ, s₁ ∈ S → s₂ ∈ S → s₃ ∈ S → s₁ + s₂ = 2 * s₃ → s₁ = s₃ ∧ s₂ = s₃) := rfl

/-- Zero weights satisfy `IsWeightedZeroSumRel 0 s` for every tuple `s`. -/
@[scoped simp] theorem isWeightedZeroSumRel_zero_left {k : ℕ} (s : Fin k → ℤ) :
    IsWeightedZeroSumRel (0 : Fin k → ℤ) s := by simp [IsWeightedZeroSumRel]

/-- The zero tuple satisfies `IsWeightedZeroSumRel a 0` for every weight vector `a`. -/
@[scoped simp] theorem isWeightedZeroSumRel_zero_right {k : ℕ} (a : Fin k → ℤ) :
    IsWeightedZeroSumRel a (0 : Fin k → ℤ) := by simp [IsWeightedZeroSumRel]

/-- Every constant tuple `fun _ ↦ x` satisfies `IsWeightedZeroSumRel a` whenever `∑ i, a i = 0`. -/
theorem isWeightedZeroSumRel_const_of_sum_eq_zero {k : ℕ} {a : Fin k → ℤ}
    (ha : ∑ i : Fin k, a i = 0) (x : ℤ) : IsWeightedZeroSumRel a (fun _ ↦ x) := by
  rw [isWeightedZeroSumRel_def, ← Finset.sum_mul, ha, zero_mul]

/-- Negating the weight vector preserves `IsWeightedZeroSumRel`. -/
@[scoped simp] theorem isWeightedZeroSumRel_neg_left {k : ℕ} {a s : Fin k → ℤ} :
    IsWeightedZeroSumRel (-a) s ↔ IsWeightedZeroSumRel a s := by
  simp only [isWeightedZeroSumRel_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_eq_zero]

/-- Negating the weight vector preserves `AvoidsDominantZeroSum`. -/
@[scoped simp] theorem avoidsDominantZeroSum_neg_weights {k : ℕ}
    (a : Fin k → ℤ) (i₀ : Fin k) (S : Finset ℤ) :
    AvoidsDominantZeroSum (-a) i₀ S ↔ AvoidsDominantZeroSum a i₀ S := by
  simp only [avoidsDominantZeroSum_def, isWeightedZeroSumRel_neg_left, Pi.neg_apply, neg_ne_zero]

/-- Subset monotonicity (heredity) of `AvoidsDominantZeroSum`. -/
theorem AvoidsDominantZeroSum.mono {k : ℕ} {a : Fin k → ℤ} {i₀ : Fin k} {S T : Finset ℤ}
    (hST : S ⊆ T) (hT : AvoidsDominantZeroSum a i₀ T) : AvoidsDominantZeroSum a i₀ S :=
  fun s hs hrel i hai ↦ hT s (fun j ↦ hST (hs j)) hrel i hai

/-- Subset monotonicity (heredity) of `AvoidsPositiveStar`. -/
theorem AvoidsPositiveStar.mono {r : ℕ} {c : Fin r → ℤ} {S T : Finset ℤ}
    (hST : S ⊆ T) (hT : AvoidsPositiveStar c T) : AvoidsPositiveStar c S :=
  fun s s₀ hs hs₀ hrel i ↦ hT s s₀ (fun j ↦ hST (hs j)) (hST hs₀) hrel i

/-- Subset monotonicity (heredity) of `IsThreeAPFree`. -/
theorem IsThreeAPFree.mono {S T : Finset ℤ} (hST : S ⊆ T) (hT : IsThreeAPFree T) :
    IsThreeAPFree S :=
  fun s₁ s₂ s₃ h₁ h₂ h₃ hap ↦ hT s₁ s₂ s₃ (hST h₁) (hST h₂) (hST h₃) hap

/-- Every singleton `{x}` satisfies `AvoidsDominantZeroSum`. -/
theorem avoidsDominantZeroSum_singleton {k : ℕ} (a : Fin k → ℤ) (i₀ : Fin k) (x : ℤ) :
    AvoidsDominantZeroSum a i₀ {x} := by
  intro s hs _ i _
  rw [Finset.mem_singleton.mp (hs i), Finset.mem_singleton.mp (hs i₀)]

/-- Every singleton `{x}` satisfies `AvoidsPositiveStar`. -/
theorem avoidsPositiveStar_singleton {r : ℕ} (c : Fin r → ℤ) (x : ℤ) :
    AvoidsPositiveStar c {x} := by
  intro s s₀ hs hs₀ _ i
  rw [Finset.mem_singleton.mp (hs i), Finset.mem_singleton.mp hs₀]

/-- Every singleton `{x}` is three-term progression free. -/
theorem isThreeAPFree_singleton (x : ℤ) : IsThreeAPFree {x} := by
  intro s₁ s₂ s₃ h₁ h₂ h₃ _
  rw [Finset.mem_singleton.mp h₁, Finset.mem_singleton.mp h₂, Finset.mem_singleton.mp h₃]
  exact ⟨rfl, rfl⟩

/-- Single-negative-pivot core of the Master Zero-Sum Exclusion Theorem: if `∑ i, a i = 0`,
`∀ i ≠ i₀, 0 ≤ a i`, `1 ≤ m`, and `rdxPosWeightSum a * (m - 1) < B`, then
`AvoidsDominantZeroSum a i₀ (digitSphereImage d m R B)` holds for all `d` and `R`. -/
theorem avoidsDominantZeroSum_digitSphereImage_of_nonneg_off_pivot {d k m R B : ℕ}
    {a : Fin k → ℤ} {i₀ : Fin k}
    (ha_sum : ∑ i : Fin k, a i = 0)
    (ha_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i)
    (hm : 1 ≤ m)
    (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ)) :
    AvoidsDominantZeroSum a i₀ (digitSphereImage d m R B) := by
  intro s hs hrel
  have hex : ∀ i : Fin k, ∃ v ∈ shellSlice d m R, rdxEval B v = s i :=
    fun i ↦ mem_digitSphereImage.mp (hs i)
  choose v hv_slice hv_eval using hex
  have hv_box : ∀ i : Fin k, v i ∈ rdxDigitBox d m := by
    intro i
    rw [rdxDigitBox_eq_shellBox]
    exact shellSlice_subset_shellBox d m R (hv_slice i)
  have heval_rel : ∑ i : Fin k, a i * rdxEval B (v i) = 0 := by
    simpa [IsWeightedZeroSumRel, hv_eval] using hrel
  have hcoord := coord_linear_eq_of_rdxEval_sum_eq_zero ha_sum hm hv_box hB heval_rel
  have hvec_rel : IsZeroVecLinearRel a (fun i ↦ natToIntVec (v i)) := by
    rw [isZeroVecLinearRel_iff]
    intro j
    simpa [natToIntVec_apply] using hcoord j
  have hx_norm : ∀ i : Fin k, csNormSqInt (natToIntVec (v i)) = (R : ℤ) := by
    intro i
    rw [← shellNormSq_cast_eq_csNormSqInt, (mem_shellSlice.mp (hv_slice i)).2]
  intro i hai
  by_cases hi : i = i₀
  · rw [hi]
  · have hai_pos : 0 < a i := lt_of_le_of_ne (ha_nonneg i hi) hai.symm
    have hvec_eq :=
      eq_pivot_of_balanced_nonneg_off_pivot ha_nonneg ha_sum hx_norm hvec_rel hi hai_pos
    have hv_eq : v i = v i₀ := natToIntVec_injective hvec_eq
    rw [← hv_eval i, ← hv_eval i₀, hv_eq]

/-- **Master Weighted Zero-Sum Exclusion Theorem on `digitSphereImage`**: under translation
invariance `∑ i : Fin k, a i = 0`, carry headroom `rdxPosWeightSum a * (m - 1) < B` with `1 ≤ m`,
and single-pivot sign dominance (`a i₀ < 0` with `∀ i ≠ i₀, 0 ≤ a i`, or `0 < a i₀` with
`∀ i ≠ i₀, a i ≤ 0`), `AvoidsDominantZeroSum a i₀ (digitSphereImage d m R B)` holds for every
dimension `d` and every squared radius `R`. -/
theorem avoidsDominantZeroSum_digitSphereImage {d k m R B : ℕ}
    {a : Fin k → ℤ} {i₀ : Fin k}
    (ha_sum : ∑ i : Fin k, a i = 0)
    (hpivot : (a i₀ < 0 ∧ ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i) ∨
      (0 < a i₀ ∧ ∀ i : Fin k, i ≠ i₀ → a i ≤ 0))
    (hm : 1 ≤ m)
    (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ)) :
    AvoidsDominantZeroSum a i₀ (digitSphereImage d m R B) := by
  rcases hpivot with ⟨_, ha_nonneg⟩ | ⟨_, ha_nonpos⟩
  · exact avoidsDominantZeroSum_digitSphereImage_of_nonneg_off_pivot ha_sum ha_nonneg hm hB
  · rw [← avoidsDominantZeroSum_neg_weights]
    have hneg_sum : ∑ i : Fin k, (-a) i = 0 := by
      simp [Finset.sum_neg_distrib, ha_sum]
    have hneg_nonneg : ∀ i : Fin k, i ≠ i₀ → 0 ≤ (-a) i := by
      intro i hi
      have hle := ha_nonpos i hi
      simp only [Pi.neg_apply]
      linarith
    have hneg_pos : rdxPosWeightSum (-a) * ((m : ℤ) - 1) < (B : ℤ) := by
      rwa [rdxPosWeightSum_neg, rdxNegWeightSum_eq_rdxPosWeightSum_of_sum_eq_zero ha_sum]
    exact avoidsDominantZeroSum_digitSphereImage_of_nonneg_off_pivot
      hneg_sum hneg_nonneg hm hneg_pos

/-- Positive weight sum of the augmented star vector `Fin.snoc c (-(∑ i, c i))` when `0 ≤ c i`
for all `i : Fin r`. -/
theorem rdxPosWeightSum_snoc_neg_sum {r : ℕ} {c : Fin r → ℤ} (hc : ∀ i : Fin r, 0 ≤ c i) :
    rdxPosWeightSum (Fin.snoc c (-(∑ i : Fin r, c i))) = ∑ i : Fin r, c i := by
  rw [rdxPosWeightSum_eq_sum_ite, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum_nonneg : 0 ≤ ∑ i : Fin r, c i := Finset.sum_nonneg fun i _ ↦ hc i
  have hlast : (if 0 < -(∑ i : Fin r, c i) then -(∑ i : Fin r, c i) else 0) = 0 := by
    split_ifs with hlt
    · linarith
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hpos
  · rfl
  · linarith [hc i]

/-- **Master Positive-Star Exclusion Theorem on `digitSphereImage`** (via carry-free lifting and
barycenter variance sphere rigidity): if `∀ i : Fin r, 0 < c i`, `1 ≤ m`, and
`(∑ i : Fin r, c i) * (m - 1) < B`, then `AvoidsPositiveStar c (digitSphereImage d m R B)` holds
for every dimension `d` and squared radius `R`. -/
theorem avoidsPositiveStar_digitSphereImage {d r m R B : ℕ} {c : Fin r → ℤ}
    (hc : ∀ i : Fin r, 0 < c i) (hm : 1 ≤ m)
    (hB : (∑ i : Fin r, c i) * ((m : ℤ) - 1) < (B : ℤ)) :
    AvoidsPositiveStar c (digitSphereImage d m R B) := by
  intro s s₀ hs hs₀ hstar
  have hex : ∀ i : Fin r, ∃ u ∈ shellSlice d m R, rdxEval B u = s i :=
    fun i ↦ mem_digitSphereImage.mp (hs i)
  choose u hu_slice hu_eval using hex
  obtain ⟨u₀, hu₀_slice, hu₀_eval⟩ := mem_digitSphereImage.mp hs₀
  let a : Fin (r + 1) → ℤ := Fin.snoc c (-(∑ i : Fin r, c i))
  let v : Fin (r + 1) → Fin d → ℕ := Fin.snoc u u₀
  have ha_sum : ∑ idx : Fin (r + 1), a idx = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [a]
  have hv_box : ∀ idx : Fin (r + 1), v idx ∈ rdxDigitBox d m := by
    intro idx
    rw [rdxDigitBox_eq_shellBox]
    rcases Fin.eq_castSucc_or_eq_last idx with ⟨i, rfl⟩ | rfl
    · simpa [v, Fin.snoc_castSucc] using shellSlice_subset_shellBox d m R (hu_slice i)
    · simpa [v, Fin.snoc_last] using shellSlice_subset_shellBox d m R hu₀_slice
  have hp : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ) := by
    dsimp only [a]
    rw [rdxPosWeightSum_snoc_neg_sum (fun i ↦ (hc i).le)]
    exact hB
  have heval_rel : ∑ idx : Fin (r + 1), a idx * rdxEval B (v idx) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [a, v, Fin.snoc_castSucc, Fin.snoc_last, hu_eval, hu₀_eval]
    linarith
  have hcoord := coord_linear_eq_of_rdxEval_sum_eq_zero ha_sum hm hv_box hp heval_rel
  have hbary : IsWeightedBarycenter c (fun i ↦ natToIntVec (u i)) (natToIntVec u₀) := by
    rw [isWeightedBarycenter_def]
    intro j
    have hj := hcoord j
    rw [Fin.sum_univ_castSucc] at hj
    simp only [a, v, Fin.snoc_castSucc, Fin.snoc_last] at hj
    simp only [natToIntVec_apply]
    linarith
  have hsphere : ∀ i : Fin r, baryNormSq (natToIntVec (u i)) = (R : ℤ) := by
    intro i
    rw [← shellNormSq_cast_eq_baryNormSq, (mem_shellSlice.mp (hu_slice i)).2]
  have hy₀ : baryNormSq (natToIntVec u₀) = (R : ℤ) := by
    rw [← shellNormSq_cast_eq_baryNormSq, (mem_shellSlice.mp hu₀_slice).2]
  have hall := eq_anchor_of_isWeightedBarycenter_sphere hc hbary hsphere hy₀
  intro i
  have hu_eq : u i = u₀ := natToIntVec_injective (hall i)
  rw [← hu_eval i, ← hu₀_eval, hu_eq]

/-- **Behrend Parallelogram / Three-Term Progression Exclusion (1946)**: for `1 ≤ m` and
`2 * m - 1 ≤ B` (including minimal base `B = 2 * m - 1`), any
`s₁, s₂, s₃ ∈ digitSphereImage d m R B` satisfying `s₁ + s₂ = 2 * s₃` satisfy
`s₁ = s₃ ∧ s₂ = s₃`. -/
theorem eq_of_mem_digitSphereImage_three_ap {d m R B : ℕ}
    (hm : 1 ≤ m) (hB : 2 * m - 1 ≤ B) {s₁ s₂ s₃ : ℤ}
    (hs₁ : s₁ ∈ digitSphereImage d m R B) (hs₂ : s₂ ∈ digitSphereImage d m R B)
    (hs₃ : s₃ ∈ digitSphereImage d m R B) (hap : s₁ + s₂ = 2 * s₃) :
    s₁ = s₃ ∧ s₂ = s₃ := by
  let c : Fin 2 → ℤ := ![1, 1]
  have hc : ∀ i : Fin 2, 0 < c i := by
    intro i
    fin_cases i
    · decide
    · decide
  have hB_star : (∑ i : Fin 2, c i) * ((m : ℤ) - 1) < (B : ℤ) := by
    simp only [c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hs_mem : ∀ i : Fin 2, (![s₁, s₂] : Fin 2 → ℤ) i ∈ digitSphereImage d m R B := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  have hsum_eq : ∑ i : Fin 2, c i * (![s₁, s₂] : Fin 2 → ℤ) i = (∑ i : Fin 2, c i) * s₃ := by
    simp only [c, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hall := avoidsPositiveStar_digitSphereImage hc hm hB_star ![s₁, s₂] s₃ hs_mem hs₃ hsum_eq
  exact ⟨hall 0, hall 1⟩

/-- Every `digitSphereImage d m R B` with `1 ≤ m` and `2 * m - 1 ≤ B` is progression-free. -/
theorem isThreeAPFree_digitSphereImage {d m R B : ℕ} (hm : 1 ≤ m) (hB : 2 * m - 1 ≤ B) :
    IsThreeAPFree (digitSphereImage d m R B) :=
  fun _ _ _ hs₁ hs₂ hs₃ hap ↦ eq_of_mem_digitSphereImage_three_ap hm hB hs₁ hs₂ hs₃ hap

/-- At the canonical optimal radius, `optimalDigitSphereImage d m B` is progression-free whenever
`1 ≤ m` and `2 * m - 1 ≤ B`. -/
theorem isThreeAPFree_optimalDigitSphereImage {d m B : ℕ} (hm : 1 ≤ m) (hB : 2 * m - 1 ≤ B) :
    IsThreeAPFree (optimalDigitSphereImage d m B) :=
  isThreeAPFree_digitSphereImage hm hB

/-- Classical Behrend minimal-base specialization: for `1 ≤ m`, `digitSphereImage d m R (2 * m - 1)`
is three-term progression free at every squared radius `R`. -/
theorem isThreeAPFree_behrend_minimal_base {d m R : ℕ} (hm : 1 ≤ m) :
    IsThreeAPFree (digitSphereImage d m R (2 * m - 1)) :=
  isThreeAPFree_digitSphereImage hm le_rfl

/-- General two-weight star exclusion on `digitSphereImage`: if `0 < c₁`, `0 < c₂`, `1 ≤ m`, and
`(c₁ + c₂) * (m - 1) < B`, then any `s₁, s₂, s₃ ∈ digitSphereImage d m R B` satisfying
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` obey `s₁ = s₃ ∧ s₂ = s₃`. -/
theorem eq_of_mem_digitSphereImage_two_weight_star {d m R B : ℕ} {c₁ c₂ : ℤ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hm : 1 ≤ m) (hB : (c₁ + c₂) * ((m : ℤ) - 1) < (B : ℤ))
    {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ∈ digitSphereImage d m R B)
    (hs₂ : s₂ ∈ digitSphereImage d m R B) (hs₃ : s₃ ∈ digitSphereImage d m R B)
    (hstar : c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃) : s₁ = s₃ ∧ s₂ = s₃ := by
  let c : Fin 2 → ℤ := ![c₁, c₂]
  have hc : ∀ i : Fin 2, 0 < c i := by
    intro i
    fin_cases i
    · exact hc₁
    · exact hc₂
  have hB_star : (∑ i : Fin 2, c i) * ((m : ℤ) - 1) < (B : ℤ) := by
    simpa [c, Fin.sum_univ_two] using hB
  have hs_mem : ∀ i : Fin 2, (![s₁, s₂] : Fin 2 → ℤ) i ∈ digitSphereImage d m R B := by
    intro i
    fin_cases i
    · exact hs₁
    · exact hs₂
  have hsum_eq : ∑ i : Fin 2, c i * (![s₁, s₂] : Fin 2 → ℤ) i = (∑ i : Fin 2, c i) * s₃ := by
    simpa [c, Fin.sum_univ_two] using hstar
  have hall := avoidsPositiveStar_digitSphereImage hc hm hB_star ![s₁, s₂] s₃ hs_mem hs₃ hsum_eq
  exact ⟨hall 0, hall 1⟩

/-- **Ruzsa Three-Variable Star Exclusion (1993)**: if `1 ≤ m`, `1 ≤ c₁ ≤ L`, `1 ≤ c₂ ≤ L`, and
`2 * L * (m - 1) < B`, then any `s₁, s₂, s₃ ∈ digitSphereImage d m R B` satisfying
`c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃` satisfy `s₁ = s₃ ∧ s₂ = s₃`. -/
theorem eq_of_mem_digitSphereImage_ruzsa_star {d m R B L : ℕ} {c₁ c₂ : ℤ}
    (hm : 1 ≤ m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₁L : c₁ ≤ (L : ℤ)) (hc₂L : c₂ ≤ (L : ℤ))
    (hB : 2 * L * (m - 1) < B) {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ∈ digitSphereImage d m R B)
    (hs₂ : s₂ ∈ digitSphereImage d m R B) (hs₃ : s₃ ∈ digitSphereImage d m R B)
    (hstar : c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃) : s₁ = s₃ ∧ s₂ = s₃ := by
  have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) - 1 := by omega
  have hsum_le : c₁ + c₂ ≤ 2 * (L : ℤ) := by linarith
  have hmul_le : (c₁ + c₂) * ((m : ℤ) - 1) ≤ (2 * (L : ℤ)) * ((m : ℤ) - 1) :=
    mul_le_mul_of_nonneg_right hsum_le hm_nonneg
  have hB_cast : (2 * (L : ℤ)) * ((m : ℤ) - 1) < (B : ℤ) := by
    have hm1_cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
    have hnat_cast : ((2 * L * (m - 1) : ℕ) : ℤ) < (B : ℤ) := by exact_mod_cast hB
    push_cast at hnat_cast
    rw [hm1_cast] at hnat_cast
    linarith
  exact eq_of_mem_digitSphereImage_two_weight_star
    (by linarith) (by linarith) hm (lt_of_le_of_lt hmul_le hB_cast) hs₁ hs₂ hs₃ hstar

/-- Ruzsa star exclusion at the explicit base `B = 2 * L * m + 1` for `1 ≤ m` and
`1 ≤ c₁, c₂ ≤ L`. -/
theorem eq_of_mem_digitSphereImage_ruzsa_base_succ {d m R L : ℕ} {c₁ c₂ : ℤ}
    (hm : 1 ≤ m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₁L : c₁ ≤ (L : ℤ)) (hc₂L : c₂ ≤ (L : ℤ))
    {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ∈ digitSphereImage d m R (2 * L * m + 1))
    (hs₂ : s₂ ∈ digitSphereImage d m R (2 * L * m + 1))
    (hs₃ : s₃ ∈ digitSphereImage d m R (2 * L * m + 1))
    (hstar : c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃) : s₁ = s₃ ∧ s₂ = s₃ := by
  have hle : 2 * L * (m - 1) ≤ 2 * L * m := Nat.mul_le_mul_left (2 * L) (Nat.sub_le m 1)
  exact eq_of_mem_digitSphereImage_ruzsa_star hm hc₁ hc₂ hc₁L hc₂L (Nat.lt_succ_of_le hle)
    hs₁ hs₂ hs₃ hstar

/-- Ruzsa star exclusion at the multiplier base `B = (2 * L + 1) * m` for `1 ≤ m` and
`1 ≤ c₁, c₂ ≤ L`. -/
theorem eq_of_mem_digitSphereImage_ruzsa_mul_base {d m R L : ℕ} {c₁ c₂ : ℤ}
    (hm : 1 ≤ m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hc₁L : c₁ ≤ (L : ℤ)) (hc₂L : c₂ ≤ (L : ℤ))
    {s₁ s₂ s₃ : ℤ} (hs₁ : s₁ ∈ digitSphereImage d m R ((2 * L + 1) * m))
    (hs₂ : s₂ ∈ digitSphereImage d m R ((2 * L + 1) * m))
    (hs₃ : s₃ ∈ digitSphereImage d m R ((2 * L + 1) * m))
    (hstar : c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃) : s₁ = s₃ ∧ s₂ = s₃ := by
  have hle : 2 * L * (m - 1) ≤ 2 * L * m := Nat.mul_le_mul_left (2 * L) (Nat.sub_le m 1)
  have hlt : 2 * L * m < (2 * L + 1) * m := by nlinarith
  exact eq_of_mem_digitSphereImage_ruzsa_star hm hc₁ hc₂ hc₁L hc₂L (lt_of_le_of_lt hle hlt)
    hs₁ hs₂ hs₃ hstar

/-- Optimal-shell specialization of `avoidsDominantZeroSum_digitSphereImage`. -/
theorem avoidsDominantZeroSum_optimalDigitSphereImage {d k m B : ℕ} {a : Fin k → ℤ} {i₀ : Fin k}
    (ha_sum : ∑ i : Fin k, a i = 0)
    (hpivot : (a i₀ < 0 ∧ ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i) ∨
      (0 < a i₀ ∧ ∀ i : Fin k, i ≠ i₀ → a i ≤ 0))
    (hm : 1 ≤ m) (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ)) :
    AvoidsDominantZeroSum a i₀ (optimalDigitSphereImage d m B) :=
  avoidsDominantZeroSum_digitSphereImage ha_sum hpivot hm hB

/-- Optimal-shell specialization of `avoidsPositiveStar_digitSphereImage`. -/
theorem avoidsPositiveStar_optimalDigitSphereImage {d r m B : ℕ} {c : Fin r → ℤ}
    (hc : ∀ i : Fin r, 0 < c i) (hm : 1 ≤ m)
    (hB : (∑ i : Fin r, c i) * ((m : ℤ) - 1) < (B : ℤ)) :
    AvoidsPositiveStar c (optimalDigitSphereImage d m B) :=
  avoidsPositiveStar_digitSphereImage hc hm hB

/-- **Existential Rich Dominant-Pivot Zero-Sum-Free Sphere Shell Theorem**: for `1 ≤ m ≤ B` and any
zero-sum weight vector `a : Fin k → ℤ` with single-pivot sign dominance and carry headroom
`rdxPosWeightSum a * (m - 1) < B`, there exists an explicit nonempty subset
`S ⊆ Finset.Icc 1 (B ^ d)` (namely `optimalDigitSphereImage d m B`) satisfying
`m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S` and `AvoidsDominantZeroSum a i₀ S`. -/
theorem exists_rich_zeroSumFree_sphereShell {d k m B : ℕ} {a : Fin k → ℤ} {i₀ : Fin k}
    (hm : 1 ≤ m) (hmB : m ≤ B) (ha_sum : ∑ i : Fin k, a i = 0)
    (hpivot : (a i₀ < 0 ∧ ∀ i : Fin k, i ≠ i₀ → 0 ≤ a i) ∨
      (0 < a i₀ ∧ ∀ i : Fin k, i ≠ i₀ → a i ≤ 0))
    (hB : rdxPosWeightSum a * ((m : ℤ) - 1) < (B : ℤ)) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 ((B : ℤ) ^ d) ∧ S.Nonempty ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S ∧ AvoidsDominantZeroSum a i₀ S :=
  ⟨optimalDigitSphereImage d m B, optimalDigitSphereImage_subset_Icc hmB,
    optimalDigitSphereImage_nonempty hm, pow_le_mul_card_optimalDigitSphereImage hmB,
    avoidsDominantZeroSum_optimalDigitSphereImage ha_sum hpivot hm hB⟩

/-- **Existential Rich Positive-Star-Free Sphere Shell Theorem**: for `1 ≤ m ≤ B` and positive
weights `c : Fin r → ℤ` satisfying `(∑ i, c i) * (m - 1) < B`, `optimalDigitSphereImage d m B`
witnesses a nonempty subset `S ⊆ Finset.Icc 1 (B ^ d)` with `m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S`
and `AvoidsPositiveStar c S`. -/
theorem exists_rich_positiveStarFree_sphereShell {d r m B : ℕ} {c : Fin r → ℤ}
    (hm : 1 ≤ m) (hmB : m ≤ B) (hc : ∀ i : Fin r, 0 < c i)
    (hB : (∑ i : Fin r, c i) * ((m : ℤ) - 1) < (B : ℤ)) :
    ∃ S : Finset ℤ, S ⊆ Finset.Icc 1 ((B : ℤ) ^ d) ∧ S.Nonempty ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S ∧ AvoidsPositiveStar c S :=
  ⟨optimalDigitSphereImage d m B, optimalDigitSphereImage_subset_Icc hmB,
    optimalDigitSphereImage_nonempty hm, pow_le_mul_card_optimalDigitSphereImage hmB,
    avoidsPositiveStar_optimalDigitSphereImage hc hm hB⟩

/-- **Behrend Rich Progression-Free Sphere Shell Theorem (1946)**: for every dimension `d` and digit
bound `1 ≤ m`, at minimal carry-free base `B = 2 * m - 1`, `optimalDigitSphereImage d m (2 * m - 1)`
lies in `Finset.Icc 1 ((2 * m - 1) ^ d)`, is three-term progression free, and satisfies both the
integer pigeonhole bound `m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S` and the real pigeonhole bound
`(m : ℝ) ^ d / ((d : ℝ) * ((m : ℝ) - 1) ^ 2 + 1) ≤ (#S : ℝ)`. -/
theorem exists_behrend_threeAPFree_sphereShell {d m : ℕ} (hm : 1 ≤ m) :
    ∃ S : Finset ℤ,
      S ⊆ Finset.Icc 1 (((2 * m - 1 : ℕ) : ℤ) ^ d) ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S ∧
      (m : ℝ) ^ d / ((d : ℝ) * ((m : ℝ) - 1) ^ 2 + 1) ≤ (#S : ℝ) ∧
      IsThreeAPFree S := by
  have hmB : m ≤ 2 * m - 1 := by omega
  exact ⟨optimalDigitSphereImage d m (2 * m - 1),
    optimalDigitSphereImage_subset_Icc hmB,
    pow_le_mul_card_optimalDigitSphereImage hmB,
    real_pigeonhole_card_optimalDigitSphereImage hm hmB,
    isThreeAPFree_optimalDigitSphereImage hm le_rfl⟩

/-- **Sub-Radix `{0, ..., B - 1} ^ d` Ruzsa Star-Free Shell Theorem**: for `1 ≤ L` and
`2 * L + 1 ≤ B`, taking `m = subRadixDigitBound B (2 * L) = (B - 1) / (2 * L) + 1` yields an
explicit subset `S = optimalDigitSphereImage d m B` inside
`fullBaseSphereImage d B (optimalShellRadius d m) ⊆ Finset.Icc 1 (B ^ d)` that avoids all Ruzsa
star relations with `1 ≤ c₁, c₂ ≤ L` and obeys both `m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S` and
`B ^ d ≤ (2 * L) ^ d * ((d * (m - 1) ^ 2 + 1) * #S)`. -/
theorem exists_subRadix_ruzsaStarFree_sphereShell {d B L : ℕ}
    (hL : 1 ≤ L) (hBL : 2 * L + 1 ≤ B) :
    let m := subRadixDigitBound B (2 * L)
    ∃ S : Finset ℤ,
      S ⊆ fullBaseSphereImage d B (optimalShellRadius d m) ∧
      fullBaseSphereImage d B (optimalShellRadius d m) ⊆ Finset.Icc 1 ((B : ℤ) ^ d) ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * #S ∧
      B ^ d ≤ (2 * L) ^ d * ((d * (m - 1) ^ 2 + 1) * #S) ∧
      ∀ (c₁ c₂ : ℤ), 1 ≤ c₁ → c₁ ≤ (L : ℤ) → 1 ≤ c₂ → c₂ ≤ (L : ℤ) →
        ∀ s₁ s₂ s₃ : ℤ, s₁ ∈ S → s₂ ∈ S → s₃ ∈ S →
          c₁ * s₁ + c₂ * s₂ = (c₁ + c₂) * s₃ → s₁ = s₃ ∧ s₂ = s₃ := by
  have hW : 1 ≤ 2 * L := by omega
  obtain ⟨hm2, hmB, hcarry, _⟩ := subRadixDigitBound_properties hW hBL
  obtain ⟨hsub_full, hfull_Icc, hB_pigeon⟩ := subRadix_optimalDigitSphereImage_in_fullBase
    (d := d) hW hBL
  have hm1 : 1 ≤ subRadixDigitBound B (2 * L) := by omega
  refine ⟨optimalDigitSphereImage d (subRadixDigitBound B (2 * L)) B,
    hsub_full, hfull_Icc, pow_le_mul_card_optimalDigitSphereImage hmB, hB_pigeon, ?_⟩
  intro c₁ c₂ hc₁ hc₁L hc₂ hc₂L s₁ s₂ s₃ hs₁ hs₂ hs₃ hstar
  exact eq_of_mem_digitSphereImage_ruzsa_star hm1 hc₁ hc₂ hc₁L hc₂L hcarry hs₁ hs₂ hs₃ hstar

end WeightedLinearExclusion

/-! ### 4. Explicit Small-Parameter Shells and Sharpness Counterexamples -/

section SmallShellsAndSharpness

/-- Explicit evaluation `digitSphereImage 2 3 2 5 = {7}` (`![1, 1] ↦ 1 + 1 + 5 = 7`). -/
theorem digitSphereImage_two_three_two_five_eq :
    digitSphereImage 2 3 2 5 = {7} := by decide

/-- Explicit evaluation `digitSphereImage 2 3 4 5 = {3, 11}` (`![2, 0] ↦ 3`, `![0, 2] ↦ 11`). -/
theorem digitSphereImage_two_three_four_five_eq :
    digitSphereImage 2 3 4 5 = {3, 11} := by decide

/-- Explicit evaluation `digitSphereImage 2 3 5 5 = {8, 12}` (`![2, 1] ↦ 8`, `![1, 2] ↦ 12`). -/
theorem digitSphereImage_two_three_five_five_eq :
    digitSphereImage 2 3 5 5 = {8, 12} := by decide

/-- Explicit evaluation `optimalDigitSphereImage 2 3 5 = {2, 6}` at `optimalShellRadius 2 3 = 1`
(`![1, 0] ↦ 2`, `![0, 1] ↦ 6`). -/
theorem optimalDigitSphereImage_two_three_five_eq :
    optimalDigitSphereImage 2 3 5 = {2, 6} := by decide

/-- **Explicit Six-Element Behrend Sphere Shell at `(d, m, R, B) = (3, 3, 5, 5)`**: the six
permutations of `(2, 1, 0)` in `{0, 1, 2} ^ 3` evaluate under `rdxEval 5` to
`{8, 12, 28, 36, 52, 56}`. -/
theorem digitSphereImage_three_three_five_five_eq :
    digitSphereImage 3 3 5 5 = {8, 12, 28, 36, 52, 56} := by decide

/-- Since `optimalShellRadius 3 3 = 5`, `optimalDigitSphereImage 3 3 5` equals
`{8, 12, 28, 36, 52, 56}`. -/
theorem optimalDigitSphereImage_three_three_five_eq :
    optimalDigitSphereImage 3 3 5 = {8, 12, 28, 36, 52, 56} := by
  rw [optimalDigitSphereImage_def, optimalShellRadius_three_three,
    digitSphereImage_three_three_five_five_eq]

/-- Complete verified profile of `optimalDigitSphereImage 3 3 5`: it has cardinality `6`, lies
inside Ruzsa's tightened interval `Finset.Icc 1 75 ⊆ Finset.Icc 1 125`, and satisfies both
`IsThreeAPFree` and `AvoidsDominantZeroSum ![1, 1, -2] 2`. -/
theorem witness_behrend_shell_three_three_five :
    #(optimalDigitSphereImage 3 3 5) = 6 ∧
      optimalDigitSphereImage 3 3 5 ⊆ Finset.Icc 1 75 ∧
      IsThreeAPFree (optimalDigitSphereImage 3 3 5) ∧
      AvoidsDominantZeroSum (![1, 1, -2] : Fin 3 → ℤ) 2 (optimalDigitSphereImage 3 3 5) := by
  have hsub : optimalDigitSphereImage 3 3 5 ⊆ Finset.Icc 1 75 := by
    simpa using optimalDigitSphereImage_subset_Icc_mul_pow_pred
      (d := 3) (m := 3) (B := 5) (by decide) (by decide)
  have hap : IsThreeAPFree (optimalDigitSphereImage 3 3 5) :=
    isThreeAPFree_optimalDigitSphereImage (by decide) (by decide)
  have hsum : ∑ i : Fin 3, (![1, 1, -2] : Fin 3 → ℤ) i = 0 := by decide
  have hpivot :
      ((![1, 1, -2] : Fin 3 → ℤ) 2 < 0 ∧
        ∀ i : Fin 3, i ≠ 2 → 0 ≤ (![1, 1, -2] : Fin 3 → ℤ) i) ∨
      (0 < (![1, 1, -2] : Fin 3 → ℤ) 2 ∧
        ∀ i : Fin 3, i ≠ 2 → (![1, 1, -2] : Fin 3 → ℤ) i ≤ 0) :=
    Or.inl ⟨by decide, by decide⟩
  have hcarry : rdxPosWeightSum (![1, 1, -2] : Fin 3 → ℤ) * ((3 : ℤ) - 1) < (5 : ℤ) := by
    rw [witness_weightSums_star.1]
    norm_num
  refine ⟨?_, hsub, hap,
    avoidsDominantZeroSum_optimalDigitSphereImage hsum hpivot (by decide) hcarry⟩
  rw [optimalDigitSphereImage_three_three_five_eq]
  decide

/-- **Sharpness Counterexample 1a (Carry-Headroom Failure at `(d, m, R, B) = (3, 3, 5, 2)`)**:
when `(c₁ + c₂) * (m - 1) = 5 * 2 ≥ 2 = B`, the pairwise distinct integers `5, 9, 10` all belong
to `digitSphereImage 3 3 5 2` and satisfy `1 * 5 + 4 * 10 - 5 * 9 = 0`, refuting both
`AvoidsDominantZeroSum ![1, 4, -5] 2` and `AvoidsPositiveStar ![1, 4]`. -/
theorem carry_headroom_failure_digitSphereImage_two :
    (5 : ℤ) ∈ digitSphereImage 3 3 5 2 ∧
      (9 : ℤ) ∈ digitSphereImage 3 3 5 2 ∧
      (10 : ℤ) ∈ digitSphereImage 3 3 5 2 ∧
      ((5 : ℤ) ≠ 9 ∧ (5 : ℤ) ≠ 10 ∧ (9 : ℤ) ≠ 10) ∧
      IsWeightedZeroSumRel (![1, 4, -5] : Fin 3 → ℤ) ![5, 10, 9] ∧
      ¬ AvoidsDominantZeroSum (![1, 4, -5] : Fin 3 → ℤ) 2 (digitSphereImage 3 3 5 2) ∧
      ¬ AvoidsPositiveStar (![1, 4] : Fin 2 → ℤ) (digitSphereImage 3 3 5 2) := by
  have h5 : (5 : ℤ) ∈ digitSphereImage 3 3 5 2 := by decide
  have h9 : (9 : ℤ) ∈ digitSphereImage 3 3 5 2 := by decide
  have h10 : (10 : ℤ) ∈ digitSphereImage 3 3 5 2 := by decide
  have hrel : IsWeightedZeroSumRel (![1, 4, -5] : Fin 3 → ℤ) ![5, 10, 9] := by
    rw [isWeightedZeroSumRel_def, Fin.sum_univ_three]
    norm_num
  refine ⟨h5, h9, h10, ⟨by norm_num, by norm_num, by norm_num⟩, hrel, ?_, ?_⟩
  · intro hav
    have hs : ∀ i : Fin 3, (![5, 10, 9] : Fin 3 → ℤ) i ∈ digitSphereImage 3 3 5 2 := by
      intro i
      fin_cases i
      · exact h5
      · exact h10
      · exact h9
    have heq := hav ![5, 10, 9] hs hrel 0 (by decide)
    norm_num at heq
  · intro hstar
    have hs : ∀ i : Fin 2, (![5, 10] : Fin 2 → ℤ) i ∈ digitSphereImage 3 3 5 2 := by
      intro i
      fin_cases i
      · exact h5
      · exact h10
    have hsum :
        ∑ i : Fin 2, (![1, 4] : Fin 2 → ℤ) i * (![5, 10] : Fin 2 → ℤ) i =
          (∑ i : Fin 2, (![1, 4] : Fin 2 → ℤ) i) * (9 : ℤ) := by
      simp [Fin.sum_univ_two]
    have heq := hstar ![5, 10] 9 hs h9 hsum 0
    norm_num at heq

/-- **Sharpness Counterexample 1b (Carry-Headroom Failure Even in the Injective Regime `m ≤ B`)**:
at `(d, m, R, B) = (3, 3, 5, 5)`, where `m = 3 ≤ 5 = B` so `rdxEval 5` is injective on
`rdxDigitBox 3 3`, the pairwise distinct elements `8, 12, 28 ∈ digitSphereImage 3 3 5 5` still
satisfy `4 * 8 + 1 * 28 = 5 * 12` because `(4 + 1) * (3 - 1) = 10 ≥ 5 = B`. -/
theorem carry_headroom_failure_injective_base_five :
    (8 : ℤ) ∈ digitSphereImage 3 3 5 5 ∧
      (12 : ℤ) ∈ digitSphereImage 3 3 5 5 ∧
      (28 : ℤ) ∈ digitSphereImage 3 3 5 5 ∧
      (4 : ℤ) * 8 + 1 * 28 = (4 + 1) * 12 ∧
      ¬ AvoidsPositiveStar (![4, 1] : Fin 2 → ℤ) (digitSphereImage 3 3 5 5) := by
  have h8 : (8 : ℤ) ∈ digitSphereImage 3 3 5 5 := by decide
  have h12 : (12 : ℤ) ∈ digitSphereImage 3 3 5 5 := by decide
  have h28 : (28 : ℤ) ∈ digitSphereImage 3 3 5 5 := by decide
  refine ⟨h8, h12, h28, by norm_num, ?_⟩
  intro hstar
  have hs : ∀ i : Fin 2, (![8, 28] : Fin 2 → ℤ) i ∈ digitSphereImage 3 3 5 5 := by
    intro i
    fin_cases i
    · exact h8
    · exact h28
  have hsum :
      ∑ i : Fin 2, (![4, 1] : Fin 2 → ℤ) i * (![8, 28] : Fin 2 → ℤ) i =
        (∑ i : Fin 2, (![4, 1] : Fin 2 → ℤ) i) * (12 : ℤ) := by
    simp [Fin.sum_univ_two]
  have heq := hstar ![8, 28] 12 hs h12 hsum 0
  norm_num at heq

/-- Base-`B` image of the non-strictly-convex discrete `ℓ¹`-sphere `{v ∈ shellBox d m |
csL1NormNat v = R}` under `rdxEval B`. -/
def l1DigitSphereImage (d m R B : ℕ) : Finset ℤ :=
  ((shellBox d m).filter fun v ↦ csL1NormNat v = R).image (rdxEval B)

/-- Base-`B` image of the non-strictly-convex discrete `ℓ^∞`-sphere `{v ∈ shellBox d m |
csLInfNormNat v = R}` under `rdxEval B`. -/
def lInfDigitSphereImage (d m R B : ℕ) : Finset ℤ :=
  ((shellBox d m).filter fun v ↦ csLInfNormNat v = R).image (rdxEval B)

/-- Definitional unfolding of `l1DigitSphereImage`. -/
theorem l1DigitSphereImage_def (d m R B : ℕ) :
    l1DigitSphereImage d m R B =
      ((shellBox d m).filter fun v ↦ csL1NormNat v = R).image (rdxEval B) := rfl

/-- Definitional unfolding of `lInfDigitSphereImage`. -/
theorem lInfDigitSphereImage_def (d m R B : ℕ) :
    lInfDigitSphereImage d m R B =
      ((shellBox d m).filter fun v ↦ csLInfNormNat v = R).image (rdxEval B) := rfl

/-- Membership characterization of `l1DigitSphereImage d m R B`. -/
@[scoped simp] theorem mem_l1DigitSphereImage {d m R B : ℕ} {s : ℤ} :
    s ∈ l1DigitSphereImage d m R B ↔
      ∃ v ∈ shellBox d m, csL1NormNat v = R ∧ rdxEval B v = s := by
  simp only [l1DigitSphereImage_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- Membership characterization of `lInfDigitSphereImage d m R B`. -/
@[scoped simp] theorem mem_lInfDigitSphereImage {d m R B : ℕ} {s : ℤ} :
    s ∈ lInfDigitSphereImage d m R B ↔
      ∃ v ∈ shellBox d m, csLInfNormNat v = R ∧ rdxEval B v = s := by
  simp only [lInfDigitSphereImage_def, Finset.mem_image, Finset.mem_filter, and_assoc]

/-- **Sharpness Counterexample 2a (Non-Strictly-Convex `ℓ¹` Shell Fails 3-AP Exclusion)**: even at
carry-free Behrend base `B = 5 = 2 * 3 - 1` on `{0, 1, 2} ^ 2`, `l1DigitSphereImage 2 3 2 5`
equals `{3, 7, 11}`, which forms a nontrivial three-term arithmetic progression `3 + 11 = 2 * 7`. -/
theorem l1DigitSphereImage_two_three_two_five_fails_three_ap :
    l1DigitSphereImage 2 3 2 5 = {3, 7, 11} ∧
      (3 : ℤ) + 11 = 2 * 7 ∧
      ¬ IsThreeAPFree (l1DigitSphereImage 2 3 2 5) := by
  have heq : l1DigitSphereImage 2 3 2 5 = {3, 7, 11} := by decide
  refine ⟨heq, by norm_num, ?_⟩
  intro hfree
  have h3 : (3 : ℤ) ∈ l1DigitSphereImage 2 3 2 5 := by
    rw [heq]
    decide
  have h7 : (7 : ℤ) ∈ l1DigitSphereImage 2 3 2 5 := by
    rw [heq]
    decide
  have h11 : (11 : ℤ) ∈ l1DigitSphereImage 2 3 2 5 := by
    rw [heq]
    decide
  have hcol := (hfree 3 11 7 h3 h11 h7 (by norm_num)).1
  norm_num at hcol

/-- **Sharpness Counterexample 2b (Non-Strictly-Convex `ℓ^∞` Shell Fails 3-AP Exclusion)**: at
carry-free Behrend base `B = 5` on `{0, 1, 2} ^ 2`, `lInfDigitSphereImage 2 3 2 5` equals
`{3, 8, 11, 12, 13}` and contains the three-term progression `{3, 8, 13}` (`3 + 13 = 2 * 8`). -/
theorem lInfDigitSphereImage_two_three_two_five_fails_three_ap :
    lInfDigitSphereImage 2 3 2 5 = {3, 8, 11, 12, 13} ∧
      ({3, 8, 13} : Finset ℤ) ⊆ lInfDigitSphereImage 2 3 2 5 ∧
      (3 : ℤ) + 13 = 2 * 8 ∧
      ¬ IsThreeAPFree (lInfDigitSphereImage 2 3 2 5) := by
  have heq : lInfDigitSphereImage 2 3 2 5 = {3, 8, 11, 12, 13} := by decide
  have hsub : ({3, 8, 13} : Finset ℤ) ⊆ lInfDigitSphereImage 2 3 2 5 := by
    rw [heq]
    decide
  refine ⟨heq, hsub, by norm_num, ?_⟩
  intro hfree
  have h3 : (3 : ℤ) ∈ lInfDigitSphereImage 2 3 2 5 := hsub (by decide)
  have h8 : (8 : ℤ) ∈ lInfDigitSphereImage 2 3 2 5 := hsub (by decide)
  have h13 : (13 : ℤ) ∈ lInfDigitSphereImage 2 3 2 5 := hsub (by decide)
  have hcol := (hfree 3 13 8 h3 h13 h8 (by norm_num)).1
  norm_num at hcol

/-- Positive weight sum of the balanced indefinite Sidon weight vector `![1, 1, -1, -1]`. -/
theorem rdxPosWeightSum_sidon_four :
    rdxPosWeightSum (![1, 1, -1, -1] : Fin 4 → ℤ) = 2 := by
  rw [rdxPosWeightSum_eq_sum_ite, Fin.sum_univ_four]
  decide

/-- Helper evaluating `rdxEval B` on the four binary sphere vectors `![1, 1, 0, 0]`,
`![0, 0, 1, 1]`, `![1, 0, 1, 0]`, and `![0, 1, 0, 1]` in `shellSlice 4 2 2`. -/
private lemma four_binary_vectors_mem_digitSphereImage (B : ℕ) :
    2 + (B : ℤ) ∈ digitSphereImage 4 2 2 B ∧
      1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3 ∈ digitSphereImage 4 2 2 B ∧
      2 + (B : ℤ) ^ 2 ∈ digitSphereImage 4 2 2 B ∧
      1 + (B : ℤ) + (B : ℤ) ^ 3 ∈ digitSphereImage 4 2 2 B := by
  have hv₁ : (![1, 1, 0, 0] : Fin 4 → ℕ) ∈ shellSlice 4 2 2 := by decide
  have hv₂ : (![0, 0, 1, 1] : Fin 4 → ℕ) ∈ shellSlice 4 2 2 := by decide
  have hv₃ : (![1, 0, 1, 0] : Fin 4 → ℕ) ∈ shellSlice 4 2 2 := by decide
  have hv₄ : (![0, 1, 0, 1] : Fin 4 → ℕ) ∈ shellSlice 4 2 2 := by decide
  refine ⟨mem_digitSphereImage.mpr ⟨![1, 1, 0, 0], hv₁, ?_⟩,
    mem_digitSphereImage.mpr ⟨![0, 0, 1, 1], hv₂, ?_⟩,
    mem_digitSphereImage.mpr ⟨![1, 0, 1, 0], hv₃, ?_⟩,
    mem_digitSphereImage.mpr ⟨![0, 1, 0, 1], hv₄, ?_⟩⟩
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_four]
    simp
    ring
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_four]
    simp
    ring
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_four]
    simp
    ring
  · rw [rdxEval_def, rdxEvalHom_def, Fin.sum_univ_four]
    simp
    ring

/-- **Sharpness Counterexample 3 (Balanced Indefinite Four-Term Relation `x₁ + x₂ - x₃ - x₄ = 0`
on a Euclidean Sphere)**: for every base `B ≥ 3` (where `m = 2 ≤ B` and carry headroom
`rdxPosWeightSum ![1, 1, -1, -1] * (2 - 1) = 2 < B` holds strictly), `digitSphereImage 4 2 2 B`
contains four strictly increasing integers satisfying `s₁ + s₂ - s₃ - s₄ = 0`, so
`AvoidsDominantZeroSum ![1, 1, -1, -1] i₀ (digitSphereImage 4 2 2 B)` fails for every pivot `i₀`.
This proves that single-pivot sign dominance in `avoidsDominantZeroSum_digitSphereImage` is
indispensable. -/
theorem indefinite_four_term_rel_on_digitSphereImage {B : ℕ} (hB : 3 ≤ B) :
    (∑ i : Fin 4, (![1, 1, -1, -1] : Fin 4 → ℤ) i = 0) ∧
      rdxPosWeightSum (![1, 1, -1, -1] : Fin 4 → ℤ) * ((2 : ℤ) - 1) < (B : ℤ) ∧
      (2 + (B : ℤ) < 2 + (B : ℤ) ^ 2 ∧
        2 + (B : ℤ) ^ 2 < 1 + (B : ℤ) + (B : ℤ) ^ 3 ∧
        1 + (B : ℤ) + (B : ℤ) ^ 3 < 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3) ∧
      IsWeightedZeroSumRel (![1, 1, -1, -1] : Fin 4 → ℤ)
        ![2 + (B : ℤ), 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3,
          2 + (B : ℤ) ^ 2, 1 + (B : ℤ) + (B : ℤ) ^ 3] ∧
      ∀ i₀ : Fin 4,
        ¬ AvoidsDominantZeroSum (![1, 1, -1, -1] : Fin 4 → ℤ) i₀ (digitSphereImage 4 2 2 B) := by
  obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := four_binary_vectors_mem_digitSphereImage B
  have hBz : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hlt₁ : 2 + (B : ℤ) < 2 + (B : ℤ) ^ 2 := by nlinarith
  have hlt₂ : 2 + (B : ℤ) ^ 2 < 1 + (B : ℤ) + (B : ℤ) ^ 3 := by
    have hfac : (1 + (B : ℤ) + (B : ℤ) ^ 3) - (2 + (B : ℤ) ^ 2) =
        ((B : ℤ) - 1) * ((B : ℤ) ^ 2 + 1) := by ring
    nlinarith
  have hlt₃ : 1 + (B : ℤ) + (B : ℤ) ^ 3 < 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3 := by nlinarith
  have hrel :
      IsWeightedZeroSumRel (![1, 1, -1, -1] : Fin 4 → ℤ)
        ![2 + (B : ℤ), 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3,
          2 + (B : ℤ) ^ 2, 1 + (B : ℤ) + (B : ℤ) ^ 3] := by
    rw [isWeightedZeroSumRel_def, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  refine ⟨by decide, ?_, ⟨hlt₁, hlt₂, hlt₃⟩, hrel, ?_⟩
  · rw [rdxPosWeightSum_sidon_four]
    linarith
  · intro i₀ hav
    let s : Fin 4 → ℤ :=
      ![2 + (B : ℤ), 1 + (B : ℤ) ^ 2 + (B : ℤ) ^ 3,
        2 + (B : ℤ) ^ 2, 1 + (B : ℤ) + (B : ℤ) ^ 3]
    have hs : ∀ i : Fin 4, s i ∈ digitSphereImage 4 2 2 B := by
      intro i
      fin_cases i
      · exact hm₁
      · exact hm₂
      · exact hm₃
      · exact hm₄
    have heq₀ : s 0 = s i₀ := hav s hs hrel 0 (by decide)
    have heq₂ : s 2 = s i₀ := hav s hs hrel 2 (by decide)
    have h02 : 2 + (B : ℤ) = 2 + (B : ℤ) ^ 2 := heq₀.trans heq₂.symm
    linarith

/-- Concrete `B = 5` instance of `indefinite_four_term_rel_on_digitSphereImage`: the four pairwise
distinct elements `7, 27, 131, 151 ∈ digitSphereImage 4 2 2 5` satisfy `7 + 151 - 27 - 131 = 0`. -/
theorem indefinite_four_term_rel_witness_base_five :
    ({7, 27, 131, 151} : Finset ℤ) ⊆ digitSphereImage 4 2 2 5 ∧
      (1 : ℤ) * 7 + 1 * 151 + (-1) * 27 + (-1) * 131 = 0 ∧
      ∀ i₀ : Fin 4,
        ¬ AvoidsDominantZeroSum (![1, 1, -1, -1] : Fin 4 → ℤ) i₀ (digitSphereImage 4 2 2 5) := by
  have hsub : ({7, 27, 131, 151} : Finset ℤ) ⊆ digitSphereImage 4 2 2 5 := by decide
  exact ⟨hsub, by norm_num, (indefinite_four_term_rel_on_digitSphereImage (by decide)).2.2.2.2⟩

end SmallShellsAndSharpness

end Additive.DigitSphereShell

