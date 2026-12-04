/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Strong
public import TauCeti.Analysis.Convex.Sequence.Interpolation
public import TauCeti.Analysis.Convex.Sequence.SlopeData.Compressed
public import TauCeti.Analysis.Convex.Sequence.Supporting

import PaperLib.Analysis.Convex.UniformConvexJensen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.Analysis.Convex.Sequence.Basic
import TauCeti.Analysis.Convex.Sequence.FiniteSlopeMultiset
import TauCeti.Analysis.Convex.Sequence.SlopeData.Basic
import TauCeti.Data.EReal.Operations

/-!
# Compressed Newton Polygons, Discrete Legendre Duality, and Uniform Convexity

This module bridges compressed finite Newton polygon slope data
(`TauCeti.FiniteCompressedSlopeData`), piecewise-linear Legendre–Fenchel duality
(`TauCeti.linearInterpolate`, `TauCeti.supportingValue`), and quantitative first-order and
Jensen modulus bounds for uniformly convex functions (`UniformConvexOn`). All results are proved
under standard Lean axioms.

## Main results

1. **Compressed Newton polygon geometry** (universe-polymorphic over `[LinearOrder Γ]`):
   - Segment-count bounds and equality characterizations (`compressedSlope_sum_segmentLength`,
     `compressedSlope_segmentCount_bound`, `compressedSlope_segmentCount_eq_zero_iff`,
     `compressedSlope_segmentCount_eq_expand_length_iff`,
     `compressedSlope_segmentCount_eq_expand_length_iff_strictMono`,
     `compressedSlope_segmentCount_mul_le`, `compressedSlope_compress_segmentCount_eq_card_image`,
     `compressedSlope_compress_segmentCount_le`,
     `compressedSlope_compress_segmentCount_eq_length_iff`).
   - Break-point vertices (`segmentBreakAbscissa`, `segmentBreakHeight`, and agreement
     `segmentBreakHeight_coe_eq_heights`).
2. **Discrete and piecewise-linear Legendre–Fenchel duality** on `FiniteCompressedSlopeData ℝ`:
   - `compressedLegendre`, `convexOn_compressedLegendre`, `compressedLegendre_supportingValue`,
     `compressedLegendre_eq_sup_vertices`, and boundary evaluations
     `compressedLegendre_eq_start_of_le_slopes`, `compressedLegendre_eq_end_of_slopes_le`.
   - `compressedSlope_fenchelYoung`, `compressedSlope_compressedLegendre_eq_sSup`,
     `compressedSlope_piecewiseLinear_legendre`, and `compressedSlope_heights_legendre`.
3. **Uniform convexity slope-increment and Jensen bridge**:
   - Discrete second-difference lower bounds
     (`uniformConvex_secondDiff_ge_of_hasFDerivWithinAt`,
     `uniformConvex_secondDiff_ge_of_hasDerivWithinAt`, `uniformConvex_secondDiff_ge_midpoint`).
   - Integer-grid sampling (`sampledUniformConvexSlopeData`,
     `sampledUniformConvexCompressedData`), quantitative slope-increment gaps
     (`uniformConvex_discreteSlope_strictGap`, `uniformConvex_discreteSlope_gap_midpoint`),
     maximal compressed segment count (`uniformConvex_compressedSlope_segmentCount_eq`,
     `uniformConvex_compressedSlope_segmentCount_eq_of_midpoint`), and sampled-height Jensen
     modulus bounds (`uniformConvex_sampledHeights_jensen_modulus_le`,
     `uniformConvex_sampledHeights_adjacent_modulus_le`).
   - Uniform convexity of quadratic and affine model functions
     (`quadraticCompressedSlope_uniformConvexOn`, `affineCompressedSlope_uniformConvexOn`), paired
     with private non-vacuity and sharpness witnesses.

## Source correspondence

Read against the paired outline `\label{sec:compressed-jensen-bridge}`.
-/

public section

open Finset Filter Set

namespace PaperLib.Analysis.SlopeMajorizationInterop

/-! ### Section 1: Compressed Newton polygon geometry and segment count bounds -/

section Geometry

variable {Γ : Type*} [LinearOrder Γ]

private lemma filter_lt_succ {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n => i.val < j.succ.val) =
      insert j (Finset.univ.filter fun i : Fin n => i.val < j.castSucc.val) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Fin.val_castSucc, Nat.lt_succ_iff, le_iff_eq_or_lt, Fin.ext_iff]

/-- The sum of the positive integer segment lengths of a compressed finite Newton polygon equals
the total horizontal length of its expanded unit-slope representation. -/
theorem compressedSlope_sum_segmentLength (d : TauCeti.FiniteCompressedSlopeData Γ) :
    ∑ i : Fin d.segmentCount, (d.segmentLength i : ℕ) = d.expand.length := by
  rw [d.expand_length, Finsupp.sum]
  refine Finset.sum_bij (fun i _ => d.segmentSlope i)
    (fun i _ => d.segmentSlope_mem_support i)
    (fun _ _ _ _ h => d.strictMono_segmentSlope.injective h)
    (fun m hm => ?_) (fun i _ => d.coe_segmentLength i)
  have hm' : m ∈ Set.range d.segmentSlope := by rw [d.range_segmentSlope]; exact hm
  rcases hm' with ⟨i, hi⟩
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- If every maximal segment of a compressed polygon has horizontal length at least `r`, then
`d.segmentCount * r ≤ d.expand.length`. -/
theorem compressedSlope_segmentCount_mul_le (d : TauCeti.FiniteCompressedSlopeData Γ) {r : ℕ}
    (hr : ∀ i : Fin d.segmentCount, r ≤ (d.segmentLength i : ℕ)) :
    d.segmentCount * r ≤ d.expand.length := by
  calc
    d.segmentCount * r = ∑ _i : Fin d.segmentCount, r := by simp
    _ ≤ ∑ i : Fin d.segmentCount, (d.segmentLength i : ℕ) := Finset.sum_le_sum fun i _ => hr i
    _ = d.expand.length := compressedSlope_sum_segmentLength d

/-- The number of maximal straight segments of a compressed finite Newton polygon is at most its
total horizontal length. -/
theorem compressedSlope_segmentCount_bound (d : TauCeti.FiniteCompressedSlopeData Γ) :
    d.segmentCount ≤ d.expand.length := by
  simpa using compressedSlope_segmentCount_mul_le d (r := 1) fun i => (d.segmentLength i).pos

/-- A compressed finite Newton polygon has zero segments if and only if its horizontal length is
zero (a singleton polygon). -/
theorem compressedSlope_segmentCount_eq_zero_iff (d : TauCeti.FiniteCompressedSlopeData Γ) :
    d.segmentCount = 0 ↔ d.expand.length = 0 := by
  constructor
  · intro h0
    rw [← compressedSlope_sum_segmentLength d]
    exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
  · intro h0
    have hle := compressedSlope_segmentCount_bound d
    omega

/-- The segment count equals the total horizontal length if and only if every maximal segment has
unit length. -/
theorem compressedSlope_segmentCount_eq_expand_length_iff
    (d : TauCeti.FiniteCompressedSlopeData Γ) :
    d.segmentCount = d.expand.length ↔ ∀ i : Fin d.segmentCount, (d.segmentLength i : ℕ) = 1 := by
  rw [← compressedSlope_sum_segmentLength d]
  have hiff := Finset.sum_eq_sum_iff_of_le (s := (Finset.univ : Finset (Fin d.segmentCount)))
    (f := fun _ => (1 : ℕ)) (g := fun i => (d.segmentLength i : ℕ))
    (fun i _ => (d.segmentLength i).pos)
  simpa [eq_comm] using hiff

/-- Compressing a unit-slope finite polygon produces as many maximal segments as there are
distinct slopes in the image of `e.slope`. -/
theorem compressedSlope_compress_segmentCount_eq_card_image (e : TauCeti.FiniteSlopeData Γ) :
    e.compress.segmentCount = (Finset.univ.image e.slope).card := by
  rw [e.compress.segmentCount_def]
  congr 1
  ext m
  simp only [Finsupp.mem_support_iff, e.compress_lengths, Nat.pos_iff_ne_zero.symm,
    Multiset.count_pos, e.mem_slopeMultiset, Finset.mem_image, Finset.mem_univ, true_and]

/-- The compressed segment count of any finite unit-slope polygon is bounded above by its
horizontal length. -/
theorem compressedSlope_compress_segmentCount_le (e : TauCeti.FiniteSlopeData Γ) :
    e.compress.segmentCount ≤ e.length := by
  simpa [e.expand_compress] using compressedSlope_segmentCount_bound e.compress

/-- Compressing a finite unit-slope polygon preserves its length if and only if its unit slopes
are strictly increasing. -/
theorem compressedSlope_compress_segmentCount_eq_length_iff (e : TauCeti.FiniteSlopeData Γ) :
    e.compress.segmentCount = e.length ↔ StrictMono e.slope := by
  rw [compressedSlope_compress_segmentCount_eq_card_image e]
  have hiff : (Finset.univ.image e.slope).card = (Finset.univ : Finset (Fin e.length)).card ↔
      Set.InjOn e.slope (Finset.univ : Finset (Fin e.length)) := Finset.card_image_iff
  simp only [Finset.card_univ, Fintype.card_fin] at hiff
  rw [hiff]
  constructor
  · intro hinj
    exact e.monotone.strictMono_of_injective fun a b hab =>
      hinj (Finset.mem_coe.mpr (Finset.mem_univ a))
        (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  · intro hsm a _ b _ hab
    exact hsm.injective hab

/-- The segment count of a compressed finite Newton polygon equals its total horizontal length
if and only if its expanded unit slopes are strictly increasing. -/
theorem compressedSlope_segmentCount_eq_expand_length_iff_strictMono
    (d : TauCeti.FiniteCompressedSlopeData Γ) :
    d.segmentCount = d.expand.length ↔ StrictMono d.expand.slope := by
  simpa [d.compress_expand] using compressedSlope_compress_segmentCount_eq_length_iff d.expand

/-- The horizontal abscissa of the `j`-th break-point vertex of a compressed finite Newton
polygon. -/
noncomputable def segmentBreakAbscissa (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) : ℕ :=
  d.start + ∑ i : Fin d.segmentCount with i.val < j.val, (d.segmentLength i : ℕ)

/-- Definitional expansion of `segmentBreakAbscissa`. -/
theorem segmentBreakAbscissa_def (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) :
    segmentBreakAbscissa d j =
      d.start + ∑ i : Fin d.segmentCount with i.val < j.val, (d.segmentLength i : ℕ) := by
  rfl

/-- The initial break-point abscissa equals `d.start`. -/
@[simp]
theorem segmentBreakAbscissa_zero (d : TauCeti.FiniteCompressedSlopeData Γ) :
    segmentBreakAbscissa d 0 = d.start := by
  simp [segmentBreakAbscissa_def]

/-- The final break-point abscissa equals `d.start + d.expand.length`. -/
@[simp]
theorem segmentBreakAbscissa_last (d : TauCeti.FiniteCompressedSlopeData Γ) :
    segmentBreakAbscissa d (Fin.last d.segmentCount) = d.start + d.expand.length := by
  rw [segmentBreakAbscissa_def, ← compressedSlope_sum_segmentLength d]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp

/-- Advancing from the `j`-th to the `(j + 1)`-th break point increases the abscissa by the
length of the `j`-th maximal segment. -/
theorem segmentBreakAbscissa_succ (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) :
    segmentBreakAbscissa d j.succ =
      segmentBreakAbscissa d j.castSucc + (d.segmentLength j : ℕ) := by
  rw [segmentBreakAbscissa_def, segmentBreakAbscissa_def, add_assoc]
  congr 1
  rw [filter_lt_succ j, Finset.sum_insert (by simp), add_comm]

/-- The break-point abscissae of a compressed finite Newton polygon are strictly increasing. -/
theorem segmentBreakAbscissa_strictMono (d : TauCeti.FiniteCompressedSlopeData Γ) :
    StrictMono (segmentBreakAbscissa d) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j => ?_
  rw [segmentBreakAbscissa_succ]
  exact Nat.lt_add_of_pos_right (d.segmentLength j).pos

/-- Every break-point abscissa is at least `d.start`. -/
theorem segmentBreakAbscissa_ge_start (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) :
    d.start ≤ segmentBreakAbscissa d j := by
  rw [← segmentBreakAbscissa_zero d]
  exact (segmentBreakAbscissa_strictMono d).monotone (Fin.zero_le j)

/-- Every break-point abscissa is at most `d.start + d.expand.length`. -/
theorem segmentBreakAbscissa_le_end (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) :
    segmentBreakAbscissa d j ≤ d.start + d.expand.length := by
  rw [← segmentBreakAbscissa_last d]
  exact (segmentBreakAbscissa_strictMono d).monotone (Fin.le_last j)

private noncomputable def segOffset (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) : ℕ :=
  ∑ i : Fin d.segmentCount with i.val < j.val, (d.segmentLength i : ℕ)

private lemma segOffset_zero (d : TauCeti.FiniteCompressedSlopeData Γ) : segOffset d 0 = 0 := by
  simp [segOffset]

private lemma segOffset_last (d : TauCeti.FiniteCompressedSlopeData Γ) :
    segOffset d (Fin.last d.segmentCount) = d.expand.length := by
  have h := segmentBreakAbscissa_last d
  rw [segmentBreakAbscissa_def] at h
  exact Nat.add_left_cancel h

private lemma segOffset_succ (d : TauCeti.FiniteCompressedSlopeData Γ) (j : Fin d.segmentCount) :
    segOffset d j.succ = segOffset d j.castSucc + (d.segmentLength j : ℕ) := by
  have h := segmentBreakAbscissa_succ d j
  rw [segmentBreakAbscissa_def, segmentBreakAbscissa_def, add_assoc] at h
  exact Nat.add_left_cancel h

private lemma segOffset_le_length (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) :
    segOffset d j ≤ d.expand.length := by
  have h := segmentBreakAbscissa_le_end d j
  rw [segmentBreakAbscissa_def] at h
  dsimp [segOffset]
  omega

private lemma card_expand_slope_eq_segmentSlope (d : TauCeti.FiniteCompressedSlopeData Γ)
    (i : Fin d.segmentCount) :
    (Finset.univ.filter fun k : Fin d.expand.length =>
      d.expand.slope k = d.segmentSlope i).card = (d.segmentLength i : ℕ) := by
  have hcount := d.expand.count_slopeMultiset (d.segmentSlope i)
  rw [d.slopeMultiset_expand, Finsupp.count_toMultiset, ← d.coe_segmentLength i] at hcount
  exact hcount.symm

private lemma card_expand_slope_lt_segmentSlope (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) :
    (Finset.univ.filter fun k : Fin d.expand.length =>
      d.expand.slope k < d.segmentSlope j).card = segOffset d j.castSucc := by
  have hmem_range : ∀ k : Fin d.expand.length,
      ∃ i : Fin d.segmentCount, d.expand.slope k = d.segmentSlope i := by
    intro k
    have hmem : d.expand.slope k ∈ d.expand.slopeMultiset :=
      d.expand.mem_slopeMultiset.mpr ⟨k, rfl⟩
    rw [d.slopeMultiset_expand, Finsupp.mem_toMultiset] at hmem
    have hr : d.expand.slope k ∈ Set.range d.segmentSlope := by
      rw [d.range_segmentSlope]; exact hmem
    rcases hr with ⟨i, hi⟩
    exact ⟨i, hi.symm⟩
  have hbiUnion :
      (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k < d.segmentSlope j) =
        (Finset.univ.filter fun i : Fin d.segmentCount => i.val < j.val).biUnion fun i =>
          Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k =
            d.segmentSlope i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hlt
      rcases hmem_range k with ⟨i, hi⟩
      refine ⟨i, ?_, hi⟩
      rw [hi] at hlt
      exact d.strictMono_segmentSlope.lt_iff_lt.mp hlt
    · rintro ⟨i, hij, hi⟩
      rw [hi]
      exact d.strictMono_segmentSlope hij
  rw [hbiUnion, Finset.card_biUnion]
  · simp only [segOffset, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun i _ => card_expand_slope_eq_segmentSlope d i
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hne (d.strictMono_segmentSlope.injective (hk₁.symm.trans hk₂))

private lemma card_expand_slope_le_segmentSlope (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) :
    (Finset.univ.filter fun k : Fin d.expand.length =>
      d.expand.slope k ≤ d.segmentSlope j).card = segOffset d j.succ := by
  have hdisj :
      Disjoint
        (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k < d.segmentSlope j)
        (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k =
          d.segmentSlope j) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hk₁.ne hk₂
  have hunion :
      (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k ≤ d.segmentSlope j) =
        (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k < d.segmentSlope j) ∪
        (Finset.univ.filter fun k : Fin d.expand.length => d.expand.slope k =
          d.segmentSlope j) := by
    ext k; simp [le_iff_lt_or_eq]
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_expand_slope_lt_segmentSlope,
    card_expand_slope_eq_segmentSlope, segOffset_succ]

private lemma card_filter_lt_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun k' : Fin n => k'.val < k.val).card = k.val := by
  have h : (Finset.univ.filter fun k' : Fin n => k'.val < k.val) =
      (Finset.univ : Finset (Fin k.val)).map
        ⟨fun t => ⟨t.val, lt_trans t.isLt k.isLt⟩, fun a b hab => by
          ext; simpa using congrArg Fin.val hab⟩ := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hk' => ⟨⟨k'.val, hk'⟩, rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.isLt⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_le_fin {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun k' : Fin n => k'.val ≤ k.val).card = k.val + 1 := by
  have h : (Finset.univ.filter fun k' : Fin n => k'.val ≤ k.val) =
      (Finset.univ : Finset (Fin (k.val + 1))).map
        ⟨fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt k.isLt⟩, fun a b hab => by
          ext; simpa using congrArg Fin.val hab⟩ := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hk' => ⟨⟨k'.val, Nat.lt_succ_of_le hk'⟩, rfl⟩,
      fun ⟨t, ht⟩ => ht ▸ Nat.lt_succ_iff.mp t.isLt⟩
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma expand_slope_eq_segmentSlope (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) (k : Fin d.expand.length)
    (hlo : segOffset d j.castSucc ≤ k.val) (hhi : k.val < segOffset d j.succ) :
    d.expand.slope k = d.segmentSlope j := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hsub :
        (Finset.univ.filter fun k' : Fin d.expand.length => d.expand.slope k' ≤ d.segmentSlope j) ⊆
          Finset.univ.filter fun k' : Fin d.expand.length => k'.val < k.val := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      by_contra hge
      push Not at hge
      exact (hgt.trans_le (d.expand.monotone hge)).not_ge hk'
    have hcard := Finset.card_le_card hsub
    rw [card_expand_slope_le_segmentSlope, card_filter_lt_fin] at hcard
    omega
  · by_contra hlt
    push Not at hlt
    have hsub :
        (Finset.univ.filter fun k' : Fin d.expand.length => k'.val ≤ k.val) ⊆
          Finset.univ.filter fun k' : Fin d.expand.length =>
            d.expand.slope k' < d.segmentSlope j := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      exact (d.expand.monotone hk').trans_lt hlt
    have hcard := Finset.card_le_card hsub
    rw [card_expand_slope_lt_segmentSlope, card_filter_le_fin] at hcard
    omega

private lemma exists_segment_of_lt_expand_length (d : TauCeti.FiniteCompressedSlopeData Γ)
    {m : ℕ} (hm : m < d.expand.length) :
    ∃ j : Fin d.segmentCount, segOffset d j.castSucc ≤ m ∧ m < segOffset d j.succ := by
  have haux : ∀ (r : ℕ) (hr : r ≤ d.segmentCount),
      m < segOffset d ⟨r, Nat.lt_succ_of_le hr⟩ →
      ∃ j : Fin d.segmentCount, j.val < r ∧ segOffset d j.castSucc ≤ m ∧
        m < segOffset d j.succ := by
    intro r
    induction r with
    | zero =>
      intro _ hlt
      have h0 : segOffset d ⟨0, Nat.zero_lt_succ _⟩ = 0 := segOffset_zero d
      omega
    | succ r ih =>
      intro hr hlt
      let j : Fin d.segmentCount := ⟨r, hr⟩
      have hj_succ : (⟨r + 1, Nat.lt_succ_of_le hr⟩ : Fin (d.segmentCount + 1)) = j.succ := rfl
      have hj_cast : (⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ : Fin (d.segmentCount + 1)) =
          j.castSucc := rfl
      by_cases hmid : m < segOffset d j.castSucc
      · rcases ih (Nat.le_of_succ_le hr) (by rwa [hj_cast]) with ⟨i, hi_lt, hlo, hhi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi_lt, hlo, hhi⟩
      · push Not at hmid
        exact ⟨j, Nat.lt_succ_self r, hmid, by rwa [← hj_succ]⟩
  have hlast : (⟨d.segmentCount, Nat.lt_succ_self _⟩ : Fin (d.segmentCount + 1)) =
      Fin.last d.segmentCount := rfl
  have hlt_last : m < segOffset d ⟨d.segmentCount, Nat.lt_succ_self _⟩ := by
    rw [hlast, segOffset_last]
    exact hm
  rcases haux d.segmentCount le_rfl hlt_last with ⟨j, _, hlo, hhi⟩
  exact ⟨j, hlo, hhi⟩

/-- The vertical height at the `j`-th break-point vertex of a compressed finite Newton polygon. -/
noncomputable def segmentBreakHeight [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) : Γ :=
  d.initialHeight +
    ∑ i : Fin d.segmentCount with i.val < j.val, (d.segmentLength i : ℕ) • d.segmentSlope i

/-- Definitional expansion of `segmentBreakHeight`. -/
theorem segmentBreakHeight_def [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin (d.segmentCount + 1)) :
    segmentBreakHeight d j =
      d.initialHeight +
        ∑ i : Fin d.segmentCount with i.val < j.val,
          (d.segmentLength i : ℕ) • d.segmentSlope i := by
  rfl

/-- The initial break-point height equals `d.initialHeight`. -/
@[simp]
theorem segmentBreakHeight_zero [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ) :
    segmentBreakHeight d 0 = d.initialHeight := by
  simp [segmentBreakHeight_def]

/-- Advancing from the `j`-th to the `(j + 1)`-th break point increases the height by
`(d.segmentLength j : ℕ) • d.segmentSlope j`. -/
theorem segmentBreakHeight_succ [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) :
    segmentBreakHeight d j.succ =
      segmentBreakHeight d j.castSucc + (d.segmentLength j : ℕ) • d.segmentSlope j := by
  rw [segmentBreakHeight_def, segmentBreakHeight_def, add_assoc]
  congr 1
  rw [filter_lt_succ j, Finset.sum_insert (by simp), add_comm]

/-- The final break-point height equals `d.initialHeight + d.lengths.sum (fun m k => k • m)`. -/
@[simp]
theorem segmentBreakHeight_last [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ) :
    segmentBreakHeight d (Fin.last d.segmentCount) =
      d.initialHeight + d.lengths.sum (fun m k => k • m) := by
  rw [segmentBreakHeight_def, Finsupp.sum]
  congr 1
  have hfull :
      (Finset.univ.filter fun i : Fin d.segmentCount => i.val < (Fin.last d.segmentCount).val) =
        Finset.univ := by
    ext i; simp
  rw [hfull]
  refine Finset.sum_bij (fun i _ => d.segmentSlope i)
    (fun i _ => d.segmentSlope_mem_support i)
    (fun _ _ _ _ h => d.strictMono_segmentSlope.injective h)
    (fun m hm => ?_) (fun i _ => by rw [d.coe_segmentLength i])
  have hm' : m ∈ Set.range d.segmentSlope := by rw [d.range_segmentSlope]; exact hm
  rcases hm' with ⟨i, hi⟩
  exact ⟨i, Finset.mem_univ i, hi⟩

private lemma prefixSum_segOffset_add [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) :
    ∀ t : ℕ, t ≤ (d.segmentLength j : ℕ) →
      TauCeti.prefixSum (segOffset d j.castSucc + t) d.expand.slope =
        TauCeti.prefixSum (segOffset d j.castSucc) d.expand.slope + t • d.segmentSlope j
  | 0, _ => by simp
  | t + 1, ht => by
    have ht_lt : segOffset d j.castSucc + t < d.expand.length := by
      have h1 : segOffset d j.castSucc + t < segOffset d j.succ := by rw [segOffset_succ]; omega
      exact lt_of_lt_of_le h1 (segOffset_le_length d j.succ)
    rw [← add_assoc, TauCeti.prefixSum_succ ht_lt,
      prefixSum_segOffset_add d j t (Nat.le_of_succ_le ht), add_assoc, add_nsmul, one_nsmul]
    congr 2
    exact expand_slope_eq_segmentSlope d j ⟨segOffset d j.castSucc + t, ht_lt⟩
      (Nat.le_add_right _ _) (by dsimp only; rw [segOffset_succ]; omega)

private lemma prefixSum_segOffset [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ) :
    ∀ j : Fin (d.segmentCount + 1),
      TauCeti.prefixSum (segOffset d j) d.expand.slope =
        ∑ i : Fin d.segmentCount with i.val < j.val,
          (d.segmentLength i : ℕ) • d.segmentSlope i := by
  refine Fin.induction (by simp [segOffset_zero, TauCeti.prefixSum_zero]) fun j ih => ?_
  rw [segOffset_succ, prefixSum_segOffset_add d j (d.segmentLength j : ℕ) le_rfl, ih,
    filter_lt_succ j, Finset.sum_insert (by simp), add_comm]

/-- At every break-point abscissa `segmentBreakAbscissa d j`, the polygon height `d.heights`
coincides with `segmentBreakHeight d j`. -/
theorem segmentBreakHeight_coe_eq_heights [AddCommMonoid Γ]
    (d : TauCeti.FiniteCompressedSlopeData Γ) (j : Fin (d.segmentCount + 1)) :
    ((segmentBreakHeight d j : Γ) : WithTop Γ) = d.heights (segmentBreakAbscissa d j) := by
  rw [d.heights_def, segmentBreakAbscissa_def, ← d.expand_start]
  have hle : segOffset d j ≤ d.expand.length := segOffset_le_length d j
  change _ = d.expand.heights (d.expand.start + segOffset d j)
  rw [d.expand.heights_start_add hle, d.expand_initialHeight, prefixSum_segOffset d j,
    segmentBreakHeight_def]

private lemma heights_on_segment [AddCommMonoid Γ] (d : TauCeti.FiniteCompressedSlopeData Γ)
    (j : Fin d.segmentCount) {t : ℕ} (ht : t ≤ (d.segmentLength j : ℕ)) :
    d.heights (segmentBreakAbscissa d j.castSucc + t) =
      ((segmentBreakHeight d j.castSucc + t • d.segmentSlope j : Γ) : WithTop Γ) := by
  have hle : segOffset d j.castSucc + t ≤ d.expand.length := by
    have h1 : segOffset d j.castSucc + t ≤ segOffset d j.succ := by rw [segOffset_succ]; omega
    exact h1.trans (segOffset_le_length d j.succ)
  rw [d.heights_def, segmentBreakAbscissa_def, ← d.expand_start, add_assoc]
  change d.expand.heights (d.expand.start + (segOffset d j.castSucc + t)) = _
  rw [d.expand.heights_start_add hle, d.expand_initialHeight,
    prefixSum_segOffset_add d j t ht, prefixSum_segOffset d j.castSucc,
    segmentBreakHeight_def, add_assoc]

end Geometry

/-! ### Section 2: Discrete and piecewise-linear Legendre–Fenchel duality -/

section LegendreDuality

/-- The discrete Legendre–Fenchel conjugate of a real compressed finite Newton polygon at dual
slope `σ`. -/
noncomputable def compressedLegendre (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (d.expand.length + 1) =>
    σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀

/-- Definitional expansion of `compressedLegendre`. -/
theorem compressedLegendre_def (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ) :
    compressedLegendre d σ =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (d.expand.length + 1) =>
        σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀ := by
  rfl

/-- Each integer node `d.start + k` bounds `compressedLegendre d σ` from below. -/
theorem le_compressedLegendre (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ)
    (k : Fin (d.expand.length + 1)) :
    σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀ ≤ compressedLegendre d σ :=
  Finset.le_sup' (f := fun k : Fin (d.expand.length + 1) =>
    σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀) (Finset.mem_univ k)

/-- Universal characterization of upper bounds for `compressedLegendre d σ`. -/
theorem compressedLegendre_le_iff (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ r : ℝ) :
    compressedLegendre d σ ≤ r ↔
      ∀ k : Fin (d.expand.length + 1),
        σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀ ≤ r := by
  rw [compressedLegendre_def, Finset.sup'_le_iff]
  simp

/-- Each integer node `n` in `[d.start, d.start + d.expand.length]` bounds `compressedLegendre`
from below. -/
theorem le_compressedLegendre_of_mem (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ)
    {n : ℕ} (hlo : d.start ≤ n) (hhi : n ≤ d.start + d.expand.length) :
    σ * (n : ℝ) - (d.heights n).untop₀ ≤ compressedLegendre d σ := by
  let k : Fin (d.expand.length + 1) := ⟨n - d.start, by omega⟩
  have hk : d.start + k.val = n := by dsimp [k]; omega
  simpa [hk] using le_compressedLegendre d σ k

/-- The discrete Legendre–Fenchel conjugate `compressedLegendre d` is convex on `ℝ`. -/
theorem convexOn_compressedLegendre (d : TauCeti.FiniteCompressedSlopeData ℝ) :
    ConvexOn ℝ Set.univ (compressedLegendre d) := by
  refine ⟨convex_univ, fun σ₁ _ σ₂ _ a b ha hb hab => ?_⟩
  rw [compressedLegendre_le_iff]
  intro k
  have h1 := le_compressedLegendre d σ₁ k
  have h2 := le_compressedLegendre d σ₂ k
  have hcomb :
      (a • σ₁ + b • σ₂) * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀ =
        a * (σ₁ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀) +
          b * (σ₂ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀) := by
    simp only [smul_eq_mul]
    calc
      (a * σ₁ + b * σ₂) * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀
          = (a * σ₁ + b * σ₂) * (d.start + k : ℕ) -
              (a + b) * (d.heights (d.start + k)).untop₀ := by rw [hab, one_mul]
      _ = a * (σ₁ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀) +
            b * (σ₂ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀) := by ring
  rw [hcomb, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The discrete Legendre–Fenchel conjugate is the negation of `TauCeti.supportingValue`. -/
theorem compressedLegendre_supportingValue (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ) :
    TauCeti.supportingValue d.heights σ = ((-(compressedLegendre d σ) : ℝ) : EReal) := by
  apply le_antisymm
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin (d.expand.length + 1) =>
        σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀)
    have hle := TauCeti.supportingValue_le d.heights σ (d.start + k)
    have hne : d.heights (d.start + k) ≠ ⊤ := by
      rw [d.heights_ne_top_iff, ← d.expand_length]; omega
    have hcoe : ((d.heights (d.start + k)).untop₀ : WithTop ℝ) = d.heights (d.start + k) :=
      WithTop.coe_untop₀_of_ne_top hne
    have hto : (d.heights (d.start + k)).toEReal = ((d.heights (d.start + k)).untop₀ : EReal) := by
      conv_lhs => rw [← hcoe]
      exact WithTop.toEReal_coe _
    have heq : (d.heights (d.start + k)).untop₀ - σ * (d.start + k : ℕ) =
        -(compressedLegendre d σ) := by
      rw [compressedLegendre_def, hk]; ring
    rw [hto, ← EReal.coe_sub, heq] at hle
    exact hle
  · rw [TauCeti.coe_le_supportingValue_iff_untop₀]
    intro n hn
    rw [d.heights_ne_top_iff, ← d.expand_length] at hn
    linarith [le_compressedLegendre_of_mem d σ hn.1 hn.2]

/-- Vertex reduction: the Legendre–Fenchel conjugate of a compressed finite Newton polygon depends
only on its `segmentCount + 1` break-point vertices. -/
theorem compressedLegendre_eq_sup_vertices (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ) :
    compressedLegendre d σ =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d.segmentCount + 1) =>
        σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j := by
  apply le_antisymm
  · rw [compressedLegendre_le_iff]
    intro k
    set M := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d.segmentCount + 1) =>
      σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j
    have hvertex : ∀ j : Fin (d.segmentCount + 1),
        σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j ≤ M := fun j =>
      Finset.le_sup' (f := fun j : Fin (d.segmentCount + 1) =>
        σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j) (Finset.mem_univ j)
    by_cases hlast : k.val = d.expand.length
    · have habs : d.start + k.val = segmentBreakAbscissa d (Fin.last d.segmentCount) := by
        rw [segmentBreakAbscissa_last, hlast]
      have hh : (d.heights (d.start + k.val)).untop₀ =
          segmentBreakHeight d (Fin.last d.segmentCount) := by
        rw [habs, ← segmentBreakHeight_coe_eq_heights d (Fin.last d.segmentCount)]
        exact WithTop.untop₀_coe _
      rw [hh, habs]
      exact hvertex (Fin.last d.segmentCount)
    · have hlt : k.val < d.expand.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) hlast
      rcases exists_segment_of_lt_expand_length d hlt with ⟨j, hlo, hhi⟩
      set t : ℕ := k.val - segOffset d j.castSucc
      set L : ℕ := (d.segmentLength j : ℕ)
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (d.segmentLength j).pos
      have ht_le : t ≤ L := by have hs := segOffset_succ d j; omega
      have habs : d.start + k.val = segmentBreakAbscissa d j.castSucc + t := by
        change d.start + k.val = d.start + segOffset d j.castSucc + t
        omega
      have hh : (d.heights (d.start + k.val)).untop₀ =
          segmentBreakHeight d j.castSucc + (t : ℝ) * d.segmentSlope j := by
        rw [habs, heights_on_segment d j ht_le, WithTop.untop₀_coe, nsmul_eq_mul]
      have h0 := hvertex j.castSucc
      have h1 := hvertex j.succ
      rw [segmentBreakAbscissa_succ, segmentBreakHeight_succ, Nat.cast_add, nsmul_eq_mul] at h1
      have hw1 : 0 ≤ ((L : ℝ) - (t : ℝ)) / (L : ℝ) :=
        div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ht_le)) hLpos.le
      have hw2 : 0 ≤ (t : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg t) hLpos.le
      have hlin :
          σ * ((d.start + k.val : ℕ) : ℝ) - (d.heights (d.start + k.val)).untop₀ =
            (((L : ℝ) - (t : ℝ)) / (L : ℝ)) *
                (σ * (segmentBreakAbscissa d j.castSucc : ℝ) - segmentBreakHeight d j.castSucc) +
              ((t : ℝ) / (L : ℝ)) *
                (σ * ((segmentBreakAbscissa d j.castSucc : ℝ) + (L : ℝ)) -
                  (segmentBreakHeight d j.castSucc + (L : ℝ) * d.segmentSlope j)) := by
        rw [hh, habs, Nat.cast_add]
        field_simp [hLpos.ne']
        ring
      have hle_comb := add_le_add (mul_le_mul_of_nonneg_left h0 hw1)
        (mul_le_mul_of_nonneg_left h1 hw2)
      have hsum_w : (((L : ℝ) - (t : ℝ)) / (L : ℝ)) * M + ((t : ℝ) / (L : ℝ)) * M = M := by
        field_simp [hLpos.ne']; ring
      linarith
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hh : (d.heights (segmentBreakAbscissa d j)).untop₀ = segmentBreakHeight d j := by
      rw [← segmentBreakHeight_coe_eq_heights d j, WithTop.untop₀_coe]
    rw [← hh]
    exact le_compressedLegendre_of_mem d σ (segmentBreakAbscissa_ge_start d j)
      (segmentBreakAbscissa_le_end d j)

/-- Boundary formula: if `σ` does not exceed any segment slope of `d`, then the Legendre–Fenchel
conjugate is attained at the left endpoint `d.start`. -/
theorem compressedLegendre_eq_start_of_le_slopes (d : TauCeti.FiniteCompressedSlopeData ℝ)
    {σ : ℝ} (hσ : ∀ i : Fin d.segmentCount, σ ≤ d.segmentSlope i) :
    compressedLegendre d σ = σ * (d.start : ℝ) - d.initialHeight := by
  rw [compressedLegendre_eq_sup_vertices]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    refine Fin.induction (by simp) (fun i ih => ?_) j
    rw [segmentBreakAbscissa_succ, segmentBreakHeight_succ, Nat.cast_add, nsmul_eq_mul]
    have hstep : (d.segmentLength i : ℕ) * (σ - d.segmentSlope i) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (hσ i))
    linarith
  · have h0 := Finset.le_sup' (f := fun j : Fin (d.segmentCount + 1) =>
      σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j) (Finset.mem_univ (0 : Fin _))
    simpa only [segmentBreakAbscissa_zero, segmentBreakHeight_zero] using h0

/-- Boundary formula: if `σ` is at least every segment slope of `d`, then the Legendre–Fenchel
conjugate is attained at the right endpoint `d.start + d.expand.length`. -/
theorem compressedLegendre_eq_end_of_slopes_le (d : TauCeti.FiniteCompressedSlopeData ℝ)
    {σ : ℝ} (hσ : ∀ i : Fin d.segmentCount, d.segmentSlope i ≤ σ) :
    compressedLegendre d σ =
      σ * ((d.start + d.expand.length : ℕ) : ℝ) -
        (d.heights (d.start + d.expand.length)).untop₀ := by
  rw [compressedLegendre_eq_sup_vertices]
  have hlast_h : (d.heights (d.start + d.expand.length)).untop₀ =
      segmentBreakHeight d (Fin.last d.segmentCount) := by
    rw [← segmentBreakAbscissa_last d, ← segmentBreakHeight_coe_eq_heights d (Fin.last _),
      WithTop.untop₀_coe]
  rw [hlast_h, ← segmentBreakAbscissa_last d]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    have hmono : Monotone fun r : Fin (d.segmentCount + 1) =>
        σ * (segmentBreakAbscissa d r : ℝ) - segmentBreakHeight d r := by
      refine Fin.monotone_iff_le_succ.mpr fun i => ?_
      rw [segmentBreakAbscissa_succ, segmentBreakHeight_succ, Nat.cast_add, nsmul_eq_mul]
      have hstep : 0 ≤ (d.segmentLength i : ℕ) * (σ - d.segmentSlope i) :=
        mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hσ i))
      linarith
    exact hmono (Fin.le_last j)
  · exact Finset.le_sup' (f := fun j : Fin (d.segmentCount + 1) =>
      σ * (segmentBreakAbscissa d j : ℝ) - segmentBreakHeight d j)
      (Finset.mem_univ (Fin.last d.segmentCount))

/-- Fenchel–Young inequality for the piecewise-linear interpolation of a compressed finite Newton
polygon. -/
theorem compressedSlope_fenchelYoung (d : TauCeti.FiniteCompressedSlopeData ℝ) (σ : ℝ)
    {x : ℝ} (hx : x ∈ TauCeti.interpolationDomain d.heights) :
    σ * x - TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x ≤
      compressedLegendre d σ := by
  have hdom : TauCeti.interpolationDomain d.heights =
      Set.Icc (d.start : ℝ) ((d.start + d.expand.length : ℕ) : ℝ) := by
    simpa [d.expand_length] using
      TauCeti.interpolationDomain_eq_Icc (h := d.heights) (fun _ => d.heights_ne_top_iff)
  rw [hdom] at hx
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg d.start) hx.1
  by_cases htop : x = ((d.start + d.expand.length : ℕ) : ℝ)
  · subst htop
    rw [TauCeti.linearInterpolate_natCast]
    exact le_compressedLegendre_of_mem d σ (Nat.le_add_right _ _) le_rfl
  · have hx_lt : x < ((d.start + d.expand.length : ℕ) : ℝ) := lt_of_le_of_ne hx.2 htop
    set n : ℕ := ⌊x⌋₊
    have hn_lo : d.start ≤ n := Nat.le_floor hx.1
    have hn_lt : n < d.start + d.expand.length := (Nat.floor_lt hx0).mpr hx_lt
    have hx_lo : (n : ℝ) ≤ x := Nat.floor_le hx0
    have hx_hi : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    set t : ℝ := x - (n : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr hx_lo
    have ht1 : t ≤ 1 := by linarith
    have hlin : TauCeti.linearInterpolate (fun m => (d.heights m).untop₀) x =
        (1 - t) * (d.heights n).untop₀ + t * (d.heights (n + 1)).untop₀ := by
      rw [TauCeti.linearInterpolate_def]; dsimp [n, t]; ring
    have hx_comb : x = (1 - t) * (n : ℝ) + t * ((n + 1 : ℕ) : ℝ) := by
      push_cast; dsimp [t]; ring
    have h0 := le_compressedLegendre_of_mem d σ hn_lo hn_lt.le
    have h1 := le_compressedLegendre_of_mem d σ (Nat.le_succ_of_le hn_lo) hn_lt
    have hrew :
        σ * x - TauCeti.linearInterpolate (fun m => (d.heights m).untop₀) x =
          (1 - t) * (σ * (n : ℝ) - (d.heights n).untop₀) +
            t * (σ * ((n + 1 : ℕ) : ℝ) - (d.heights (n + 1)).untop₀) := by
      rw [hlin, hx_comb]; ring
    rw [hrew]
    have hbound := add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left h1 ht0)
    linarith

/-- The discrete Legendre–Fenchel conjugate equals the continuous supremum of `σ * x - L(x)`
over the interpolation domain of `d.heights`. -/
theorem compressedSlope_compressedLegendre_eq_sSup (d : TauCeti.FiniteCompressedSlopeData ℝ)
    (σ : ℝ) :
    compressedLegendre d σ =
      sSup {y : ℝ | ∃ x ∈ TauCeti.interpolationDomain d.heights,
        y = σ * x - TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x} := by
  set S : Set ℝ := {y : ℝ | ∃ x ∈ TauCeti.interpolationDomain d.heights,
    y = σ * x - TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x}
  have hne : S.Nonempty := by
    refine ⟨σ * (d.start : ℝ) -
      TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) (d.start : ℝ),
      (d.start : ℝ), ?_, rfl⟩
    rw [TauCeti.natCast_mem_interpolationDomain, d.heights_start]
    exact WithTop.coe_ne_top
  have hbdd : BddAbove S := by
    refine ⟨compressedLegendre d σ, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact compressedSlope_fenchelYoung d σ hx
  apply le_antisymm
  · rw [compressedLegendre_le_iff]
    intro k
    have hmem : ((d.start + k : ℕ) : ℝ) ∈ TauCeti.interpolationDomain d.heights := by
      rw [TauCeti.natCast_mem_interpolationDomain, d.heights_ne_top_iff, ← d.expand_length]
      omega
    have hin : σ * (d.start + k : ℕ) - (d.heights (d.start + k)).untop₀ ∈ S :=
      ⟨((d.start + k : ℕ) : ℝ), hmem, by rw [TauCeti.linearInterpolate_natCast]⟩
    exact le_csSup hbdd hin
  · refine csSup_le hne ?_
    rintro y ⟨x, hx, rfl⟩
    exact compressedSlope_fenchelYoung d σ hx

/-- Fenchel–Moreau biconjugate reconstruction: the piecewise-linear interpolation of a compressed
finite Newton polygon equals the Legendre–Fenchel biconjugate of `compressedLegendre d` on its
entire interpolation domain. -/
theorem compressedSlope_piecewiseLinear_legendre (d : TauCeti.FiniteCompressedSlopeData ℝ)
    {x : ℝ} (hx : x ∈ TauCeti.interpolationDomain d.heights) :
    TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x =
      sSup {y : ℝ | ∃ σ : ℝ, y = σ * x - compressedLegendre d σ} := by
  set S : Set ℝ := {y : ℝ | ∃ σ : ℝ, y = σ * x - compressedLegendre d σ}
  have hne : S.Nonempty := ⟨0 * x - compressedLegendre d 0, 0, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x, ?_⟩
    rintro y ⟨σ, rfl⟩
    linarith [compressedSlope_fenchelYoung d σ hx]
  apply le_antisymm
  · obtain ⟨c, m, hmin, heq⟩ :=
      d.isConvexSeq_heights.exists_affine_minorant_eq_linearInterpolate hx
    have hleg : compressedLegendre d m ≤ -c := by
      rw [compressedLegendre_le_iff]
      intro k
      have hk := hmin (d.start + k)
      have hne_top : d.heights (d.start + k) ≠ ⊤ := by
        rw [d.heights_ne_top_iff, ← d.expand_length]; omega
      have hcoe : ((d.heights (d.start + k)).untop₀ : WithTop ℝ) = d.heights (d.start + k) :=
        WithTop.coe_untop₀_of_ne_top hne_top
      rw [← hcoe, WithTop.coe_le_coe] at hk
      linarith
    calc
      TauCeti.linearInterpolate (fun n => (d.heights n).untop₀) x = c + m * x := heq.symm
      _ ≤ m * x - compressedLegendre d m := by linarith
      _ ≤ sSup S := le_csSup hbdd ⟨m, rfl⟩
  · refine csSup_le hne ?_
    rintro y ⟨σ, rfl⟩
    linarith [compressedSlope_fenchelYoung d σ hx]

/-- Integer-node Fenchel–Moreau biconjugate reconstruction for the heights of a compressed finite
Newton polygon. -/
theorem compressedSlope_heights_legendre (d : TauCeti.FiniteCompressedSlopeData ℝ)
    {n : ℕ} (hlo : d.start ≤ n) (hhi : n ≤ d.start + d.expand.length) :
    (d.heights n).untop₀ =
      sSup {y : ℝ | ∃ σ : ℝ, y = σ * (n : ℝ) - compressedLegendre d σ} := by
  have hx : (n : ℝ) ∈ TauCeti.interpolationDomain d.heights := by
    rw [TauCeti.natCast_mem_interpolationDomain, d.heights_ne_top_iff, ← d.expand_length]
    exact ⟨hlo, hhi⟩
  simpa [TauCeti.linearInterpolate_natCast] using compressedSlope_piecewiseLinear_legendre d hx

end LegendreDuality

/-! ### Section 3: Quantitative discrete slope-increment and Jensen bounds from `UniformConvexOn` -/

section UniformConvexBridge

/-- Symmetric discrete second-difference lower bound for a Fréchet-differentiable uniformly convex
function on a real normed space. -/
theorem uniformConvex_secondDiff_ge_of_hasFDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {φ : ℝ → ℝ} {f : E → ℝ}
    (hf : UniformConvexOn s φ f) {x v : E}
    (hx : x ∈ s) (hxp : x + v ∈ s) (hxm : x - v ∈ s)
    {f' : E →L[ℝ] ℝ} (hf' : HasFDerivWithinAt f f' s x) :
    2 * φ ‖v‖ ≤ (f (x + v) - f x) - (f x - f (x - v)) := by
  have hφ0 : φ 0 ≤ 0 := Convex.UniformConvexOn.nonpos_zero hf ⟨x, hx⟩
  have hp := Convex.UniformConvexOn.add_fderiv_add_le hf hφ0 hx hxp hf'
  have hm := Convex.UniformConvexOn.add_fderiv_add_le hf hφ0 hx hxm hf'
  rw [add_sub_cancel_left] at hp
  rw [show (x - v) - x = -v by abel, map_neg, norm_neg] at hm
  linarith

/-- One-dimensional symmetric discrete second-difference lower bound for a differentiable
uniformly convex function on `s ⊆ ℝ`. -/
theorem uniformConvex_secondDiff_ge_of_hasDerivWithinAt
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) {x h : ℝ}
    (hx : x ∈ s) (hxp : x + h ∈ s) (hxm : x - h ∈ s)
    {f' : ℝ} (hf' : HasDerivWithinAt f f' s x) :
    2 * φ |h| ≤ (f (x + h) - f x) - (f x - f (x - h)) := by
  have hφ0 : φ 0 ≤ 0 := Convex.UniformConvexOn.nonpos_zero hf ⟨x, hx⟩
  have hp := Convex.UniformConvexOn.add_deriv_mul_add_le hf hφ0 hx hxp hf'
  have hm := Convex.UniformConvexOn.add_deriv_mul_add_le hf hφ0 hx hxm hf'
  rw [show (x + h) - x = h by ring] at hp
  rw [show (x - h) - x = -h by ring, abs_neg] at hm
  linarith

/-- Derivative-free symmetric discrete second-difference lower bound obtained directly from the
midpoint uniform convexity inequality. -/
theorem uniformConvex_secondDiff_ge_midpoint
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) {x h : ℝ}
    (hxp : x + h ∈ s) (hxm : x - h ∈ s) :
    (1 / 2 : ℝ) * φ (2 * |h|) ≤ (f (x + h) - f x) - (f x - f (x - h)) := by
  have huc := hf.2 hxp hxm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (x + h) + (1 / 2 : ℝ) • (x - h) = x := by simp only [smul_eq_mul]; ring
  have hnorm : ‖(x + h) - (x - h)‖ = 2 * |h| := by
    rw [Real.norm_eq_abs, show (x + h) - (x - h) = 2 * h by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hmid, hnorm, smul_eq_mul, smul_eq_mul] at huc
  linarith

private lemma sampled_mem_of_Icc {s : Set ℝ} {l k : ℕ}
    (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s) {m : ℕ} (hlo : l ≤ m) (hhi : m ≤ l + k) :
    (m : ℝ) ∈ s :=
  hsub ⟨Nat.cast_le.mpr hlo, Nat.cast_le.mpr hhi⟩

private lemma sampled_step_mem {s : Set ℝ} {l k r : ℕ}
    (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s) (hr : r + 1 < k) :
    ((l + r + 1 : ℕ) : ℝ) ∈ s ∧ ((l + r + 1 : ℕ) : ℝ) + 1 ∈ s ∧ ((l + r + 1 : ℕ) : ℝ) - 1 ∈ s := by
  refine ⟨sampled_mem_of_Icc hsub (by omega) (by omega), ?_, ?_⟩
  · rw [show ((l + r + 1 : ℕ) : ℝ) + 1 = ((l + r + 2 : ℕ) : ℝ) by push_cast; ring]
    exact sampled_mem_of_Icc hsub (by omega) (by omega)
  · rw [show ((l + r + 1 : ℕ) : ℝ) - 1 = ((l + r : ℕ) : ℝ) by push_cast; ring]
    exact sampled_mem_of_Icc hsub (by omega) (by omega)

section Sampled

variable {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
  (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
  (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s)

include hf hφ l k hsub in
/-- Sample a uniformly convex function `f : ℝ → ℝ` with nonnegative modulus `φ` at the integer
grid `l, l + 1, ..., l + k` to form a `TauCeti.FiniteSlopeData ℝ`. -/
@[expose]
def sampledUniformConvexSlopeData : TauCeti.FiniteSlopeData ℝ where
  start := l
  initialHeight := f l
  length := k
  slope := fun i => f ((l + i.val + 1 : ℕ) : ℝ) - f ((l + i.val : ℕ) : ℝ)
  monotone := by
    cases k with
    | zero => intro i; exact i.elim0
    | succ k' =>
      refine Fin.monotone_iff_le_succ
        (f := fun i : Fin (k' + 1) =>
          f ((l + i.val + 1 : ℕ) : ℝ) - f ((l + i.val : ℕ) : ℝ)).mpr fun i => ?_
      obtain ⟨_, hxp, hxm⟩ := sampled_step_mem hsub (r := i.val) (by omega)
      have hgap := uniformConvex_secondDiff_ge_midpoint hf (x := ((l + i.val + 1 : ℕ) : ℝ))
        (h := 1) hxp hxm
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * φ (2 * |(1 : ℝ)|) :=
        mul_nonneg (by norm_num) (hφ _ (by positivity))
      rw [show ((l + i.val + 1 : ℕ) : ℝ) + 1 = ((l + i.succ.val + 1 : ℕ) : ℝ) by
          simp only [Fin.val_succ]; push_cast; ring,
        show ((l + i.val + 1 : ℕ) : ℝ) - 1 = ((l + i.castSucc.val : ℕ) : ℝ) by
          simp only [Fin.val_castSucc]; push_cast; ring] at hgap
      simp only [Fin.val_castSucc, Fin.val_succ] at hgap ⊢
      rw [show l + (i.val + 1) = l + i.val + 1 by omega] at hgap ⊢
      linarith

/-- Starting abscissa of `sampledUniformConvexSlopeData`. -/
@[simp]
theorem sampledUniformConvexSlopeData_start :
    (sampledUniformConvexSlopeData hf hφ l k hsub).start = l := rfl

/-- Initial height of `sampledUniformConvexSlopeData`. -/
@[simp]
theorem sampledUniformConvexSlopeData_initialHeight :
    (sampledUniformConvexSlopeData hf hφ l k hsub).initialHeight = f l := rfl

/-- Horizontal length of `sampledUniformConvexSlopeData`. -/
@[simp]
theorem sampledUniformConvexSlopeData_length :
    (sampledUniformConvexSlopeData hf hφ l k hsub).length = k := rfl

/-- Unit slope formula for `sampledUniformConvexSlopeData`. -/
@[simp]
theorem sampledUniformConvexSlopeData_slope (i : Fin k) :
    (sampledUniformConvexSlopeData hf hφ l k hsub).slope i =
      f ((l + i.val + 1 : ℕ) : ℝ) - f ((l + i.val : ℕ) : ℝ) := rfl

/-- Height evaluation of `sampledUniformConvexSlopeData` on all natural numbers. -/
theorem sampledUniformConvexSlopeData_heights (n : ℕ) :
    (sampledUniformConvexSlopeData hf hφ l k hsub).heights n =
      if l ≤ n ∧ n ≤ l + k then (f n : WithTop ℝ) else ⊤ := by
  rw [TauCeti.FiniteSlopeData.heights_def]
  simp only [sampledUniformConvexSlopeData_start, sampledUniformConvexSlopeData_length,
    sampledUniformConvexSlopeData_initialHeight]
  by_cases hn : l ≤ n ∧ n ≤ l + k
  · simp only [hn]
    have htel : ∀ m : ℕ, m ≤ k →
        f l + TauCeti.prefixSum m (sampledUniformConvexSlopeData hf hφ l k hsub).slope =
          f ((l + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [TauCeti.prefixSum_zero, add_zero, add_zero]
      | succ m ih =>
        intro hm
        have hlt : m < (sampledUniformConvexSlopeData hf hφ l k hsub).length := by
          rw [sampledUniformConvexSlopeData_length]; omega
        rw [TauCeti.prefixSum_succ hlt, ← add_assoc, ih (Nat.le_of_succ_le hm)]
        have hslope : (sampledUniformConvexSlopeData hf hφ l k hsub).slope ⟨m, hlt⟩ =
            f ((l + m + 1 : ℕ) : ℝ) - f ((l + m : ℕ) : ℝ) := rfl
        rw [hslope, show l + m + 1 = l + (m + 1) by omega]
        ring
    have h := htel (n - l) (by omega)
    rw [show l + (n - l) = n by omega] at h
    exact congrArg (fun r : ℝ => (r : WithTop ℝ)) h
  · simp only [hn, ite_false]

/-- On grid points `l ≤ n ≤ l + k`, `sampledUniformConvexSlopeData.heights n` equals `f n`. -/
@[simp]
theorem sampledUniformConvexSlopeData_heights_of_mem {n : ℕ} (hlo : l ≤ n) (hhi : n ≤ l + k) :
    (sampledUniformConvexSlopeData hf hφ l k hsub).heights n = (f n : WithTop ℝ) := by
  rw [sampledUniformConvexSlopeData_heights, ite_eq_left_iff.mpr fun h => absurd ⟨hlo, hhi⟩ h]

/-- Compressed finite Newton polygon obtained by compressing `sampledUniformConvexSlopeData`. -/
noncomputable def sampledUniformConvexCompressedData : TauCeti.FiniteCompressedSlopeData ℝ :=
  (sampledUniformConvexSlopeData hf hφ l k hsub).compress

/-- Definitional identity relating `sampledUniformConvexCompressedData` to `.compress`. -/
theorem sampledUniformConvexCompressedData_eq_compress :
    sampledUniformConvexCompressedData hf hφ l k hsub =
      (sampledUniformConvexSlopeData hf hφ l k hsub).compress := by
  rfl

/-- Starting abscissa of `sampledUniformConvexCompressedData`. -/
@[simp]
theorem sampledUniformConvexCompressedData_start :
    (sampledUniformConvexCompressedData hf hφ l k hsub).start = l := by
  rw [sampledUniformConvexCompressedData_eq_compress, TauCeti.FiniteSlopeData.compress_start,
    sampledUniformConvexSlopeData_start]

/-- Initial height of `sampledUniformConvexCompressedData`. -/
@[simp]
theorem sampledUniformConvexCompressedData_initialHeight :
    (sampledUniformConvexCompressedData hf hφ l k hsub).initialHeight = f l := by
  rw [sampledUniformConvexCompressedData_eq_compress,
    TauCeti.FiniteSlopeData.compress_initialHeight, sampledUniformConvexSlopeData_initialHeight]

/-- Expanding `sampledUniformConvexCompressedData` recovers `sampledUniformConvexSlopeData`. -/
@[simp]
theorem sampledUniformConvexCompressedData_expand :
    (sampledUniformConvexCompressedData hf hφ l k hsub).expand =
      sampledUniformConvexSlopeData hf hφ l k hsub := by
  rw [sampledUniformConvexCompressedData_eq_compress, TauCeti.FiniteSlopeData.expand_compress]

/-- The compressed polygon has the exact same height sequence as the sampled unit-slope data. -/
@[simp]
theorem sampledUniformConvexCompressedData_heights :
    (sampledUniformConvexCompressedData hf hφ l k hsub).heights =
      (sampledUniformConvexSlopeData hf hφ l k hsub).heights := by
  rw [sampledUniformConvexCompressedData_eq_compress, TauCeti.FiniteSlopeData.heights_compress]

end Sampled

private lemma slope_gap_of_step_bound {k : ℕ} {g : Fin k → ℝ} {δ : ℝ}
    (hstep : ∀ r : Fin (k - 1), δ ≤ g ⟨r.val + 1, by omega⟩ - g ⟨r.val, by omega⟩) :
    ∀ {i j : Fin k}, i ≤ j → ((j.val - i.val : ℕ) : ℝ) * δ ≤ g j - g i := by
  intro i j hij
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.val = i.val + m := ⟨j.val - i.val, (Nat.add_sub_of_le hij).symm⟩
  have hsub_eq : j.val - i.val = m := by omega
  rw [hsub_eq]
  clear hsub_eq hij
  induction m generalizing j with
  | zero =>
    have hij_eq : j = i := Fin.ext (by omega)
    subst hij_eq; simp
  | succ m ih =>
    let j' : Fin k := ⟨i.val + m, by omega⟩
    have hj' := ih (j := j') rfl
    have hr := hstep ⟨i.val + m, by omega⟩
    have hj_eq : (⟨i.val + m + 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
    rw [hj_eq] at hr
    push_cast
    linarith

/-- Quantitative strict slope-increment gap on sampled differentiable uniformly convex slope data:
between indices `i ≤ j`, the unit slopes increase by at least `(j - i) * (2 * φ 1)`. -/
theorem uniformConvex_discreteSlope_strictGap
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hf_diff : DifferentiableOn ℝ f s)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s)
    {i j : Fin k} (hij : i ≤ j) :
    ((j.val - i.val : ℕ) : ℝ) * (2 * φ 1) ≤
      (sampledUniformConvexSlopeData hf hφ l k hsub).slope j -
        (sampledUniformConvexSlopeData hf hφ l k hsub).slope i := by
  refine slope_gap_of_step_bound
    (g := fun r : Fin k => (sampledUniformConvexSlopeData hf hφ l k hsub).slope r)
    (δ := 2 * φ 1) (fun r => ?_) hij
  obtain ⟨hx, hxp, hxm⟩ := sampled_step_mem hsub (r := r.val) (by omega)
  have hgap := uniformConvex_secondDiff_ge_of_hasDerivWithinAt hf hx hxp hxm
    (hf_diff _ hx).hasDerivWithinAt
  rw [abs_one, show ((l + r.val + 1 : ℕ) : ℝ) + 1 = ((l + (r.val + 1) + 1 : ℕ) : ℝ) by
      push_cast; ring,
    show ((l + r.val + 1 : ℕ) : ℝ) - 1 = ((l + r.val : ℕ) : ℝ) by push_cast; ring] at hgap
  simp only [sampledUniformConvexSlopeData_slope]
  rw [show ((l + (r.val + 1) : ℕ) : ℝ) = ((l + r.val + 1 : ℕ) : ℝ) by push_cast; ring]
  exact hgap

/-- If `f` is differentiable and uniformly convex with `0 < φ 1`, then the sampled unit slopes
are strictly increasing. -/
theorem uniformConvex_discreteSlope_strictMono
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hf_diff : DifferentiableOn ℝ f s) (hφ1 : 0 < φ 1)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s) :
    StrictMono (sampledUniformConvexSlopeData hf hφ l k hsub).slope := by
  intro i j hij
  have hgap := uniformConvex_discreteSlope_strictGap hf hφ hf_diff l k hsub hij.le
  have hpos : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
  nlinarith

/-- Differentiable maximal segment-count theorem: if `0 < φ 1`, no two consecutive unit slopes
coalesce under compression, so the compressed Newton polygon has maximal segment count `k`. -/
theorem uniformConvex_compressedSlope_segmentCount_eq
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hf_diff : DifferentiableOn ℝ f s) (hφ1 : 0 < φ 1)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s) :
    (sampledUniformConvexCompressedData hf hφ l k hsub).segmentCount = k := by
  rw [sampledUniformConvexCompressedData_eq_compress]
  simpa [sampledUniformConvexSlopeData_length] using
    (compressedSlope_compress_segmentCount_eq_length_iff
      (sampledUniformConvexSlopeData hf hφ l k hsub)).mpr
      (uniformConvex_discreteSlope_strictMono hf hφ hf_diff hφ1 l k hsub)

/-- Derivative-free quantitative slope-increment gap on sampled uniformly convex slope data using
the midpoint modulus `(1 / 2) * φ 2`. -/
theorem uniformConvex_discreteSlope_gap_midpoint
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s)
    {i j : Fin k} (hij : i ≤ j) :
    ((j.val - i.val : ℕ) : ℝ) * ((1 / 2 : ℝ) * φ 2) ≤
      (sampledUniformConvexSlopeData hf hφ l k hsub).slope j -
        (sampledUniformConvexSlopeData hf hφ l k hsub).slope i := by
  refine slope_gap_of_step_bound
    (g := fun r : Fin k => (sampledUniformConvexSlopeData hf hφ l k hsub).slope r)
    (δ := (1 / 2 : ℝ) * φ 2) (fun r => ?_) hij
  obtain ⟨_, hxp, hxm⟩ := sampled_step_mem hsub (r := r.val) (by omega)
  have hgap := uniformConvex_secondDiff_ge_midpoint hf (x := ((l + r.val + 1 : ℕ) : ℝ))
    (h := 1) hxp hxm
  rw [show (2 : ℝ) * |(1 : ℝ)| = 2 by norm_num,
    show ((l + r.val + 1 : ℕ) : ℝ) + 1 = ((l + (r.val + 1) + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((l + r.val + 1 : ℕ) : ℝ) - 1 = ((l + r.val : ℕ) : ℝ) by push_cast; ring] at hgap
  simp only [sampledUniformConvexSlopeData_slope]
  rw [show ((l + (r.val + 1) : ℕ) : ℝ) = ((l + r.val + 1 : ℕ) : ℝ) by push_cast; ring]
  exact hgap

/-- Derivative-free maximal segment-count theorem: if `0 < φ 2`, then the compressed Newton
polygon has maximal segment count `k` without requiring differentiability of `f`. -/
theorem uniformConvex_compressedSlope_segmentCount_eq_of_midpoint
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r) (hφ2 : 0 < φ 2)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s) :
    (sampledUniformConvexCompressedData hf hφ l k hsub).segmentCount = k := by
  have hsm : StrictMono (sampledUniformConvexSlopeData hf hφ l k hsub).slope := by
    intro i j hij
    have hgap := uniformConvex_discreteSlope_gap_midpoint hf hφ l k hsub hij.le
    have hpos : (0 : ℝ) < ((j.val - i.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hij)
    nlinarith
  rw [sampledUniformConvexCompressedData_eq_compress]
  simpa [sampledUniformConvexSlopeData_length] using
    (compressedSlope_compress_segmentCount_eq_length_iff
      (sampledUniformConvexSlopeData hf hφ l k hsub)).mpr hsm

/-- Discrete Jensen modulus lower bound expressed directly on the sampled heights of
`sampledUniformConvexCompressedData`. -/
theorem uniformConvex_sampledHeights_jensen_modulus_le
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hf_diff : DifferentiableOn ℝ f s)
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s)
    {w : Fin (k + 1) → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ∑ i : Fin (k + 1),
        w i * φ |((l + i.val : ℕ) : ℝ) - ∑ j : Fin (k + 1), w j * ((l + j.val : ℕ) : ℝ)| ≤
      ∑ i : Fin (k + 1),
        w i * ((sampledUniformConvexCompressedData hf hφ l k hsub).heights (l + i.val)).untop₀ -
        f (∑ i : Fin (k + 1), w i * ((l + i.val : ℕ) : ℝ)) := by
  have hs_ne : s.Nonempty := ⟨(l : ℝ), sampled_mem_of_Icc hsub le_rfl (by omega)⟩
  have hφ0 : φ 0 ≤ 0 := Convex.UniformConvexOn.nonpos_zero hf hs_ne
  have hjen := Convex.UniformConvexOn.sum_mul_modulus_real_le hf hφ0 hf_diff
    (t := Finset.univ) (w := w) (x := fun i : Fin (k + 1) => ((l + i.val : ℕ) : ℝ))
    (fun i _ => hw₀ i) hw₁ (fun i _ => sampled_mem_of_Icc hsub (by omega) (by omega))
  have hsum_eq :
      ∑ i : Fin (k + 1), w i * f ((l + i.val : ℕ) : ℝ) =
        ∑ i : Fin (k + 1),
          w i * ((sampledUniformConvexCompressedData hf hφ l k hsub).heights (l +
            i.val)).untop₀ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sampledUniformConvexCompressedData_heights,
      sampledUniformConvexSlopeData_heights_of_mem hf hφ l k hsub (by omega) (by omega),
      WithTop.untop₀_coe]
  rwa [hsum_eq] at hjen

/-- Adjacent-difference Jensen modulus lower bound (Sayyari-type) on the sampled integer heights
of `sampledUniformConvexCompressedData` for a monotone nonnegative modulus `φ`. -/
theorem uniformConvex_sampledHeights_adjacent_modulus_le
    {s : Set ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ}
    (hf : UniformConvexOn s φ f) (hφ : ∀ r, 0 ≤ r → 0 ≤ φ r)
    (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (l k : ℕ) (hsub : Set.Icc (l : ℝ) ((l + k : ℕ) : ℝ) ⊆ s)
    {w : Fin (k + 1) → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    ∑ i : Fin k, w i.castSucc * w i.succ * φ 1 ≤
      ∑ i : Fin (k + 1),
        w i * ((sampledUniformConvexCompressedData hf hφ l k hsub).heights (l + i.val)).untop₀ -
        f (∑ i : Fin (k + 1), w i * ((l + i.val : ℕ) : ℝ)) := by
  have hadj := Convex.UniformConvexOn.adjacent_modulus_sum_le hf hφ hφ_mono
    (x := fun i : Fin (k + 1) => ((l + i.val : ℕ) : ℝ)) (p := w)
    (fun i => sampled_mem_of_Icc hsub (by omega) (by omega))
    (fun a b hab => Nat.cast_le.mpr (by omega)) hw₀ hw₁
  have hsum_eq :
      ∑ i : Fin (k + 1), w i * f ((l + i.val : ℕ) : ℝ) =
        ∑ i : Fin (k + 1),
          w i * ((sampledUniformConvexCompressedData hf hφ l k hsub).heights (l +
            i.val)).untop₀ := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sampledUniformConvexCompressedData_heights,
      sampledUniformConvexSlopeData_heights_of_mem hf hφ l k hsub (by omega) (by omega),
      WithTop.untop₀_coe]
  have hlhs_eq :
      ∑ i : Fin k, w i.castSucc * w i.succ * φ 1 =
        ∑ i : Fin (k + 1 - 1),
          w ⟨i.1, Nat.lt_of_lt_pred i.2⟩ * w ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ *
            φ (((l + (i.1 + 1) : ℕ) : ℝ) - ((l + i.1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show ((l + (i.1 + 1) : ℕ) : ℝ) - ((l + i.1 : ℕ) : ℝ) = 1 by push_cast; ring]
    rfl
  rw [hsum_eq] at hadj
  rwa [hlhs_eq]

/-! ### Section 4: Concrete non-vacuity and sharpness witnesses -/

/-- The quadratic function `t ↦ t^2` is uniformly convex on `ℝ` with modulus `r ↦ r^2`. -/
theorem quadraticCompressedSlope_uniformConvexOn :
    UniformConvexOn Set.univ (fun r : ℝ => r ^ 2) (fun t : ℝ => t ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : (a * x + b * y) ^ 2 = a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 := by
    have : a = 1 - b := by linarith
    subst this; ring
  linarith

/-- The affine function `t ↦ 2 * t + 1` is uniformly convex on `ℝ` with degenerate modulus `0`. -/
theorem affineCompressedSlope_uniformConvexOn :
    UniformConvexOn Set.univ (fun _ : ℝ => (0 : ℝ)) (fun t : ℝ => 2 * t + 1) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul, mul_zero, sub_zero]
  nlinarith

/-- Concrete non-vacuity witness: sampling `f(t) = t^2` (uniformly convex with modulus
`φ(r) = r^2`) on `{0, 1, 2, 3}` achieves maximal compressed segment count `3`, exact slope gap
`2`, and concrete Legendre–Fenchel conjugate value `compressedLegendre d 2 = 1`. -/
private theorem quadraticCompressedSlope_uniformConvex_witness :
    let d := sampledUniformConvexCompressedData quadraticCompressedSlope_uniformConvexOn
      (fun _ _ => sq_nonneg _) 0 3 (Set.subset_univ _)
    d.segmentCount = 3 ∧
      (∀ i j : Fin 3, i ≤ j →
        ((j.val - i.val : ℕ) : ℝ) * 2 ≤
          (sampledUniformConvexSlopeData quadraticCompressedSlope_uniformConvexOn
            (fun _ _ => sq_nonneg _) 0 3 (Set.subset_univ _)).slope j -
          (sampledUniformConvexSlopeData quadraticCompressedSlope_uniformConvexOn
            (fun _ _ => sq_nonneg _) 0 3 (Set.subset_univ _)).slope i) ∧
      compressedLegendre d 2 = 1 := by
  intro d
  have hdiff : DifferentiableOn ℝ (fun t : ℝ => t ^ 2) Set.univ :=
    (differentiable_id.pow 2).differentiableOn
  refine ⟨?_, ?_, ?_⟩
  · exact uniformConvex_compressedSlope_segmentCount_eq quadraticCompressedSlope_uniformConvexOn
      (fun _ _ => sq_nonneg _) hdiff (by norm_num) 0 3 (Set.subset_univ _)
  · intro i j hij
    simpa using uniformConvex_discreteSlope_strictGap quadraticCompressedSlope_uniformConvexOn
      (fun _ _ => sq_nonneg _) hdiff 0 3 (Set.subset_univ _) hij
  · apply le_antisymm
    · rw [compressedLegendre_le_iff]
      intro k
      have hk_len : d.expand.length = 3 := by simp [d]
      have hk_le : k.val ≤ 3 := by have := k.isLt; omega
      have hh : (d.heights (d.start + k)).untop₀ = ((k.val : ℝ) ^ 2) := by
        simp only [d, sampledUniformConvexCompressedData_start,
          sampledUniformConvexCompressedData_heights, zero_add]
        rw [sampledUniformConvexSlopeData_heights_of_mem quadraticCompressedSlope_uniformConvexOn
          (fun _ _ => sq_nonneg _) 0 3 (Set.subset_univ _) (Nat.zero_le _) (by omega),
          WithTop.untop₀_coe]
      rw [hh]
      simp only [d, sampledUniformConvexCompressedData_start, zero_add]
      nlinarith [sq_nonneg ((k.val : ℝ) - 1)]
    · have h1 := le_compressedLegendre_of_mem d 2 (n := 1) (by simp [d]) (by simp [d])
      have hh : (d.heights 1).untop₀ = (1 : ℝ) := by
        simp only [d, sampledUniformConvexCompressedData_heights]
        rw [sampledUniformConvexSlopeData_heights_of_mem quadraticCompressedSlope_uniformConvexOn
          (fun _ _ => sq_nonneg _) 0 3 (Set.subset_univ _) (by norm_num) (by norm_num),
          WithTop.untop₀_coe]
        norm_num
      rw [hh] at h1
      push_cast at h1
      linarith

/-- Sharpness witness: sampling the affine function `f(t) = 2 * t + 1` (uniformly convex only
with degenerate modulus `φ = 0`) on `{0, 1, 2, 3}` collapses all `3` unit segments into a single
maximal segment (`segmentCount = 1 < 3`), demonstrating that `0 < φ 1` is sharp. -/
private theorem affineCompressedSlope_collapse_witness :
    let d := sampledUniformConvexCompressedData affineCompressedSlope_uniformConvexOn
      (fun _ _ => le_rfl) 0 3 (Set.subset_univ _)
    d.expand.length = 3 ∧ d.segmentCount = 1 ∧ compressedLegendre d 2 = -1 := by
  intro d
  have hlen : d.expand.length = 3 := by simp [d]
  have hslope_const : ∀ i : Fin 3,
      (sampledUniformConvexSlopeData affineCompressedSlope_uniformConvexOn
        (fun _ _ => le_rfl) 0 3 (Set.subset_univ _)).slope i = 2 := by
    intro i
    simp only [sampledUniformConvexSlopeData_slope, zero_add]
    push_cast; ring
  refine ⟨hlen, ?_, ?_⟩
  · change (sampledUniformConvexCompressedData affineCompressedSlope_uniformConvexOn
      (fun _ _ => le_rfl) 0 3 (Set.subset_univ _)).segmentCount = 1
    rw [sampledUniformConvexCompressedData_eq_compress,
      compressedSlope_compress_segmentCount_eq_card_image]
    have himg :
        Finset.univ.image
          (sampledUniformConvexSlopeData affineCompressedSlope_uniformConvexOn
            (fun _ _ => le_rfl) 0 3 (Set.subset_univ _)).slope = {2} := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hslope_const i,
        fun hm => ⟨⟨0, by rw [sampledUniformConvexSlopeData_length]; omega⟩, by
          rw [hm]; exact hslope_const ⟨0, by decide⟩⟩⟩
    rw [himg, Finset.card_singleton]
  · apply le_antisymm
    · rw [compressedLegendre_le_iff]
      intro k
      have hk_le : k.val ≤ 3 := by have := k.isLt; omega
      have hh : (d.heights (d.start + k)).untop₀ = 2 * (k.val : ℝ) + 1 := by
        simp only [d, sampledUniformConvexCompressedData_start,
          sampledUniformConvexCompressedData_heights, zero_add]
        rw [sampledUniformConvexSlopeData_heights_of_mem affineCompressedSlope_uniformConvexOn
          (fun _ _ => le_rfl) 0 3 (Set.subset_univ _) (Nat.zero_le _) (by omega),
          WithTop.untop₀_coe]
      rw [hh]
      simp only [d, sampledUniformConvexCompressedData_start, zero_add]
      linarith
    · have h0 := le_compressedLegendre_of_mem d 2 (n := 0) (by simp [d]) (by simp [d])
      have hh : (d.heights 0).untop₀ = (1 : ℝ) := by
        simp only [d, sampledUniformConvexCompressedData_heights]
        rw [sampledUniformConvexSlopeData_heights_of_mem affineCompressedSlope_uniformConvexOn
          (fun _ _ => le_rfl) 0 3 (Set.subset_univ _) (by norm_num) (by norm_num),
          WithTop.untop₀_coe]
        norm_num
      rw [hh] at h0
      push_cast at h0
      linarith

end UniformConvexBridge

end PaperLib.Analysis.SlopeMajorizationInterop
