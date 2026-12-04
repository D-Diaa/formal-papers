/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Attractor.Kneading
public import PaperLib.Dynamics.Circle.CircleLift
public import PaperLib.Dynamics.Circle.RotationalSet.Itinerary
public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.Families

import PaperLib.Dynamics.Circle.RotationalSet.Orbit
import PaperLib.Dynamics.PeriodicPts.PermOrbit
import PaperLib.Dynamics.Topological.RecurrenceSet
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Partitions, Return-Time Recurrence, and Tent Semiconjugacy for Circle Lifts

This module constructs Markov arc partitions and itinerary coding for degree-$p$ $C^1$ circle
endomorphism lifts (`markovEndpoint`, `markovArc`, `markovDigit`, `markovItinerary`,
`markovCylinder`), proves power-iterate conjugacy, topological exactness, periodic-point density,
cofinite $1$-return recurrence, syndetic multiple recurrence, and chromatic return-time
recurrence for expanding $C^1$ circle endomorphisms, and establishes the folding semiconjugacy
`tentCoord` from angle doubling to the full tent map under standard Lean axioms.

## Main declarations

* **Markov partitions and itinerary coding**:
  `markovEndpoint`, `markovArc`, `markovDigit`, `markovItinerary`, `markovCylinder`,
  `pairwiseDisjoint_markovArc`, `iUnion_markovArc_eq_univ`, `bijOn_markovArc_circleMap`,
  `markovArc_image_circleMap`, `markovCylinder_nonempty`, `markovDigit_linear`,
  `markovItinerary_linear`, and `markovItinerary_semiconj_baseItinerary`.
* **Expanding circle dynamics and Furstenberg return families**:
  `exists_iterate_semiconj_circleMulMap_of_isCircleExpanding`,
  `exists_iterate_image_eq_univ_of_isCircleExpanding`, `dense_periodicPts_circleMulMap`,
  `dense_periodicPts_of_isCircleExpanding`, `returnTimesL_one_mem_furstenbergCofinite`,
  `expandingCircleLift_syndeticRecurrent`, and
  `chromaticallyRecurrent_returnTimes_of_isCircleExpanding`.
* **Angle-doubling tent semiconjugacy and concrete examples**:
  `tentCoord`, `tentCoord_mem_Icc`, `tentCoord_circleMulMap_two`,
  `tentCoord_circleMulMap_two_iterate`, `kneadingAddress_tentCoord_eq_iff`,
  `nonAffineExpanding_markovItinerary_conjugate`, and
  `not_isTopologicallyLARecurrent_circleMulMap_zero`.
-/

public section

namespace PaperLib.Dynamics.Circle

open _root_.Dynamics Function _root_.MeasureTheory Set
open scoped Topology

/-! ### 1. Markov Partitions and Itinerary Coding for $C^1$ Circle Lifts -/

section MarkovCircleLifts

/-- $j$-th Markov partition endpoint $x_j = F^{-1}(F(0) + j) \in \mathbb{R}$ for a circle lift
$F : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def markovEndpoint (F : ℝ → ℝ) (j : ℕ) : ℝ :=
  liftSymm F (F 0 + (j : ℝ))

/-- Definitional unfolding of `markovEndpoint`. -/
lemma markovEndpoint_def (F : ℝ → ℝ) (j : ℕ) :
    markovEndpoint F j = liftSymm F (F 0 + (j : ℝ)) := rfl

/-- When $F$ is strictly monotone, `markovEndpoint F 0 = 0`. -/
@[simp]
theorem markovEndpoint_zero {F : ℝ → ℝ} (hmono : StrictMono F) :
    markovEndpoint F 0 = 0 := by
  simp [markovEndpoint_def, liftSymm_apply_self hmono 0]

/-- For a degree-$p$ $C^1$ circle lift with positive derivative, `markovEndpoint F p = 1`. -/
theorem markovEndpoint_degree {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) :
    markovEndpoint F p = 1 := by
  rw [markovEndpoint_def, ← hF.map_add_one 0, zero_add]
  exact liftSymm_apply_self (hF.strictMono hpos) 1

/-- Strict monotonicity of `markovEndpoint F` in $j$ when $F$ is strictly monotone and surjective.
-/
theorem markovEndpoint_strictMono {F : ℝ → ℝ} (hmono : StrictMono F) (hsurj : Surjective F) :
    StrictMono (markovEndpoint F) := fun i j hij ↦ by
  rw [markovEndpoint_def, markovEndpoint_def]
  have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  exact strictMono_liftSymm hmono hsurj (by linarith)

/-- $j$-th half-open Markov arc $[x_j, x_{j+1})_{\mathbb{S}}$ on `UnitAddCircle`. -/
@[expose] noncomputable def markovArc (F : ℝ → ℝ) (j : ℕ) : Set UnitAddCircle :=
  circleIco (markovEndpoint F j) (markovEndpoint F (j + 1))

/-- Definitional unfolding of `markovArc`. -/
lemma markovArc_def (F : ℝ → ℝ) (j : ℕ) :
    markovArc F j = circleIco (markovEndpoint F j) (markovEndpoint F (j + 1)) := rfl

/-- Membership characterization for `markovArc`. -/
@[simp, grind =]
lemma mem_markovArc_iff (F : ℝ → ℝ) (j : ℕ) (z : UnitAddCircle) :
    z ∈ markovArc F j ↔ z ∈ circleIco (markovEndpoint F j) (markovEndpoint F (j + 1)) :=
  Iff.rfl

/-- Coordinate characterization of `markovArc` for a degree-$p$ $C^1$ circle lift with $F' > 0$.
-/
theorem mem_markovArc_iff_coord {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) {j : ℕ} (hj : j < p)
    (z : UnitAddCircle) :
    z ∈ markovArc F j ↔
      markovEndpoint F j ≤ UnitAddCircle.coord z ∧
        UnitAddCircle.coord z < markovEndpoint F (j + 1) := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  have hsm := markovEndpoint_strictMono hmono hsurj
  have h0 : 0 ≤ markovEndpoint F j :=
    (markovEndpoint_zero hmono).symm ▸ hsm.monotone (Nat.zero_le j)
  have h1 : markovEndpoint F (j + 1) ≤ 1 :=
    (markovEndpoint_degree hF hpos).symm ▸ hsm.monotone (Nat.succ_le_of_lt hj)
  rw [mem_markovArc_iff, mem_circleIco_iff]
  refine ⟨fun ⟨x, ⟨hx1, hx2⟩, hxz⟩ ↦ ?_, fun h ↦
    ⟨UnitAddCircle.coord z, h, UnitAddCircle.coe_coord z⟩⟩
  have hmem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨h0.trans hx1, hx2.trans_le h1⟩
  have hcoord : UnitAddCircle.coord z = x := by
    rw [← hxz, UnitAddCircle.coord_coe_of_mem_Ico hmem]
  exact hcoord ▸ ⟨hx1, hx2⟩

/-- Pairwise disjointness of the $p$ Markov arcs `markovArc F j` ($j < p$). -/
theorem pairwiseDisjoint_markovArc {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) :
    (Set.Iio p).PairwiseDisjoint (markovArc F) := by
  intro i hi j hj hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hzi hzj
  rw [mem_markovArc_iff_coord hF hpos hi z] at hzi
  rw [mem_markovArc_iff_coord hF hpos hj z] at hzj
  have hsm := markovEndpoint_strictMono (hF.strictMono hpos) (hF.surjective hpos)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle := hsm.monotone (Nat.succ_le_of_lt hlt)
    linarith [hzi.2, hzj.1]
  · have hle := hsm.monotone (Nat.succ_le_of_lt hgt)
    linarith [hzj.2, hzi.1]

/-- Markov digit $\lfloor F(\mathrm{coord}(z)) - F(0) \rfloor \in \mathbb{N}$ of $z \in
\mathbb{S}$ relative to $F : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def markovDigit (F : ℝ → ℝ) (z : UnitAddCircle) : ℕ :=
  Nat.floor (F (UnitAddCircle.coord z) - F 0)

/-- Definitional unfolding of `markovDigit`. -/
lemma markovDigit_def (F : ℝ → ℝ) (z : UnitAddCircle) :
    markovDigit F z = Nat.floor (F (UnitAddCircle.coord z) - F 0) := rfl

/-- For a degree-$p$ $C^1$ circle lift with $F' > 0$, `markovDigit F z < p` for every $z$. -/
theorem markovDigit_lt {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) (z : UnitAddCircle) :
    markovDigit F z < p := by
  have hmono := hF.strictMono hpos
  have h0 : 0 ≤ F (UnitAddCircle.coord z) - F 0 :=
    sub_nonneg.mpr (hmono.monotone (UnitAddCircle.coord_nonneg z))
  have hlt : F (UnitAddCircle.coord z) - F 0 < (p : ℝ) := by
    have hF1 : F (UnitAddCircle.coord z) < F 1 := hmono (UnitAddCircle.coord_lt_one z)
    have hp1 : F 1 = F 0 + (p : ℝ) := by simpa using hF.map_add_one 0
    linarith
  rw [markovDigit_def]
  exact (Nat.floor_lt h0).mpr hlt

/-- Membership in `markovArc F j` coincides with `markovDigit F z = j`. -/
theorem mem_markovArc_iff_markovDigit_eq {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) {j : ℕ} (hj : j < p)
    (z : UnitAddCircle) :
    z ∈ markovArc F j ↔ markovDigit F z = j := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  have h0 : 0 ≤ F (UnitAddCircle.coord z) - F 0 :=
    sub_nonneg.mpr (hmono.monotone (UnitAddCircle.coord_nonneg z))
  rw [mem_markovArc_iff_coord hF hpos hj z, markovDigit_def, Nat.floor_eq_iff h0]
  have hleft : markovEndpoint F j ≤ UnitAddCircle.coord z ↔
      (j : ℝ) ≤ F (UnitAddCircle.coord z) - F 0 := by
    rw [markovEndpoint_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := hmono.monotone h
      rw [apply_liftSymm hsurj] at this
      linarith
    · have : F 0 + (j : ℝ) ≤ F (UnitAddCircle.coord z) := by linarith
      have := (strictMono_liftSymm hmono hsurj).monotone this
      rwa [liftSymm_apply_self hmono] at this
  have hright : UnitAddCircle.coord z < markovEndpoint F (j + 1) ↔
      F (UnitAddCircle.coord z) - F 0 < (j : ℝ) + 1 := by
    rw [markovEndpoint_def]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := hmono h
      rw [apply_liftSymm hsurj] at this
      push_cast at this
      linarith
    · have : F (UnitAddCircle.coord z) < F 0 + ((j + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have := strictMono_liftSymm hmono hsurj this
      rwa [liftSymm_apply_self hmono] at this
  rw [hleft, hright]

/-- The $p$ Markov arcs `markovArc F j` ($j < p$) cover `UnitAddCircle`. -/
theorem iUnion_markovArc_eq_univ {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) :
    (⋃ j < p, markovArc F j) = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ Set.mem_iUnion₂.mpr
    ⟨markovDigit F z, markovDigit_lt hF hpos z,
      (mem_markovArc_iff_markovDigit_eq hF hpos (markovDigit_lt hF hpos z) z).mpr rfl⟩

/-- Markov covering bijectivity: for every $j < p$, $f$ maps `markovArc F j` bijectively onto
`UnitAddCircle`. -/
theorem bijOn_markovArc_circleMap {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) {j : ℕ} (hj : j < p) :
    Set.BijOn f (markovArc F j) Set.univ := by
  have hmono := hF.strictMono hpos
  have hsurj := hF.surjective hpos
  refine ⟨fun _ _ ↦ trivial, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w₀ _ ↦ ?_⟩
  · rw [mem_markovArc_iff_markovDigit_eq hF hpos hj] at hz₁ hz₂
    have h1 := (mem_markovArc_iff_coord hF hpos hj z₁).mp
      ((mem_markovArc_iff_markovDigit_eq hF hpos hj z₁).mpr hz₁)
    have h2 := (mem_markovArc_iff_coord hF hpos hj z₂).mp
      ((mem_markovArc_iff_markovDigit_eq hF hpos hj z₂).mpr hz₂)
    have hF1_lo : F 0 + (j : ℝ) ≤ F (UnitAddCircle.coord z₁) := by
      have := hmono.monotone h1.1
      rwa [markovEndpoint_def, apply_liftSymm hsurj] at this
    have hF1_hi : F (UnitAddCircle.coord z₁) < F 0 + ((j : ℝ) + 1) := by
      have := hmono h1.2
      rwa [markovEndpoint_def, apply_liftSymm hsurj, Nat.cast_add, Nat.cast_one] at this
    have hF2_lo : F 0 + (j : ℝ) ≤ F (UnitAddCircle.coord z₂) := by
      have := hmono.monotone h2.1
      rwa [markovEndpoint_def, apply_liftSymm hsurj] at this
    have hF2_hi : F (UnitAddCircle.coord z₂) < F 0 + ((j : ℝ) + 1) := by
      have := hmono h2.2
      rwa [markovEndpoint_def, apply_liftSymm hsurj, Nat.cast_add, Nat.cast_one] at this
    have hcoe_eq : ((F (UnitAddCircle.coord z₁) - F (UnitAddCircle.coord z₂) : ℝ) :
        UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero, hF.toIsCircleMapLift.semiconj.eq,
        hF.toIsCircleMapLift.semiconj.eq, UnitAddCircle.coe_coord, UnitAddCircle.coe_coord, heq]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hcoe_eq
    rw [zsmul_eq_mul, mul_one] at hk
    have hk_lt : |(k : ℝ)| < 1 := by
      rw [hk, abs_lt]
      constructor <;> linarith
    have hk0 : k = 0 := by
      rw [abs_lt] at hk_lt
      exact Int.le_antisymm (Int.lt_add_one_iff.mp (by exact_mod_cast hk_lt.2))
        (by exact_mod_cast (by linarith : (-1 : ℝ) < k))
    have hFeq : F (UnitAddCircle.coord z₁) = F (UnitAddCircle.coord z₂) := by
      rw [hk0, Int.cast_zero] at hk
      linarith
    exact UnitAddCircle.coord_injective (hmono.injective hFeq)
  · let w : UnitAddCircle := w₀ - (F 0 : UnitAddCircle)
    let y : ℝ := F 0 + (j : ℝ) + UnitAddCircle.coord w
    let x : ℝ := liftSymm F y
    have hy_lo : F 0 + (j : ℝ) ≤ y := by
      dsimp only [y]
      linarith [UnitAddCircle.coord_nonneg w]
    have hy_hi : y < F 0 + ((j : ℝ) + 1) := by
      dsimp only [y]
      linarith [UnitAddCircle.coord_lt_one w]
    have hx_lo : markovEndpoint F j ≤ x := by
      rw [markovEndpoint_def]
      exact (strictMono_liftSymm hmono hsurj).monotone hy_lo
    have hx_hi : x < markovEndpoint F (j + 1) := by
      rw [markovEndpoint_def, Nat.cast_add, Nat.cast_one]
      exact strictMono_liftSymm hmono hsurj hy_hi
    have hsm := markovEndpoint_strictMono hmono hsurj
    have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(markovEndpoint_zero hmono).symm ▸ (hsm.monotone (Nat.zero_le j)).trans hx_lo,
        hx_hi.trans_le ((markovEndpoint_degree hF hpos).symm ▸ hsm.monotone
          (Nat.succ_le_of_lt hj))⟩
    refine ⟨(x : UnitAddCircle), ?_, ?_⟩
    · rw [mem_markovArc_iff_coord hF hpos hj, UnitAddCircle.coord_coe_of_mem_Ico hx_mem]
      exact ⟨hx_lo, hx_hi⟩
    · rw [← hF.toIsCircleMapLift.semiconj.eq, apply_liftSymm hsurj]
      have hy_rw : (y : UnitAddCircle) =
          ((F 0 + UnitAddCircle.coord w + ((j : ℤ) : ℝ) : ℝ) : UnitAddCircle) := by
        congr 1; push_cast; ring
      rw [hy_rw, UnitAddCircle.coe_add_int, AddCircle.coe_add, UnitAddCircle.coe_coord]
      dsimp only [w]
      abel

/-- Image surjectivity of each Markov arc: $f(\mathrm{markovArc}\,F\,j) = \mathbb{S}$ for
$j < p$. -/
theorem markovArc_image_circleMap {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) {j : ℕ} (hj : j < p) :
    f '' markovArc F j = Set.univ :=
  (bijOn_markovArc_circleMap hF hpos hj).image_eq

/-- Markov itinerary $n \mapsto \mathrm{markovDigit}\,F\,(f^{[n]}(z))$ of $z \in \mathbb{S}$. -/
@[expose] noncomputable def markovItinerary (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle)
    (z : UnitAddCircle) (n : ℕ) : ℕ :=
  markovDigit F ((f^[n]) z)

/-- Definitional unfolding of `markovItinerary`. -/
lemma markovItinerary_def (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) (z : UnitAddCircle) :
    markovItinerary F f z = fun n ↦ markovDigit F ((f^[n]) z) := rfl

/-- Time-zero value of `markovItinerary`. -/
@[simp, grind =]
lemma markovItinerary_zero (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) (z : UnitAddCircle) :
    markovItinerary F f z 0 = markovDigit F z := rfl

/-- Shift identity for `markovItinerary`. -/
@[simp, grind =]
lemma markovItinerary_succ (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle)
    (z : UnitAddCircle) (n : ℕ) :
    markovItinerary F f z (n + 1) = markovItinerary F f (f z) n := by
  rw [markovItinerary_def, markovItinerary_def]
  exact congrArg (markovDigit F) (Function.iterate_succ_apply f n z)

/-- Every entry of `markovItinerary F f z` is strictly less than $p$. -/
theorem markovItinerary_lt {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x)
    (z : UnitAddCircle) (n : ℕ) :
    markovItinerary F f z n < p :=
  markovDigit_lt hF hpos ((f^[n]) z)

/-- Markov cylinder set $\{z \in \mathbb{S} \mid \forall i < |w|,\,
\mathrm{markovItinerary}\,F\,f\,z\,i = w_i\}$ of a finite word $w \in \mathbb{N}^*$. -/
@[expose] def markovCylinder (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) (w : List ℕ) :
    Set UnitAddCircle :=
  {z : UnitAddCircle | ∀ i : Fin w.length, markovItinerary F f z i.1 = w[i]}

/-- Definitional unfolding of `markovCylinder`. -/
lemma markovCylinder_def (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) (w : List ℕ) :
    markovCylinder F f w =
      {z : UnitAddCircle | ∀ i : Fin w.length, markovItinerary F f z i.1 = w[i]} := rfl

/-- Membership characterization for `markovCylinder`. -/
@[grind =]
lemma mem_markovCylinder_iff (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) (w : List ℕ)
    (z : UnitAddCircle) :
    z ∈ markovCylinder F f w ↔ ∀ i : Fin w.length, markovItinerary F f z i.1 = w[i] := Iff.rfl

/-- The Markov cylinder of the empty word is `Set.univ`. -/
@[simp]
theorem markovCylinder_nil (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle) :
    markovCylinder F f [] = Set.univ := by
  ext z
  simp [markovCylinder_def]

/-- Cons decomposition of a Markov cylinder into the head digit fiber and shifted preimage. -/
theorem markovCylinder_cons (F : ℝ → ℝ) (f : UnitAddCircle → UnitAddCircle)
    (a : ℕ) (w : List ℕ) :
    markovCylinder F f (a :: w) =
      {z : UnitAddCircle | markovDigit F z = a} ∩ f ⁻¹' markovCylinder F f w := by
  ext z
  simp only [mem_markovCylinder_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun i ↦ ?_⟩,
    fun ⟨h0, htail⟩ i ↦ ?_⟩
  · simpa [markovItinerary_succ] using h ⟨i.1 + 1, Nat.succ_lt_succ i.isLt⟩
  · cases hi : i.1 with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
      subst hi0
      simpa using h0
    | succ k =>
      have hk : k < w.length := by have := i.isLt; simp only [List.length_cons] at this; omega
      have hik : i = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext hi
      subst hik
      simpa [markovItinerary_succ] using htail ⟨k, hk⟩

/-- Every admissible finite word $w$ over $\{0, \dots, p - 1\}$ has a nonempty Markov cylinder in
$\mathbb{S}$. -/
theorem markovCylinder_nonempty {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x)
    (w : List ℕ) (hw : ∀ a ∈ w, a < p) :
    (markovCylinder F f w).Nonempty := by
  induction w with
  | nil =>
    rw [markovCylinder_nil]
    exact ⟨0, trivial⟩
  | cons a w ih =>
    have ha : a < p := hw a (List.mem_cons_self)
    have hw' : ∀ b ∈ w, b < p := fun b hb ↦ hw b (List.mem_cons_of_mem a hb)
    obtain ⟨y, hy⟩ := ih hw'
    have hcov := markovArc_image_circleMap hF hpos ha
    have hy_img : y ∈ f '' markovArc F a := hcov ▸ trivial
    obtain ⟨z, hz_arc, hfz⟩ := hy_img
    have hz_dig : markovDigit F z = a := (mem_markovArc_iff_markovDigit_eq hF hpos ha z).mp hz_arc
    refine ⟨z, ?_⟩
    rw [markovCylinder_cons]
    exact ⟨hz_dig, by rwa [Set.mem_preimage, hfz]⟩

/-- For the linear lift `x ↦ p * x` of `circleMulMap p`, `markovDigit` equals `baseDigit p`. -/
@[simp]
theorem markovDigit_linear (p : ℕ) (z : UnitAddCircle) :
    markovDigit (fun x : ℝ ↦ (p : ℝ) * x) z = baseDigit p z := by
  simp [markovDigit_def, baseDigit_def]

/-- For the linear lift `x ↦ p * x`, `markovItinerary` equals `baseItinerary p`. -/
@[simp]
theorem markovItinerary_linear (p : ℕ) (z : UnitAddCircle) :
    markovItinerary (fun x : ℝ ↦ (p : ℝ) * x) (circleMulMap p) z = baseItinerary p z := by
  funext n
  simp [markovItinerary_def, baseItinerary_def]

/-- Conjugacy identification of Markov and base-$p$ itineraries: if $H : \mathbb{R} \to
\mathbb{R}$ is a strictly monotone lift of $h : \mathbb{S} \simeq_t \mathbb{S}$ satisfying
$H(0) = 0$, $H(x + 1) = H(x) + 1$, $F(H(x)) = H(p x)$ (so $F(0) = 0$), and
$f \circ h = h \circ \mathrm{circleMulMap}\,p$, then
`markovItinerary F f (h z) = baseItinerary p z` for all $z \in \mathbb{S}$. -/
theorem markovItinerary_semiconj_baseItinerary {p : ℕ}
    {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    {h : UnitAddCircle ≃ₜ UnitAddCircle} {H : ℝ → ℝ}
    (hH_lift : IsCircleMapLift H h) (hH_mono : StrictMono H)
    (hH_per : ∀ x : ℝ, H (x + 1) = H x + 1)
    (hH_conj : ∀ x : ℝ, F (H x) = H ((p : ℝ) * x))
    (hsemi : f ∘ h = h ∘ circleMulMap p) (hH0 : H 0 = 0)
    (z : UnitAddCircle) :
    markovItinerary F f (h z) = baseItinerary p z := by
  have hF0 : F 0 = 0 := by simpa [hH0] using hH_conj 0
  have hH_add_nat : ∀ k : ℕ, H (k : ℝ) = (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simpa using hH0
    | succ k ih =>
      push_cast
      rw [hH_per, ih]
  have hH_Ico : ∀ {x : ℝ}, x ∈ Set.Ico (0 : ℝ) 1 → H x ∈ Set.Ico (0 : ℝ) 1 := fun {x} hx ↦ by
    refine ⟨hH0 ▸ hH_mono.monotone hx.1, ?_⟩
    have hH1 : H 1 = 1 := by simpa using hH_add_nat 1
    exact hH1 ▸ hH_mono hx.2
  have hdigit : ∀ w : UnitAddCircle, markovDigit F (h w) = baseDigit p w := fun w ↦ by
    let x := UnitAddCircle.coord w
    have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨UnitAddCircle.coord_nonneg w, UnitAddCircle.coord_lt_one w⟩
    have hcoord_hw : UnitAddCircle.coord (h w) = H x := by
      have hw_eq : (H x : UnitAddCircle) = h w := by
        rw [hH_lift.semiconj.eq, UnitAddCircle.coe_coord]
      rw [← hw_eq, UnitAddCircle.coord_coe_of_mem_Ico (hH_Ico hx_mem)]
    rw [markovDigit_def, hcoord_hw, hF0, sub_zero, hH_conj]
    have hnonneg_Fx : 0 ≤ H ((p : ℝ) * x) := by
      rw [← hH0]
      exact hH_mono.monotone (mul_nonneg (Nat.cast_nonneg p) (UnitAddCircle.coord_nonneg w))
    have hnonneg_px : 0 ≤ (p : ℝ) * x :=
      mul_nonneg (Nat.cast_nonneg p) (UnitAddCircle.coord_nonneg w)
    rw [Nat.floor_eq_iff hnonneg_Fx]
    have hbase := (Nat.floor_eq_iff hnonneg_px).mp rfl
    change (baseDigit p w : ℝ) ≤ (p : ℝ) * x ∧ (p : ℝ) * x < (baseDigit p w : ℝ) + 1 at hbase
    refine ⟨?_, ?_⟩
    · rw [← hH_add_nat (baseDigit p w)]
      exact hH_mono.monotone hbase.1
    · rw [← Nat.cast_one, ← Nat.cast_add, ← hH_add_nat (baseDigit p w + 1)]
      exact hH_mono (by push_cast; exact hbase.2)
  funext n
  have hiter : (f^[n]) (h z) = h ((circleMulMap p)^[n] z) := by
    have hs : Function.Semiconj h (circleMulMap p) f := fun y ↦ (congrFun hsemi y).symm
    exact (hs.iterate_right n z).symm
  rw [markovItinerary_def]
  dsimp only
  rw [hiter, hdigit, baseItinerary_def]

end MarkovCircleLifts

/-! ### 2. Return-Time Families for Expanding $C^1$ Circle Endomorphisms -/

section ExpandingCircleReturns

private lemma deriv_iterate_pos {p : ℕ} {F : ℝ → ℝ} {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hpos : ∀ x : ℝ, 0 < deriv F x) (n : ℕ) (x : ℝ) :
    0 < deriv (F^[n]) x := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ',
      deriv_comp x (hF.differentiable _) ((hF.iterate k).differentiable _)]
    exact mul_pos (hpos _) (ih x)

private lemma deriv_iterate_eq_of_isCircleMapLift {F F' : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleMapLift F f)
    (hF' : IsCircleMapLift F' f) (n : ℕ) (x : ℝ) :
    deriv (F^[n]) x = deriv (F'^[n]) x := by
  obtain ⟨k, hk⟩ := (hF.iterate n).exists_int_sub_eq_of_isCircleMapLift (hF'.iterate n)
  have hfun : F^[n] = fun t : ℝ ↦ (F'^[n]) t + (k : ℝ) := funext hk
  rw [hfun, deriv_add_const]

/-- Power-iterate conjugacy for general expanding $C^1$ circle endomorphisms: if `f` admits
a degree-$p$ $C^1$ lift `F` and satisfies `IsCircleExpanding p f`, then some positive iterate
`f^[N]` ($N \ge 1$) is topologically conjugate to `circleMulMap (p ^ N)`. -/
theorem exists_iterate_semiconj_circleMulMap_of_isCircleExpanding {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) :
    ∃ (N : ℕ) (h : UnitAddCircle ≃ₜ UnitAddCircle) (H : ℝ → ℝ),
      1 ≤ N ∧ 2 ≤ p ^ N ∧
      IsCircleMapLift H h ∧ StrictMono H ∧ (∀ x : ℝ, H (x + 1) = H x + 1) ∧
      (∀ x : ℝ, (F^[N]) (H x) = H (((p ^ N : ℕ) : ℝ) * x)) ∧
      (f^[N]) ∘ h = h ∘ circleMulMap (p ^ N) := by
  have hp2 : 2 ≤ p := hf.two_le
  have hpos : ∀ x : ℝ, 0 < deriv F x := hf.deriv_pos hp2 hF
  obtain ⟨F', hF', D, lam, hD, hlam, hbound⟩ := (isCircleExpanding_iff p f).mp hf
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / D) hlam
  let N := max k 1
  have hN1 : 1 ≤ N := le_max_right k 1
  have hkN : k ≤ N := le_max_left k 1
  have hpN : 2 ≤ p ^ N :=
    le_trans hp2 (Nat.le_self_pow (Nat.ne_of_gt hN1) p)
  let a : ℝ := D * lam ^ N
  have ha_pow : lam ^ k ≤ lam ^ N := pow_le_pow_right₀ hlam.le hkN
  have ha1 : 1 < a := by
    have h1 : 1 < D * lam ^ k := by
      have hmul := mul_lt_mul_of_pos_left hk hD
      rwa [mul_one_div, div_self hD.ne'] at hmul
    exact h1.trans_le (mul_le_mul_of_nonneg_left ha_pow hD.le)
  have hderiv_ge : ∀ x : ℝ, a ≤ deriv (F^[N]) x := fun x ↦ by
    have hder_pos := deriv_iterate_pos hF hpos N x
    have heq := deriv_iterate_eq_of_isCircleMapLift hF.toIsCircleMapLift hF'.toIsCircleMapLift N x
    have hb := hbound N x
    rw [← heq, abs_of_pos hder_pos] at hb
    exact hb
  have hFN := hF.iterate N
  have hexp : ∀ x y : ℝ, a * |x - y| ≤ |(F^[N]) x - (F^[N]) y| := fun x y ↦ by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope (F^[N]) hlt
        hFN.continuous_lift.continuousOn hFN.differentiable.differentiableOn
      have hdy : 0 < y - x := sub_pos.mpr hlt
      have hmul : a * (y - x) ≤ (F^[N]) y - (F^[N]) x := by
        rw [← (eq_div_iff hdy.ne').mp hc]
        exact mul_le_mul_of_nonneg_right (hderiv_ge c) hdy.le
      rw [abs_sub_comm x y, abs_sub_comm ((F^[N]) x) ((F^[N]) y), abs_of_pos hdy,
        abs_of_nonneg ((mul_pos (zero_lt_one.trans ha1) hdy).le.trans hmul)]
      exact hmul
    · simp
    · obtain ⟨c, -, hc⟩ := exists_deriv_eq_slope (F^[N]) hgt
        hFN.continuous_lift.continuousOn hFN.differentiable.differentiableOn
      have hdx : 0 < x - y := sub_pos.mpr hgt
      have hmul : a * (x - y) ≤ (F^[N]) x - (F^[N]) y := by
        rw [← (eq_div_iff hdx.ne').mp hc]
        exact mul_le_mul_of_nonneg_right (hderiv_ge c) hdx.le
      rw [abs_of_pos hdx, abs_of_nonneg ((mul_pos (zero_lt_one.trans ha1) hdx).le.trans hmul)]
      exact hmul
  have hFN_mono : StrictMono (F^[N]) := hFN.strictMono fun x ↦ deriv_iterate_pos hF hpos N x
  obtain ⟨h, H, hh_lift, hH_mono, hH_per, hH_conj, hsemi, -⟩ :=
    exists_homeomorph_semiconj_circleMulMap hpN hFN.toIsCircleMapLift hFN.map_add_one
      hFN_mono ⟨a, ha1, hexp⟩
  exact ⟨N, h, H, hN1, hpN, hh_lift, hH_mono, hH_per, hH_conj, hsemi⟩

/-- Topological exactness: for any expanding $C^1$ circle endomorphism `f` and any nonempty
open set `U : Set UnitAddCircle`, some positive iterate `(f^[k]) '' U` covers `Set.univ`. -/
theorem exists_iterate_image_eq_univ_of_isCircleExpanding {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) {U : Set UnitAddCircle} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ k ≥ 1, (f^[k]) '' U = Set.univ := by
  obtain ⟨N, h, _, hN1, hpN, _, _, _, _, hsemi⟩ :=
    exists_iterate_semiconj_circleMulMap_of_isCircleExpanding hF hf
  have hVne : (h ⁻¹' U).Nonempty :=
    ⟨h.symm hUne.some, by simpa using hUne.some_mem⟩
  obtain ⟨m, hm1, himg⟩ := exists_iterate_circleMulMap_image_eq_univ hpN
    (hUo.preimage h.continuous) hVne
  have hs : Function.Semiconj h (circleMulMap (p ^ N)) (f^[N]) :=
    fun z ↦ (congrFun hsemi z).symm
  have hiter_semi : ∀ z : UnitAddCircle,
      (f^[N * m]) (h z) = h ((circleMulMap (p ^ N))^[m] z) := fun z ↦ by
    rw [Function.iterate_mul]
    exact (hs.iterate_right m z).symm
  refine ⟨N * m, Nat.mul_pos hN1 hm1, ?_⟩
  ext w
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  have hw_pre : h.symm w ∈ (circleMulMap (p ^ N))^[m] '' (h ⁻¹' U) := by
    rw [himg]; trivial
  obtain ⟨z₀, hz₀, hzw⟩ := hw_pre
  refine ⟨h z₀, hz₀, ?_⟩
  rw [hiter_semi z₀, hzw, h.apply_symm_apply]

/-- Density of periodic points for `circleMulMap d` ($d \ge 2$). -/
theorem dense_periodicPts_circleMulMap {d : ℕ} (hd : 2 ≤ d) :
    Dense (Function.periodicPts (circleMulMap d)) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨q, hq_pos, hq_lt⟩ : ∃ q : ℕ, 1 ≤ q ∧ 1 / ((d ^ q - 1 : ℕ) : ℝ) < ε := by
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨M + 1, by omega, ?_⟩
    have hpow : M + 1 < d ^ (M + 1) := by
      have h2 := Nat.lt_two_pow_self (n := M + 1)
      have hdp : 2 ^ (M + 1) ≤ d ^ (M + 1) := Nat.pow_le_pow_left hd (M + 1)
      omega
    have hle : (M + 1 : ℝ) ≤ ((d ^ (M + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt hpow
    exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hM
  let D : ℕ := d ^ q - 1
  have hdq_gt : 1 < d ^ q := by
    have : 2 ^ q ≤ d ^ q := Nat.pow_le_pow_left hd q
    have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2
    omega
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hdq_gt
  have hD_real : (0 : ℝ) < D := by exact_mod_cast hD_pos
  let x := UnitAddCircle.coord y
  let k : ℕ := Nat.floor ((D : ℝ) * x)
  have hk_nonneg : 0 ≤ (D : ℝ) * x := mul_nonneg (Nat.cast_nonneg D) (UnitAddCircle.coord_nonneg y)
  have hk_lt : k < D :=
    (Nat.floor_lt hk_nonneg).mpr (mul_lt_of_lt_one_right hD_real (UnitAddCircle.coord_lt_one y))
  let z₀ : UnitAddCircle := (((k : ℝ) / D : ℝ) : UnitAddCircle)
  have hz₀_per : z₀ ∈ Function.periodicPts (circleMulMap d) := by
    refine ⟨q, hq_pos, ?_⟩
    exact (iterate_circleMulMap_eq_self_iff (by omega : 1 < d) hq_pos z₀).mpr
      ⟨⟨k, hk_lt⟩, rfl⟩
  have hz₀_dist : dist z₀ y < ε := by
    have hk_bounds := (Nat.floor_eq_iff hk_nonneg).mp rfl
    change (k : ℝ) ≤ (D : ℝ) * x ∧ (D : ℝ) * x < (k : ℝ) + 1 at hk_bounds
    have hdiff_nonneg : 0 ≤ x - (k : ℝ) / D := by
      rw [sub_nonneg, div_le_iff₀ hD_real]
      linarith
    have hdiff_lt : x - (k : ℝ) / D < 1 / (D : ℝ) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hD_real]
      linarith
    have hdist_le : dist z₀ y ≤ |(k : ℝ) / D - x| := by
      rw [← UnitAddCircle.coe_coord y]
      simpa only [z₀, Real.norm_eq_abs, dist_eq_norm, AddCircle.coe_sub, Int.cast_zero,
        add_zero] using UnitAddCircle.norm_coe_le_abs_add_int ((k : ℝ) / D - x) 0
    have habs : |(k : ℝ) / D - x| < 1 / (D : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
      exact hdiff_lt
    exact (hdist_le.trans_lt habs).trans hq_lt
  exact ⟨z₀, hz₀_dist, hz₀_per⟩

/-- Every expanding $C^1$ circle endomorphism has dense periodic points on `UnitAddCircle`. -/
theorem dense_periodicPts_of_isCircleExpanding {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) :
    Dense (Function.periodicPts f) := by
  obtain ⟨N, h, _, hN1, hpN, _, _, _, _, hsemi⟩ :=
    exists_iterate_semiconj_circleMulMap_of_isCircleExpanding hF hf
  rw [dense_iff_inter_open]
  intro U hUo ⟨y, hy⟩
  obtain ⟨z₀, hz₀V, hz₀_per⟩ :=
    dense_periodicPts_circleMulMap hpN |>.inter_open_nonempty (h ⁻¹' U) (hUo.preimage h.continuous)
      ⟨h.symm y, by simpa using hy⟩
  obtain ⟨q, hq_pos, hzq⟩ := hz₀_per
  have hs : Function.Semiconj h (circleMulMap (p ^ N)) (f^[N]) :=
    fun w ↦ (congrFun hsemi w).symm
  have hper_f : h z₀ ∈ Function.periodicPts f := by
    refine ⟨N * q, Nat.mul_pos hN1 hq_pos, ?_⟩
    dsimp only [Function.IsPeriodicPt, Function.IsFixedPt]
    rw [Function.iterate_mul]
    have hq_step : (f^[N])^[q] (h z₀) = h ((circleMulMap (p ^ N))^[q] z₀) :=
      (hs.iterate_right q z₀).symm
    rw [hq_step, hzq.eq]
  exact ⟨h z₀, hz₀V, hper_f⟩

/-- For any expanding $C^1$ circle endomorphism, the $1$-return set `returnTimesL f 1 U`
(`hittingTimes f U U`) is cofinite for every nonempty open $U \subseteq \mathbb{S}$. -/
theorem returnTimesL_one_mem_furstenbergCofinite {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) :
    IsTopologicallyLARecurrent f 1 furstenbergCofinite := by
  intro U hUo hUne
  obtain ⟨k, _, hk⟩ := exists_iterate_image_eq_univ_of_isCircleExpanding hF hf hUo hUne
  have hsurj : Surjective f := by
    have hF_surj := hF.surjective (hf.deriv_pos hf.two_le hF)
    intro w
    obtain ⟨x, hx⟩ := hF_surj (UnitAddCircle.coord w)
    refine ⟨(x : UnitAddCircle), ?_⟩
    rw [← hF.toIsCircleMapLift.semiconj.eq, hx, UnitAddCircle.coe_coord]
  rw [mem_furstenbergCofinite_iff]
  refine (Set.finite_lt_nat k).subset fun n hn ↦ by_contra fun hn_not ↦ ?_
  rw [Set.mem_compl_iff, returnTimesL_one_eq_hittingTimes, mem_hittingTimes_iff] at hn
  rw [Set.mem_ofPred_eq, not_lt] at hn_not
  have himg_n : (f^[n]) '' U = Set.univ := by
    rw [show n = (n - k) + k by omega, Function.iterate_add, Set.image_comp, hk,
      Set.image_univ, (hsurj.iterate (n - k)).range_eq]
  apply hn
  rw [himg_n, Set.univ_inter]
  exact hUne

/-- Syndetic and multiple recurrence for expanding $C^1$ circle endomorphisms: every expanding
$C^1$ circle lift $F$ of $f$ of degree $p$ satisfies $2 \le p$, $\deg(F) = p$, topological
$(\ell, \mathcal{A}_{\mathrm{sy}})$-recurrence for all $\ell \in \mathbb{N}$, and multiple
recurrence `IsMultiplyRecurrentSystem f`. -/
theorem expandingCircleLift_syndeticRecurrent {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle}
    (hF : IsCircleC1Lift p F f) (hf : IsCircleExpanding p f) :
    2 ≤ p ∧ circleLiftDegree F = (p : ℤ) ∧
      (∀ ℓ : ℕ, IsTopologicallyLARecurrent f ℓ {A : Set ℕ | Set.IsAddSyndeticSet A}) ∧
      IsMultiplyRecurrentSystem f := by
  have hp2 : 2 ≤ p := hf.two_le
  have hdeg : circleLiftDegree F = (p : ℤ) := hF.circleLiftDegree_eq
  have hsyn : ∀ ℓ : ℕ, IsTopologicallyLARecurrent f ℓ {A : Set ℕ | Set.IsAddSyndeticSet A} := by
    intro ℓ U hUo hUne
    obtain ⟨z, hzU, hz_per⟩ :=
      (dense_periodicPts_of_isCircleExpanding hF hf).inter_open_nonempty U hUo hUne
    let Q := Function.minimalPeriod f z
    have hQ_pos : 0 < Q := Function.minimalPeriod_pos_of_mem_periodicPts hz_per
    rw [Set.mem_ofPred_eq, Set.isAddSyndeticSet_iff]
    refine ⟨Finset.range Q, fun s ↦ ?_⟩
    by_cases hdiv : Q ∣ s
    · refine ⟨0, Finset.mem_range.mpr hQ_pos, ?_⟩
      rw [zero_add, mem_returnTimesL_iff]
      refine ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
      rw [Set.mem_preimage]
      have hper : Function.IsPeriodicPt f (j * s) z :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_of_dvd_right hdiv j)
      rwa [hper.eq]
    · have : 0 < s % Q := Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
      have _hrem_lt : s % Q < Q := Nat.mod_lt s hQ_pos
      refine ⟨Q - s % Q, Finset.mem_range.mpr (by omega), ?_⟩
      rw [mem_returnTimesL_iff]
      refine ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
      rw [Set.mem_preimage]
      have hdvd : Q ∣ (Q - s % Q + s) := by
        have hdecomp := Nat.div_add_mod s Q
        refine ⟨s / Q + 1, ?_⟩
        rw [mul_add, mul_one]
        omega
      have hper : Function.IsPeriodicPt f (j * (Q - s % Q + s)) z :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_of_dvd_right hdvd j)
      rwa [hper.eq]
  have hmult : IsMultiplyRecurrentSystem f := by
    rw [isMultiplyRecurrentSystem_iff_forall_infinite (hF.continuous_circleMap)]
    intro ℓ _ U hUo hUne
    have hsynU := hsyn ℓ U hUo hUne
    rw [Set.mem_ofPred_eq] at hsynU
    rw [mem_furstenbergInfinite_iff]
    exact Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ by
      obtain ⟨F₀, hF₀⟩ := hsynU
      obtain ⟨t, _, hts⟩ := hF₀ (M + 1)
      have hle : t + (M + 1) ≤ M := hM hts
      omega
  exact ⟨hp2, hdeg, hsyn, hmult⟩

private lemma isTopRecurrenceSet_returnTimes_private {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) {U : Set UnitAddCircle} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ z ∈ U, z ∈ Function.periodicPts f ∧ IsTopRecurrenceSet.{0} (returnTimes f z U) := by
  obtain ⟨z, hzU, hz_per⟩ :=
    (dense_periodicPts_of_isCircleExpanding hF hf).inter_open_nonempty U hUo hUne
  refine ⟨z, hzU, hz_per, ?_⟩
  rw [isTopRecurrenceSet_iff_isChromaticallyRecurrent, isChromaticallyRecurrent_iff]
  intro r _ c
  let Q := Function.minimalPeriod f z
  have hQ_pos : 0 < Q := Function.minimalPeriod_pos_of_mem_periodicPts hz_per
  have hnot : ¬ Function.Injective (fun m : ℕ ↦ c (m * Q)) := fun hinj ↦ by
    have hle : ∀ N : ℕ, N ≤ r := fun N ↦ by
      simpa using Fintype.card_le_of_injective (fun j : Fin N ↦ c (j.1 * Q))
        (fun a b hab ↦ Fin.ext (hinj hab))
    exact absurd (hle (r + 1)) (by omega)
  obtain ⟨m₁, m₂, hcm, hne⟩ := Function.not_injective_iff.mp hnot
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨m₁ * Q, (m₂ - m₁) * Q, ?_, Nat.mul_pos (Nat.sub_pos_of_lt hlt) hQ_pos, ?_⟩
    · rw [mem_returnTimes_iff]
      have hper : Function.IsPeriodicPt f ((m₂ - m₁) * Q) z :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_left Q (m₂ - m₁))
      rwa [hper.eq]
    · rwa [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]
  · refine ⟨m₂ * Q, (m₁ - m₂) * Q, ?_, Nat.mul_pos (Nat.sub_pos_of_lt hgt) hQ_pos, ?_⟩
    · rw [mem_returnTimes_iff]
      have hper : Function.IsPeriodicPt f ((m₁ - m₂) * Q) z :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_left Q (m₁ - m₂))
      rwa [hper.eq]
    · rwa [← Nat.add_mul, Nat.add_sub_cancel' hgt.le, eq_comm]

/-- Every nonempty open set $U$ under an expanding $C^1$ circle lift contains a periodic point
whose return-time set `returnTimes f z U` is chromatically recurrent. -/
theorem chromaticallyRecurrent_returnTimes_of_isCircleExpanding {p : ℕ} {F : ℝ → ℝ}
    {f : UnitAddCircle → UnitAddCircle} (hF : IsCircleC1Lift p F f)
    (hf : IsCircleExpanding p f) {U : Set UnitAddCircle} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ z ∈ U, z ∈ Function.periodicPts f ∧ ∀ (r : ℕ), 1 ≤ r → ∀ c : ℕ → Fin r,
      ∃ x : ℕ, ∃ d ∈ returnTimes f z U, 0 < d ∧ c x = c (x + d) := by
  obtain ⟨z, hzU, hz_per, htop⟩ := isTopRecurrenceSet_returnTimes_private hF hf hUo hUne
  exact ⟨z, hzU, hz_per, isChromaticallyRecurrent_iff.mp
    (isTopRecurrenceSet_iff_isChromaticallyRecurrent.mp htop)⟩

end ExpandingCircleReturns

/-! ### 3. Angle-Doubling Tent Semiconjugacy and Concrete Examples -/

section DoublingTentSemiconjugacy

/-- Folding projection $\pi_{\mathrm{tent}}(z) = \mathrm{tentMap}(\mathrm{coord}(z)) \in [0, 1]$
from `UnitAddCircle` to the unit interval $[0, 1]$. -/
@[expose] noncomputable def tentCoord (z : UnitAddCircle) : ℝ :=
  _root_.Dynamics.tentMap (UnitAddCircle.coord z)

/-- Definitional unfolding of `tentCoord`. -/
lemma tentCoord_def (z : UnitAddCircle) :
    tentCoord z = _root_.Dynamics.tentMap (UnitAddCircle.coord z) := rfl

/-- `tentCoord z` always takes values in $[0, 1]$. -/
theorem tentCoord_mem_Icc (z : UnitAddCircle) : tentCoord z ∈ Set.Icc (0 : ℝ) 1 :=
  _root_.Dynamics.mapsTo_tentMap_Icc
    ⟨UnitAddCircle.coord_nonneg z, (UnitAddCircle.coord_lt_one z).le⟩

/-- Exact semiconjugacy from angle doubling to the tent map:
$\pi_{\mathrm{tent}}(\mathrm{circleMulMap}\,2\,z) = \mathrm{tentMap}(\pi_{\mathrm{tent}}(z))$
for every $z \in \mathbb{S}$. -/
theorem tentCoord_circleMulMap_two (z : UnitAddCircle) :
    tentCoord (circleMulMap 2 z) = _root_.Dynamics.tentMap (tentCoord z) := by
  let x := UnitAddCircle.coord z
  have hx0 : 0 ≤ x := UnitAddCircle.coord_nonneg z
  have hx1 : x < 1 := UnitAddCircle.coord_lt_one z
  have hcz : UnitAddCircle.coord (circleMulMap 2 z) = Int.fract (2 * x) := by
    have hz : (x : UnitAddCircle) = z := UnitAddCircle.coe_coord z
    rw [← hz, circleMulMap_coe, Nat.cast_ofNat, UnitAddCircle.coord_coe]
  rw [tentCoord_def, tentCoord_def, hcz]
  by_cases hx_half : x < 1 / 2
  · have h2x_mem : 2 * x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [Int.fract_eq_self.mpr h2x_mem]
    have ht1 : _root_.Dynamics.tentMap x = 2 * x := by
      rw [_root_.Dynamics.tentMap_apply, abs_of_nonpos (by linarith)]
      ring
    rw [ht1]
  · push Not at hx_half
    have h2x_sub : 2 * x - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hfract : Int.fract (2 * x) = 2 * x - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨h2x_sub.1, h2x_sub.2, 1, by ring⟩
    rw [hfract]
    have ht1 : _root_.Dynamics.tentMap x = 2 - 2 * x := by
      rw [_root_.Dynamics.tentMap_apply, abs_of_nonneg (by linarith)]
      ring
    rw [ht1, ← _root_.Dynamics.tentMap_one_sub (2 * x - 1)]
    congr 1
    ring

/-- Iterate semiconjugacy between `circleMulMap 2` and `Dynamics.tentMap`. -/
theorem tentCoord_circleMulMap_two_iterate (n : ℕ) (z : UnitAddCircle) :
    tentCoord ((circleMulMap 2)^[n] z) = (_root_.Dynamics.tentMap^[n]) (tentCoord z) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      tentCoord_circleMulMap_two, ih]

/-- Symbolic kneading address of `tentCoord z` at $c = 1 / 2$ characterized directly via
`UnitAddCircle.coord z`. -/
theorem kneadingAddress_tentCoord_eq_iff (z : UnitAddCircle) :
    (Kneading.address (1 / 2) (tentCoord z) = Kneading.Symbol.R ↔
        1 / 4 < UnitAddCircle.coord z ∧ UnitAddCircle.coord z < 3 / 4) ∧
      (Kneading.address (1 / 2) (tentCoord z) = Kneading.Symbol.C ↔
        UnitAddCircle.coord z = 1 / 4 ∨ UnitAddCircle.coord z = 3 / 4) ∧
      (Kneading.address (1 / 2) (tentCoord z) = Kneading.Symbol.L ↔
        UnitAddCircle.coord z < 1 / 4 ∨ 3 / 4 < UnitAddCircle.coord z) := by
  rw [Kneading.address_eq_R_iff, Kneading.address_eq_C_iff, Kneading.address_eq_L_iff,
    tentCoord_def, _root_.Dynamics.tentMap_apply]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have habs : |2 * UnitAddCircle.coord z - 1| < 1 / 2 := by linarith
      rcases abs_lt.mp habs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have habs : |2 * UnitAddCircle.coord z - 1| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      linarith
  · constructor
    · intro h
      have habs : |2 * UnitAddCircle.coord z - 1| = 1 / 2 := by linarith
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h) <;> · rw [h]; norm_num
  · constructor
    · intro h
      have habs : 1 / 2 < |2 * UnitAddCircle.coord z - 1| := by linarith
      rcases lt_abs.mp habs with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        linarith

/-- Non-affine degree-$2$ circle lift itinerary conjugacy and syndetic recurrence: there exists a
basepoint-preserving homeomorphism conjugating `nonAffineExpandingCircleMap` to `circleMulMap 2`
that identifies its Markov itinerary with `baseItinerary 2`, and both `circleMulMap 2` and
`nonAffineExpandingCircleMap` are syndetically $\ell$-recurrent for all $\ell$. -/
theorem nonAffineExpanding_markovItinerary_conjugate :
    (∃ h : UnitAddCircle ≃ₜ UnitAddCircle, h 0 = 0 ∧
      ∀ z : UnitAddCircle,
        markovItinerary nonAffineExpandingLift nonAffineExpandingCircleMap (h z) =
          baseItinerary 2 z) ∧
      (∀ ℓ : ℕ, IsTopologicallyLARecurrent (circleMulMap 2) ℓ
          {A : Set ℕ | Set.IsAddSyndeticSet A} ∧
        IsTopologicallyLARecurrent nonAffineExpandingCircleMap ℓ
          {A : Set ℕ | Set.IsAddSyndeticSet A}) := by
  have hlin : IsCircleC1Lift 2 (fun x : ℝ ↦ 2 * x) (circleMulMap 2) := by
    simpa using isCircleC1Lift_mul_nat 2
  obtain ⟨h, H, hh_lift, hH_mono, hH_per, hH_conj, hsemi, hH0, hh0⟩ :=
    exists_homeomorph_semiconj_nonAffineExpanding
  have hcod : ∀ z : UnitAddCircle,
      markovItinerary nonAffineExpandingLift nonAffineExpandingCircleMap (h z) =
        baseItinerary 2 z := fun z ↦
    markovItinerary_semiconj_baseItinerary (p := 2) hh_lift hH_mono
      hH_per (fun x ↦ by simpa using hH_conj x) hsemi hH0 z
  have hsyn1 :=
    (expandingCircleLift_syndeticRecurrent hlin isCircleExpanding_circleMulMap_two).2.2.1
  have hsyn2 := (expandingCircleLift_syndeticRecurrent isCircleC1Lift_nonAffineExpanding
    isCircleExpanding_nonAffineExpanding).2.2.1
  exact ⟨⟨h, hh0, hcod⟩, fun ℓ ↦ ⟨hsyn1 ℓ, hsyn2 ℓ⟩⟩

/-- Failure of topological recurrence for the degree-$0$ constant map `circleMulMap 0`: for every
$\ell \ge 1$, `circleMulMap 0` is not topologically $(\ell, \mathcal{A}_\infty)$-recurrent. -/
theorem not_isTopologicallyLARecurrent_circleMulMap_zero (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ¬ IsTopologicallyLARecurrent (circleMulMap 0) ℓ furstenbergInfinite := by
  intro hrec
  let U : Set UnitAddCircle := Metric.ball ((1 / 2 : ℝ) : UnitAddCircle) (1 / 4)
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUne : U.Nonempty := ⟨((1 / 2 : ℝ) : UnitAddCircle), Metric.mem_ball_self (by norm_num)⟩
  have hinf := mem_furstenbergInfinite_iff.mp (hrec U hUo hUne)
  obtain ⟨n, hn, hne0⟩ := hinf.exists_notMem_finite (Set.finite_singleton 0)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
  obtain ⟨x, hx⟩ := mem_returnTimesL_iff.mp hn
  have hx1 : (circleMulMap 0)^[n] x ∈ U := by
    simpa using Set.mem_iInter₂.mp hx 1 hℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  rw [Function.iterate_succ_apply', circleMulMap_zero_left] at hx1
  have hdist : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) < 1 / 4 := hx1
  have hhalf : dist (0 : UnitAddCircle) ((1 / 2 : ℝ) : UnitAddCircle) = 1 / 2 := by
    rw [← AddCircle.coe_zero (p := (1 : ℝ)),
      UnitAddCircle.dist_coe_eq_abs_of_le_half (by norm_num)]
    norm_num
  linarith

end DoublingTentSemiconjugacy

end PaperLib.Dynamics.Circle

end
