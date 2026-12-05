/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.DistanceSet.Basic
public import PaperLib.Geometry.Euclidean.RationalDistance.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Solymosi's Minimum-Distance Conjecture for Planar Integral Point Sets

This module formalizes Solymosi's open conjecture (J. Solymosi, *Distances in Planar Integral Point
Sets*, 2026) asserting that for planar integral-distance point sets with no three collinear
points, even the minimum pairwise distance grows at least as `|P| ^ (c * log (log |P|))` for an
absolute constant `c > 0`. Under standard Lean axioms, we establish its equivalence with a lower
bound on `sInf (P : Set _).distances`, derive its conditional `|P| ^ (c * log (log |P|))` diameter
lower bound, and construct the unit equilateral triangle of cardinality `3` to prove that
`1 < 3 ^ (c * log (log 3))` forces `4 ≤ n₀` for every positive constant `c > 0`.

## Main declarations

* `PaperLib.EuclideanGeometry.NoThreeCollinearMinDistConjecture`,
  `PaperLib.EuclideanGeometry.noThreeCollinearMinDistConjecture_def`,
  `PaperLib.EuclideanGeometry.noThreeCollinearMinDistConjecture_iff`: Solymosi's minimum-distance
  conjecture for finite planar integral-distance sets with no three collinear points.
* `PaperLib.EuclideanGeometry.le_sInf_distances_iff`,
  `PaperLib.EuclideanGeometry.noThreeCollinearMinDistConjecture_iff_sInf_distances`:
  characterization via `sInf (P : Set _).distances`.
* `PaperLib.EuclideanGeometry.exists_diam_lower_bound_of_noThreeCollinearMinDistConjecture`:
  conditional superpolynomial diameter lower bound on general-position planar integral-distance
  sets.
* `PaperLib.EuclideanGeometry.unitEquilateralFinset`,
  `PaperLib.EuclideanGeometry.card_unitEquilateralFinset`,
  `PaperLib.EuclideanGeometry.dist_eq_one_of_mem_unitEquilateralFinset`,
  `PaperLib.EuclideanGeometry.isIntegralDistanceSet_unitEquilateralFinset`,
  `PaperLib.EuclideanGeometry.not_collinear_of_mem_unitEquilateralFinset`: the unit equilateral
  triangle `{(0, 0), (1, 0), (1/2, √3/2)}` in `ℝ²`.
* `PaperLib.EuclideanGeometry.one_lt_three_rpow_mul_log_log_three`,
  `PaperLib.EuclideanGeometry.not_forall_card_three_rpow_log_log_le_dist`,
  `PaperLib.EuclideanGeometry.four_le_of_forall_isIntegralDistanceSet_rpow_log_log_le_dist`:
  strict inequality `1 < 3 ^ (c * log (log 3))` for every `c > 0` and necessity of `4 ≤ n₀`.
## References

* N. H. Anning and P. Erdős, *Integral distances*, Bull. Amer. Math. Soc. **51** (1945),
  598--600, DOI `10.1090/s0002-9904-1945-08407-9`.
* P. Brass, W. Moser, and J. Pach, *Research Problems in Discrete Geometry*, Springer, 2005,
  DOI `10.1007/0-387-29929-7`.
* R. K. Guy, *Unsolved Problems in Number Theory*, Springer, 2004,
  DOI `10.1007/978-0-387-26677-0`.
* J. Solymosi, *Distances in Planar Integral Point Sets*, 2026.
-/

public section

namespace PaperLib.EuclideanGeometry

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

@[simp] private lemma vec2_zero (x y : ℝ) : (!₂[x, y] : R2) 0 = x := rfl

@[simp] private lemma vec2_one (x y : ℝ) : (!₂[x, y] : R2) 1 = y := rfl

private lemma r2_dist_sq (u v : R2) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private def planarCollinearDet (A B C : R2) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

private lemma planarCollinearDet_eq_zero_of_collinear {A B C : R2}
    (hcol : Collinear ℝ ({A, B, C} : Set R2)) : planarCollinearDet A B C = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : A ∈ ({A, B, C} : Set R2))).mp hcol
  obtain ⟨rB, rfl⟩ := hv B (by simp)
  obtain ⟨rC, rfl⟩ := hv C (by simp)
  simp only [planarCollinearDet, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Section 1: Solymosi's Minimum-Distance Conjecture and Consequences -/

/-- **Solymosi's Minimum-Distance Conjecture** (J. Solymosi, *Distances in Planar Integral Point
Sets*, 2026): there exist an absolute constant `c > 0` and a threshold `n₀ : ℕ` such that for
every finite planar integral-distance set `P` with `n₀ ≤ P.card` and no three distinct collinear
points, every pair of distinct points `x, y ∈ P` satisfies
`(P.card : ℝ) ^ (c * log (log P.card)) ≤ dist x y`. -/
@[expose] def NoThreeCollinearMinDistConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
    ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      n₀ ≤ P.card →
      IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
      (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y →
        (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤ dist x y

theorem noThreeCollinearMinDistConjecture_def :
    NoThreeCollinearMinDistConjecture =
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
        ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          n₀ ≤ P.card →
          IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
          (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
            ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
          ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y →
            (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤ dist x y := rfl

@[grind =]
theorem noThreeCollinearMinDistConjecture_iff :
    NoThreeCollinearMinDistConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
        ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          n₀ ≤ P.card →
          IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
          (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
            ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
          ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y →
            (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤ dist x y := Iff.rfl

/-- For any finite subset `P` of a pseudometric space with `2 ≤ P.card`, a real bound `B` lies at
or below `sInf (P : Set E).distances` if and only if `B ≤ dist x y` for all distinct `x, y ∈ P`. -/
theorem le_sInf_distances_iff {E : Type*} [PseudoMetricSpace E] {P : Finset E}
    (hP : 2 ≤ P.card) {B : ℝ} :
    B ≤ sInf (P : Set E).distances ↔ ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y → B ≤ dist x y := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hne₀⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hne : (P : Set E).distances.Nonempty :=
    ⟨dist x₀ y₀, x₀, hx₀, y₀, hy₀, hne₀, rfl⟩
  have hbdd : BddBelow (P : Set E).distances := ⟨0, fun _ hr ↦ Set.distances_nonneg hr⟩
  rw [le_csInf_iff hbdd hne]
  refine ⟨fun h x y hx hy hxy ↦ h (dist x y) ⟨x, hx, y, hy, hxy, rfl⟩, ?_⟩
  rintro h _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact h hx hy hxy

/-- Reformulation of `NoThreeCollinearMinDistConjecture` in terms of `sInf (P : Set _).distances`
on sets of cardinality at least `n₀ ≥ 2`. -/
theorem noThreeCollinearMinDistConjecture_iff_sInf_distances :
    NoThreeCollinearMinDistConjecture ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
          n₀ ≤ P.card →
          IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
          (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
            ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
          (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤
            sInf (P : Set (EuclideanSpace ℝ (Fin 2))).distances := by
  rw [noThreeCollinearMinDistConjecture_iff]
  constructor
  · rintro ⟨c, hc, n₀, hn₀⟩
    refine ⟨c, hc, max n₀ 2, le_max_right n₀ 2, fun P hP hInt hnc ↦ ?_⟩
    rw [le_sInf_distances_iff ((le_max_right n₀ 2).trans hP)]
    exact hn₀ P ((le_max_left n₀ 2).trans hP) hInt hnc
  · rintro ⟨c, hc, n₀, hn₀2, hn₀⟩
    refine ⟨c, hc, n₀, fun P hP hInt hnc ↦ ?_⟩
    exact (le_sInf_distances_iff (hn₀2.trans hP)).mp (hn₀ P hP hInt hnc)

/-- Conditional consequence of `NoThreeCollinearMinDistConjecture`: assuming Solymosi's conjecture,
there exist `c > 0` and `n₀ ≥ 3` such that every finite planar integral-distance set `P` with
`n₀ ≤ P.card` and no three collinear points has diameter at least
`|P| ^ (c * log (log |P|))`. -/
theorem exists_diam_lower_bound_of_noThreeCollinearMinDistConjecture
    (hConj : NoThreeCollinearMinDistConjecture) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        n₀ ≤ P.card →
        IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
          ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
        (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤
          Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨c, hc, n₀, hn₀⟩ := noThreeCollinearMinDistConjecture_iff.mp hConj
  refine ⟨c, hc, max n₀ 3, le_max_right n₀ 3, fun P hP hInt hnc ↦ ?_⟩
  have hP3 : 3 ≤ P.card := (le_max_right n₀ 3).trans hP
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  calc (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ)))
      ≤ dist x y := hn₀ P ((le_max_left n₀ 3).trans hP) hInt hnc hx hy hxy
    _ ≤ Metric.diam (P : Set R2) :=
        Metric.dist_le_diam_of_mem P.finite_toSet.isBounded hx hy

/-! ### Section 2: Unit Equilateral Triangle and Threshold Necessity `4 ≤ n₀` -/

/-- The unit equilateral triangle `{(0, 0), (1, 0), (1/2, √3/2)}` in `ℝ²`. -/
@[expose] noncomputable def unitEquilateralFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]}

theorem unitEquilateralFinset_def :
    unitEquilateralFinset =
      ({!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} :
        Finset (EuclideanSpace ℝ (Fin 2))) := rfl

@[simp, grind =]
theorem mem_unitEquilateralFinset {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitEquilateralFinset ↔
      x = !₂[0, 0] ∨ x = !₂[1, 0] ∨ x = !₂[1 / 2, Real.sqrt 3 / 2] := by
  simp [unitEquilateralFinset_def]

private lemma eq_zero_ne_eq_one : (!₂[0, 0] : R2) ≠ !₂[1, 0] := by
  intro h
  have := congrArg (· 0) h
  norm_num at this

private lemma eq_zero_ne_eq_apex : (!₂[0, 0] : R2) ≠ !₂[1 / 2, Real.sqrt 3 / 2] := by
  intro h
  have := congrArg (· 0) h
  norm_num at this

private lemma eq_one_ne_eq_apex : (!₂[1, 0] : R2) ≠ !₂[1 / 2, Real.sqrt 3 / 2] := by
  intro h
  have := congrArg (· 0) h
  norm_num at this

/-- `unitEquilateralFinset` has cardinality `3`. -/
@[simp]
theorem card_unitEquilateralFinset : unitEquilateralFinset.card = 3 := by
  rw [unitEquilateralFinset_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · intro h
    exact eq_one_ne_eq_apex (Finset.mem_singleton.mp h)
  · intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact eq_zero_ne_eq_one h1
    · exact eq_zero_ne_eq_apex (Finset.mem_singleton.mp h2)

/-- Every pair of distinct vertices of `unitEquilateralFinset` lies at Euclidean distance `1`. -/
theorem dist_eq_one_of_mem_unitEquilateralFinset {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitEquilateralFinset) (hy : y ∈ unitEquilateralFinset) (hxy : x ≠ y) :
    dist x y = 1 := by
  have h01 : dist (!₂[0, 0] : R2) !₂[1, 0] = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [r2_dist_sq]; norm_num)
  have h02 : dist (!₂[0, 0] : R2) !₂[1 / 2, Real.sqrt 3 / 2] = 1 := by
    refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
    rw [r2_dist_sq, vec2_zero, vec2_zero, vec2_one, vec2_one]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq3
  have h12 : dist (!₂[1, 0] : R2) !₂[1 / 2, Real.sqrt 3 / 2] = 1 := by
    refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
    rw [r2_dist_sq, vec2_zero, vec2_zero, vec2_one, vec2_one]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 4 : ℝ) * hsq3
  rcases mem_unitEquilateralFinset.mp hx with rfl | rfl | rfl <;>
    rcases mem_unitEquilateralFinset.mp hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact h01
  · exact h02
  · rw [dist_comm]; exact h01
  · exact absurd rfl hxy
  · exact h12
  · rw [dist_comm]; exact h02
  · rw [dist_comm]; exact h12
  · exact absurd rfl hxy

/-- `unitEquilateralFinset` is a planar integral-distance set. -/
theorem isIntegralDistanceSet_unitEquilateralFinset :
    IsIntegralDistanceSet (unitEquilateralFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [isIntegralDistanceSet_iff]
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    exact ⟨0, by simp⟩
  · exact ⟨1, by simp [dist_eq_one_of_mem_unitEquilateralFinset hx hy hxy]⟩

/-- No three distinct vertices of `unitEquilateralFinset` are collinear. -/
theorem not_collinear_of_mem_unitEquilateralFinset {x y z : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitEquilateralFinset) (hy : y ∈ unitEquilateralFinset)
    (hz : z ∈ unitEquilateralFinset) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  have hsub : ({x, y, z} : Finset R2) ⊆ unitEquilateralFinset := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hx
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hy
      · rw [Finset.mem_singleton.mp hp]; exact hz
  have hcard3 : ({x, y, z} : Finset R2).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have heq : ({x, y, z} : Finset R2) = unitEquilateralFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, card_unitEquilateralFinset])
  have hset_eq : ({x, y, z} : Set R2) =
      ({!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} : Set R2) := by
    simpa [unitEquilateralFinset_def] using congrArg (fun s : Finset R2 ↦ (s : Set R2)) heq
  rw [hset_eq]
  intro hcol
  have hdet := planarCollinearDet_eq_zero_of_collinear hcol
  have hdet_eq : planarCollinearDet !₂[0, 0] !₂[1, 0] !₂[1 / 2, Real.sqrt 3 / 2] =
      Real.sqrt 3 / 2 := by
    simp [planarCollinearDet]
  rw [hdet_eq] at hdet
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- For every `c > 0`, `1 < (3 : ℝ) ^ (c * Real.log (Real.log 3))` because `exp 1 < 3`. -/
theorem one_lt_three_rpow_mul_log_log_three {c : ℝ} (hc : 0 < c) :
    1 < (3 : ℝ) ^ (c * Real.log (Real.log 3)) := by
  have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog3_gt_one : 1 < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp_lt
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt_one
  exact Real.one_lt_rpow (by norm_num) (mul_pos hc hloglog3_pos)

/-- Sharpness of the threshold `n₀` at cardinality `3`: for every `c > 0`, `unitEquilateralFinset`
is a `3`-element planar integral-distance set with no three collinear points that violates the
pairwise distance bound `(P.card : ℝ) ^ (c * log (log P.card)) ≤ dist x y`. -/
theorem not_forall_card_three_rpow_log_log_le_dist {c : ℝ} (hc : 0 < c) :
    ¬ ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = 3 →
        IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
        (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
          ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
        ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y →
          (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤ dist x y := by
  intro hall
  have hle := hall unitEquilateralFinset card_unitEquilateralFinset
    isIntegralDistanceSet_unitEquilateralFinset
    (fun _ _ _ hx hy hz hxy hxz hyz ↦
      not_collinear_of_mem_unitEquilateralFinset hx hy hz hxy hxz hyz)
    (by simp : (!₂[0, 0] : R2) ∈ unitEquilateralFinset)
    (by simp : (!₂[1, 0] : R2) ∈ unitEquilateralFinset)
    eq_zero_ne_eq_one
  rw [card_unitEquilateralFinset, Nat.cast_ofNat,
    dist_eq_one_of_mem_unitEquilateralFinset (by simp) (by simp) eq_zero_ne_eq_one] at hle
  exact not_lt_of_ge hle (one_lt_three_rpow_mul_log_log_three hc)

/-- Any threshold `n₀ : ℕ` witnessing the pairwise bound in `NoThreeCollinearMinDistConjecture` for
a constant `c > 0` necessarily satisfies `4 ≤ n₀`. -/
theorem four_le_of_forall_isIntegralDistanceSet_rpow_log_log_le_dist
    {c : ℝ} (hc : 0 < c) {n₀ : ℕ}
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
      n₀ ≤ P.card →
      IsIntegralDistanceSet (P : Set (EuclideanSpace ℝ (Fin 2))) →
      (∀ ⦃x y z⦄, x ∈ P → y ∈ P → z ∈ P → x ≠ y → x ≠ z → y ≠ z →
        ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ ⦃x y⦄, x ∈ P → y ∈ P → x ≠ y →
        (P.card : ℝ) ^ (c * Real.log (Real.log (P.card : ℝ))) ≤ dist x y) :
    4 ≤ n₀ := by
  by_contra! hlt
  exact not_forall_card_three_rpow_log_log_le_dist hc fun P hcard ↦
    h P (by omega)

end PaperLib.EuclideanGeometry
