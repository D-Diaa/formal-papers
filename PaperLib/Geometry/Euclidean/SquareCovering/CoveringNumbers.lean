/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.SquareCovering.Basic

/-!
# Square Boundaries, Chord-Measure Bounds, and Unit-Square Covering Numbers

Topological boundary characterizations for planar squares in `EuclideanSpace ℝ (Fin 2)`, a
$1$-dimensional Lebesgue chord-measure bound for closed sets of bounded diameter, and the extremal
unit-square covering functions `EuclideanGeometry.maxSquareCoveringSide` ($S(n)$),
`EuclideanGeometry.maxBoundarySquareCoveringSide` ($S_{\mathrm{bd}}(n)$), and
`EuclideanGeometry.minUnitSquaresOver` ($\Pi(k)$), together with
`EuclideanGeometry.SixUnitSquareCoveringConjecture`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EuclideanGeometry.CanCoverSquare`, `EuclideanGeometry.CanCoverSquareBoundary`: predicates
  asserting that `n` unit squares cover a square of side `a ≥ 0` or its topological frontier.
* `EuclideanGeometry.maxSquareCoveringSide`, `EuclideanGeometry.maxBoundarySquareCoveringSide`:
  suprema $S(n)$ and $S_{\mathrm{bd}}(n)$ of unit-square-coverable and boundary-coverable square
  side lengths.
* `EuclideanGeometry.minUnitSquaresOver`: Soifer's covering number $\Pi(k)$, the minimum number
  of unit squares covering a square of side strictly greater than `k`.
* `EuclideanGeometry.SixUnitSquareCoveringConjecture`: predicate asserting that no square of side
  length strictly greater than `2` can be covered by six unit squares.

## Main results

* `EuclideanGeometry.mem_frontier_centeredSquare_iff`, `EuclideanGeometry.frontier_closedSquare`,
  `EuclideanGeometry.mem_frontier_coordSquare_iff`,
  `EuclideanGeometry.frontier_image_isometryEquiv`,
  `EuclideanGeometry.IsSquareOfSide.frontier_subset`,
  `EuclideanGeometry.nonempty_frontier_closedSquare`: topological frontier characterizations and
  nonemptiness for planar squares.
* `EuclideanGeometry.volume_real_preimage_unit_line_le_diam`: $1$-dimensional Lebesgue measure
  bound for line intersections with closed sets of bounded diameter.
* `EuclideanGeometry.CanCoverSquare.toBoundary`, `EuclideanGeometry.mem_closedSquare_zero_iff`,
  `EuclideanGeometry.canCoverSquare_iff_coordSquare`,
  `EuclideanGeometry.canCoverSquareBoundary_iff_coordSquare`,
  `EuclideanGeometry.CanCoverSquare.mono_side`, `EuclideanGeometry.CanCoverSquare.mono_count`,
  `EuclideanGeometry.CanCoverSquareBoundary.mono_count`: coordinate reductions and monotonicity.
* `EuclideanGeometry.CanCoverSquareBoundary.le_mul_sqrt_two`,
  `EuclideanGeometry.one_le_maxSquareCoveringSide`,
  `EuclideanGeometry.maxSquareCoveringSide_le_maxBoundarySquareCoveringSide`,
  `EuclideanGeometry.maxBoundarySquareCoveringSide_le_mul_sqrt_two`: basic bounds
  $1 \le S(n) \le S_{\mathrm{bd}}(n) \le n\sqrt{2}$ for $n \ge 1$.
* `EuclideanGeometry.canCoverSquare_four_two`, `EuclideanGeometry.canCoverSquare_two_one`,
  `EuclideanGeometry.not_canCoverSquareBoundary_one_two`,
  `EuclideanGeometry.sixUnitSquareCoveringConjecture_iff_maxSquareCoveringSide_eq_two`:
  explicit positive/negative witnesses and equivalence with $S(6) = 2$.

## References

* E. Friedman and D. Paterson, *Covering squares with unit squares*, Geombinatorics **15** (2006),
  no. 3.
* A. Soifer, *Covering a square of side $n + \varepsilon$ with unit squares*, J. Combin. Theory
  Ser. A **113** (2006), 380–383.
* J. Januszewski, *A note on covering a square of side length $2 + \varepsilon$ with unit squares*,
  Amer. Math. Monthly **116** (2009), no. 2, 174–178.
* [B. Grünbaum and G. C. Shephard, *Tilings and patterns*][GrunbaumShephard1987], W. H. Freeman and
  Company, New York, 1987, Ch. 1–3, ISBN 0-7167-1193-1, MR857454.
* [J. R. Munkres, *Topology*][Munkres2000], 2nd ed., Prentice Hall, Inc., Upper Saddle River, NJ,
  2000, Ch. 2, ISBN 0-13-181629-2.
* [W. Rudin, *Real and Complex Analysis*][rudin1987], 3rd ed., McGraw-Hill Book Company, 1987,
  Ch. 2, ISBN 0-07-100276-6.

## Tags

Euclidean geometry, unit square covering, topological frontier, chord measure, covering number,
six-square covering conjecture
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set
open scoped ENNReal

/-! ### Square boundaries and 1-dimensional convex segment bounds -/

section SquareBoundary

private lemma interior_centeredSquare_subset (a : ℝ) :
    interior (centeredSquare a) ⊆
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Ioo (-a / 2) (a / 2) ∧
        q 1 ∈ Set.Ioo (-a / 2) (a / 2)} := by
  intro q hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hsub : Metric.ball q ε ⊆ centeredSquare a := hball.trans interior_subset
  have hbound : ∀ (i : Fin 2) (s : ℝ), |s| < ε →
      q i + s ∈ Set.Icc (-a / 2) (a / 2) := fun i s hs ↦ by
    have hmem : q + EuclideanSpace.single i s ∈ Metric.ball q ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs]
      exact hs
    have hsq := hsub hmem
    rw [mem_centeredSquare_iff] at hsq
    fin_cases i
    · simpa using hsq.1
    · simpa using hsq.2
  have h0a := hbound 0 (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have h0b := hbound 0 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  have h1a := hbound 1 (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
  have h1b := hbound 1 (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
  exact ⟨⟨by linarith [h0b.1], by linarith [h0a.2]⟩,
    ⟨by linarith [h1b.1], by linarith [h1a.2]⟩⟩

/-- Membership characterization for the boundary (`frontier`) of `centeredSquare a` (`0 < a`). -/
theorem mem_frontier_centeredSquare_iff {a : ℝ} (ha : 0 < a)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (centeredSquare a) ↔
      p ∈ centeredSquare a ∧ (|p 0| = a / 2 ∨ |p 1| = a / 2) := by
  have hint : interior (centeredSquare a) =
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Set.Ioo (-a / 2) (a / 2) ∧
        q 1 ∈ Set.Ioo (-a / 2) (a / 2)} := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | q 0 ∈ Set.Ioo (-a / 2) (a / 2) ∧ q 1 ∈ Set.Ioo (-a / 2) (a / 2)}
    have hUopen : IsOpen U :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have hUsub : U ⊆ centeredSquare a := fun q hq ↦
      mem_centeredSquare_iff.mpr ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
    exact Subset.antisymm (interior_centeredSquare_subset a) (interior_maximal hUsub hUopen)
  rw [frontier, (isClosed_centeredSquare a).closure_eq, hint, Set.mem_sdiff]
  constructor
  · rintro ⟨hp, hpint⟩
    refine ⟨hp, ?_⟩
    rw [mem_centeredSquare_iff_abs] at hp
    obtain ⟨h0l, h0u⟩ := abs_le.mp hp.1
    obtain ⟨h1l, h1u⟩ := abs_le.mp hp.2
    change ¬ (p 0 ∈ Set.Ioo (-a / 2) (a / 2) ∧ p 1 ∈ Set.Ioo (-a / 2) (a / 2)) at hpint
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hpint
    rcases hpint with (h | h) | (h | h)
    · left; rw [abs_of_nonpos (by linarith)]; linarith
    · left; rw [abs_of_nonneg (by linarith)]; linarith
    · right; rw [abs_of_nonpos (by linarith)]; linarith
    · right; rw [abs_of_nonneg (by linarith)]; linarith
  · rintro ⟨hp, hbd⟩
    refine ⟨hp, fun hpint ↦ ?_⟩
    change p 0 ∈ Set.Ioo (-a / 2) (a / 2) ∧ p 1 ∈ Set.Ioo (-a / 2) (a / 2) at hpint
    rcases hbd with h0 | h1
    · have hlt : |p 0| < a / 2 := abs_lt.mpr ⟨by linarith [hpint.1.1], by linarith [hpint.1.2]⟩
      linarith
    · have hlt : |p 1| < a / 2 := abs_lt.mpr ⟨by linarith [hpint.2.1], by linarith [hpint.2.2]⟩
      linarith

/-- The boundary (`frontier`) of `closedSquare c θ a` is the rotated/translated image of
`frontier (centeredSquare a)`. -/
theorem frontier_closedSquare (c : EuclideanSpace ℝ (Fin 2)) (θ a : ℝ) :
    frontier (closedSquare c θ a) = (fun p ↦ c + planarRot θ p) '' frontier (centeredSquare a) := by
  let g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((planarRot θ).toIsometryEquiv.trans (IsometryEquiv.vaddConst c)).toHomeomorph
  have hg : closedSquare c θ a = g '' centeredSquare a := by
    ext p
    simp [closedSquare_def, g, vadd_eq_add, add_comm]
  rw [hg, ← g.image_frontier]
  ext p
  simp [g, vadd_eq_add, add_comm]

/-- Membership characterization for `frontier (coordSquare a)` (`0 < a`). -/
theorem mem_frontier_coordSquare_iff {a : ℝ} (ha : 0 < a) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ frontier (coordSquare a) ↔
      p ∈ coordSquare a ∧ (p 0 = 0 ∨ p 0 = a ∨ p 1 = 0 ∨ p 1 = a) := by
  rw [mem_coordSquare_iff, coordSquare_eq_closedSquare, frontier_closedSquare]
  simp only [planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, Set.mem_image,
    mem_frontier_centeredSquare_iff ha]
  constructor
  · rintro ⟨q, ⟨hqm, hqb⟩, rfl⟩
    rw [mem_centeredSquare_iff] at hqm
    have hp0 : (planarPoint (a / 2) (a / 2) + q) 0 = a / 2 + q 0 := by simp
    have hp1 : (planarPoint (a / 2) (a / 2) + q) 1 = a / 2 + q 1 := by simp
    refine ⟨⟨⟨by linarith [hqm.1.1], by linarith [hqm.1.2]⟩,
      ⟨by linarith [hqm.2.1], by linarith [hqm.2.2]⟩⟩, ?_⟩
    rcases hqb with h0 | h1
    · rcases abs_eq (by linarith : 0 ≤ a / 2) |>.mp h0 with hq0 | hq0
      · right; left; linarith
      · left; linarith
    · rcases abs_eq (by linarith : 0 ≤ a / 2) |>.mp h1 with hq1 | hq1
      · right; right; right; linarith
      · right; right; left; linarith
  · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hbd⟩
    refine ⟨p - planarPoint (a / 2) (a / 2), ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · rw [mem_centeredSquare_iff]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    · rcases hbd with h0 | h0 | h1 | h1
      · left; simp [h0, abs_neg, abs_of_pos (half_pos ha)]
      · left; simp [h0, show a - a / 2 = a / 2 by ring, abs_of_pos (half_pos ha)]
      · right; simp [h1, abs_neg, abs_of_pos (half_pos ha)]
      · right; simp [h1, show a - a / 2 = a / 2 by ring, abs_of_pos (half_pos ha)]

/-- Any isometry equivalence preserves `frontier` of a set. -/
theorem frontier_image_isometryEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    frontier (Φ '' S) = Φ '' frontier S :=
  (Φ.toHomeomorph.image_frontier S).symm

/-- For any closed square `S`, `frontier S ⊆ S`. -/
theorem IsSquareOfSide.frontier_subset {a : ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsSquareOfSide a S) : frontier S ⊆ S := by
  rw [frontier, hS.isClosed.closure_eq]
  exact Set.sdiff_subset

/-- One-dimensional measure bound: for a unit-speed line `t ↦ p₀ + t • u` (`‖u‖ = 1`) and a
closed set `C` of diameter at most `M` (`0 ≤ M`), the parameter preimage `C_I` inside `[0, a]`
has $1$-dimensional Lebesgue measure at most `M`. -/
theorem volume_real_preimage_unit_line_le_diam {C : Set (EuclideanSpace ℝ (Fin 2))}
    {p₀ u : EuclideanSpace ℝ (Fin 2)} {a M : ℝ} (hC_closed : IsClosed C)
    (hu : ‖u‖ = 1) (hM : 0 ≤ M) (hdiam : ∀ p ∈ C, ∀ q ∈ C, dist p q ≤ M) :
    volume.real {t ∈ Set.Icc 0 a | p₀ + t • u ∈ C} ≤ M := by
  set T : Set ℝ := {t ∈ Set.Icc 0 a | p₀ + t • u ∈ C}
  by_cases hne : T.Nonempty
  · have hT_closed : IsClosed T :=
      isClosed_Icc.inter
        (hC_closed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
    have hT_bdd : Bornology.IsBounded T := isCompact_Icc.isBounded.subset fun _ ht ↦ ht.1
    have hT_comp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hT_closed hT_bdd
    obtain ⟨t_min, ht_min, ht_min_le⟩ := hT_comp.exists_isMinOn hne continuousOn_id
    obtain ⟨t_max, ht_max, ht_max_ge⟩ := hT_comp.exists_isMaxOn hne continuousOn_id
    have ht_le : t_min ≤ t_max := ht_min_le ht_max
    have hT_sub : T ⊆ Set.Icc t_min t_max := fun t ht ↦ ⟨ht_min_le ht, ht_max_ge ht⟩
    have hdiff_le : t_max - t_min ≤ M := by
      have hdist_eq : dist (p₀ + t_max • u) (p₀ + t_min • u) = t_max - t_min := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr ht_le)]
      rw [← hdist_eq]
      exact hdiam _ ht_max.2 _ ht_min.2
    have hvol_le : volume T ≤ volume (Set.Icc t_min t_max) := measure_mono hT_sub
    rw [Real.volume_Icc] at hvol_le
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hM
      (hvol_le.trans (ENNReal.ofReal_le_ofReal hdiff_le))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_def, measure_empty, ENNReal.toReal_zero]
    exact hM

end SquareBoundary

/-! ### Covering predicates, extremal functions, and basic bounds -/

section CoveringNumbers

/-- Predicate asserting that `n` unit squares can cover a square of edge length `a ≥ 0`. -/
@[expose]
def CanCoverSquare (n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
    ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)), (∀ i, IsUnitSquare (F i)) ∧ S ⊆ ⋃ i, F i

/-- Definitional unfolding of `EuclideanGeometry.CanCoverSquare`. -/
theorem canCoverSquare_def (n : ℕ) (a : ℝ) :
    CanCoverSquare n a =
      (0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
        ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsUnitSquare (F i)) ∧ S ⊆ ⋃ i, F i) := rfl

/-- Characterization of `EuclideanGeometry.CanCoverSquare`. -/
@[simp, grind =]
theorem canCoverSquare_iff {n : ℕ} {a : ℝ} :
    CanCoverSquare n a ↔
      0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
        ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsUnitSquare (F i)) ∧ S ⊆ ⋃ i, F i := Iff.rfl

/-- Predicate asserting that `n` unit squares can cover the boundary `frontier S` of a square `S`
of edge length `a ≥ 0`. -/
@[expose]
def CanCoverSquareBoundary (n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
    ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsUnitSquare (F i)) ∧ frontier S ⊆ ⋃ i, F i

/-- Definitional unfolding of `EuclideanGeometry.CanCoverSquareBoundary`. -/
theorem canCoverSquareBoundary_def (n : ℕ) (a : ℝ) :
    CanCoverSquareBoundary n a =
      (0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
        ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsUnitSquare (F i)) ∧ frontier S ⊆ ⋃ i, F i) := rfl

/-- Characterization of `EuclideanGeometry.CanCoverSquareBoundary`. -/
@[simp, grind =]
theorem canCoverSquareBoundary_iff {n : ℕ} {a : ℝ} :
    CanCoverSquareBoundary n a ↔
      0 ≤ a ∧ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsSquareOfSide a S ∧
        ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
          (∀ i, IsUnitSquare (F i)) ∧ frontier S ⊆ ⋃ i, F i := Iff.rfl

/-- `S(n)`: the supremum of edge lengths `a ≥ 0` of squares coverable by `n` unit squares. -/
@[expose]
noncomputable def maxSquareCoveringSide (n : ℕ) : ℝ :=
  sSup {a : ℝ | CanCoverSquare n a}

/-- Definitional unfolding of `EuclideanGeometry.maxSquareCoveringSide`. -/
theorem maxSquareCoveringSide_def (n : ℕ) :
    maxSquareCoveringSide n = sSup {a : ℝ | CanCoverSquare n a} := rfl

/-- `S_bd(n)`: the supremum of edge lengths `a ≥ 0` of squares whose boundary can be covered by `n`
unit squares. -/
@[expose]
noncomputable def maxBoundarySquareCoveringSide (n : ℕ) : ℝ :=
  sSup {a : ℝ | CanCoverSquareBoundary n a}

/-- Definitional unfolding of `EuclideanGeometry.maxBoundarySquareCoveringSide`. -/
theorem maxBoundarySquareCoveringSide_def (n : ℕ) :
    maxBoundarySquareCoveringSide n = sSup {a : ℝ | CanCoverSquareBoundary n a} := rfl

/-- Soifer's covering number `Π(k)`: the minimum number `n` of unit squares that can cover a square
of edge length strictly greater than `k : ℕ`. -/
@[expose]
noncomputable def minUnitSquaresOver (k : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ x : ℝ, (k : ℝ) < x ∧ CanCoverSquare n x}

/-- Definitional unfolding of `EuclideanGeometry.minUnitSquaresOver`. -/
theorem minUnitSquaresOver_def (k : ℕ) :
    minUnitSquaresOver k = sInf {n : ℕ | ∃ x : ℝ, (k : ℝ) < x ∧ CanCoverSquare n x} := rfl

/-- Six-unit-square covering conjecture (Friedman--Paterson, *Geombinatorics* 15(3), 2006;
Soifer, *J. Combin. Theory Ser. A* 113, 2006; Januszewski, *Amer. Math. Monthly* 116(2), 2009):
no square of edge length strictly greater than `2` can be covered by six unit squares. -/
@[expose]
def SixUnitSquareCoveringConjecture : Prop :=
  ∀ x : ℝ, 2 < x → ¬ CanCoverSquare 6 x

/-- Definitional unfolding of `EuclideanGeometry.SixUnitSquareCoveringConjecture`. -/
theorem sixUnitSquareCoveringConjecture_def :
    SixUnitSquareCoveringConjecture = ∀ x : ℝ, 2 < x → ¬ CanCoverSquare 6 x := rfl

/-- Characterization of `EuclideanGeometry.SixUnitSquareCoveringConjecture`. -/
theorem sixUnitSquareCoveringConjecture_iff :
    SixUnitSquareCoveringConjecture ↔ ∀ x : ℝ, 2 < x → ¬ CanCoverSquare 6 x := Iff.rfl

/-- Every covering of a square `S` also covers its boundary `frontier S`. -/
theorem CanCoverSquare.toBoundary {n : ℕ} {a : ℝ} (h : CanCoverSquare n a) :
    CanCoverSquareBoundary n a := by
  obtain ⟨ha, S, hS, F, hF, hcov⟩ := h
  exact ⟨ha, S, hS, F, hF, hS.frontier_subset.trans hcov⟩

/-- Coordinate membership characterization for an axis-aligned `closedSquare c 0 a`. -/
theorem mem_closedSquare_zero_iff {c p : EuclideanSpace ℝ (Fin 2)} {a : ℝ} :
    p ∈ closedSquare c 0 a ↔
      p 0 ∈ Set.Icc (c 0 - a / 2) (c 0 + a / 2) ∧
        p 1 ∈ Set.Icc (c 1 - a / 2) (c 1 + a / 2) := by
  rw [closedSquare_zero, Set.mem_vadd_set]
  simp only [vadd_eq_add]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_centeredSquare_iff] at hq
    simp only [PiLp.add_apply, Set.mem_Icc]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  · rintro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
    refine ⟨p - c, mem_centeredSquare_iff.mpr ?_, add_sub_cancel _ _⟩
    simp only [PiLp.sub_apply, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- For `0 ≤ a`, the boundary (`frontier`) of `closedSquare c θ a` is nonempty. -/
theorem nonempty_frontier_closedSquare {c : EuclideanSpace ℝ (Fin 2)} {θ a : ℝ} (ha : 0 ≤ a) :
    (frontier (closedSquare c θ a)).Nonempty := by
  refine ⟨c + planarRot θ (planarPoint (a / 2) (a / 2)), ?_⟩
  rw [frontier_closedSquare]
  refine ⟨planarPoint (a / 2) (a / 2), ?_, rfl⟩
  rw [frontier, (isClosed_centeredSquare a).closure_eq, Set.mem_sdiff]
  constructor
  · rw [mem_centeredSquare_iff]
    simp only [planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro hint
    have hmem := (interior_centeredSquare_subset a hint).1
    simp only [planarPoint_apply_zero, Set.mem_Ioo] at hmem
    linarith

/-- Canonical coordinate formulation of `CanCoverSquare`: a square of side `a ≥ 0` can be covered
by `n` unit squares iff `coordSquare a` can be covered by `n` unit squares. -/
theorem canCoverSquare_iff_coordSquare {n : ℕ} {a : ℝ} :
    CanCoverSquare n a ↔
      0 ≤ a ∧ ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsUnitSquare (F i)) ∧ coordSquare a ⊆ ⋃ i, F i := by
  constructor
  · rintro ⟨ha, S, hS, F, hF, hcov⟩
    obtain ⟨Φ, hΦ⟩ := hS.exists_isometryEquiv_coordSquare
    refine ⟨ha, fun i ↦ Φ '' F i, fun i ↦ (hF i).image_isometryEquiv Φ, ?_⟩
    rw [← hΦ]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
  · rintro ⟨ha, F, hF, hcov⟩
    exact ⟨ha, coordSquare a, isSquareOfSide_coordSquare ha, F, hF, hcov⟩

/-- Canonical coordinate formulation of `CanCoverSquareBoundary`: the boundary of a square of side
`a ≥ 0` can be covered by `n` unit squares iff `frontier (coordSquare a)` can be covered by `n` unit
squares. -/
theorem canCoverSquareBoundary_iff_coordSquare {n : ℕ} {a : ℝ} :
    CanCoverSquareBoundary n a ↔
      0 ≤ a ∧ ∃ F : Fin n → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ i, IsUnitSquare (F i)) ∧ frontier (coordSquare a) ⊆ ⋃ i, F i := by
  constructor
  · rintro ⟨ha, S, hS, F, hF, hcov⟩
    obtain ⟨Φ, hΦ⟩ := hS.exists_isometryEquiv_coordSquare
    refine ⟨ha, fun i ↦ Φ '' F i, fun i ↦ (hF i).image_isometryEquiv Φ, ?_⟩
    rw [← hΦ, frontier_image_isometryEquiv]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
    exact Set.mem_iUnion.mpr ⟨i, x, hi, rfl⟩
  · rintro ⟨ha, F, hF, hcov⟩
    exact ⟨ha, coordSquare a, isSquareOfSide_coordSquare ha, F, hF, hcov⟩

/-- Decreasing the target square side length preserves `CanCoverSquare`. -/
theorem CanCoverSquare.mono_side {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : CanCoverSquare n b) : CanCoverSquare n a := by
  obtain ⟨_, F, hF, hcov⟩ := canCoverSquare_iff_coordSquare.mp hb
  refine canCoverSquare_iff_coordSquare.mpr ⟨ha, F, hF, fun p hp ↦ hcov ?_⟩
  rw [mem_coordSquare_iff] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, ⟨hp.2.1, hp.2.2.trans hab⟩⟩

private lemma iUnion_reindex_of_le {α : Type*} {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (F : Fin m → Set α) :
    ∃ f : Fin n → Fin m, (⋃ j, F j) ⊆ ⋃ i, F (f i) := by
  let f : Fin n → Fin m := fun i ↦ if hi : (i : ℕ) < m then ⟨i, hi⟩ else ⟨0, hm⟩
  refine ⟨f, fun p hp ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
  refine Set.mem_iUnion.mpr ⟨⟨j, Nat.lt_of_lt_of_le j.isLt hmn⟩, ?_⟩
  simpa [f, j.isLt] using hj

/-- Increasing the number of unit squares preserves `CanCoverSquare`. -/
theorem CanCoverSquare.mono_count {m n : ℕ} (hmn : m ≤ n) {a : ℝ}
    (h : CanCoverSquare m a) : CanCoverSquare n a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨_, _, hS, _, _, hcov⟩ := h
    obtain ⟨p, hp⟩ := hS.nonempty
    exact absurd (hcov hp) (by simp)
  · obtain ⟨ha, S, hS, F, hF, hcov⟩ := h
    obtain ⟨f, hf⟩ := iUnion_reindex_of_le hm hmn F
    exact ⟨ha, S, hS, F ∘ f, fun i ↦ hF (f i), hcov.trans hf⟩

/-- Increasing the number of unit squares preserves `CanCoverSquareBoundary`. -/
theorem CanCoverSquareBoundary.mono_count {m n : ℕ} (hmn : m ≤ n) {a : ℝ}
    (h : CanCoverSquareBoundary m a) : CanCoverSquareBoundary n a := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨_, _, ⟨ha, c, θ, rfl⟩, _, _, hcov⟩ := h
    obtain ⟨p, hp⟩ := nonempty_frontier_closedSquare ha (c := c) (θ := θ)
    exact absurd (hcov hp) (by simp)
  · obtain ⟨ha, S, hS, F, hF, hcov⟩ := h
    obtain ⟨f, hf⟩ := iUnion_reindex_of_le hm hmn F
    exact ⟨ha, S, hS, F ∘ f, fun i ↦ hF (f i), hcov.trans hf⟩

/-- Any square covered on its boundary by `n` unit squares has side length at most `n * √2`. -/
theorem CanCoverSquareBoundary.le_mul_sqrt_two {n : ℕ} {a : ℝ} (h : CanCoverSquareBoundary n a) :
    a ≤ (n : ℝ) * Real.sqrt 2 := by
  obtain ⟨ha, F, hF, hcov⟩ := canCoverSquareBoundary_iff_coordSquare.mp h
  rcases ha.eq_or_lt with rfl | hapos
  · positivity
  · let e₀ := planarPoint 1 0
    have he₀ : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    let T : Fin n → Set ℝ := fun i ↦ {t ∈ Set.Icc 0 a | 0 + t • e₀ ∈ F i}
    have hcov_Icc : Set.Icc 0 a ⊆ ⋃ i : Fin n, T i := fun t ht ↦ by
      have hmem : 0 + t • e₀ ∈ frontier (coordSquare a) := by
        rw [mem_frontier_coordSquare_iff hapos, mem_coordSquare_iff]
        have h0 : (0 + t • e₀ : EuclideanSpace ℝ (Fin 2)) 0 = t := by
          rw [zero_add, PiLp.smul_apply, smul_eq_mul, planarPoint_apply_zero, mul_one]
        have h1 : (0 + t • e₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
          rw [zero_add, PiLp.smul_apply, smul_eq_mul, planarPoint_apply_one, mul_zero]
        rw [h0, h1]
        exact ⟨⟨ht, ⟨le_refl 0, hapos.le⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hmem)
      exact Set.mem_iUnion.mpr ⟨i, ht, hi⟩
    have hT_le : ∀ i : Fin n, volume (T i) ≤ ENNReal.ofReal (Real.sqrt 2) := fun i ↦ by
      have hreal := volume_real_preimage_unit_line_le_diam (p₀ := 0) (a := a)
        (hF i).isClosed he₀ (Real.sqrt_nonneg 2)
        fun p hp q hq ↦ (hF i).dist_le hp hq
      have hfin : volume (T i) ≠ ⊤ := by
        have hsub : T i ⊆ Set.Icc 0 a := fun _ ht ↦ ht.1
        exact ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          (measure_mono hsub)
      rw [measureReal_def] at hreal
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg 2)]
      exact hreal
    have hvol_all : ENNReal.ofReal a ≤ (n : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 2) := by
      calc ENNReal.ofReal a
          = volume (Set.Icc 0 a) := by rw [Real.volume_Icc, sub_zero]
        _ ≤ volume (⋃ i : Fin n, T i) := measure_mono hcov_Icc
        _ ≤ ∑' i : Fin n, volume (T i) := measure_iUnion_le T
        _ = ∑ i : Fin n, volume (T i) := tsum_fintype _
        _ ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.sqrt 2) := Finset.sum_le_sum fun i _ ↦ hT_le i
        _ = (n : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 2) := by simp
    have hmul : (n : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt 2) =
        ENNReal.ofReal ((n : ℝ) * Real.sqrt 2) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    rw [hmul, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg 2))]
      at hvol_all
    exact hvol_all

/-- Upper boundedness of `{a | CanCoverSquareBoundary n a}`. -/
theorem bddAbove_canCoverSquareBoundary (n : ℕ) :
    BddAbove {a : ℝ | CanCoverSquareBoundary n a} :=
  ⟨(n : ℝ) * Real.sqrt 2, fun _ ha ↦ ha.le_mul_sqrt_two⟩

/-- Upper boundedness of `{a | CanCoverSquare n a}`. -/
theorem bddAbove_canCoverSquare (n : ℕ) : BddAbove {a : ℝ | CanCoverSquare n a} :=
  ⟨(n : ℝ) * Real.sqrt 2, fun _ ha ↦ ha.toBoundary.le_mul_sqrt_two⟩

/-- For every `n ≥ 1`, `n` unit squares cover a unit square. -/
theorem canCoverSquare_one {n : ℕ} (hn : 1 ≤ n) : CanCoverSquare n 1 := by
  refine ⟨zero_le_one, unitCoordSquare, isUnitSquare_unitCoordSquare,
    fun _ ↦ unitCoordSquare, fun _ ↦ isUnitSquare_unitCoordSquare, fun p hp ↦ ?_⟩
  exact Set.mem_iUnion.mpr ⟨⟨0, hn⟩, hp⟩

/-- For `n ≥ 1`, `1 ≤ S(n)`. -/
theorem one_le_maxSquareCoveringSide {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxSquareCoveringSide n :=
  le_csSup (bddAbove_canCoverSquare n) (canCoverSquare_one hn)

/-- For `n ≥ 1`, `S(n) ≤ S_bd(n)`. -/
theorem maxSquareCoveringSide_le_maxBoundarySquareCoveringSide {n : ℕ} (hn : 1 ≤ n) :
    maxSquareCoveringSide n ≤ maxBoundarySquareCoveringSide n := by
  refine csSup_le ⟨1, canCoverSquare_one hn⟩ fun a ha ↦ ?_
  exact le_csSup (bddAbove_canCoverSquareBoundary n) ha.toBoundary

/-- Upper bound `S_bd(n) ≤ n * √2` for `n ≥ 1`. -/
theorem maxBoundarySquareCoveringSide_le_mul_sqrt_two {n : ℕ} (hn : 1 ≤ n) :
    maxBoundarySquareCoveringSide n ≤ (n : ℝ) * Real.sqrt 2 :=
  csSup_le ⟨1, (canCoverSquare_one hn).toBoundary⟩ fun _ ha ↦ ha.le_mul_sqrt_two

/-- If `a > S(n)`, no `n` unit squares can cover a square of side `a`. -/
theorem not_canCoverSquare_of_maxSquareCoveringSide_lt {n : ℕ} {a : ℝ}
    (ha : maxSquareCoveringSide n < a) : ¬ CanCoverSquare n a := fun hcov ↦
  not_lt_of_ge (le_csSup (bddAbove_canCoverSquare n) hcov) ha

/-- If `a > S_bd(n)`, no `n` unit squares can cover the boundary of a square of side `a`. -/
theorem not_canCoverSquareBoundary_of_maxBoundarySquareCoveringSide_lt {n : ℕ} {a : ℝ}
    (ha : maxBoundarySquareCoveringSide n < a) : ¬ CanCoverSquareBoundary n a := fun hcov ↦
  not_lt_of_ge (le_csSup (bddAbove_canCoverSquareBoundary n) hcov) ha

/-- Four unit squares cover `[0, 2]^2`, showing `CanCoverSquare 4 2`. -/
theorem canCoverSquare_four_two : CanCoverSquare 4 2 := by
  refine canCoverSquare_iff_coordSquare.mpr ⟨by norm_num, ?_⟩
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 2))
    | 0 => closedSquare (planarPoint (1 / 2) (1 / 2)) 0 1
    | 1 => closedSquare (planarPoint (3 / 2) (1 / 2)) 0 1
    | 2 => closedSquare (planarPoint (1 / 2) (3 / 2)) 0 1
    | 3 => closedSquare (planarPoint (3 / 2) (3 / 2)) 0 1
  refine ⟨F, fun i ↦ by fin_cases i <;> exact isSquareOfSide_closedSquare zero_le_one _ _, ?_⟩
  intro p hp
  rw [mem_coordSquare_iff] at hp
  rcases hp with ⟨⟨hx0, hx2⟩, ⟨hy0, hy2⟩⟩
  by_cases hx : p 0 ≤ 1 <;> by_cases hy : p 1 ≤ 1 <;>
    [refine Set.mem_iUnion.mpr ⟨0, ?_⟩;
     refine Set.mem_iUnion.mpr ⟨2, ?_⟩;
     refine Set.mem_iUnion.mpr ⟨1, ?_⟩;
     refine Set.mem_iUnion.mpr ⟨3, ?_⟩] <;>
    · rw [mem_closedSquare_zero_iff]
      simp only [planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Icc]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Two unit squares cover a unit square (`n = 2, a = 1` positive witness). -/
theorem canCoverSquare_two_one : CanCoverSquare 2 1 :=
  (canCoverSquare_one (le_refl 1)).mono_count (by norm_num)

/-- Negative witness: `1` unit square cannot cover the boundary of a square of side `2`. -/
theorem not_canCoverSquareBoundary_one_two : ¬ CanCoverSquareBoundary 1 2 := fun h ↦ by
  have hle := h.le_mul_sqrt_two
  rw [Nat.cast_one, one_mul] at hle
  have hsq : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Equivalence between `SixUnitSquareCoveringConjecture` and `maxSquareCoveringSide 6 = 2`. -/
theorem sixUnitSquareCoveringConjecture_iff_maxSquareCoveringSide_eq_two :
    SixUnitSquareCoveringConjecture ↔ maxSquareCoveringSide 6 = 2 := by
  have h2le : 2 ≤ maxSquareCoveringSide 6 :=
    le_csSup (bddAbove_canCoverSquare 6) (canCoverSquare_four_two.mono_count (by norm_num))
  constructor
  · intro hconj
    refine le_antisymm ?_ h2le
    refine csSup_le ⟨2, canCoverSquare_four_two.mono_count (by norm_num)⟩ fun x hx ↦ ?_
    by_contra hgt
    exact hconj x (not_le.mp hgt) hx
  · intro heq x hx hcov
    have hle := le_csSup (bddAbove_canCoverSquare 6) hcov
    rw [← maxSquareCoveringSide_def, heq] at hle
    linarith

end CoveringNumbers

end EuclideanGeometry
