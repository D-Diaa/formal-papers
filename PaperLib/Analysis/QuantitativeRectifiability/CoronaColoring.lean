/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaTree
import PaperLib.Combinatorics.SimpleGraph.InfiniteGraph.Coloring

/-!
# Corona Bounded-Degree Coloring, Children, and Rotated Graph Patches

This module provides the sibling-coloring, dyadic-child, ball-nesting, and rotated-graph patch
machinery for the Azzam–Schul and David–Semmes corona decomposition, proved under standard Lean
axioms:

## Main definitions

* `PaperLib.Analysis.QuantitativeRectifiability.coronaCoordRadius`: integer coordinate search
  radius `⌈D⌉₊ + 1` for neighboring Whitney stopping cubes.
* `PaperLib.Analysis.QuantitativeRectifiability.coronaColorCount`: uniform number of sibling colors
  exceeding both `4^n` and the bounded-degree neighbor count `5 * (2 * coronaCoordRadius D + 1)^n`.
* `PaperLib.Analysis.QuantitativeRectifiability.cellRadius`: scaled ambient patch ball radius
  `ρ * Q.scale`.
* `PaperLib.Analysis.QuantitativeRectifiability.cellCenterImg`: ambient image `g(c_Q)` of the
  center of a dyadic cell `Q`.
* `PaperLib.Analysis.QuantitativeRectifiability.cellGrandchildren`: the `4^n` generation-`Q.gen + 2`
  dyadic grandchildren of `Q`.
* `PaperLib.Analysis.QuantitativeRectifiability.cellChildren`: piecewise corona children of `Q`
  (grandchildren for non-flat cells, Whitney stopping cubes for flat non-degenerate cells, empty
  for flat degenerate cells).

## Main results

* `PaperLib.Analysis.QuantitativeRectifiability.exists_sibling_coloring`: uniform bounded-degree
  coloring of `cellChildren` separating intersecting doubled ambient patch balls via
  `PaperLib.SimpleGraph.exists_coloring_of_bounded_degree`.
* `PaperLib.Analysis.QuantitativeRectifiability.ball_nested_of_mem_cellChildren`: strict nesting of
  doubled ambient patch balls across corona layers.
* `PaperLib.Analysis.QuantitativeRectifiability.exists_cellPatch`: closed rotated `1`-Lipschitz
  graph patch inside `B(g(c_Q), cellRadius ρ Q)` covering `g(coronaGraphDomain)` on flat
  non-degenerate cells and attaching within `cellRadius ρ S / 2` of every child center image.
* `PaperLib.Analysis.QuantitativeRectifiability.exists_baseGraph`: full rotated `1`-Lipschitz base
  graph for a root cell `Q₀`.

## References

* J. Azzam and R. Schul, *Hard Sard: Quantitative Implicit Function and Extension Theorems for
  Lipschitz Maps*, Geom. Funct. Anal. 22 (2012), 1062–1123, DOI: 10.1007/s00039-012-0189-0.
* G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Math. Surveys Monogr.
  38, Amer. Math. Soc., 1993, DOI: 10.1090/surv/038.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  DOI: 10.1017/cbo9780511623813.
* G. David, *Wavelets and Singular Integrals on Curves and Surfaces*, Lecture Notes in Math. 1465,
  Springer, 1991, DOI: 10.1007/bfb0091544.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology

namespace PaperLib.Analysis.QuantitativeRectifiability

open _root_.MeasureTheory Set Filter

section ColoringAndSiblings

/-- Coordinate search radius for bounded-degree coloring of neighboring Whitney stopping cubes. -/
@[expose]
def coronaCoordRadius (D : ℝ) : ℕ :=
  Nat.ceil D + 1

/-- Uniform number of colors used at every corona layer, strictly exceeding both `4^n` (for
grandchildren of non-flat cubes) and the Whitney neighbor degree bound. -/
@[expose]
def coronaColorCount (n : ℕ) (D : ℝ) : ℕ :=
  max (4 ^ n + 1) (5 * (2 * coronaCoordRadius D + 1) ^ n + 1)

/-- The uniform corona color count is always positive. -/
lemma coronaColorCount_pos (n : ℕ) (D : ℝ) : 0 < coronaColorCount n D :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

variable {n : ℕ}

/-- Ambient patch ball radius `r(Q) = ρ * ℓ(Q)` attached to a dyadic cell `Q`. -/
@[expose]
def cellRadius (ρ : ℝ) (Q : DyadicCell n) : ℝ :=
  ρ * Q.scale

/-- Ambient image `g(c_Q)` of the center of a dyadic cell `Q`. -/
@[expose]
def cellCenterImg (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Q : DyadicCell n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  g (WithLp.toLp 2 Q.center)

/-- Definitional formula for `cellRadius`. -/
lemma cellRadius_def (ρ : ℝ) (Q : DyadicCell n) :
    cellRadius ρ Q = ρ * Q.scale := rfl

/-- Definitional formula for `cellCenterImg`. -/
lemma cellCenterImg_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (Q : DyadicCell n) : cellCenterImg g Q = g (WithLp.toLp 2 Q.center) := rfl

/-- Positivity of `cellRadius ρ Q` whenever `0 < ρ`. -/
lemma cellRadius_pos {ρ : ℝ} (hρ : 0 < ρ) (Q : DyadicCell n) : 0 < cellRadius ρ Q :=
  mul_pos hρ Q.scale_pos

/-- The `4^n` generation-`(Q.gen + 2)` grandchildren of a dyadic cell `Q`. -/
@[expose]
def cellGrandchildren (Q : DyadicCell n) : Set (DyadicCell n) :=
  {R : DyadicCell n | R.subcube Q ∧ R.gen = Q.gen + 2}

/-- Membership characterization for `cellGrandchildren`. -/
@[simp]
lemma mem_cellGrandchildren_iff {Q R : DyadicCell n} :
    R ∈ cellGrandchildren Q ↔ R.subcube Q ∧ R.gen = Q.gen + 2 := Iff.rfl

/-- Every point of `Q.cube` belongs to some grandchild cube of `Q`. -/
lemma exists_mem_cellGrandchildren {Q : DyadicCell n} {u : Fin n → ℝ} (hu : u ∈ Q.cube) :
    ∃ R ∈ cellGrandchildren Q, u ∈ R.cube := by
  let R : DyadicCell n := ⟨Q.gen + 2, dyadicIndex n (Q.gen + 2) u⟩
  have huR : u ∈ R.cube := mem_dyadicCube_dyadicIndex n (Q.gen + 2) u
  have hRQ : R.subcube Q := by
    rcases DyadicCell.subcube_or_disjoint (Q₁ := Q) (Q₂ := R) (Nat.le_add_right Q.gen 2) with
      hsub | hdisj
    · exact hsub
    · exact absurd (Set.disjoint_left.mp hdisj huR hu) id
  exact ⟨R, ⟨hRQ, rfl⟩, huR⟩

/-- Distinct grandchildren of a dyadic cell have disjoint cubes. -/
lemma pairwiseDisjoint_cellGrandchildren (Q : DyadicCell n) :
    Set.Pairwise (cellGrandchildren Q) fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube := by
  intro R₁ h₁ R₂ h₂ hne
  by_contra hnd
  rw [Set.not_disjoint_iff] at hnd
  exact hne (DyadicCell.eq_of_gen_eq_of_inter_nonempty (h₁.2.trans h₂.2.symm) hnd)

/-- The grandchildren of `Q` lie in a finite set of cardinality at most `4^n`. -/
lemma exists_finset_cellGrandchildren (Q : DyadicCell n) :
    ∃ F : Finset (DyadicCell n), F.card ≤ 4 ^ n ∧ ∀ R ∈ cellGrandchildren Q, R ∈ F := by
  classical
  let idxSet : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun m ↦ Finset.Ico (4 * Q.idx m) (4 * Q.idx m + 4)
  let F : Finset (DyadicCell n) := idxSet.image fun k ↦ ⟨Q.gen + 2, k⟩
  refine ⟨F, ?_, ?_⟩
  · have h1 : F.card ≤ idxSet.card := Finset.card_image_le
    have h2 : idxSet.card = 4 ^ n := by
      rw [Fintype.card_piFinset]
      have hfactor : ∀ m : Fin n, (Finset.Ico (4 * Q.idx m) (4 * Q.idx m + 4)).card = 4 := by
        intro m
        rw [Int.card_Ico]
        omega
      simp only [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    omega
  · intro R hR
    refine Finset.mem_image.mpr ⟨R.idx, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro m
      rw [Finset.mem_Ico]
      have hscale : Q.scale = 4 * R.scale := by
        simp only [DyadicCell.scale_def, hR.2, dyadicScale_succ]
        ring
      have hmem := (mem_dyadicCube_iff.mp (hR.1.2 R.center_mem)) m
      simp only [Set.mem_Ico, DyadicCell.center_def, dyadicCenter_apply,
        DyadicCell.scale_def] at hmem hscale
      have hpos : 0 < dyadicScale R.gen := R.scale_pos
      have hlow : (4 * Q.idx m : ℝ) ≤ (R.idx m : ℝ) + 1 / 2 := by
        have h1 : (Q.idx m : ℝ) * (4 * dyadicScale R.gen) ≤
            ((R.idx m : ℝ) + 1 / 2) * dyadicScale R.gen := by
          rw [← hscale]; exact hmem.1
        have h2 : (4 * (Q.idx m : ℝ)) * dyadicScale R.gen ≤
            ((R.idx m : ℝ) + 1 / 2) * dyadicScale R.gen := by linarith
        exact le_of_mul_le_mul_right h2 hpos
      have hhi : (R.idx m : ℝ) + 1 / 2 < (4 * Q.idx m : ℝ) + 4 := by
        have h1 : ((R.idx m : ℝ) + 1 / 2) * dyadicScale R.gen <
            ((Q.idx m : ℝ) + 1) * (4 * dyadicScale R.gen) := by
          rw [← hscale]; exact hmem.2
        have h2 : ((R.idx m : ℝ) + 1 / 2) * dyadicScale R.gen <
            (4 * (Q.idx m : ℝ) + 4) * dyadicScale R.gen := by linarith
        exact lt_of_mul_lt_mul_right h2 hpos.le
      have h1 : 4 * Q.idx m ≤ R.idx m := by
        by_contra hlt
        push Not at hlt
        have hle : R.idx m + 1 ≤ 4 * Q.idx m := by omega
        have hle' : (R.idx m : ℝ) + 1 ≤ 4 * (Q.idx m : ℝ) := by exact_mod_cast hle
        linarith
      have h2 : R.idx m < 4 * Q.idx m + 4 := by
        by_contra hge
        push Not at hge
        have hge' : 4 * (Q.idx m : ℝ) + 4 ≤ (R.idx m : ℝ) := by exact_mod_cast hge
        linarith
      exact ⟨h1, h2⟩
    · cases R with | mk j k =>
        have hj : j = Q.gen + 2 := hR.2
        subst hj
        rfl

/-- Children of a corona cell `Q`:
- if `Q` is non-flat (`¬ isFlatCell g η Q`), its `4^n` grandchildren;
- if `Q` is flat and non-degenerate, its Whitney stopping cubes `whitneyStopCell g σ η Q`;
- if `Q` is flat and degenerate, empty. -/
@[expose]
def cellChildren (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) : Set (DyadicCell n) :=
  {R : DyadicCell n |
    (¬ isFlatCell g η Q ∧ R ∈ cellGrandchildren Q) ∨
      (isFlatCell g η Q ∧ isNonDegenerateCell g σ Q ∧ whitneyStopCell g σ η Q R)}

/-- Membership characterization for `cellChildren`. -/
@[simp]
lemma mem_cellChildren_iff {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q R : DyadicCell n} :
    R ∈ cellChildren g σ η Q ↔
      (¬ isFlatCell g η Q ∧ R ∈ cellGrandchildren Q) ∨
        (isFlatCell g η Q ∧ isNonDegenerateCell g σ Q ∧ whitneyStopCell g σ η Q R) := Iff.rfl

/-- For a non-flat cell, `cellChildren` coincides with `cellGrandchildren`. -/
lemma cellChildren_of_not_flat {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q : DyadicCell n} (hnf : ¬ isFlatCell g η Q) :
    cellChildren g σ η Q = cellGrandchildren Q := by
  ext R
  simp only [mem_cellChildren_iff, hnf, not_false_eq_true, true_and, false_and, or_false]

/-- For a flat non-degenerate cell, `cellChildren` consists of its Whitney stopping cubes. -/
lemma cellChildren_of_good {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q : DyadicCell n} (hf : isFlatCell g η Q) (hnd : isNonDegenerateCell g σ Q) :
    cellChildren g σ η Q = {R : DyadicCell n | whitneyStopCell g σ η Q R} := by
  ext R
  simp only [mem_cellChildren_iff, hf, not_true_eq_false, false_and, hnd, true_and, false_or,
    Set.mem_ofPred_eq]

/-- For a flat degenerate cell, `cellChildren` is empty. -/
lemma cellChildren_of_degenerate {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q : DyadicCell n} (hf : isFlatCell g η Q) (hnd : ¬ isNonDegenerateCell g σ Q) :
    cellChildren g σ η Q = ∅ := by
  ext R
  simp only [mem_cellChildren_iff, hf, not_true_eq_false, false_and, hnd, true_and, or_self,
    Set.mem_empty_iff_false]

/-- Every child of `Q` is a dyadic subcube of `Q`. -/
lemma cellChildren_subcube {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} {Q R : DyadicCell n} (hR : R ∈ cellChildren g σ η Q) : R.subcube Q := by
  rcases hR with ⟨_, hgc⟩ | ⟨_, _, hW⟩
  · exact hgc.1
  · exact hW.1

/-- Every child of `Q` drops by at least two dyadic generations whenever `1 ≤ n` and `0 < σ`. -/
lemma cellChildren_gen_ge_add_two (hn : 1 ≤ n)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η : ℝ} (hσ : 0 < σ) {Q R : DyadicCell n} (hR : R ∈ cellChildren g σ η Q) :
    Q.gen + 2 ≤ R.gen := by
  rcases hR with ⟨_, hgc⟩ | ⟨_, _, hW⟩
  · have hgen : R.gen = Q.gen + 2 := hgc.2
    omega
  · exact whitneyStopCell_gen_ge_add_two hn hσ hW

/-- Distinct children of `Q` have pairwise disjoint cubes. -/
lemma pairwiseDisjoint_cellChildren (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (σ η : ℝ) (Q : DyadicCell n) :
    Set.Pairwise (cellChildren g σ η Q) fun R₁ R₂ ↦ Disjoint R₁.cube R₂.cube := by
  by_cases hf : isFlatCell g η Q
  · by_cases hnd : isNonDegenerateCell g σ Q
    · rw [cellChildren_of_good hf hnd]
      exact pairwiseDisjoint_isMaximalSubcube Q (whitneyStopPred g σ η Q)
    · rw [cellChildren_of_degenerate hf hnd]
      exact Set.pairwise_empty _
  · rw [cellChildren_of_not_flat hf]
    exact pairwiseDisjoint_cellGrandchildren Q

private lemma gen_le_add_two_of_scale_le_four_mul {j₁ j₂ : ℕ}
    (hscale : dyadicScale j₁ ≤ 4 * dyadicScale j₂) : j₂ ≤ j₁ + 2 := by
  have hpow : (2 : ℝ) ^ j₂ ≤ (2 : ℝ) ^ (j₁ + 2) := by
    have hp1 := dyadicScale_mul_two_pow j₁
    have hp2 := dyadicScale_mul_two_pow j₂
    have hmul : dyadicScale j₁ * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂) ≤
        (4 * dyadicScale j₂) * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    have hL : dyadicScale j₁ * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂) = (2 : ℝ) ^ j₂ := by
      calc dyadicScale j₁ * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂)
          = (dyadicScale j₁ * (2 : ℝ) ^ j₁) * (2 : ℝ) ^ j₂ := by ring
        _ = (2 : ℝ) ^ j₂ := by rw [hp1, one_mul]
    have hR : (4 * dyadicScale j₂) * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂) = (2 : ℝ) ^ (j₁ + 2) := by
      calc (4 * dyadicScale j₂) * ((2 : ℝ) ^ j₁ * (2 : ℝ) ^ j₂)
          = 4 * (dyadicScale j₂ * (2 : ℝ) ^ j₂) * (2 : ℝ) ^ j₁ := by ring
        _ = 4 * (2 : ℝ) ^ j₁ := by rw [hp2, mul_one]
        _ = (2 : ℝ) ^ (j₁ + 2) := by rw [pow_add]; norm_num; ring
    linarith
  have hnat : (2 : ℕ) ^ j₂ ≤ 2 ^ (j₁ + 2) := by exact_mod_cast hpow
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat

/-- Existence of a sibling coloring of `cellChildren g σ η Q` with `coronaColorCount n (4 * sep)`
colors separating all intersecting doubled ambient patch balls, given `4`-scale comparability and
`sep`-center separation for intersecting Whitney stopping siblings. -/
theorem exists_sibling_coloring
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {σ η ρ sep : ℝ} (hsep : 0 ≤ sep) {Q : DyadicCell n}
    (hcomp : isFlatCell g η Q → isNonDegenerateCell g σ Q →
      ∀ ⦃R₁ R₂ : DyadicCell n⦄,
        whitneyStopCell g σ η Q R₁ → whitneyStopCell g σ η Q R₂ →
        ¬ Disjoint
          (Metric.ball (cellCenterImg g R₁) (2 * cellRadius ρ R₁))
          (Metric.ball (cellCenterImg g R₂) (2 * cellRadius ρ R₂)) →
        R₁.scale ≤ 4 * R₂.scale ∧ R₂.scale ≤ 4 * R₁.scale ∧
          dist R₁.center R₂.center ≤ sep * R₁.scale) :
    ∃ col : DyadicCell n → Fin (coronaColorCount n (4 * sep)),
      ∀ R₁ ∈ cellChildren g σ η Q, ∀ R₂ ∈ cellChildren g σ η Q,
        R₁ ≠ R₂ → col R₁ = col R₂ →
          Disjoint
            (Metric.ball (cellCenterImg g R₁) (2 * cellRadius ρ R₁))
            (Metric.ball (cellCenterImg g R₂) (2 * cellRadius ρ R₂)) := by
  classical
  let N : ℕ := coronaColorCount n (4 * sep)
  let adj : DyadicCell n → DyadicCell n → Prop := fun R₁ R₂ ↦
    R₁ ∈ cellChildren g σ η Q ∧ R₂ ∈ cellChildren g σ η Q ∧
      ¬ Disjoint
        (Metric.ball (cellCenterImg g R₁) (2 * cellRadius ρ R₁))
        (Metric.ball (cellCenterImg g R₂) (2 * cellRadius ρ R₂))
  have hsymm : ∀ ⦃x y⦄, adj x y → adj y x := fun _ _ h ↦ ⟨h.2.1, h.1, fun hd ↦ h.2.2 hd.symm⟩
  have hdeg : ∀ R₁ : DyadicCell n, ∃ F : Finset (DyadicCell n),
      F.card < N ∧ ∀ R₂, R₂ ≠ R₁ → adj R₁ R₂ → R₂ ∈ F := by
    intro R₁
    by_cases hflat : isFlatCell g η Q
    · by_cases hnd : isNonDegenerateCell g σ Q
      · let M : ℕ := coronaCoordRadius (4 * sep)
        let gens : Finset ℕ := Finset.Icc (R₁.gen - 2) (R₁.gen + 2)
        let box : ℕ → Finset (DyadicCell n) := fun j ↦
          (Fintype.piFinset fun m : Fin n ↦
            Finset.Icc (⌊R₁.center m / dyadicScale j - 1 / 2⌋ - (M : ℤ))
              (⌊R₁.center m / dyadicScale j - 1 / 2⌋ + (M : ℤ))).image fun k ↦ ⟨j, k⟩
        let F : Finset (DyadicCell n) := gens.biUnion box
        refine ⟨F, ?_, ?_⟩
        · have h1 : F.card ≤ ∑ j ∈ gens, (box j).card := Finset.card_biUnion_le
          have hbox : ∀ j ∈ gens, (box j).card ≤ (2 * M + 1) ^ n := by
            intro j _
            have himg : (box j).card ≤
                (Fintype.piFinset fun m : Fin n ↦
                  Finset.Icc (⌊R₁.center m / dyadicScale j - 1 / 2⌋ - (M : ℤ))
                    (⌊R₁.center m / dyadicScale j - 1 / 2⌋ + (M : ℤ))).card :=
              Finset.card_image_le
            refine himg.trans_eq ?_
            rw [Fintype.card_piFinset]
            have hfac : ∀ m : Fin n,
                (Finset.Icc (⌊R₁.center m / dyadicScale j - 1 / 2⌋ - (M : ℤ))
                  (⌊R₁.center m / dyadicScale j - 1 / 2⌋ + (M : ℤ))).card = 2 * M + 1 := by
              intro m
              rw [Int.card_Icc]
              omega
            simp only [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have h2 : ∑ j ∈ gens, (box j).card ≤ gens.card * (2 * M + 1) ^ n := by
            calc ∑ j ∈ gens, (box j).card
                ≤ ∑ _j ∈ gens, (2 * M + 1) ^ n := Finset.sum_le_sum hbox
              _ = gens.card * (2 * M + 1) ^ n := by simp only [Finset.sum_const, smul_eq_mul]
          have hgens : gens.card ≤ 5 := by
            simp only [gens, Nat.card_Icc]
            omega
          have h3 : gens.card * (2 * M + 1) ^ n ≤ 5 * (2 * M + 1) ^ n :=
            Nat.mul_le_mul_right _ hgens
          have h4 : 5 * (2 * M + 1) ^ n < N :=
            lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
          omega
        · intro R₂ _ hadj
          have hR₁_W : whitneyStopCell g σ η Q R₁ := by
            have h := hadj.1; rw [cellChildren_of_good hflat hnd] at h; exact h
          have hR₂_W : whitneyStopCell g σ η Q R₂ := by
            have h := hadj.2.1; rw [cellChildren_of_good hflat hnd] at h; exact h
          have hcomp' := hcomp hflat hnd hR₁_W hR₂_W hadj.2.2
          have hgen_le : R₂.gen ≤ R₁.gen + 2 := gen_le_add_two_of_scale_le_four_mul hcomp'.1
          have hgen_ge : R₁.gen - 2 ≤ R₂.gen := by
            have h4 := gen_le_add_two_of_scale_le_four_mul hcomp'.2.1
            omega
          refine Finset.mem_biUnion.mpr ⟨R₂.gen, Finset.mem_Icc.mpr ⟨hgen_ge, hgen_le⟩, ?_⟩
          refine Finset.mem_image.mpr ⟨R₂.idx, ?_, by cases R₂; rfl⟩
          rw [Fintype.mem_piFinset]
          intro m
          rw [Finset.mem_Icc]
          have hcoord : |R₂.center m - R₁.center m| ≤ (4 * sep) * R₂.scale := by
            have h1 : |R₂.center m - R₁.center m| ≤ dist R₁.center R₂.center := by
              rw [abs_sub_comm, dist_eq_norm]
              simpa [Real.norm_eq_abs, Pi.sub_apply] using
                norm_le_pi_norm (R₁.center - R₂.center) m
            calc |R₂.center m - R₁.center m|
                ≤ sep * R₁.scale := h1.trans hcomp'.2.2
              _ ≤ sep * (4 * R₂.scale) := mul_le_mul_of_nonneg_left hcomp'.1 hsep
              _ = (4 * sep) * R₂.scale := by ring
          have hpos : 0 < dyadicScale R₂.gen := R₂.scale_pos
          have hdiv : |(R₂.idx m : ℝ) - (R₁.center m / dyadicScale R₂.gen - 1 / 2)| ≤ 4 * sep := by
            have hrew : R₂.center m - R₁.center m =
                ((R₂.idx m : ℝ) - (R₁.center m / dyadicScale R₂.gen - 1 / 2)) *
                  dyadicScale R₂.gen := by
              simp only [DyadicCell.center_def, dyadicCenter_apply]
              field_simp [hpos.ne']
              ring
            rw [hrew, abs_mul, abs_of_pos hpos] at hcoord
            exact le_of_mul_le_mul_right hcoord hpos
          have hceil : 4 * sep ≤ (M : ℝ) - 1 := by
            have hle := Nat.le_ceil (4 * sep)
            have hM : (M : ℝ) = (Nat.ceil (4 * sep) : ℝ) + 1 := by
              simp only [M, coronaCoordRadius, Nat.cast_add, Nat.cast_one]
            linarith
          have habs := abs_le.mp (hdiv.trans hceil)
          have hfl1 := Int.floor_le (R₁.center m / dyadicScale R₂.gen - 1 / 2)
          have hfl2 := Int.lt_floor_add_one (R₁.center m / dyadicScale R₂.gen - 1 / 2)
          have hlow : ⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ - (M : ℤ) ≤ R₂.idx m := by
            by_contra hlt
            push Not at hlt
            have hle : R₂.idx m + 1 ≤ ⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ - (M : ℤ) := by
              omega
            have hle' : (R₂.idx m : ℝ) + 1 ≤
                (⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ : ℝ) - (M : ℝ) := by
              exact_mod_cast hle
            linarith
          have hhi : R₂.idx m ≤ ⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ + (M : ℤ) := by
            by_contra hgt
            push Not at hgt
            have hge : ⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ + (M : ℤ) + 1 ≤ R₂.idx m := by
              omega
            have hge' : (⌊R₁.center m / dyadicScale R₂.gen - 1 / 2⌋ : ℝ) + (M : ℝ) + 1 ≤
                (R₂.idx m : ℝ) := by
              exact_mod_cast hge
            linarith
          exact ⟨hlow, hhi⟩
      · refine ⟨∅, coronaColorCount_pos n (4 * sep), fun R₂ _ hadj ↦ ?_⟩
        have h := hadj.1
        rw [cellChildren_of_degenerate hflat hnd] at h
        exact False.elim h
    · obtain ⟨F, hF_card, hF_mem⟩ := exists_finset_cellGrandchildren Q
      have hcard : F.card < N :=
        lt_of_le_of_lt hF_card (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      refine ⟨F, hcard, fun R₂ _ hadj ↦ ?_⟩
      have h := hadj.2.1
      rw [cellChildren_of_not_flat hflat] at h
      exact hF_mem R₂ h
  obtain ⟨col, hcol⟩ := PaperLib.SimpleGraph.exists_coloring_of_bounded_degree adj hsymm N hdeg
  refine ⟨col, fun R₁ h₁ R₂ h₂ hne heq ↦ ?_⟩
  by_contra hnd
  exact hcol R₁ R₂ hne ⟨h₁, h₂, hnd⟩ heq

end ColoringAndSiblings

section PatchesAndNesting

variable {n : ℕ}

/-- Every child `R ∈ cellChildren g σ η Q` has its doubled ambient patch ball strictly nested
inside the doubled ambient patch ball of `Q` whenever `g` is `L`-Lipschitz and
`L * √n ≤ 3 * ρ`. -/
lemma ball_nested_of_mem_cellChildren (hn : 1 ≤ n)
    {L : ℝ≥0} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith L g) {σ η ρ : ℝ} (hσ : 0 < σ)
    (hρ : (L : ℝ) * Real.sqrt n ≤ 3 * ρ) {Q R : DyadicCell n}
    (hR : R ∈ cellChildren g σ η Q) :
    Metric.ball (cellCenterImg g R) (2 * cellRadius ρ R) ⊆
      Metric.ball (cellCenterImg g Q) (2 * cellRadius ρ Q) := by
  have hsub := cellChildren_subcube hR
  have hgen := cellChildren_gen_ge_add_two hn hσ hR
  have hR_scale : 4 * R.scale ≤ Q.scale := by
    have hle : R.scale ≤ dyadicScale (Q.gen + 2) := dyadicScale_anti hgen
    have hsucc : dyadicScale (Q.gen + 2) = Q.scale / 4 := by
      simp only [DyadicCell.scale_def, dyadicScale_succ]
      ring
    linarith
  have hdist : dist (cellCenterImg g R) (cellCenterImg g Q) ≤
      (L : ℝ) * ((1 / 2 : ℝ) * Real.sqrt n * Q.scale) := by
    have h1 : dist (g (WithLp.toLp 2 R.center)) (g (WithLp.toLp 2 Q.center)) ≤
        (L : ℝ) * dist (WithLp.toLp 2 R.center) (WithLp.toLp 2 Q.center) :=
      hg.dist_le_mul (WithLp.toLp 2 R.center) (WithLp.toLp 2 Q.center)
    rw [cellCenterImg_def, cellCenterImg_def]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (dyadicCube_dist_center_le (hsub.2 R.center_mem)) L.coe_nonneg)
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have htri := dist_triangle y (cellCenterImg g R) (cellCenterImg g Q)
  have hρ_nonneg : 0 ≤ ρ := by
    have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
    have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
    nlinarith
  have hQ_pos : 0 < Q.scale := Q.scale_pos
  simp only [cellRadius_def] at hy ⊢
  nlinarith

/-- Every cell `Q` satisfying the conditional cone bound on `coronaGraphDomain g σ η Q` admits a
closed rotated `1`-Lipschitz graph patch inside `B(g(c_Q), cellRadius ρ Q)` containing
`g(coronaGraphDomain g σ η Q)` when `Q` is flat and non-degenerate, and providing an attachment
point within `cellRadius ρ S / 2` of `g(c_S)` for every child `S ∈ cellChildren g σ η Q`. -/
theorem exists_cellPatch (hn : 1 ≤ n)
    {L : ℝ≥0} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith L g) {σ η ρ : ℝ} (hσ_pos : 0 < σ) (hρ_pos : 0 < ρ)
    (hρ : 4 * (L : ℝ) * Real.sqrt n ≤ ρ) {Q : DyadicCell n}
    (hcone : isFlatCell g η Q → isNonDegenerateCell g σ Q →
      ∀ u₁ ∈ coronaGraphDomain g σ η Q, ∀ u₂ ∈ coronaGraphDomain g σ η Q,
        ‖(g (WithLp.toLp 2 u₁) - g (WithLp.toLp 2 u₂)) -
            slopeAvgMap g Q.cube (WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂)‖ ≤
          (σ / 2) * ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖) :
    ∃ (R : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n)),
      LipschitzWith 1 φ ∧
        graphPatch R φ u₀ (cellRadius ρ Q / 4) ⊆
          Metric.ball (cellCenterImg g Q) (cellRadius ρ Q) ∧
        (isFlatCell g η Q → isNonDegenerateCell g σ Q →
          g '' (WithLp.toLp 2 '' coronaGraphDomain g σ η Q) ⊆
            graphPatch R φ u₀ (cellRadius ρ Q / 4)) ∧
        (∀ S ∈ cellChildren g σ η Q,
          ∃ z ∈ graphPatch R φ u₀ (cellRadius ρ Q / 4),
            dist (cellCenterImg g S) z ≤ cellRadius ρ S / 2) := by
  by_cases hgood : isFlatCell g η Q ∧ isNonDegenerateCell g σ Q
  · obtain ⟨hQ_flat, hQ_nd⟩ := hgood
    let U : Set (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 '' coronaGraphDomain g σ η Q
    have hcone' : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
        ‖(g u₁ - g u₂) - (slopeAvgMap g Q.cube).toLinearMap (u₁ - u₂)‖ ≤
          (σ / 2) * ‖u₁ - u₂‖ := by
      rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
      exact hcone hQ_flat hQ_nd v₁ hv₁ v₂ hv₂
    obtain ⟨R, φ, hφ, hgraph⟩ := exists_rotatedLipschitzGraph_of_cone hσ_pos
      (slopeAvgMap g Q.cube).toLinearMap hQ_nd hcone'
    have huStar_ex : ∃ uStar ∈ coronaGraphDomain g σ η Q, uStar ∈ Q.cube := by
      rcases mem_coronaGoodPoints_or_exists_whitneyStop hn hσ_pos Q.center_mem with
        hgp | ⟨W, hW, _⟩
      · exact ⟨Q.center, Or.inl hgp, Q.center_mem⟩
      · exact ⟨W.center, Or.inr ⟨W, hW, rfl⟩, hW.1.2 W.center_mem⟩
    obtain ⟨uStar, huStar_dom, huStar_cube⟩ := huStar_ex
    let u₀ : EuclideanSpace ℝ (Fin n) := (R.symm (g (WithLp.toLp 2 uStar))).initCoords
    have hg_uStar : g (WithLp.toLp 2 uStar) = R (u₀.snocCoords (φ u₀)) :=
      hgraph (WithLp.toLp 2 uStar) ⟨uStar, huStar_dom, rfl⟩
    have hQ_pos : 0 < Q.scale := Q.scale_pos
    have hsub : graphPatch R φ u₀ (cellRadius ρ Q / 4) ⊆
        Metric.ball (cellCenterImg g Q) (cellRadius ρ Q) := by
      intro y hy
      rcases mem_graphPatch_iff.mp hy with ⟨u, hu, rfl⟩
      rw [Metric.mem_ball]
      have h1 : dist (R (u.snocCoords (φ u))) (g (WithLp.toLp 2 uStar)) ≤
          Real.sqrt (1 + (1 : ℝ) ^ 2) * (cellRadius ρ Q / 4) := by
        rw [hg_uStar, R.isometry.dist_eq]
        have hlip := (EuclideanSpace.lipschitzWith_snocCoords hφ).dist_le_mul u u₀
        rw [NNReal.coe_one, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hu)
          (Real.sqrt_nonneg _))
      have hsq2 : Real.sqrt (1 + (1 : ℝ) ^ 2) < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h2 : dist (g (WithLp.toLp 2 uStar)) (cellCenterImg g Q) ≤
          (L : ℝ) * ((1 / 2 : ℝ) * Real.sqrt n * Q.scale) := by
        have hlip : dist (g (WithLp.toLp 2 uStar)) (g (WithLp.toLp 2 Q.center)) ≤
            (L : ℝ) * dist (WithLp.toLp 2 uStar) (WithLp.toLp 2 Q.center) :=
          hg.dist_le_mul (WithLp.toLp 2 uStar) (WithLp.toLp 2 Q.center)
        rw [cellCenterImg_def]
        exact hlip.trans (mul_le_mul_of_nonneg_left (dyadicCube_dist_center_le huStar_cube)
          L.coe_nonneg)
      have htri := dist_triangle (R (u.snocCoords (φ u))) (g (WithLp.toLp 2 uStar))
        (cellCenterImg g Q)
      have hr_pos : 0 < cellRadius ρ Q := cellRadius_pos hρ_pos Q
      have h1' : dist (R (u.snocCoords (φ u))) (g (WithLp.toLp 2 uStar)) <
          cellRadius ρ Q / 2 := by
        calc dist (R (u.snocCoords (φ u))) (g (WithLp.toLp 2 uStar))
            ≤ Real.sqrt (1 + (1 : ℝ) ^ 2) * (cellRadius ρ Q / 4) := h1
          _ < 2 * (cellRadius ρ Q / 4) := mul_lt_mul_of_pos_right hsq2 (by positivity)
          _ = cellRadius ρ Q / 2 := by ring
      have h2' : (L : ℝ) * ((1 / 2 : ℝ) * Real.sqrt n * Q.scale) ≤ cellRadius ρ Q / 4 := by
        rw [cellRadius_def]
        nlinarith
      linarith
    have hcov : g '' (WithLp.toLp 2 '' coronaGraphDomain g σ η Q) ⊆
        graphPatch R φ u₀ (cellRadius ρ Q / 4) := by
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv_cube : v ∈ Q.cube := by
        rcases hv with hgp | ⟨W, hW, rfl⟩
        · exact hgp.1
        · exact hW.1.2 W.center_mem
      rw [mem_graphPatch_iff]
      refine ⟨(R.symm (g (WithLp.toLp 2 v))).initCoords, ?_,
        (hgraph (WithLp.toLp 2 v) ⟨v, hv, rfl⟩).symm⟩
      rw [Metric.mem_closedBall]
      have h1 : dist ((R.symm (g (WithLp.toLp 2 v))).initCoords) u₀ ≤
          dist (g (WithLp.toLp 2 v)) (g (WithLp.toLp 2 uStar)) := by
        calc dist ((R.symm (g (WithLp.toLp 2 v))).initCoords)
              ((R.symm (g (WithLp.toLp 2 uStar))).initCoords)
            ≤ dist (R.symm (g (WithLp.toLp 2 v))) (R.symm (g (WithLp.toLp 2 uStar))) := by
              simpa using EuclideanSpace.lipschitzWith_initCoords.dist_le_mul
                (R.symm (g (WithLp.toLp 2 v))) (R.symm (g (WithLp.toLp 2 uStar)))
          _ = dist (g (WithLp.toLp 2 v)) (g (WithLp.toLp 2 uStar)) := R.symm.isometry.dist_eq _ _
      have h2 : dist (g (WithLp.toLp 2 v)) (g (WithLp.toLp 2 uStar)) ≤
          (L : ℝ) * dist (WithLp.toLp 2 v) (WithLp.toLp 2 uStar) :=
        hg.dist_le_mul (WithLp.toLp 2 v) (WithLp.toLp 2 uStar)
      have h3 : dist (WithLp.toLp 2 v) (WithLp.toLp 2 uStar) ≤ Real.sqrt n * Q.scale := by
        have htri := dist_triangle (WithLp.toLp 2 v) (WithLp.toLp 2 Q.center)
          (WithLp.toLp 2 uStar)
        rw [dist_comm (WithLp.toLp 2 Q.center), dist_eq_norm, dist_eq_norm, dist_eq_norm,
          DyadicCell.center_def] at htri
        have ha := dyadicCube_dist_center_le hv_cube
        have hb := dyadicCube_dist_center_le huStar_cube
        rw [dist_eq_norm, DyadicCell.scale_def]
        linarith
      have h4 : (L : ℝ) * (Real.sqrt n * Q.scale) ≤ cellRadius ρ Q / 4 := by
        rw [cellRadius_def]
        nlinarith
      have h23 : dist (g (WithLp.toLp 2 v)) (g (WithLp.toLp 2 uStar)) ≤
          (L : ℝ) * (Real.sqrt n * Q.scale) :=
        h2.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)
      linarith
    refine ⟨R, φ, u₀, hφ, hsub, fun _ _ ↦ hcov, fun S hS ↦ ?_⟩
    have hSW : whitneyStopCell g σ η Q S := by
      rw [cellChildren_of_good hQ_flat hQ_nd] at hS; exact hS
    refine ⟨cellCenterImg g S, hcov ⟨WithLp.toLp 2 S.center,
      ⟨S.center, Or.inr ⟨S, hSW, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_self]
    exact (div_pos (cellRadius_pos hρ_pos S) two_pos).le
  · let y₀ := cellCenterImg g Q
    let R := LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ y₀ (Fin.last n)
    let u₀ : EuclideanSpace ℝ (Fin n) := y₀.initCoords
    have hφ : LipschitzWith 1 φ :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [φ]
    have hy₀_mem : y₀ ∈ graphPatch R φ u₀ (cellRadius ρ Q / 4) := by
      rw [mem_graphPatch_iff]
      refine ⟨u₀, Metric.mem_closedBall_self (by have := cellRadius_pos hρ_pos Q; positivity), ?_⟩
      simp [R, φ, u₀]
    have hsub : graphPatch R φ u₀ (cellRadius ρ Q / 4) ⊆ Metric.ball y₀ (cellRadius ρ Q) := by
      intro y hy
      rcases mem_graphPatch_iff.mp hy with ⟨u, hu, rfl⟩
      rw [Metric.mem_ball]
      have hdist : dist (R (u.snocCoords (φ u))) y₀ = dist u u₀ := by
        have hy0 : y₀ = u₀.snocCoords (φ u) := by simp [u₀, φ]
        change dist (u.snocCoords (φ u)) y₀ = dist u u₀
        rw [hy0]
        exact (EuclideanSpace.isometry_snocCoords_const n (φ u)).dist_eq u u₀
      rw [hdist]
      have h1 : dist u u₀ ≤ cellRadius ρ Q / 4 := Metric.mem_closedBall.mp hu
      have hr := cellRadius_pos hρ_pos Q
      linarith
    refine ⟨R, φ, u₀, hφ, hsub, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hgood, fun S hS ↦ ?_⟩
    refine ⟨y₀, hy₀_mem, ?_⟩
    have hsub_SQ := cellChildren_subcube hS
    have h1 : dist (cellCenterImg g S) y₀ ≤
        (L : ℝ) * ((1 / 2 : ℝ) * Real.sqrt n * Q.scale) := by
      have hlip : dist (g (WithLp.toLp 2 S.center)) (g (WithLp.toLp 2 Q.center)) ≤
          (L : ℝ) * dist (WithLp.toLp 2 S.center) (WithLp.toLp 2 Q.center) :=
        hg.dist_le_mul (WithLp.toLp 2 S.center) (WithLp.toLp 2 Q.center)
      simp only [y₀, cellCenterImg_def]
      exact hlip.trans (mul_le_mul_of_nonneg_left
        (dyadicCube_dist_center_le (hsub_SQ.2 S.center_mem)) L.coe_nonneg)
    by_cases hflat : isFlatCell g η Q
    · have hnd : ¬ isNonDegenerateCell g σ Q := fun hnd ↦ hgood ⟨hflat, hnd⟩
      rw [cellChildren_of_degenerate hflat hnd] at hS
      exact False.elim hS
    · have hSgc : S ∈ cellGrandchildren Q := by
        rw [cellChildren_of_not_flat hflat] at hS; exact hS
      have hscale : Q.scale = 4 * S.scale := by
        simp only [DyadicCell.scale_def, hSgc.2, dyadicScale_succ]; ring
      have hS_pos : 0 < S.scale := S.scale_pos
      rw [cellRadius_def]
      nlinarith

/-- Base rotated `1`-Lipschitz graph for a root cell `Q₀`. -/
theorem exists_baseGraph (hn : 1 ≤ n)
    {L : ℝ≥0} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hg : LipschitzWith L g) {σ η ρ : ℝ} (hσ_pos : 0 < σ) (hρ_pos : 0 < ρ)
    (hρ : 4 * (L : ℝ) * Real.sqrt n ≤ ρ) {Q₀ : DyadicCell n}
    (hcone : isFlatCell g η Q₀ → isNonDegenerateCell g σ Q₀ →
      ∀ u₁ ∈ coronaGraphDomain g σ η Q₀, ∀ u₂ ∈ coronaGraphDomain g σ η Q₀,
        ‖(g (WithLp.toLp 2 u₁) - g (WithLp.toLp 2 u₂)) -
            slopeAvgMap g Q₀.cube (WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂)‖ ≤
          (σ / 2) * ‖WithLp.toLp 2 u₁ - WithLp.toLp 2 u₂‖) :
    ∃ Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))),
      IsRotatedLipschitzGraphWith 1 Γ₀ ∧
        (isFlatCell g η Q₀ → isNonDegenerateCell g σ Q₀ →
          g '' (WithLp.toLp 2 '' coronaGraphDomain g σ η Q₀) ⊆ Γ₀) ∧
        (∀ S ∈ cellChildren g σ η Q₀,
          ∃ z ∈ Γ₀, dist (cellCenterImg g S) z ≤ cellRadius ρ S / 2) := by
  obtain ⟨R, φ, u₀, hφ, _, hcov, hattach⟩ :=
    exists_cellPatch hn hg hσ_pos hρ_pos hρ hcone
  let Γ₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    R '' (Set.range fun u : EuclideanSpace ℝ (Fin n) ↦ u.snocCoords (φ u))
  have hsub := graphPatch_subset_graph R φ u₀ (cellRadius ρ Q₀ / 4)
  refine ⟨Γ₀, ⟨R, φ, hφ, rfl⟩, fun hf hnd ↦ (hcov hf hnd).trans hsub, fun S hS ↦ ?_⟩
  obtain ⟨z, hz, hdist⟩ := hattach S hS
  exact ⟨z, hsub hz, hdist⟩

end PatchesAndNesting

end PaperLib.Analysis.QuantitativeRectifiability

end
