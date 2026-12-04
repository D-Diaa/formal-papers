/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.CoveringNumbers

import PaperLib.Statistics.HighDimensional.SparsePacking
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Product-Cube Covering Bounds and Effective-Sparse $\ell_1$-Ball Covering Numbers

General $\ell_p$ ($1 \le p < \infty$, `PiLp p`) coordinate-splitting identities, product-cube
packing and covering bounds, explicit volumetric covering bounds for effectively sparse
$\ell_1$-constrained parameter balls, and concrete `Fin 4` and `Fin 2` non-vacuity and threshold
sharpness witnesses, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.piLpRestrict`: coordinate restriction
  `PiLp p (fun _ : ι ↦ ℝ) → PiLp p (fun _ : S ↦ ℝ)` onto a `Finset ι`.
- `ProbabilityTheory.piLpZeroExtend`: zero-extension
  `PiLp p (fun _ : S ↦ ℝ) → PiLp p (fun _ : ι ↦ ℝ)` outside `S`.
- `ProbabilityTheory.piLpCubeSet`: product-cube cylinder
  $A \times [-\delta, \delta]^{S^c}$ embedded along a coordinate subset `S`.
- `ProbabilityTheory.effectiveSparseL1Ball`: effectively $k$-sparse $\ell_1$-ball
  $\{x : |\{j : |x_j| > \delta\}| \le k,\ \|x\|_1 \le R\}$ in `PiLp p (fun _ : ι ↦ ℝ)`.

## Main results

- `ProbabilityTheory.isometry_piLpZeroExtend`,
  `ProbabilityTheory.norm_rpow_eq_norm_piLpRestrict_rpow_add`,
  `ProbabilityTheory.norm_sub_rpow_eq_norm_piLpRestrict_rpow_add`,
  `ProbabilityTheory.norm_piLpRestrict_le`,
  `ProbabilityTheory.norm_le_sum_abs`,
  `ProbabilityTheory.norm_piLpRestrict_le_sum_abs`,
  `ProbabilityTheory.finrank_piLp_real`: zero-extension isometry, $\ell_p$ norm splitting,
  non-expansiveness of restriction, and finite-dimensional rank.
- `ProbabilityTheory.packingNumber_piLpRestrict_le_piLpCubeSet`,
  `ProbabilityTheory.packingNumber_piLpCubeSet_le`,
  `ProbabilityTheory.packingNumber_piLpCubeSet_le_of_rpow_le`,
  `ProbabilityTheory.coveringNumber_piLpCubeSet_le`,
  `ProbabilityTheory.coveringNumber_piLpCubeSet_le_of_rpow_le`,
  `ProbabilityTheory.coveringNumber_piLpCubeSet_closedBall_le`,
  `ProbabilityTheory.exists_finset_isCover_piLpCubeSet_closedBall`: product-cube packing and
  covering bounds and closed-ball volumetric covers.
- `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball`,
  `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_of_rpow_le`,
  `ProbabilityTheory.coveringNumber_effectiveSparseL1Ball_le`,
  `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_exp_le`,
  `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_one`,
  `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_two`: covering numbers and
  internal finite covers for `effectiveSparseL1Ball`, including `p = 1` and `p = 2`
  (`EuclideanSpace ℝ ι`) specializations.
- `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_witness_fin4`,
  `ProbabilityTheory.exists_finset_isCover_effectiveSparseL1Ball_two_witness_fin4`,
  `ProbabilityTheory.packingNumber_piLpCubeSet_sharpness_witness`: nontrivial `Fin 4` covering
  witnesses and `Fin 2` threshold sharpness counterexample.

## References

- G. Raskutti, M. J. Wainwright, and B. Yu, *Minimax Rates of Estimation for High-Dimensional
  Linear Regression Over $\ell_q$-Balls*, IEEE Trans. Inform. Theory **57** (2011), 6976–6994,
  `doi:10.1109/tit.2011.2165799`.
- R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  `doi:10.1017/9781108231596`.
- M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019,
  `doi:10.1017/9781108627771`.

## Tags

covering number, packing number, sparse l1 ball, product cube, metric entropy
-/

public section

open Metric Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Coordinate splitting, zero-extension, and $\ell_p$ norm identities -/

section CoordinateSplitting

variable {ι : Type*} {p : ℝ≥0∞}

/-- Restrict a vector `x : PiLp p (fun _ : ι ↦ ℝ)` to the coordinates in a `Finset ι`. -/
@[expose] def piLpRestrict (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    PiLp p (fun _ : S ↦ ℝ) :=
  WithLp.toLp p fun j : S ↦ x j.1

/-- Definitional expansion of `ProbabilityTheory.piLpRestrict`. -/
lemma piLpRestrict_def (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    piLpRestrict S x = WithLp.toLp p fun j : S ↦ x j.1 := rfl

/-- Coordinate evaluation of `ProbabilityTheory.piLpRestrict`. -/
@[simp, grind =]
lemma piLpRestrict_apply (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) (j : S) :
    piLpRestrict S x j = x j.1 := rfl

/-- Coordinate restriction maps `0` to `0`. -/
@[simp, grind =]
lemma piLpRestrict_zero (S : Finset ι) :
    piLpRestrict (p := p) S 0 = 0 := rfl

/-- Coordinate restriction preserves addition. -/
@[simp, grind =]
lemma piLpRestrict_add (S : Finset ι) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    piLpRestrict S (x + y) = piLpRestrict S x + piLpRestrict S y := rfl

/-- Coordinate restriction preserves subtraction. -/
@[simp, grind =]
lemma piLpRestrict_sub (S : Finset ι) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    piLpRestrict S (x - y) = piLpRestrict S x - piLpRestrict S y := rfl

/-- Coordinate restriction preserves negation. -/
@[simp, grind =]
lemma piLpRestrict_neg (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    piLpRestrict S (-x) = -piLpRestrict S x := rfl

/-- Coordinate restriction preserves scalar multiplication. -/
@[simp, grind =]
lemma piLpRestrict_smul (S : Finset ι) (c : ℝ) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    piLpRestrict S (c • x) = c • piLpRestrict S x := rfl

/-- Extend a vector `u : PiLp p (fun _ : S ↦ ℝ)` by zero outside `S` into
`PiLp p (fun _ : ι ↦ ℝ)`. -/
@[expose] def piLpZeroExtend [DecidableEq ι] (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ)) :
    PiLp p (fun _ : ι ↦ ℝ) :=
  WithLp.toLp p fun j : ι ↦ if hj : j ∈ S then u ⟨j, hj⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.piLpZeroExtend`. -/
lemma piLpZeroExtend_def [DecidableEq ι] (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ)) :
    piLpZeroExtend S u =
      WithLp.toLp p fun j : ι ↦ if hj : j ∈ S then u ⟨j, hj⟩ else 0 := rfl

/-- Evaluation of `ProbabilityTheory.piLpZeroExtend` on a coordinate in `S`. -/
@[simp, grind =]
lemma piLpZeroExtend_apply_mem [DecidableEq ι] (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ))
    {j : ι} (hj : j ∈ S) : piLpZeroExtend S u j = u ⟨j, hj⟩ := by
  simp [piLpZeroExtend_def, hj]

/-- Evaluation of `ProbabilityTheory.piLpZeroExtend` outside `S`. -/
@[simp, grind =]
lemma piLpZeroExtend_apply_notMem [DecidableEq ι] (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ))
    {j : ι} (hj : j ∉ S) : piLpZeroExtend S u j = 0 := by
  simp [piLpZeroExtend_def, hj]

/-- Zero-extension maps `0` to `0`. -/
@[simp, grind =]
lemma piLpZeroExtend_zero [DecidableEq ι] (S : Finset ι) :
    piLpZeroExtend (p := p) S 0 = 0 := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Zero-extension preserves addition. -/
lemma piLpZeroExtend_add [DecidableEq ι] (S : Finset ι) (u v : PiLp p (fun _ : S ↦ ℝ)) :
    piLpZeroExtend S (u + v) = piLpZeroExtend S u + piLpZeroExtend S v := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Zero-extension preserves subtraction. -/
lemma piLpZeroExtend_sub [DecidableEq ι] (S : Finset ι) (u v : PiLp p (fun _ : S ↦ ℝ)) :
    piLpZeroExtend S (u - v) = piLpZeroExtend S u - piLpZeroExtend S v := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Zero-extension preserves negation. -/
lemma piLpZeroExtend_neg [DecidableEq ι] (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ)) :
    piLpZeroExtend S (-u) = -piLpZeroExtend S u := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Zero-extension preserves scalar multiplication. -/
lemma piLpZeroExtend_smul [DecidableEq ι] (S : Finset ι) (c : ℝ)
    (u : PiLp p (fun _ : S ↦ ℝ)) :
    piLpZeroExtend S (c • u) = c • piLpZeroExtend S u := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-- Restricting a zero-extended vector back to `S` recovers the original vector. -/
@[simp, grind =]
lemma piLpRestrict_piLpZeroExtend [DecidableEq ι] (S : Finset ι)
    (u : PiLp p (fun _ : S ↦ ℝ)) :
    piLpRestrict S (piLpZeroExtend S u) = u := by
  ext ⟨j, hj⟩
  simp [hj]

/-- Exact $\ell_p$ norm splitting for $0 < p.\mathrm{toReal}$:
`‖x‖ ^ p.toReal = ‖piLpRestrict S x‖ ^ p.toReal + ∑ j ∈ Sᶜ, |x j| ^ p.toReal`. -/
theorem norm_rpow_eq_norm_piLpRestrict_rpow_add [Fintype ι] [DecidableEq ι]
    (hp : 0 < p.toReal) (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x‖ ^ p.toReal = ‖piLpRestrict S x‖ ^ p.toReal + ∑ j ∈ Sᶜ, |x j| ^ p.toReal := by
  have hsum_nn : 0 ≤ ∑ j : ι, ‖x j‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hsub_nn : 0 ≤ ∑ j : S, ‖piLpRestrict S x j‖ ^ p.toReal :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [PiLp.norm_eq_sum hp, PiLp.norm_eq_sum hp, one_div,
    Real.rpow_inv_rpow hsum_nn hp.ne', Real.rpow_inv_rpow hsub_nn hp.ne']
  have hsplit : ∑ j : ι, ‖x j‖ ^ p.toReal =
      ∑ j ∈ S, ‖x j‖ ^ p.toReal + ∑ j ∈ Sᶜ, ‖x j‖ ^ p.toReal :=
    (Finset.sum_add_sum_compl S fun j ↦ ‖x j‖ ^ p.toReal).symm
  rw [hsplit]
  simp only [Real.norm_eq_abs, piLpRestrict_apply]
  congr 1
  exact (Finset.sum_coe_sort S fun j ↦ |x j| ^ p.toReal).symm

/-- Exact $\ell_p$ difference-norm splitting for $0 < p.\mathrm{toReal}$:
`‖x - y‖ ^ p.toReal = ‖piLpRestrict S x - piLpRestrict S y‖ ^ p.toReal + ∑ j ∈ Sᶜ, ...`. -/
theorem norm_sub_rpow_eq_norm_piLpRestrict_rpow_add [Fintype ι] [DecidableEq ι]
    (hp : 0 < p.toReal) (S : Finset ι) (x y : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖x - y‖ ^ p.toReal =
      ‖piLpRestrict S x - piLpRestrict S y‖ ^ p.toReal + ∑ j ∈ Sᶜ, |x j - y j| ^ p.toReal := by
  simpa only [piLpRestrict_sub, PiLp.sub_apply] using
    norm_rpow_eq_norm_piLpRestrict_rpow_add hp S (x - y)

/-- Zero-extension preserves the `PiLp p` norm whenever `1 ≤ p`. -/
@[simp]
theorem norm_piLpZeroExtend [Fintype ι] [DecidableEq ι] [Fact (1 ≤ p)]
    (S : Finset ι) (u : PiLp p (fun _ : S ↦ ℝ)) :
    ‖piLpZeroExtend S u‖ = ‖u‖ := by
  rcases p.dichotomy with rfl | hp
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · have hu0 : u = 0 := Subsingleton.elim _ _
      simp [hu0]
    · obtain ⟨j₀, hj₀⟩ := hS
      have : Nonempty S := ⟨⟨j₀, hj₀⟩⟩
      have : Nonempty ι := ⟨j₀⟩
      simp only [PiLp.norm_eq_ciSup]
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun j ↦ ?_
        by_cases hj : j ∈ S
        · simpa [hj] using le_ciSup (Finite.bddAbove_range fun i : S ↦ ‖u i‖) ⟨j, hj⟩
        · simp only [piLpZeroExtend_apply_notMem S u hj, norm_zero]
          exact le_trans (norm_nonneg _)
            (le_ciSup (Finite.bddAbove_range fun i : S ↦ ‖u i‖) ⟨j₀, hj₀⟩)
      · refine ciSup_le fun ⟨j, hj⟩ ↦ ?_
        simpa [hj] using le_ciSup (Finite.bddAbove_range fun i : ι ↦ ‖piLpZeroExtend S u i‖) j
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hsplit := norm_rpow_eq_norm_piLpRestrict_rpow_add hp0 S (piLpZeroExtend S u)
    have hzero : ∑ j ∈ Sᶜ, |piLpZeroExtend S u j| ^ p.toReal = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [piLpZeroExtend_apply_notMem S u (Finset.mem_compl.mp hj), abs_zero,
          Real.zero_rpow hp0.ne']
    rw [piLpRestrict_piLpZeroExtend, hzero, add_zero] at hsplit
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp hsplit

/-- Zero-extension preserves distances on `PiLp p` whenever `1 ≤ p`. -/
@[simp]
theorem dist_piLpZeroExtend [Fintype ι] [DecidableEq ι] [Fact (1 ≤ p)]
    (S : Finset ι) (u v : PiLp p (fun _ : S ↦ ℝ)) :
    dist (piLpZeroExtend S u) (piLpZeroExtend S v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← piLpZeroExtend_sub, norm_piLpZeroExtend]

/-- `piLpZeroExtend S` is an isometry for `[Fact (1 ≤ p)]`. -/
theorem isometry_piLpZeroExtend [Fintype ι] [DecidableEq ι] [Fact (1 ≤ p)] (S : Finset ι) :
    Isometry (piLpZeroExtend (p := p) S) :=
  Isometry.of_dist_eq fun u v ↦ dist_piLpZeroExtend S u v

/-- Coordinate restriction is non-expansive on `PiLp p` whenever `1 ≤ p`. -/
theorem norm_piLpRestrict_le [Fintype ι] [Fact (1 ≤ p)]
    (S : Finset ι) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖piLpRestrict S x‖ ≤ ‖x‖ := by
  classical
  rcases p.dichotomy with rfl | hp
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · have h0 : piLpRestrict (p := ∞) (∅ : Finset ι) x = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
      exact norm_nonneg x
    · obtain ⟨j₀, hj₀⟩ := hS
      have : Nonempty S := ⟨⟨j₀, hj₀⟩⟩
      have : Nonempty ι := ⟨j₀⟩
      simp only [PiLp.norm_eq_ciSup]
      refine ciSup_le fun ⟨j, _⟩ ↦ ?_
      simpa using le_ciSup (Finite.bddAbove_range fun i : ι ↦ ‖x i‖) j
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    have hsplit := norm_rpow_eq_norm_piLpRestrict_rpow_add hp0 S x
    have htail : 0 ≤ ∑ j ∈ Sᶜ, |x j| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow : ‖piLpRestrict S x‖ ^ p.toReal ≤ ‖x‖ ^ p.toReal := by linarith
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hpow

/-- For every `p ≥ 1`, the `PiLp p` norm on a finite real product is bounded by the $\ell_1$
norm. -/
theorem norm_le_sum_abs {κ : Type*} [Fintype κ] [Fact (1 ≤ p)]
    (u : PiLp p (fun _ : κ ↦ ℝ)) :
    ‖u‖ ≤ ∑ j : κ, |u j| := by
  classical
  let f : κ → PiLp p (fun _ : κ ↦ ℝ) := fun j ↦ PiLp.single p j (u j)
  have hdecomp : u = ∑ j : κ, f j := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [f, PiLp.single_apply]
  have htri : ‖∑ j : κ, f j‖ ≤ ∑ j : κ, ‖f j‖ := norm_sum_le Finset.univ f
  have hsum : ∑ j : κ, ‖f j‖ = ∑ j : κ, |u j| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [PiLp.norm_single, Real.norm_eq_abs]
  calc
    ‖u‖ = ‖∑ j : κ, f j‖ := congrArg norm hdecomp
    _ ≤ ∑ j : κ, ‖f j‖ := htri
    _ = ∑ j : κ, |u j| := hsum

/-- For every `p ≥ 1`, `‖piLpRestrict S x‖ ≤ ∑ j ∈ S, |x j|`. -/
theorem norm_piLpRestrict_le_sum_abs (S : Finset ι) [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖piLpRestrict S x‖ ≤ ∑ j ∈ S, |x j| :=
  (norm_le_sum_abs (piLpRestrict S x)).trans_eq (Finset.sum_coe_sort S fun j ↦ |x j|)

/-- The real vector-space dimension of `PiLp p (fun _ : κ ↦ ℝ)` equals `Fintype.card κ`. -/
@[simp]
theorem finrank_piLp_real (p : ℝ≥0∞) (κ : Type*) [Fintype κ] :
    Module.finrank ℝ (PiLp p (fun _ : κ ↦ ℝ)) = Fintype.card κ := by
  rw [(WithLp.linearEquiv p ℝ (κ → ℝ)).finrank_eq, Module.finrank_fintype_fun_eq_card]

end CoordinateSplitting

/-! ### 2. Product-cube sets and effectively sparse $\ell_1$-balls -/

section ProductAndSparseSets

variable {ι : Type*} {p : ℝ≥0∞}

/-- Product-cube set in `PiLp p (fun _ : ι ↦ ℝ)` associated to `S : Finset ι`,
`A : Set (PiLp p (fun _ : S ↦ ℝ))`, and off-support bound `δ`: vectors whose restriction to `S`
lies in `A` and whose coordinates outside `S` have absolute value at most `δ`. -/
@[expose] def piLpCubeSet (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ))) (δ : ℝ) :
    Set (PiLp p (fun _ : ι ↦ ℝ)) :=
  {x | piLpRestrict S x ∈ A ∧ ∀ j ∉ S, |x j| ≤ δ}

/-- Definitional expansion of `ProbabilityTheory.piLpCubeSet`. -/
lemma piLpCubeSet_def (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ))) (δ : ℝ) :
    piLpCubeSet S A δ = {x | piLpRestrict S x ∈ A ∧ ∀ j ∉ S, |x j| ≤ δ} := rfl

/-- Membership characterization of `ProbabilityTheory.piLpCubeSet`. -/
@[simp, grind =]
lemma mem_piLpCubeSet_iff {S : Finset ι} {A : Set (PiLp p (fun _ : S ↦ ℝ))} {δ : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    x ∈ piLpCubeSet S A δ ↔ piLpRestrict S x ∈ A ∧ ∀ j ∉ S, |x j| ≤ δ := Iff.rfl

/-- Zero-extension of any point `u ∈ A` lies in `piLpCubeSet S A δ` whenever `0 ≤ δ`. -/
lemma piLpZeroExtend_mem_piLpCubeSet [DecidableEq ι] {S : Finset ι}
    {A : Set (PiLp p (fun _ : S ↦ ℝ))} {δ : ℝ} (hδ : 0 ≤ δ) {u : PiLp p (fun _ : S ↦ ℝ)}
    (hu : u ∈ A) : piLpZeroExtend S u ∈ piLpCubeSet S A δ := by
  refine ⟨by simpa using hu, fun j hj ↦ ?_⟩
  simpa [hj] using hδ

/-- Effectively $k$-sparse $\ell_1$-ball in `PiLp p (fun _ : ι ↦ ℝ)`: vectors with at most `k`
coordinates exceeding `δ` in magnitude and total $\ell_1$ norm at most `R`. -/
@[expose] noncomputable def effectiveSparseL1Ball (ι : Type*) [Fintype ι] (p : ℝ≥0∞)
    (k : ℕ) (δ R : ℝ) : Set (PiLp p (fun _ : ι ↦ ℝ)) :=
  {x | (Finset.univ.filter fun j ↦ δ < |x j|).card ≤ k ∧ ∑ j, |x j| ≤ R}

/-- Definitional expansion of `ProbabilityTheory.effectiveSparseL1Ball`. -/
lemma effectiveSparseL1Ball_def (ι : Type*) [Fintype ι] (p : ℝ≥0∞) (k : ℕ) (δ R : ℝ) :
    effectiveSparseL1Ball ι p k δ R =
      {x | (Finset.univ.filter fun j ↦ δ < |x j|).card ≤ k ∧ ∑ j, |x j| ≤ R} := rfl

/-- Membership characterization of `ProbabilityTheory.effectiveSparseL1Ball`. -/
@[simp, grind =]
lemma mem_effectiveSparseL1Ball_iff [Fintype ι] {p : ℝ≥0∞} {k : ℕ} {δ R : ℝ}
    {x : PiLp p (fun _ : ι ↦ ℝ)} :
    x ∈ effectiveSparseL1Ball ι p k δ R ↔
      (Finset.univ.filter fun j ↦ δ < |x j|).card ≤ k ∧ ∑ j, |x j| ≤ R := Iff.rfl

/-- The zero vector belongs to `effectiveSparseL1Ball ι p k δ R` whenever `0 ≤ δ` and `0 ≤ R`. -/
lemma zero_mem_effectiveSparseL1Ball [Fintype ι] {p : ℝ≥0∞} {k : ℕ} {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (0 : PiLp p (fun _ : ι ↦ ℝ)) ∈ effectiveSparseL1Ball ι p k δ R := by
  rw [mem_effectiveSparseL1Ball_iff]
  have hempty : (Finset.univ.filter fun j : ι ↦ δ < |(0 : PiLp p (fun _ : ι ↦ ℝ)) j|) = ∅ := by
    ext j
    simp [not_lt.mpr hδ]
  rw [hempty, Finset.card_empty]
  exact ⟨Nat.zero_le k, by simpa using hR⟩

end ProductAndSparseSets

/-! ### 3. Product-cube packing and covering sandwich -/

section ProductCubeSandwich

variable {ι : Type*} [Fintype ι] {p : ℝ≥0∞}

/-- Lower bound in the product-cube packing sandwich: for `0 ≤ δ` and `1 ≤ p`,
`(packingNumber ε A : ℝ≥0∞) ≤ packingNumber ε (piLpCubeSet S A δ)`. -/
theorem packingNumber_piLpRestrict_le_piLpCubeSet [Fact (1 ≤ p)]
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ))) {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ≥0) :
    (packingNumber ε A : ℝ≥0∞) ≤ packingNumber ε (piLpCubeSet S A δ) := by
  classical
  refine ENat.toENNReal_le.mpr ?_
  simp only [packingNumber, iSup_le_iff]
  intro C hCA hCsep
  let f := piLpZeroExtend (p := p) S
  have hf : Isometry f := isometry_piLpZeroExtend S
  have hsub : f '' C ⊆ piLpCubeSet S A δ := by
    rintro _ ⟨u, hu, rfl⟩
    exact piLpZeroExtend_mem_piLpCubeSet hδ (hCA hu)
  have hsep : IsSeparated ε (f '' C) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    have huv' : u ≠ v := fun h ↦ huv (congrArg f h)
    simpa only [hf.edist_eq] using hCsep hu hv huv'
  rw [← hf.injective.injOn.encard_image]
  exact hsep.encard_le_packingNumber hsub

/-- Algebraic equivalence for the product-cube threshold condition:
`2 * δ * (T * n) ^ (1 / p.toReal) ≤ ε` implies `n * (2 * δ) ^ p.toReal ≤ ε ^ p.toReal / T`. -/
lemma card_mul_two_mul_rpow_le_of_le {q T δ ε : ℝ} (hq : 0 < q) (hT : 1 < T) (hδ : 0 ≤ δ)
    {n : ℕ} (h : 2 * δ * (T * (n : ℝ)) ^ (1 / q) ≤ ε) :
    (n : ℝ) * (2 * δ) ^ q ≤ ε ^ q / T := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hTn_nn : 0 ≤ T * (n : ℝ) := mul_nonneg hT_pos.le (Nat.cast_nonneg n)
  have hbase_nn : 0 ≤ 2 * δ * (T * (n : ℝ)) ^ (1 / q) :=
    mul_nonneg (mul_nonneg zero_le_two hδ) (Real.rpow_nonneg hTn_nn _)
  have hpow := Real.rpow_le_rpow hbase_nn h hq.le
  rw [Real.mul_rpow (mul_nonneg zero_le_two hδ) (Real.rpow_nonneg hTn_nn _),
    ← Real.rpow_mul hTn_nn, one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
  rw [le_div_iff₀ hT_pos]
  nlinarith [hpow]

private lemma rpow_one_sub_inv_mul_eq {q T ε : ℝ} (hq : 0 < q) (hT : 1 < T) (hε : 0 < ε) :
    (((1 - T⁻¹) ^ (1 / q)) * ε) ^ q = ε ^ q - ε ^ q / T := by
  have h1_nn : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hT.le)
  rw [Real.mul_rpow (Real.rpow_nonneg h1_nn _) hε.le, ← Real.rpow_mul h1_nn,
    one_div_mul_cancel hq.ne', Real.rpow_one, sub_mul, one_mul, inv_mul_eq_div]

private lemma rpow_one_sub_inv_mul_pos {q T ε : ℝ} (hT : 1 < T) (hε : 0 < ε) :
    0 < ((1 - T⁻¹) ^ (1 / q)) * ε := by
  have h1_pos : 0 < 1 - T⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hT)
  exact mul_pos (Real.rpow_pos_of_pos h1_pos _) hε

private lemma sum_compl_abs_sub_rpow_le [DecidableEq ι] {q : ℝ} (hq : 0 < q) (S : Finset ι)
    {δ : ℝ} {x y : ι → ℝ} (hx : ∀ j ∉ S, |x j| ≤ δ) (hy : ∀ j ∉ S, |y j| ≤ δ) :
    ∑ j ∈ Sᶜ, |x j - y j| ^ q ≤ (Sᶜ.card : ℝ) * (2 * δ) ^ q := by
  calc
    ∑ j ∈ Sᶜ, |x j - y j| ^ q
        ≤ ∑ _j ∈ Sᶜ, (2 * δ) ^ q := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjS : j ∉ S := Finset.mem_compl.mp hj
          have htri : |x j - y j| ≤ 2 * δ := (abs_sub _ _).trans (by linarith [hx j hjS, hy j hjS])
          exact Real.rpow_le_rpow (abs_nonneg _) htri hq.le
    _ = (Sᶜ.card : ℝ) * (2 * δ) ^ q := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Upper bound in the product-cube packing sandwich: for `1 ≤ p < ∞`, `0 < ε`,
`1 < T`, `0 ≤ δ`, and `(Fintype.card ι - S.card) * (2 * δ) ^ p.toReal ≤ ε ^ p.toReal / T`,
`(packingNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤ packingNumber ε'.toNNReal A` where
`ε' = (1 - T⁻¹) ^ (1 / p.toReal) * ε`. -/
theorem packingNumber_piLpCubeSet_le [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ)))
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (_hδ : 0 ≤ δ)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T) :
    (packingNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤
      packingNumber (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)).toNNReal A := by
  classical
  have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  have hε_pos : (0 : ℝ) < ε := hε
  set ε' : ℝ := ((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)
  have hε' : 0 < ε' := rpow_one_sub_inv_mul_pos hT hε_pos
  have hε'_pow : ε' ^ p.toReal = (ε : ℝ) ^ p.toReal - (ε : ℝ) ^ p.toReal / T :=
    rpow_one_sub_inv_mul_eq hp0 hT hε_pos
  have hcond' : (Sᶜ.card : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T := by
    rwa [Finset.card_compl]
  refine ENat.toENNReal_le.mpr ?_
  simp only [packingNumber, iSup_le_iff]
  intro C hCA hCsep
  let r := piLpRestrict (p := p) S
  have hpair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ε' < ‖r x - r y‖ := by
    intro x hx y hy hxy
    have hx_mem := hCA hx
    have hy_mem := hCA hy
    have hed : (ε : ℝ≥0∞) < edist x y := hCsep hx hy hxy
    rw [edist_dist, dist_eq_norm, ENNReal.coe_lt_ofReal] at hed
    have hed_pow : (ε : ℝ) ^ p.toReal < ‖x - y‖ ^ p.toReal :=
      Real.rpow_lt_rpow hε_pos.le hed hp0
    have hsplit := norm_sub_rpow_eq_norm_piLpRestrict_rpow_add hp0 S x y
    have htail := sum_compl_abs_sub_rpow_le hp0 S hx_mem.2 hy_mem.2
    have hr_pow : ε' ^ p.toReal < ‖r x - r y‖ ^ p.toReal := by
      dsimp only [r]
      linarith [hsplit, htail, hcond', hε'_pow, hed_pow]
    exact (Real.rpow_lt_rpow_iff hε'.le (norm_nonneg _) hp0).mp hr_pow
  have hinj : Set.InjOn r C := by
    intro x hx y hy hxy
    by_contra hne
    have hlt := hpair x hx y hy hne
    rw [hxy, sub_self, norm_zero] at hlt
    linarith
  have hr_sub : r '' C ⊆ A := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hCA hx).1
  have hr_sep : IsSeparated ε'.toNNReal (r '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ huv
    have hxy : x ≠ y := fun h ↦ huv (congrArg r h)
    have hlt := hpair x hx y hy hxy
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hε'.le,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε'.le]
    exact hlt
  rw [← hinj.encard_image]
  exact hr_sep.encard_le_packingNumber hr_sub

/-- Product-cube packing upper bound using the
`2 * δ * (T * (Fintype.card ι - S.card)) ^ (1 / p.toReal) ≤ ε` threshold form. -/
theorem packingNumber_piLpCubeSet_le_of_rpow_le [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ)))
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : 2 * δ * (T * ((Fintype.card ι - S.card : ℕ) : ℝ)) ^ (1 / p.toReal) ≤ (ε : ℝ)) :
    (packingNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤
      packingNumber (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)).toNNReal A :=
  packingNumber_piLpCubeSet_le hp S A hε hT hδ
    (card_mul_two_mul_rpow_le_of_le (p.toReal_pos_iff_ne_top.mpr hp) hT hδ hcond)

private lemma isCover_piLpZeroExtend_of_isCover [DecidableEq ι] [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ)))
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T)
    {N₀ : Set (PiLp p (fun _ : S ↦ ℝ))}
    (hcov : IsCover (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)).toNNReal A N₀) :
    IsCover ε (piLpCubeSet S A δ) (piLpZeroExtend S '' N₀) := by
  have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
  have hε_pos : (0 : ℝ) < ε := hε
  set ε' : ℝ := ((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)
  have hε' : 0 < ε' := rpow_one_sub_inv_mul_pos hT hε_pos
  have hε'_pow : ε' ^ p.toReal = (ε : ℝ) ^ p.toReal - (ε : ℝ) ^ p.toReal / T :=
    rpow_one_sub_inv_mul_eq hp0 hT hε_pos
  have hcond' : (Sᶜ.card : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T := by
    rwa [Finset.card_compl]
  intro x hx
  have hxA : piLpRestrict S x ∈ A := hx.1
  obtain ⟨u, huN₀, hxu⟩ := hcov.exists_norm_sub_le hxA
  refine ⟨piLpZeroExtend S u, ⟨u, huN₀, rfl⟩, ?_⟩
  rw [Real.coe_toNNReal _ hε'.le] at hxu
  have hsplit := norm_sub_rpow_eq_norm_piLpRestrict_rpow_add hp0 S x (piLpZeroExtend S u)
  rw [piLpRestrict_piLpZeroExtend] at hsplit
  have htail :
      ∑ j ∈ Sᶜ, |x j - piLpZeroExtend S u j| ^ p.toReal ≤ (Sᶜ.card : ℝ) * (2 * δ) ^ p.toReal := by
    refine sum_compl_abs_sub_rpow_le hp0 S hx.2 fun j hj ↦ ?_
    simpa [hj] using hδ
  have hnorm_rpow : ‖x - piLpZeroExtend S u‖ ^ p.toReal ≤ (ε : ℝ) ^ p.toReal := by
    have h1 : ‖piLpRestrict S x - u‖ ^ p.toReal ≤ ε' ^ p.toReal :=
      Real.rpow_le_rpow (norm_nonneg _) hxu hp0.le
    linarith [hsplit, htail, hcond', hε'_pow, h1]
  have hnorm : ‖x - piLpZeroExtend S u‖ ≤ (ε : ℝ) :=
    (Real.rpow_le_rpow_iff (norm_nonneg _) hε_pos.le hp0).mp hnorm_rpow
  change edist x (piLpZeroExtend S u) ≤ ε
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe]
  exact hnorm

/-- Upper bound in the product-cube covering sandwich: for `1 ≤ p < ∞`, `0 < ε`,
`1 < T`, `0 ≤ δ`, and `(Fintype.card ι - S.card) * (2 * δ) ^ p.toReal ≤ ε ^ p.toReal / T`,
`(coveringNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤ coveringNumber ε'.toNNReal A` where
`ε' = (1 - T⁻¹) ^ (1 / p.toReal) * ε`. -/
theorem coveringNumber_piLpCubeSet_le [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ)))
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T) :
    (coveringNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤
      coveringNumber (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)).toNNReal A := by
  classical
  refine ENat.toENNReal_le.mpr ?_
  simp only [coveringNumber, le_iInf_iff]
  intro N₀ hN₀_sub hN₀_cov
  have hsub : piLpZeroExtend S '' N₀ ⊆ piLpCubeSet S A δ := by
    rintro _ ⟨u, hu, rfl⟩
    exact piLpZeroExtend_mem_piLpCubeSet hδ (hN₀_sub hu)
  have hcov : IsCover ε (piLpCubeSet S A δ) (piLpZeroExtend S '' N₀) :=
    isCover_piLpZeroExtend_of_isCover hp S A hε hT hδ hcond hN₀_cov
  exact (hcov.coveringNumber_le_encard hsub).trans (Set.encard_image_le _ _)

/-- Product-cube covering upper bound using the
`2 * δ * (T * (Fintype.card ι - S.card)) ^ (1 / p.toReal) ≤ ε` threshold form. -/
theorem coveringNumber_piLpCubeSet_le_of_rpow_le [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) (A : Set (PiLp p (fun _ : S ↦ ℝ)))
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : 2 * δ * (T * ((Fintype.card ι - S.card : ℕ) : ℝ)) ^ (1 / p.toReal) ≤ (ε : ℝ)) :
    (coveringNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤
      coveringNumber (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)).toNNReal A :=
  coveringNumber_piLpCubeSet_le hp S A hε hT hδ
    (card_mul_two_mul_rpow_le_of_le (p.toReal_pos_iff_ne_top.mpr hp) hT hδ hcond)

private lemma exists_finset_isCover_piLpCubeSet_closedBall_image [DecidableEq ι] [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (S : Finset ι) {A : Set (PiLp p (fun _ : S ↦ ℝ))} {R : ℝ} (hR : 0 ≤ R)
    (hA : A ⊆ Metric.closedBall 0 R)
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T)
    (hδ : 0 ≤ δ) :
    ∃ N : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ piLpZeroExtend S '' A ∧
      IsCover ε (piLpCubeSet S A δ) (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ S.card := by
  set ε' : ℝ := ((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ)
  have hε' : 0 < ε' := rpow_one_sub_inv_mul_pos hT hε
  set ε'nn : ℝ≥0 := ε'.toNNReal
  have hε'nn_ne : ε'nn ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr hε')
  set Rnn : ℝ≥0 := R.toNNReal
  have hA' : A ⊆ Metric.closedBall (0 : PiLp p (fun _ : S ↦ ℝ)) (Rnn : ℝ) := by
    simpa [Rnn, Real.coe_toNNReal R hR] using hA
  obtain ⟨N₀, hN₀_sub, hN₀_cov, hN₀_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hε'nn_ne hA'
  refine ⟨N₀.image (piLpZeroExtend S), ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_mono hN₀_sub
  · rw [Finset.coe_image]
    exact isCover_piLpZeroExtend_of_isCover hp S A hε hT hδ hcond hN₀_cov
  · have hdim : Module.finrank ℝ (PiLp p (fun _ : S ↦ ℝ)) = S.card := by
      rw [finrank_piLp_real, Fintype.card_coe]
    have hcard_le : ((N₀.image (piLpZeroExtend (p := p) S)).card : ℝ) ≤ (N₀.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    rw [hdim, Real.coe_toNNReal R hR, Real.coe_toNNReal ε' hε'.le] at hN₀_card
    exact hcard_le.trans hN₀_card

/-- Explicit closed-ball specialization of `coveringNumber_piLpCubeSet_le`: when
`A ⊆ Metric.closedBall 0 R` (`0 ≤ R`), the covering number of `piLpCubeSet S A δ` at scale `ε`
is at most `(1 + 2 * R / ((1 - T⁻¹) ^ (1 / p.toReal) * ε)) ^ S.card`. -/
theorem coveringNumber_piLpCubeSet_closedBall_le [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) {A : Set (PiLp p (fun _ : S ↦ ℝ))} {R : ℝ} (hR : 0 ≤ R)
    (hA : A ⊆ Metric.closedBall 0 R)
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T) :
    (coveringNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤
      ENNReal.ofReal
        ((1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ S.card) := by
  classical
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_piLpCubeSet_closedBall_image hp S hR hA hε hT hcond hδ
  have hN_cube : (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ piLpCubeSet S A δ :=
    hN_sub.trans <| by
      rintro _ ⟨u, hu, rfl⟩
      exact piLpZeroExtend_mem_piLpCubeSet hδ hu
  have hcov_le : (coveringNumber ε (piLpCubeSet S A δ) : ℝ≥0∞) ≤ (N.card : ℝ≥0∞) := by
    have hnat := hN_cov.coveringNumber_le_encard hN_cube
    rw [Set.encard_coe_eq_coe_finsetCard] at hnat
    exact_mod_cast ENat.toENNReal_le.mpr hnat
  exact hcov_le.trans (by simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN_card)

/-- Explicit finite internal `ε`-cover of `piLpCubeSet S A δ` when `A ⊆ Metric.closedBall 0 R`. -/
theorem exists_finset_isCover_piLpCubeSet_closedBall [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (S : Finset ι) {A : Set (PiLp p (fun _ : S ↦ ℝ))} {R : ℝ} (hR : 0 ≤ R)
    (hA : A ⊆ Metric.closedBall 0 R)
    {ε : ℝ≥0} (hε : 0 < ε) {T δ : ℝ} (hT : 1 < T) (hδ : 0 ≤ δ)
    (hcond : ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T) :
    ∃ N : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ piLpCubeSet S A δ ∧
      IsCover ε (piLpCubeSet S A δ) (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ S.card := by
  classical
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_piLpCubeSet_closedBall_image hp S hR hA hε hT hcond hδ
  refine ⟨N, hN_sub.trans ?_, hN_cov, hN_card⟩
  rintro _ ⟨u, hu, rfl⟩
  exact piLpZeroExtend_mem_piLpCubeSet hδ hu

end ProductCubeSandwich

/-! ### 4. Effective-sparse $\ell_1$-ball covering numbers and specializations -/

section EffectiveSparseL1BallCovering

variable {ι : Type*} [Fintype ι]

/-- Existence of an explicit internal finite `ε`-cover for `effectiveSparseL1Ball ι p k δ R`
for any `1 ≤ p < ∞`, with cardinality at most
`choose (Fintype.card ι) s * (1 + 2 * R / ((1 - T⁻¹) ^ (1 / p.toReal) * ε)) ^ s`, where
`s = min k (Fintype.card ι)`. -/
theorem exists_finset_isCover_effectiveSparseL1Ball {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {k : ℕ} {δ R T : ℝ} {ε : ℝ≥0} (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcond :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤
        (ε : ℝ) ^ p.toReal / T) :
    ∃ N : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ effectiveSparseL1Ball ι p k δ R ∧
      IsCover ε (effectiveSparseL1Ball ι p k δ R) (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        ((Fintype.card ι).choose (min k (Fintype.card ι)) : ℝ) *
          (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ min k (Fintype.card ι) := by
  classical
  set s : ℕ := min k (Fintype.card ι)
  let P : Finset (Finset ι) := Finset.univ.powersetCard s
  let B : Finset ι → Set (PiLp p (fun _ : ι ↦ ℝ)) :=
    fun S ↦ effectiveSparseL1Ball ι p k δ R ∩ {x | ∀ j ∉ S, |x j| ≤ δ}
  let A : ∀ S : Finset ι, Set (PiLp p (fun _ : S ↦ ℝ)) :=
    fun S ↦ piLpRestrict S '' B S
  have hA_ball : ∀ S : Finset ι, A S ⊆ Metric.closedBall 0 R := by
    rintro S _ ⟨x, hxB, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_piLpRestrict_le_sum_abs S x).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      fun _ _ _ ↦ abs_nonneg _).trans hxB.1.2
  have hS_cond : ∀ S ∈ P,
      ((Fintype.card ι - S.card : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤ (ε : ℝ) ^ p.toReal / T := by
    intro S hSP
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hSP).2
    rwa [hScard]
  have hN_exists : ∀ S ∈ P, ∃ N_S : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N_S : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ piLpZeroExtend S '' A S ∧
      IsCover ε (piLpCubeSet S (A S) δ) (N_S : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N_S.card : ℝ) ≤ (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ s := by
    intro S hSP
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hSP).2
    simpa only [hScard] using
      exists_finset_isCover_piLpCubeSet_closedBall_image hp S hR (hA_ball S) hε hT
        (hS_cond S hSP) hδ
  choose N_S hNS_sub hNS_cov hNS_card using fun S : P ↦ hN_exists S.1 S.2
  let N : Finset (PiLp p (fun _ : ι ↦ ℝ)) := P.attach.biUnion fun S ↦ N_S S
  refine ⟨N, ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, Finset.mem_biUnion] at hy
    obtain ⟨⟨S, hSP⟩, -, hyS⟩ := hy
    have hy_ext := hNS_sub ⟨S, hSP⟩ hyS
    obtain ⟨u, ⟨x, hxB, rfl⟩, rfl⟩ := hy_ext
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hSP).2
    rw [mem_effectiveSparseL1Ball_iff]
    refine ⟨?_, ?_⟩
    · have hfilt_sub :
          (Finset.univ.filter fun j ↦
            δ < |piLpZeroExtend S (piLpRestrict S x) j|) ⊆ S := by
        intro j hj
        rw [Finset.mem_filter] at hj
        by_contra hjS
        rw [piLpZeroExtend_apply_notMem S _ hjS, abs_zero] at hj
        linarith [hj.2]
      exact (Finset.card_le_card hfilt_sub).trans (hScard.le.trans (min_le_left _ _))
    · have hsum_eq :
          ∑ j : ι, |piLpZeroExtend S (piLpRestrict S x) j| = ∑ j ∈ S, |x j| := by
        rw [← Finset.sum_add_sum_compl S]
        have hcompl_zero :
            ∑ j ∈ Sᶜ, |piLpZeroExtend S (piLpRestrict S x) j| = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            rw [piLpZeroExtend_apply_notMem S _ (Finset.mem_compl.mp hj), abs_zero]
        have hS_eq : ∑ j ∈ S, |piLpZeroExtend S (piLpRestrict S x) j| = ∑ j ∈ S, |x j| :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [piLpZeroExtend_apply_mem S _ hj, piLpRestrict_apply]
        rw [hS_eq, hcompl_zero, add_zero]
      rw [hsum_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun _ _ _ ↦ abs_nonneg _).trans hxB.1.2
  · intro x hx
    let S₀ : Finset ι := Finset.univ.filter fun j ↦ δ < |x j|
    have hS₀_card : S₀.card ≤ s := le_min hx.1 (Finset.card_le_univ S₀)
    have hs_univ : s ≤ (Finset.univ : Finset ι).card := by
      rw [Finset.card_univ]
      exact min_le_right k (Fintype.card ι)
    obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀_card hs_univ
    have hSP : S ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    have hxB : x ∈ B S := by
      refine ⟨hx, fun j hjS ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact hjS (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩))
    have hx_cube : x ∈ piLpCubeSet S (A S) δ := ⟨⟨x, hxB, rfl⟩, hxB.2⟩
    obtain ⟨y, hyS, hxy⟩ := hNS_cov ⟨S, hSP⟩ hx_cube
    refine ⟨y, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨S, hSP⟩, Finset.mem_attach P _, ?_⟩),
      hxy⟩
    exact Finset.mem_coe.mp hyS
  · set M : ℝ := (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ s
    have hcard_le : (N.card : ℝ) ≤ ∑ S ∈ P.attach, ((N_S S).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : N.card ≤ ∑ S ∈ P.attach, (N_S S).card)
    calc
      (N.card : ℝ) ≤ ∑ S ∈ P.attach, ((N_S S).card : ℝ) := hcard_le
      _ ≤ ∑ _S ∈ P.attach, M := Finset.sum_le_sum fun S _ ↦ hNS_card S
      _ = (P.card : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
      _ = ((Fintype.card ι).choose s : ℝ) * M := by
          rw [Finset.card_powersetCard, Finset.card_univ]

/-- Existence of an internal `ε`-cover for `effectiveSparseL1Ball ι p k δ R` using the
`2 * δ * (T * (Fintype.card ι - s)) ^ (1 / p.toReal) ≤ ε` threshold form. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_of_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {k : ℕ} {δ R T : ℝ} {ε : ℝ≥0} (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ)
    (hR : 0 ≤ R)
    (hcond :
      2 * δ * (T * ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ)) ^ (1 / p.toReal) ≤
        (ε : ℝ)) :
    ∃ N : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ effectiveSparseL1Ball ι p k δ R ∧
      IsCover ε (effectiveSparseL1Ball ι p k δ R) (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        ((Fintype.card ι).choose (min k (Fintype.card ι)) : ℝ) *
          (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ min k (Fintype.card ι) :=
  exists_finset_isCover_effectiveSparseL1Ball hp hε hT hδ hR
    (card_mul_two_mul_rpow_le_of_le (p.toReal_pos_iff_ne_top.mpr hp) hT hδ hcond)

/-- Volumetric covering-number bound for `effectiveSparseL1Ball ι p k δ R` for any `1 ≤ p < ∞`. -/
theorem coveringNumber_effectiveSparseL1Ball_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {k : ℕ} {δ R T : ℝ} {ε : ℝ≥0} (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcond :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤
        (ε : ℝ) ^ p.toReal / T) :
    (coveringNumber ε (effectiveSparseL1Ball ι p k δ R) : ℝ≥0∞) ≤
      ENNReal.ofReal
        (((Fintype.card ι).choose (min k (Fintype.card ι)) : ℝ) *
          (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ min k (Fintype.card ι)) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_effectiveSparseL1Ball (ι := ι) hp hε hT hδ hR hcond
  have hcov_le : (coveringNumber ε (effectiveSparseL1Ball ι p k δ R) : ℝ≥0∞) ≤ (N.card : ℝ≥0∞) := by
    have hnat := hN_cov.coveringNumber_le_encard hN_sub
    rw [Set.encard_coe_eq_coe_finsetCard] at hnat
    exact_mod_cast ENat.toENNReal_le.mpr hnat
  exact hcov_le.trans (by simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hN_card)

/-- Exponential-binomial form of the internal `ε`-cover bound for `effectiveSparseL1Ball`
when `1 ≤ min k (Fintype.card ι)`. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_exp_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {k : ℕ} (hs : 1 ≤ min k (Fintype.card ι)) {δ R T : ℝ} {ε : ℝ≥0}
    (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcond :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ p.toReal ≤
        (ε : ℝ) ^ p.toReal / T) :
    ∃ N : Finset (PiLp p (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ⊆ effectiveSparseL1Ball ι p k δ R ∧
      IsCover ε (effectiveSparseL1Ball ι p k δ R) (N : Set (PiLp p (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        ((Real.exp 1 * (Fintype.card ι : ℝ)) / (min k (Fintype.card ι) : ℝ)) ^
            min k (Fintype.card ι) *
          (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ min k (Fintype.card ι) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_effectiveSparseL1Ball (ι := ι) hp hε hT hδ hR hcond
  refine ⟨N, hN_sub, hN_cov, hN_card.trans ?_⟩
  have h1_nn : 0 ≤ (1 - T⁻¹) ^ (1 / p.toReal) :=
    Real.rpow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hT.le)) _
  have hpow_nn :
      0 ≤ (1 + 2 * R / (((1 - T⁻¹) ^ (1 / p.toReal)) * (ε : ℝ))) ^ min k (Fintype.card ι) :=
    pow_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two hR)
      (mul_nonneg h1_nn ε.coe_nonneg))) _
  have hbinom := choose_le_exp_mul_div_pow (d := Fintype.card ι) hs
  rw [Nat.cast_min] at hbinom
  exact mul_le_mul_of_nonneg_right hbinom hpow_nn

/-- `p = 1` (`PiLp 1`) specialization of `exists_finset_isCover_effectiveSparseL1Ball` without
real powers. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_one {k : ℕ} {δ R T : ℝ} {ε : ℝ≥0}
    (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcond : 2 * δ * T * ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) ≤ (ε : ℝ)) :
    let s : ℕ := min k (Fintype.card ι)
    ∃ N : Finset (PiLp 1 (fun _ : ι ↦ ℝ)),
      (N : Set (PiLp 1 (fun _ : ι ↦ ℝ))) ⊆ effectiveSparseL1Ball ι 1 k δ R ∧
      IsCover ε (effectiveSparseL1Ball ι 1 k δ R) (N : Set (PiLp 1 (fun _ : ι ↦ ℝ))) ∧
      (N.card : ℝ) ≤
        ((Fintype.card ι).choose s : ℝ) * (1 + 2 * R / ((1 - T⁻¹) * (ε : ℝ))) ^ s := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hcond' :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ (1 : ℝ≥0∞).toReal ≤
        (ε : ℝ) ^ (1 : ℝ≥0∞).toReal / T := by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    rw [le_div_iff₀ hT_pos]
    nlinarith [hcond]
  simpa only [ENNReal.toReal_one, div_one, Real.rpow_one] using
    exists_finset_isCover_effectiveSparseL1Ball (ι := ι) (p := 1) ENNReal.one_ne_top
      hε hT hδ hR hcond'

/-- `p = 2` (`EuclideanSpace ℝ ι`) specialization of `exists_finset_isCover_effectiveSparseL1Ball`
expressed using `Real.sqrt` and squares. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_two {k : ℕ} {δ R T : ℝ} {ε : ℝ≥0}
    (hε : 0 < ε) (hT : 1 < T) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hcond :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ 2 ≤ (ε : ℝ) ^ 2 / T) :
    let s : ℕ := min k (Fintype.card ι)
    ∃ N : Finset (EuclideanSpace ℝ ι),
      (N : Set (EuclideanSpace ℝ ι)) ⊆ effectiveSparseL1Ball ι 2 k δ R ∧
      IsCover ε (effectiveSparseL1Ball ι 2 k δ R) (N : Set (EuclideanSpace ℝ ι)) ∧
      (N.card : ℝ) ≤
        ((Fintype.card ι).choose s : ℝ) *
          (1 + 2 * R / (Real.sqrt (1 - T⁻¹) * (ε : ℝ))) ^ s := by
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hcond' :
      ((Fintype.card ι - min k (Fintype.card ι) : ℕ) : ℝ) * (2 * δ) ^ (2 : ℝ≥0∞).toReal ≤
        (ε : ℝ) ^ (2 : ℝ≥0∞).toReal / T := by
    simpa [ENNReal.toReal_ofNat] using hcond
  have hres :=
    exists_finset_isCover_effectiveSparseL1Ball (ι := ι) (p := 2) h2 hε hT hδ hR hcond'
  simpa [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow] using hres

end EffectiveSparseL1BallCovering

/-! ### 5. Concrete nontrivial positive and sharpness witnesses -/

section Witnesses

/-- Concrete positive witness on `Fin 4` with `k = 1`, `R = 2`, `δ = 1 / 12`, `ε = 1`, and
`p = 1`: `effectiveSparseL1Ball (Fin 4) 1 1 (1 / 12) 2` contains a nonzero vector and admits an
internal `1`-cover of cardinality at most `36`. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_witness_fin4 :
    (∃ x ∈ effectiveSparseL1Ball (Fin 4) 1 1 (1 / 12) 2, x ≠ 0) ∧
      ∃ N : Finset (PiLp 1 (fun _ : Fin 4 ↦ ℝ)),
        (N : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ))) ⊆
          effectiveSparseL1Ball (Fin 4) 1 1 (1 / 12) 2 ∧
        IsCover (1 : ℝ≥0) (effectiveSparseL1Ball (Fin 4) 1 1 (1 / 12) 2)
          (N : Set (PiLp 1 (fun _ : Fin 4 ↦ ℝ))) ∧
        N.card ≤ 36 := by
  refine ⟨?_, ?_⟩
  · let x₀ : PiLp 1 (fun _ : Fin 4 ↦ ℝ) := WithLp.toLp 1 ![3 / 2, 1 / 12, 1 / 12, 1 / 12]
    refine ⟨x₀, ?_, ?_⟩
    · rw [mem_effectiveSparseL1Ball_iff]
      have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ (1 / 12 : ℝ) < |x₀ j|) = {0} := by
        ext j
        fin_cases j <;> simp [x₀]; norm_num
      have hsum : ∑ j : Fin 4, |x₀ j| = 7 / 4 := by
        rw [Fin.sum_univ_four]
        simp [x₀]
        norm_num
      exact ⟨by rw [hfilt, Finset.card_singleton], by linarith⟩
    · intro h0
      have hval := congrArg (fun x : PiLp 1 (fun _ : Fin 4 ↦ ℝ) ↦ x 0) h0
      simp [x₀] at hval
  · obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      exists_finset_isCover_effectiveSparseL1Ball_one (ι := Fin 4) (k := 1)
        (δ := 1 / 12) (R := 2) (T := 2) (ε := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [Fintype.card_fin]; norm_num)
    refine ⟨N, hN_sub, hN_cov, ?_⟩
    have hbound : (N.card : ℝ) ≤ 36 := by
      have hcalc : ((Fintype.card (Fin 4)).choose (min 1 (Fintype.card (Fin 4))) : ℝ) *
          (1 + 2 * (2 : ℝ) / ((1 - (2 : ℝ)⁻¹) * ((1 : ℝ≥0) : ℝ))) ^
            min 1 (Fintype.card (Fin 4)) = 36 := by
        simp [Fintype.card_fin]
        norm_num
      linarith [hN_card]
    exact_mod_cast hbound

/-- Concrete positive witness on `Fin 4` in `EuclideanSpace ℝ (Fin 4)` (`p = 2`) with `k = 1`,
`R = 2`, `δ = 1 / 6`, and `ε = 1`. -/
theorem exists_finset_isCover_effectiveSparseL1Ball_two_witness_fin4 :
    (∃ x ∈ effectiveSparseL1Ball (Fin 4) 2 1 (1 / 6) 2, x ≠ 0) ∧
      ∃ N : Finset (EuclideanSpace ℝ (Fin 4)),
        (N : Set (EuclideanSpace ℝ (Fin 4))) ⊆
          effectiveSparseL1Ball (Fin 4) 2 1 (1 / 6) 2 ∧
        IsCover (1 : ℝ≥0) (effectiveSparseL1Ball (Fin 4) 2 1 (1 / 6) 2)
          (N : Set (EuclideanSpace ℝ (Fin 4))) ∧
        (N.card : ℝ) ≤ 4 * (1 + 4 / Real.sqrt (1 / 2)) := by
  refine ⟨?_, ?_⟩
  · let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1 / 6, 1 / 6, 1 / 6]
    refine ⟨x₀, ?_, ?_⟩
    · rw [mem_effectiveSparseL1Ball_iff]
      have hfilt : (Finset.univ.filter fun j : Fin 4 ↦ (1 / 6 : ℝ) < |x₀ j|) = {0} := by
        ext j
        fin_cases j <;> simp [x₀]; norm_num
      have hsum : ∑ j : Fin 4, |x₀ j| = 3 / 2 := by
        rw [Fin.sum_univ_four]
        simp [x₀]
        norm_num
      exact ⟨by rw [hfilt, Finset.card_singleton], by linarith⟩
    · intro h0
      have hval := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0) h0
      simp [x₀] at hval
  · obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
      exists_finset_isCover_effectiveSparseL1Ball_two (ι := Fin 4) (k := 1)
        (δ := 1 / 6) (R := 2) (T := 2) (ε := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by simp [Fintype.card_fin]; norm_num)
    refine ⟨N, hN_sub, hN_cov, ?_⟩
    have hcalc : ((Fintype.card (Fin 4)).choose (min 1 (Fintype.card (Fin 4))) : ℝ) *
        (1 + 2 * (2 : ℝ) / (Real.sqrt (1 - (2 : ℝ)⁻¹) * ((1 : ℝ≥0) : ℝ))) ^
          min 1 (Fintype.card (Fin 4)) = 4 * (1 + 4 / Real.sqrt (1 / 2)) := by
      simp [Fintype.card_fin]
      norm_num
    linarith [hN_card]

/-- Sharpness witness for the `δ` vs `ε` threshold in the product-cube sandwich: on `Fin 2`
with `S = {0}` and `A = {0}`, `[0, 0] × [-δ, δ]` (`piLpCubeSet {0} {0} δ`) has
`packingNumber ε A = 1`, while whenever `(ε : ℝ) < 2 * δ` (in particular whenever `ε < δ`),
`2 ≤ packingNumber ε (piLpCubeSet {0} {0} δ)`. -/
theorem packingNumber_piLpCubeSet_sharpness_witness {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {δ : ℝ} (hδ : 0 ≤ δ) {ε : ℝ≥0} (hε : (ε : ℝ) < 2 * δ) :
    let S : Finset (Fin 2) := {0}
    let A : Set (PiLp p (fun _ : S ↦ ℝ)) := {0}
    packingNumber ε A = 1 ∧ 2 ≤ packingNumber ε (piLpCubeSet S A δ) := by
  intro S A
  refine ⟨packingNumber_singleton ε 0, ?_⟩
  have hδ_pos : 0 < δ := by linarith [ε.coe_nonneg]
  let x₀ : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p ![0, -δ]
  let x₁ : PiLp p (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp p ![0, δ]
  have hx₀_mem : x₀ ∈ piLpCubeSet S A δ := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · ext ⟨j, hj⟩
      have hj0 : j = 0 := Finset.mem_singleton.mp hj
      subst hj0
      simp [x₀]
    · fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · simp [x₀, abs_of_nonneg hδ]
  have hx₁_mem : x₁ ∈ piLpCubeSet S A δ := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · ext ⟨j, hj⟩
      have hj0 : j = 0 := Finset.mem_singleton.mp hj
      subst hj0
      simp [x₁]
    · fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · simp [x₁, abs_of_nonneg hδ]
  have hne : x₀ ≠ x₁ := by
    intro h
    have h1 := congrArg (fun x : PiLp p (fun _ : Fin 2 ↦ ℝ) ↦ x 1) h
    simp [x₀, x₁] at h1
    linarith
  have hdist : dist x₀ x₁ = 2 * δ := by
    have hp0 : 0 < p.toReal := p.toReal_pos_iff_ne_top.mpr hp
    rw [dist_eq_norm]
    have hsum : ‖x₀ - x₁‖ ^ p.toReal = (2 * δ) ^ p.toReal := by
      have hnn : 0 ≤ ∑ j : Fin 2, ‖(x₀ - x₁) j‖ ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [PiLp.norm_eq_sum hp0, one_div, Real.rpow_inv_rpow hnn hp0.ne', Fin.sum_univ_two]
      have h0 : ‖(x₀ - x₁) 0‖ = 0 := by simp [x₀, x₁]
      have h1 : ‖(x₀ - x₁) 1‖ = 2 * δ := by
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        simp only [x₀, x₁, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [show -δ - δ = -(2 * δ) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [h0, Real.zero_rpow hp0.ne', zero_add, h1]
    exact (Real.rpow_left_inj (norm_nonneg _) (by positivity) hp0.ne').mp hsum
  have hpair_sep : IsSeparated ε ({x₀, x₁} : Set (PiLp p (fun _ : Fin 2 ↦ ℝ))) := by
    intro u hu v hv huv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · rw [edist_dist, hdist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hε
    · rw [edist_dist, dist_comm, hdist, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact hε
    · exact absurd rfl huv
  have hsub : ({x₀, x₁} : Set (PiLp p (fun _ : Fin 2 ↦ ℝ))) ⊆ piLpCubeSet S A δ := by
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> assumption
  have hencard : ({x₀, x₁} : Set (PiLp p (fun _ : Fin 2 ↦ ℝ))).encard = 2 := by
    rw [Set.encard_pair hne]
  exact hencard.symm.trans_le (hpair_sep.encard_le_packingNumber hsub)

end Witnesses

end ProbabilityTheory
