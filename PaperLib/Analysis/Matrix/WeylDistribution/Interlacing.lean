/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.WeylDistribution.Defs

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Attainment
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Perturbation Invariance and Cauchy Interlacing for Weyl Distributions

Perturbation invariance of Weyl singular-value and Hermitian eigenvalue distributions under
zero-distributed differences, quantitative Lipschitz-splitting perturbation bounds, and Cauchy
interlacing inequalities for eigenvalues and singular values of isometric compressions
`Pᴴ * X * P` and `P₁ᴴ * X * P₂` (`Pᴴ * P = 1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Perturbation invariance**:
  `PaperLib.Matrix.abs_weylSingularValueAvg_sub_le_of_lipschitz_splitting`,
  `PaperLib.Matrix.abs_weylEigenvalueAvg_sub_le_of_isHermitian_lipschitz_splitting`,
  `PaperLib.Matrix.isWeylSingularValueDist_iff_of_isWeylZeroDistributed_sub`,
  `PaperLib.Matrix.isWeylEigenvalueDist_iff_of_isWeylZeroDistributed_sub`.
- **Isometric compression Cauchy interlacing**:
  `PaperLib.Matrix.IsHermitian.conjTranspose_mul_self_mul`,
  `PaperLib.Matrix.card_le_of_conjTranspose_mul_eq_one`,
  `PaperLib.Matrix.IsHermitian.eigenvalues₀_compression_le`,
  `PaperLib.Matrix.IsHermitian.le_eigenvalues₀_compression`,
  `PaperLib.Matrix.singularValues_toEuclideanLin_compression_le`,
  `PaperLib.Matrix.le_singularValues_toEuclideanLin_compression`.

## References

- R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  `doi:10.1017/cbo9780511840371`.
- R. Bhatia, *Matrix Analysis*, Springer, 1997, `doi:10.1007/978-1-4612-0653-8`.
- C. Garoni and S. Serra-Capizzano, *Generalized Locally Toeplitz Sequences: Theory and
  Applications*, Springer, 2017, `doi:10.1007/978-3-319-53679-8`.
- R. C. Thompson, *Principal submatrices IX: Interlacing inequalities for singular values of
  submatrices*, Linear Algebra Appl., 1972, `doi:10.1016/0024-3795(72)90013-4`.
- K. Fan, *On a Theorem of Weyl Concerning Eigenvalues of Linear Transformations I*, Proc. Natl.
  Acad. Sci. U.S.A., 1949, `doi:10.1073/pnas.35.11.652`.
- H. Weyl, *Inequalities between the Two Kinds of Eigenvalues of a Linear Transformation*,
  Proc. Natl. Acad. Sci. U.S.A. **35** (1949), no. 7, 408–411, `doi:10.1073/pnas.35.7.408`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Topology _root_.Matrix
open scoped BigOperators Matrix InnerProductSpace

namespace PaperLib.Matrix

/-! ### Private Helpers -/

section Helpers

open scoped Matrix.Norms.L2Operator

private def toRectCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
  LinearMap.toContinuousLinearMap A.toEuclideanLin

private lemma singularValues_toRectCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (i : ℕ) :
    ((toRectCLM A).singularValue i : ℝ) = (toEuclideanLin A).singularValues i := by
  simpa [toRectCLM] using
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues (toRectCLM A) i

private lemma singularValues_add_index_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℂ) (i j : ℕ) :
    (toEuclideanLin (A + B)).singularValues (i + j) ≤
      (toEuclideanLin A).singularValues i + (toEuclideanLin B).singularValues j := by
  have hadd : toRectCLM (A + B) = toRectCLM A + toRectCLM B := by ext x; simp [toRectCLM]
  have h : ((toRectCLM (A + B)).singularValue (i + j) : ℝ) ≤
      ((toRectCLM A).singularValue i : ℝ) + ((toRectCLM B).singularValue j : ℝ) := by
    exact_mod_cast hadd ▸ (toRectCLM A).singularValue_add_index_le (toRectCLM B) i j
  simpa only [singularValues_toRectCLM] using h

private lemma singularValues_add_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A R : Matrix m n ℂ) (i : ℕ) :
    (toEuclideanLin (A + R)).singularValues (i + R.rank) ≤
      (toEuclideanLin A).singularValues i := by
  have hrk : (toRectCLM R).rank = (R.rank : Cardinal) := by
    change Module.rank ℂ (LinearMap.range R.toEuclideanLin) = (R.rank : Cardinal)
    rw [rank_eq_finrank_range_toEuclideanLin, Module.finrank_eq_rank]
  have h0 : (toEuclideanLin R).singularValues R.rank = 0 := by
    rw [← singularValues_toRectCLM,
      ContinuousLinearMap.singularValue_eq_zero_of_rank_le (le_of_eq hrk), NNReal.coe_zero]
  simpa [h0] using singularValues_add_index_le A R i R.rank

private lemma abs_singularValues_sub_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n ℂ) (i : ℕ) :
    |(toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues i| ≤ ‖A - B‖ := by
  have h0 : ∀ X : Matrix m n ℂ, (toEuclideanLin X).singularValues 0 = ‖X‖ := fun X ↦ by
    rw [← singularValues_toRectCLM, ContinuousLinearMap.singularValue_zero,
      _root_.Matrix.l2_opNorm_def]
    rfl
  have h1 := singularValues_add_index_le B (A - B) i 0
  have h2 := singularValues_add_index_le A (B - A) i 0
  rw [add_sub_cancel, add_zero, h0] at h1; rw [add_sub_cancel, add_zero, h0, norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_sub_shift_le_of_antitone (τ : ℕ → ℝ) {M : ℝ}
    (hτ0 : ∀ j, 0 ≤ τ j) (hτM : ∀ j, τ j ≤ M) (d r : ℕ) :
    ∑ j ∈ Finset.range (d - r), (τ j - τ (j + r)) ≤ (r : ℝ) * M := by
  by_cases hrd : d ≤ r
  · have : 0 ≤ M := (hτ0 0).trans (hτM 0)
    rw [Nat.sub_eq_zero_of_le hrd, Finset.range_zero, Finset.sum_empty]; positivity
  · push Not at hrd
    have h1 := Finset.sum_range_add_sum_Ico τ (Nat.sub_le d r)
    have h2 := Finset.sum_range_add_sum_Ico τ hrd.le
    have hshift : ∑ j ∈ Finset.range (d - r), τ (j + r) = ∑ j ∈ Finset.Ico r d, τ j :=
      Finset.sum_bij (fun j _ ↦ j + r)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun b hb ↦ ⟨b - r, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hb; omega),
          by have := Finset.mem_Ico.mp hb; omega⟩) (fun _ _ ↦ rfl)
    have htail : 0 ≤ ∑ j ∈ Finset.Ico (d - r) d, τ j := Finset.sum_nonneg fun j _ ↦ hτ0 j
    have hhead : ∑ j ∈ Finset.range r, τ j ≤ (r : ℝ) * M :=
      (Finset.sum_le_sum fun j _ ↦ hτM j).trans_eq (by simp [nsmul_eq_mul])
    rw [Finset.sum_sub_distrib, hshift]; linarith

private lemma abs_sum_lip_sub_le_of_shift {f₁ f₂ τ₁ τ₂ : ℕ → ℝ} {B L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (d r : ℕ)
    (hτ₁0 : ∀ j, 0 ≤ τ₁ j) (hτ₁B : ∀ j, τ₁ j ≤ B) (hτ₁a : Antitone τ₁)
    (hτ₂0 : ∀ j, 0 ≤ τ₂ j) (hτ₂B : ∀ j, τ₂ j ≤ B) (hτ₂a : Antitone τ₂)
    (hτ₁s : ∀ j, τ₁ (j + r) ≤ τ₂ j) (hτ₂s : ∀ j, τ₂ (j + r) ≤ τ₁ j)
    (hlip : ∀ j < d, |f₁ j - f₂ j| ≤ L * |τ₁ j - τ₂ j|)
    (hbdd : ∀ j < d, |f₁ j - f₂ j| ≤ 2 * C) :
    |∑ j ∈ Finset.range d, (f₁ j - f₂ j)| ≤ 2 * (L * B + C) * (r : ℝ) := by
  have hhead : |∑ j ∈ Finset.range (d - r), (f₁ j - f₂ j)| ≤ 2 * L * (r : ℝ) * B := by
    have hsum : ∑ j ∈ Finset.range (d - r), |f₁ j - f₂ j| ≤
        ∑ j ∈ Finset.range (d - r), L * |τ₁ j - τ₂ j| :=
      Finset.sum_le_sum fun j hj ↦ hlip j (by have := Finset.mem_range.mp hj; omega)
    have hτsum : ∑ j ∈ Finset.range (d - r), |τ₁ j - τ₂ j| ≤ 2 * (r : ℝ) * B := by
      have hs1 := sum_sub_shift_le_of_antitone τ₁ hτ₁0 hτ₁B d r
      have hs2 := sum_sub_shift_le_of_antitone τ₂ hτ₂0 hτ₂B d r
      have hsub := Finset.sum_le_sum (f := fun j ↦ |τ₁ j - τ₂ j|)
        (g := fun j ↦ (τ₁ j - τ₁ (j + r)) + (τ₂ j - τ₂ (j + r)))
        (s := Finset.range (d - r)) fun j _ ↦ by
          have ha := hτ₁a (Nat.le_add_right j r); have hb := hτ₂a (Nat.le_add_right j r)
          exact abs_le.mpr ⟨by linarith [hτ₂s j], by linarith [hτ₁s j]⟩
      rw [Finset.sum_add_distrib] at hsub; linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
    rw [← Finset.mul_sum]; nlinarith
  have htail : |∑ j ∈ Finset.Ico (d - r) d, (f₁ j - f₂ j)| ≤ 2 * C * (r : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj ↦ hbdd j (Finset.mem_Ico.mp hj).2).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hle : ((d - (d - r) : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : d - (d - r) ≤ r)
    nlinarith
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le d r)]
  exact (abs_add_le _ _).trans (by linarith)

private def realClamp (R₀ t : ℝ) : ℝ := max (-R₀) (min t R₀)

private lemma realClamp_mono (R₀ : ℝ) : Monotone (realClamp R₀) := fun _ _ h ↦
  max_le_max_left (-R₀) (min_le_min_right R₀ h)

private lemma le_realClamp (R₀ t : ℝ) : -R₀ ≤ realClamp R₀ t := le_max_left _ _

private lemma realClamp_le {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (t : ℝ) : realClamp R₀ t ≤ R₀ :=
  max_le (by linarith) (min_le_right _ _)

private lemma eq_realClamp_of_support {G : ℂ → ℝ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hGsupp : ∀ z : ℂ, R₀ ≤ ‖z‖ → G z = 0) (t : ℝ) : G (t : ℂ) = G (realClamp R₀ t : ℂ) := by
  dsimp only [realClamp]
  have hnorm : ∀ u : ℝ, ‖(u : ℂ)‖ = |u| := fun u ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
  rcases le_total t R₀ with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-R₀) t with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, hGsupp _ (by rw [hnorm]; exact le_abs.mpr (Or.inr (by linarith))),
        hGsupp _ (by rw [hnorm, abs_neg, abs_of_nonneg hR₀])]
  · rw [min_eq_right h1, max_eq_right (by linarith),
      hGsupp _ (by rw [hnorm, abs_of_nonneg (hR₀.trans h1)]; exact h1),
      hGsupp _ (by rw [hnorm, abs_of_nonneg hR₀])]

private lemma exists_abs_le_of_compactSupport {E : Type*} [TopologicalSpace E] {F : E → ℝ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |F x| ≤ C := by
  rcases Set.eq_empty_or_nonempty (Set.range F) with hne | _
  · exact ⟨0, le_rfl, fun x ↦ absurd ⟨x, rfl⟩ (hne ▸ Set.notMem_empty (F x))⟩
  · obtain ⟨C₁, hC₁⟩ := (hFs.isCompact_range hFc).bddAbove
    obtain ⟨C₂, hC₂⟩ := (hFs.isCompact_range hFc).bddBelow
    refine ⟨max 0 (max C₁ (-C₂)), le_max_left _ _, fun x ↦ abs_le.mpr
      ⟨neg_le.mp (((neg_le_neg (hC₂ ⟨x, rfl⟩)).trans (le_max_right _ _)).trans
        (le_max_right _ _)), (hC₁ ⟨x, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))⟩⟩

private lemma exists_lipschitz_approx_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {F : E → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : E → ℝ) (L C R : ℝ), 0 ≤ L ∧ 0 ≤ C ∧ 0 ≤ R ∧
      (∀ x y : E, |G x - G y| ≤ L * dist x y) ∧ (∀ x : E, |G x| ≤ C) ∧
      (∀ x : E, R ≤ ‖x‖ → G x = 0) ∧ (∀ x : E, |G x - F x| ≤ ε) := by
  have hne : Nonempty E := ⟨0⟩
  obtain ⟨R₀, hR₀⟩ := hFs.isCompact.isBounded.subset_closedBall (0 : E)
  set R₁ := max R₀ 0
  have hsupp : ∀ x : E, R₁ < ‖x‖ → F x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hb := hR₀ hmem; rw [Metric.mem_closedBall, dist_zero_right] at hb
      exact not_lt.mpr (hb.trans (le_max_left R₀ 0)) hx
  obtain ⟨C₀, _, hFC₀⟩ := exists_abs_le_of_compactSupport hFc hFs
  obtain ⟨δ, hδ, hF_near⟩ :=
    Metric.uniformContinuous_iff.mp (hFs.uniformContinuous_of_continuous hFc) ε hε
  set L₀ := (2 * C₀ + 1) / δ + C₀ + ε
  have hL₀ : 0 < L₀ := by positivity
  let G_raw : E → ℝ := fun x ↦ ⨅ y : E, (F y + L₀ * dist x y)
  have hbdd : ∀ x : E, BddBelow (Set.range fun y : E ↦ F y + L₀ * dist x y) := fun x ↦
    ⟨-C₀, by rintro _ ⟨y, rfl⟩; have := (abs_le.mp (hFC₀ y)).1
             have := mul_nonneg hL₀.le (dist_nonneg (x := x) (y := y)); linarith⟩
  have hG_le_F : ∀ x : E, G_raw x ≤ F x := fun x ↦ by simpa [G_raw] using ciInf_le (hbdd x) x
  have hF_sub_le_G : ∀ x : E, F x - ε ≤ G_raw x := fun x ↦ le_ciInf fun y ↦ by
    by_cases hxy : dist x y < δ
    · have := (abs_lt.mp (by simpa [Real.dist_eq] using hF_near hxy)).2
      have := mul_nonneg hL₀.le (dist_nonneg (x := x) (y := y)); linarith
    · push Not at hxy
      have h1 : 2 * C₀ + 1 ≤ L₀ * dist x y := by
        have hLδ : 2 * C₀ + 1 ≤ L₀ * δ := by
          have hdiv : (2 * C₀ + 1) / δ ≤ L₀ := by dsimp only [L₀]; linarith
          exact (div_le_iff₀ hδ).mp hdiv
        exact hLδ.trans (mul_le_mul_of_nonneg_left hxy hL₀.le)
      have h2 := (abs_le.mp ((abs_sub (F x) (F y)).trans (add_le_add (hFC₀ x) (hFC₀ y)))).2
      linarith
  have hG_lip : ∀ x₁ x₂ : E, |G_raw x₁ - G_raw x₂| ≤ L₀ * dist x₁ x₂ := fun x₁ x₂ ↦ by
    have h1 : ∀ u v : E, G_raw u - G_raw v ≤ L₀ * dist u v := fun u v ↦
      sub_le_iff_le_add.mpr (by
        rw [add_comm, ← sub_le_iff_le_add]
        refine le_ciInf fun y ↦ sub_le_iff_le_add.mpr (ciInf_le_of_le (hbdd u) y ?_)
        have := mul_le_mul_of_nonneg_left (dist_triangle u v y) hL₀.le; linarith)
    have h2 := h1 x₂ x₁; rw [dist_comm] at h2; exact abs_le.mpr ⟨by linarith, h1 x₁ x₂⟩
  let B : E → ℝ := fun x ↦ L₀ * max 0 (R₁ + 1 - ‖x‖)
  have hB0 : ∀ x : E, 0 ≤ B x := fun _ ↦ mul_nonneg hL₀.le (le_max_left _ _)
  have hB_lip : ∀ x₁ x₂ : E, |B x₁ - B x₂| ≤ L₀ * dist x₁ x₂ := fun x₁ x₂ ↦ by
    dsimp only [B]; rw [← mul_sub, abs_mul, abs_of_pos hL₀]
    refine mul_le_mul_of_nonneg_left ?_ hL₀.le
    rcases le_total 0 (R₁ + 1 - ‖x₁‖) with h1 | h1 <;>
      rcases le_total 0 (R₁ + 1 - ‖x₂‖) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2,
        show R₁ + 1 - ‖x₁‖ - (R₁ + 1 - ‖x₂‖) = ‖x₂‖ - ‖x₁‖ by ring]
      exact (abs_norm_sub_norm_le x₂ x₁).trans_eq (dist_comm x₂ x₁ ▸ dist_eq_norm x₂ x₁).symm
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1]
      have hle : R₁ + 1 - ‖x₁‖ ≤ ‖x₂‖ - ‖x₁‖ := by linarith
      exact hle.trans ((le_abs_self _).trans ((abs_norm_sub_norm_le x₂ x₁).trans_eq
        (dist_comm x₂ x₁ ▸ dist_eq_norm x₂ x₁).symm))
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2]
      have hle : R₁ + 1 - ‖x₂‖ ≤ ‖x₁‖ - ‖x₂‖ := by linarith
      exact hle.trans ((le_abs_self _).trans ((abs_norm_sub_norm_le x₁ x₂).trans_eq
        (dist_eq_norm x₁ x₂).symm))
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact dist_nonneg
  let G : E → ℝ := fun x ↦ realClamp (B x) (G_raw x)
  refine ⟨G, L₀, L₀ * (R₁ + 1), R₁ + 1, hL₀.le, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂
    have h1 : ∀ u v : E, G u - G v ≤ L₀ * dist u v := fun u v ↦ by
      have hGu := (abs_le.mp (hG_lip u v)).2; have hBu := (abs_le.mp (hB_lip u v)).2
      have hBv := (abs_le.mp (hB_lip v u)).2; rw [dist_comm] at hBv
      dsimp only [G, realClamp]
      refine sub_le_iff_le_add.mpr (max_le
        (by linarith [le_max_left (-B v) (min (G_raw v) (B v))]) ?_)
      have hmin : min (G_raw u) (B u) ≤ min (G_raw v) (B v) + L₀ * dist u v := by
        rcases le_total (G_raw v) (B v) with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
      linarith [le_max_right (-B v) (min (G_raw v) (B v))]
    have h2 := h1 x₂ x₁; rw [dist_comm] at h2; exact abs_le.mpr ⟨by linarith, h1 x₁ x₂⟩
  · intro x; refine abs_le.mpr ⟨?_, ?_⟩
    · have : -B x ≤ G x := le_realClamp (B x) (G_raw x)
      have hBx : B x ≤ L₀ * (R₁ + 1) := mul_le_mul_of_nonneg_left
        (max_le (by positivity) (by linarith [norm_nonneg x])) hL₀.le
      linarith
    · exact (realClamp_le (hB0 x) (G_raw x)).trans (mul_le_mul_of_nonneg_left
        (max_le (by positivity) (by linarith [norm_nonneg x])) hL₀.le)
  · intro x hx
    have hBx : B x = 0 := by dsimp only [B]; rw [max_eq_left (by linarith), mul_zero]
    dsimp only [G, realClamp]; rw [hBx, neg_zero]
    rcases le_total (G_raw x) 0 with h | h
    · rw [min_eq_left h, max_eq_left h]
    · rw [min_eq_right h, max_self 0]
  · intro x
    by_cases hx : ‖x‖ ≤ R₁
    · have hBx : C₀ + ε ≤ B x := by
        have h1 : 1 ≤ max 0 (R₁ + 1 - ‖x‖) := le_max_of_le_right (by linarith)
        have hL1 : C₀ + ε ≤ L₀ := by
          have : 0 ≤ (2 * C₀ + 1) / δ := by positivity
          dsimp only [L₀]; linarith
        exact hL1.trans ((mul_one L₀).symm.trans_le (mul_le_mul_of_nonneg_left h1 hL₀.le))
      have hGx_eq : G x = G_raw x := by
        have hb : |G_raw x| ≤ C₀ + ε := abs_le.mpr
          ⟨by linarith [hF_sub_le_G x, (abs_le.mp (hFC₀ x)).1],
           by linarith [hG_le_F x, (abs_le.mp (hFC₀ x)).2]⟩
        dsimp only [G, realClamp]
        rw [min_eq_left ((abs_le.mp hb).2.trans hBx),
          max_eq_right (by linarith [(abs_le.mp hb).1])]
      rw [hGx_eq]; exact abs_le.mpr ⟨by linarith [hF_sub_le_G x], by linarith [hG_le_F x]⟩
    · push Not at hx; rw [hsupp x hx, sub_zero]
      have hFx := hsupp x hx
      have hb : |G_raw x| ≤ ε := abs_le.mpr ⟨by linarith [hF_sub_le_G x], by linarith [hG_le_F x]⟩
      dsimp only [G, realClamp]
      exact abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [(abs_le.mp hb).1])
        (by linarith [hB0 x])), max_le (by linarith [hB0 x])
        ((min_le_left _ _).trans (abs_le.mp hb).2)⟩

private lemma tendsto_avg_sub_of_lipschitz_approx {E : Type*} [NormedAddCommGroup E]
    (avgX avgY : (E → ℝ) → ℕ → ℝ)
    (hlinX : ∀ F G k, avgX (F - G) k = avgX F k - avgX G k)
    (hlinY : ∀ F G k, avgY (F - G) k = avgY F k - avgY G k)
    (hbddX : ∀ (H : E → ℝ) (ε : ℝ), 0 < ε → (∀ x, |H x| ≤ ε) → ∀ k, |avgX H k| ≤ ε)
    (hbddY : ∀ (H : E → ℝ) (ε : ℝ), 0 < ε → (∀ x, |H x| ≤ ε) → ∀ k, |avgY H k| ≤ ε)
    (happrox : ∀ (G : E → ℝ) (L C R : ℝ), 0 ≤ L → 0 ≤ C → 0 ≤ R →
      (∀ x y : E, |G x - G y| ≤ L * dist x y) → (∀ x : E, |G x| ≤ C) →
      (∀ x : E, R ≤ ‖x‖ → G x = 0) → Tendsto (fun k ↦ |avgX G k - avgY G k|) atTop (𝓝 0))
    {F : E → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F) :
    Tendsto (fun k ↦ avgX F k - avgY F k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨G, L, C, R₀, hL, hC, hR₀, hGlip, hGbdd, hGsupp, hGF⟩ :=
    exists_lipschitz_approx_of_hasCompactSupport hFc hFs (by linarith : 0 < η / 4)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (happrox G L C R₀ hL hC hR₀ hGlip hGbdd hGsupp)
    (η / 2) (half_pos hη)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hXYG := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hXYG
  have hXF : |avgX F k - avgX G k| ≤ η / 4 := by
    rw [← hlinX]; exact hbddX (F - G) (η / 4) (by linarith) (fun x ↦ by
      simpa [Pi.sub_apply, abs_sub_comm] using hGF x) k
  have hYF : |avgY G k - avgY F k| ≤ η / 4 := by
    rw [← hlinY]; exact hbddY (G - F) (η / 4) (by linarith) (fun x ↦ by
      simpa [Pi.sub_apply] using hGF x) k
  rw [Real.dist_eq, sub_zero]
  have htri : |avgX F k - avgY F k| ≤
      |avgX F k - avgX G k| + (|avgX G k - avgY G k| + |avgY G k - avgY F k|) :=
    (by ring_nf : |avgX F k - avgY F k| =
      |(avgX F k - avgX G k) + ((avgX G k - avgY G k) + (avgY G k - avgY F k))|).trans_le
      ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _))
  linarith

private def isometryOfConjTransposeMulEqOne {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {P : Matrix n m ℂ} (hP : Pᴴ * P = 1) :
    EuclideanSpace ℂ m →ₗᵢ[ℂ] EuclideanSpace ℂ n :=
  P.toEuclideanLin.isometryOfInner fun x y ↦ by
    have hadj : LinearMap.adjoint P.toEuclideanLin = Pᴴ.toEuclideanLin :=
      (toEuclideanLin_conjTranspose_eq_adjoint P).symm
    have hmul : Pᴴ.toEuclideanLin (P.toEuclideanLin x) = (Pᴴ * P).toEuclideanLin x := by
      ext i; simp [mulVec_mulVec]
    have hone : (1 : Matrix m m ℂ).toEuclideanLin x = x := by ext i; simp
    calc ⟪P.toEuclideanLin x, P.toEuclideanLin y⟫_ℂ
        = ⟪(LinearMap.adjoint P.toEuclideanLin) (P.toEuclideanLin x), y⟫_ℂ :=
            (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(Pᴴ * P).toEuclideanLin x, y⟫_ℂ := by rw [hadj, hmul]
      _ = ⟪x, y⟫_ℂ := by rw [hP, hone]

private lemma singularValues_shift_le_adjoint_isometry_comp {E F F₀ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    (A : E →ₗ[ℂ] F) (ι : F₀ →ₗᵢ[ℂ] F) (k : ℕ) :
    A.singularValues (k + (Module.finrank ℂ F - Module.finrank ℂ F₀)) ≤
      ((LinearMap.adjoint ι.toLinearMap) ∘ₗ A).singularValues k := by
  by_cases hk : k < Module.finrank ℂ F₀
  · have hdim : Module.finrank ℂ F₀ ≤ Module.finrank ℂ F :=
      ι.toLinearMap.finrank_le_finrank_of_injective ι.injective
    have hkF : k + (Module.finrank ℂ F - Module.finrank ℂ F₀) < Module.finrank ℂ F := by omega
    let C : F₀ →ₗ[ℂ] E := (LinearMap.adjoint A) ∘ₗ ι.toLinearMap
    have hC_adj : LinearMap.adjoint C = (LinearMap.adjoint ι.toLinearMap) ∘ₗ A := by
      simp [C, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    have hST : ∀ x : F₀, ⟪((LinearMap.adjoint C) ∘ₗ C) x, x⟫_ℂ =
        ⟪(A ∘ₗ LinearMap.adjoint A) (ι x), ι x⟫_ℂ := fun x ↦ by
      rw [hC_adj, LinearMap.comp_assoc]
      simp only [LinearMap.coe_comp, Function.comp_apply]
      exact LinearMap.adjoint_inner_left _ _ _
    have heig := (A.isSymmetric_self_comp_adjoint).eigenvalues_le_eigenvalues_of_isometry'
      (C.isSymmetric_adjoint_comp_self) rfl rfl ι hST hdim ⟨k, hk⟩
    have hsq : A.singularValues (k + (Module.finrank ℂ F - Module.finrank ℂ F₀)) ^ 2 ≤
        C.singularValues k ^ 2 := by
      rw [A.sq_singularValues_eq_eigenvalues_self_comp_adjoint rfl hkF,
        C.sq_singularValues_fin rfl (i := ⟨k, hk⟩)]
      convert heig using 2
      exact Fin.ext rfl
    have hle : A.singularValues (k + (Module.finrank ℂ F - Module.finrank ℂ F₀)) ≤
        C.singularValues k := by
      nlinarith [A.singularValues_nonneg (k + (Module.finrank ℂ F - Module.finrank ℂ F₀)),
        C.singularValues_nonneg k]
    rwa [← LinearMap.singularValues_adjoint C, hC_adj] at hle
  · push Not at hk
    rw [LinearMap.singularValues_of_finrank_le_right A (by omega)]
    exact LinearMap.singularValues_nonneg _ k

private lemma isWeylSingularValueDist_iff_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {m n m' n' : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (m' k)] [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s t : ℕ} {X : ∀ k, Matrix (m k) (n k) ℂ} {Y : ∀ k, Matrix (m' k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α} {f : α → Matrix (Fin s) (Fin t) ℂ}
    (hdim : Tendsto (fun k ↦ min (Fintype.card (m k)) (Fintype.card (n k))) atTop atTop ↔
      Tendsto (fun k ↦ min (Fintype.card (m' k)) (Fintype.card (n' k))) atTop atTop)
    (havg : ∀ {F : ℝ → ℝ}, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylSingularValueAvg (X k) F - weylSingularValueAvg (Y k) F)
        atTop (𝓝 0)) :
    IsWeylSingularValueDist X μ Ω f ↔ IsWeylSingularValueDist Y μ Ω f :=
  ⟨fun hX ↦ ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hdim.mp hX.2.2.2.2.1, hX.2.2.2.2.2.1,
      fun F hFc hFs ↦ by
        simpa only [sub_zero, sub_sub_cancel] using (hX.2.2.2.2.2.2 F hFc hFs).sub (havg hFc hFs)⟩,
   fun hY ↦ ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hdim.mpr hY.2.2.2.2.1, hY.2.2.2.2.2.1,
      fun F hFc hFs ↦ by
        simpa only [add_zero, add_sub_cancel] using (hY.2.2.2.2.2.2 F hFc hFs).add (havg hFc hFs)⟩⟩

private lemma isWeylEigenvalueDist_iff_of_tendsto_sub {α : Type*} [MeasurableSpace α]
    {n n' : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    [∀ k, Fintype (n' k)] [∀ k, DecidableEq (n' k)]
    {s : ℕ} {X : ∀ k, Matrix (n k) (n k) ℂ} {Y : ∀ k, Matrix (n' k) (n' k) ℂ}
    {μ : Measure α} {Ω : Set α} {f : α → Matrix (Fin s) (Fin s) ℂ}
    (hdim : Tendsto (fun k ↦ Fintype.card (n k)) atTop atTop ↔
      Tendsto (fun k ↦ Fintype.card (n' k)) atTop atTop)
    (havg : ∀ {F : ℂ → ℝ}, Continuous F → HasCompactSupport F →
      Tendsto (fun k ↦ weylEigenvalueAvg (X k) F - weylEigenvalueAvg (Y k) F) atTop (𝓝 0)) :
    IsWeylEigenvalueDist X μ Ω f ↔ IsWeylEigenvalueDist Y μ Ω f :=
  ⟨fun hX ↦ ⟨hX.1, hX.2.1, hX.2.2.1, hdim.mp hX.2.2.2.1, hX.2.2.2.2.1, fun F hFc hFs ↦ by
      simpa only [sub_zero, sub_sub_cancel] using (hX.2.2.2.2.2 F hFc hFs).sub (havg hFc hFs)⟩,
   fun hY ↦ ⟨hY.1, hY.2.1, hY.2.2.1, hdim.mpr hY.2.2.2.1, hY.2.2.2.2.1, fun F hFc hFs ↦ by
      simpa only [add_zero, add_sub_cancel] using (hY.2.2.2.2.2 F hFc hFs).add (havg hFc hFs)⟩⟩

end Helpers

/-! ### Section 1: Perturbation Bounds and Invariance Under Zero-Distributed Differences -/

section PerturbationInvariance

open scoped Matrix.Norms.L2Operator

/-- Quantitative perturbation bound for Weyl singular-value averages of Lipschitz compactly
supported test functions under a low-rank plus small-norm splitting `A - B = R + E`. -/
theorem abs_weylSingularValueAvg_sub_le_of_lipschitz_splitting {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A B R E : Matrix m n ℂ) (hsplit : A - B = R + E)
    {G : ℝ → ℝ} {L C R₀ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hR₀ : 0 ≤ R₀)
    (hGlip : ∀ x y : ℝ, |G x - G y| ≤ L * |x - y|)
    (hGbdd : ∀ x : ℝ, |G x| ≤ C) (hGsupp : ∀ x : ℝ, R₀ ≤ x → G x = 0) :
    |weylSingularValueAvg A G - weylSingularValueAvg B G| ≤
      L * ‖E‖ + 2 * (L * R₀ + C) *
        ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ * (R.rank : ℝ) := by
  set d := min (Fintype.card m) (Fintype.card n)
  rcases eq_or_ne d 0 with hd0 | hdne
  · simp only [weylSingularValueAvg_def, d, hd0, Nat.cast_zero]; norm_num
    exact mul_nonneg hL (norm_nonneg E)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdne
  have heqE : A - (B + R) = E := by rw [← sub_sub, hsplit, add_sub_cancel_left]
  have hAE : |weylSingularValueAvg A G - weylSingularValueAvg (B + R) G| ≤ L * ‖E‖ := by
    rw [weylSingularValueAvg_def, weylSingularValueAvg_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_inv, Nat.abs_cast]
    have hsum : |∑ j : Fin d,
        (G ((toEuclideanLin A).singularValues j) - G ((toEuclideanLin (B + R)).singularValues j))| ≤
        (d : ℝ) * (L * ‖E‖) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
        (hGlip _ _).trans (mul_le_mul_of_nonneg_left
          (heqE ▸ abs_singularValues_sub_le_l2OpNorm A (B + R) j) hL)).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]))
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul])
  let τ₁ : ℕ → ℝ := fun j ↦ min ((toEuclideanLin (B + R)).singularValues j) R₀
  let τ₂ : ℕ → ℝ := fun j ↦ min ((toEuclideanLin B).singularValues j) R₀
  have hGτ : ∀ (X : Matrix m n ℂ) (j : ℕ),
      G ((toEuclideanLin X).singularValues j) = G (min ((toEuclideanLin X).singularValues j) R₀) :=
    fun X j ↦ by
      rcases le_total ((toEuclideanLin X).singularValues j) R₀ with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, hGsupp _ h, hGsupp R₀ le_rfl]
  have hBR : |weylSingularValueAvg (B + R) G - weylSingularValueAvg B G| ≤
      2 * (L * R₀ + C) * (d : ℝ)⁻¹ * (R.rank : ℝ) := by
    rw [weylSingularValueAvg_def, weylSingularValueAvg_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_inv, Nat.abs_cast]
    simp_rw [hGτ (B + R), hGτ B]; rw [← Finset.sum_range fun j ↦ G (τ₁ j) - G (τ₂ j)]
    have htot := abs_sum_lip_sub_le_of_shift (f₁ := fun j ↦ G (τ₁ j)) (f₂ := fun j ↦ G (τ₂ j))
      hL hC d R.rank (fun j ↦ le_min ((toEuclideanLin (B + R)).singularValues_nonneg j) hR₀)
      (fun _ ↦ min_le_right _ _)
      (fun _ _ h ↦ min_le_min_right R₀ ((toEuclideanLin (B + R)).singularValues_antitone h))
      (fun j ↦ le_min ((toEuclideanLin B).singularValues_nonneg j) hR₀)
      (fun _ ↦ min_le_right _ _)
      (fun _ _ h ↦ min_le_min_right R₀ ((toEuclideanLin B).singularValues_antitone h))
      (fun j ↦ min_le_min_right R₀ (singularValues_add_rank_le B R j))
      (fun j ↦ min_le_min_right R₀ (by
        have h := singularValues_add_rank_le (B + R) (-R) j
        rwa [add_neg_cancel_right, _root_.Matrix.rank_neg] at h))
      (fun j _ ↦ hGlip _ _)
      (fun j _ ↦ (abs_sub _ _).trans (by linarith [hGbdd (τ₁ j), hGbdd (τ₂ j)]))
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)
  exact ((by ring_nf : |weylSingularValueAvg A G - weylSingularValueAvg B G| =
    |(weylSingularValueAvg A G - weylSingularValueAvg (B + R) G) +
      (weylSingularValueAvg (B + R) G - weylSingularValueAvg B G)|).trans_le
    (abs_add_le _ _)).trans (add_le_add hAE hBR)

/-- Quantitative perturbation bound for Weyl eigenvalue averages of Hermitian matrices and
Lipschitz compactly supported test functions under a Hermitian low-rank plus small-norm
splitting `A - B = R + E`. -/
theorem abs_weylEigenvalueAvg_sub_le_of_isHermitian_lipschitz_splitting {n : Type*} [Fintype n]
    [DecidableEq n] {A B R E : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hR : R.IsHermitian) (hsplit : A - B = R + E)
    {G : ℂ → ℝ} {L C R₀ : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hR₀ : 0 ≤ R₀)
    (hGlip : ∀ z w : ℂ, |G z - G w| ≤ L * dist z w)
    (hGbdd : ∀ z : ℂ, |G z| ≤ C) (hGsupp : ∀ z : ℂ, R₀ ≤ ‖z‖ → G z = 0) :
    |weylEigenvalueAvg A G - weylEigenvalueAvg B G| ≤
      L * ‖E‖ + 2 * (2 * L * R₀ + C) * ((Fintype.card n : ℕ) : ℝ)⁻¹ * (R.rank : ℝ) := by
  set d := Fintype.card n
  rcases eq_or_ne d 0 with hd0 | hdne
  · simp only [weylEigenvalueAvg_def, d, hd0, Nat.cast_zero]; norm_num
    exact mul_nonneg hL (norm_nonneg E)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hdne
  have hBR_herm : (B + R).IsHermitian := hB.add hR
  have heqE : A - (B + R) = E := by rw [← sub_sub, hsplit, add_sub_cancel_left]
  have hAE : |weylEigenvalueAvg A G - weylEigenvalueAvg (B + R) G| ≤ L * ‖E‖ := by
    rw [weylEigenvalueAvg_eq_sum_eigenvalues₀ hA, weylEigenvalueAvg_eq_sum_eigenvalues₀ hBR_herm,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
    have hsum : |∑ i : Fin d,
        (G (hA.eigenvalues₀ i) - G (hBR_herm.eigenvalues₀ i))| ≤ (d : ℝ) * (L * ‖E‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦ (hGlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)).trans
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← heqE]
      exact hA.abs_eigenvalues₀_sub_le_norm hBR_herm i
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hdpos.ne', one_mul])
  let τ₁ : ℕ → ℝ := fun j ↦
    if hj : j < d then realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hj⟩) + R₀ else 0
  let τ₂ : ℕ → ℝ := fun j ↦
    if hj : j < d then realClamp R₀ (hB.eigenvalues₀ ⟨j, hj⟩) + R₀ else 0
  have hτ_props : ∀ {X : Matrix n n ℂ} (hX : X.IsHermitian),
      let τ : ℕ → ℝ := fun j ↦ if hj : j < d then realClamp R₀ (hX.eigenvalues₀ ⟨j, hj⟩) + R₀ else 0
      (∀ j, 0 ≤ τ j) ∧ (∀ j, τ j ≤ 2 * R₀) ∧ Antitone τ := fun hX ↦
    ⟨fun j ↦ by dsimp only; split_ifs with hj
                · linarith [le_realClamp R₀ (hX.eigenvalues₀ ⟨j, hj⟩)]
                · exact le_rfl,
     fun j ↦ by dsimp only; split_ifs with hj
                · linarith [realClamp_le hR₀ (hX.eigenvalues₀ ⟨j, hj⟩)]
                · positivity,
     fun i j hij ↦ by
       dsimp only; split_ifs with hj hi hi
       · linarith [realClamp_mono R₀ (hX.eigenvalues₀_antitone
           ((Fin.mk_le_mk (x := i) (y := j) (hx := hi) (hy := hj)).mpr hij))]
       · omega
       · linarith [le_realClamp R₀ (hX.eigenvalues₀ ⟨i, hi⟩)]
       · exact le_rfl⟩
  have hBR : |weylEigenvalueAvg (B + R) G - weylEigenvalueAvg B G| ≤
      2 * (2 * L * R₀ + C) * (d : ℝ)⁻¹ * (R.rank : ℝ) := by
    rw [weylEigenvalueAvg_eq_sum_eigenvalues₀ hBR_herm, weylEigenvalueAvg_eq_sum_eigenvalues₀ hB,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
    let f₁ : ℕ → ℝ := fun j ↦
      if hj : j < d then G (realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hj⟩) : ℂ) else 0
    let f₂ : ℕ → ℝ := fun j ↦
      if hj : j < d then G (realClamp R₀ (hB.eigenvalues₀ ⟨j, hj⟩) : ℂ) else 0
    have hcongr_sum : ∑ i : Fin d, (G (hBR_herm.eigenvalues₀ i) - G (hB.eigenvalues₀ i)) =
        ∑ j ∈ Finset.range d, (f₁ j - f₂ j) := by
      rw [Finset.sum_fin_eq_sum_range]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj; simp only [f₁, f₂, hjd, ↓reduceDIte]
      rw [eq_realClamp_of_support hR₀ hGsupp (hBR_herm.eigenvalues₀ ⟨j, hjd⟩),
        eq_realClamp_of_support hR₀ hGsupp (hB.eigenvalues₀ ⟨j, hjd⟩)]
    rw [hcongr_sum]
    have htot := abs_sum_lip_sub_le_of_shift (f₁ := f₁) (f₂ := f₂) (B := 2 * R₀) hL hC d R.rank
      (hτ_props hBR_herm).1 (hτ_props hBR_herm).2.1 (hτ_props hBR_herm).2.2
      (hτ_props hB).1 (hτ_props hB).2.1 (hτ_props hB).2.2
      (fun j ↦ by
        change (if hjr : j + R.rank < d then
          realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j + R.rank, hjr⟩) + R₀ else 0) ≤
          if hj : j < d then realClamp R₀ (hB.eigenvalues₀ ⟨j, hj⟩) + R₀ else 0
        split_ifs with hjr hj hj
        · linarith [realClamp_mono R₀ (hBR_herm.eigenvalues₀_le_of_rank_sub_le hB
            (by rw [add_sub_cancel_left]) (i := ⟨j, hj⟩) (k := ⟨j + R.rank, hjr⟩) le_rfl)]
        · omega
        · linarith [le_realClamp R₀ (hB.eigenvalues₀ ⟨j, hj⟩)]
        · exact le_rfl)
      (fun j ↦ by
        change (if hjr : j + R.rank < d then
          realClamp R₀ (hB.eigenvalues₀ ⟨j + R.rank, hjr⟩) + R₀ else 0) ≤
          if hj : j < d then realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hj⟩) + R₀ else 0
        split_ifs with hjr hj hj
        · linarith [realClamp_mono R₀ (hB.eigenvalues₀_le_of_rank_sub_le hBR_herm
            (by rw [sub_add_cancel_left, _root_.Matrix.rank_neg])
            (i := ⟨j, hj⟩) (k := ⟨j + R.rank, hjr⟩) le_rfl)]
        · omega
        · linarith [le_realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hj⟩)]
        · exact le_rfl)
      (fun j hjd ↦ by
        simp only [f₁, f₂, hjd, ↓reduceDIte]
        have hdist : dist (realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hjd⟩) : ℂ)
            (realClamp R₀ (hB.eigenvalues₀ ⟨j, hjd⟩) : ℂ) =
            |realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hjd⟩) -
              realClamp R₀ (hB.eigenvalues₀ ⟨j, hjd⟩)| := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have habs : |realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hjd⟩) -
            realClamp R₀ (hB.eigenvalues₀ ⟨j, hjd⟩)| = |τ₁ j - τ₂ j| := by
          dsimp only [τ₁, τ₂]; simp only [hjd, ↓reduceDIte, add_sub_add_right_eq_sub]
        exact (hGlip _ _).trans (by
          rw [hdist, habs]
          exact le_of_eq (congrArg (L * ·) (by
            dsimp only [τ₁, τ₂]; simp only [hjd, ↓reduceDIte]))))
      (fun j hjd ↦ by
        simp only [f₁, f₂, hjd, ↓reduceDIte]
        exact (abs_sub _ _).trans (by
          linarith [hGbdd (realClamp R₀ (hBR_herm.eigenvalues₀ ⟨j, hjd⟩) : ℂ),
            hGbdd (realClamp R₀ (hB.eigenvalues₀ ⟨j, hjd⟩) : ℂ)]))
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)
  exact ((by ring_nf : |weylEigenvalueAvg A G - weylEigenvalueAvg B G| =
    |(weylEigenvalueAvg A G - weylEigenvalueAvg (B + R) G) +
      (weylEigenvalueAvg (B + R) G - weylEigenvalueAvg B G)|).trans_le
    (abs_add_le _ _)).trans (add_le_add hAE hBR)

/-- **Perturbation invariance for Weyl singular-value distributions**: if `X_k - Y_k` is
zero-distributed, then `X_k ∼_σ f` if and only if `Y_k ∼_σ f`. -/
theorem isWeylSingularValueDist_iff_of_isWeylZeroDistributed_sub {α : Type*} [MeasurableSpace α]
    {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s t : ℕ} {X Y : ∀ k, Matrix (m k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin t) ℂ} (hXY : IsWeylZeroDistributed (fun k ↦ X k - Y k)) :
    IsWeylSingularValueDist X μ Ω f ↔ IsWeylSingularValueDist Y μ Ω f := by
  obtain ⟨R, E, hRE, hR, hE⟩ := hXY.exists_splitting
  refine isWeylSingularValueDist_iff_of_tendsto_sub Iff.rfl (tendsto_avg_sub_of_lipschitz_approx
    (fun F k ↦ weylSingularValueAvg (X k) F) (fun F k ↦ weylSingularValueAvg (Y k) F)
    (fun F G k ↦ weylSingularValueAvg_sub_fun (X k) F G)
    (fun F G k ↦ weylSingularValueAvg_sub_fun (Y k) F G)
    (fun H ε hε hH k ↦ abs_weylSingularValueAvg_le (X k) hε.le hH)
    (fun H ε hε hH k ↦ abs_weylSingularValueAvg_le (Y k) hε.le hH)
    fun (G : ℝ → ℝ) L C R₀ hL hC hR₀ hGlip hGbdd hGsupp ↦ by
      have h2' : Tendsto (fun k ↦ (2 * (L * R₀ + C)) * ((R k).rank /
          ((min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa [Nat.cast_min] using hR.tendsto_div_nhds_zero.const_mul (2 * (L * R₀ + C))
      have h2'' : Tendsto (fun k ↦ 2 * (L * R₀ + C) *
          ((min (Fintype.card (m k)) (Fintype.card (n k)) : ℕ) : ℝ)⁻¹ * ((R k).rank : ℝ))
          atTop (𝓝 0) :=
        h2'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [div_eq_inv_mul]; ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (hE.const_mul L).add h2'')
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun k ↦
          abs_weylSingularValueAvg_sub_le_of_lipschitz_splitting (X k) (Y k) (R k) (E k) (hRE k)
            hL hC hR₀ (fun x y ↦ by simpa [Real.dist_eq] using hGlip x y) hGbdd
            (fun x hx ↦ hGsupp x (by
              simpa [Real.norm_eq_abs, abs_of_nonneg (hR₀.trans hx)] using hx))))

/-- **Perturbation invariance for Hermitian Weyl eigenvalue distributions**: if `X_k` and `Y_k`
are eventually Hermitian and `X_k - Y_k` is zero-distributed, then `X_k ∼_λ f` if and only if
`Y_k ∼_λ f`. -/
theorem isWeylEigenvalueDist_iff_of_isWeylZeroDistributed_sub {α : Type*} [MeasurableSpace α]
    {n : ℕ → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    {s : ℕ} {X Y : ∀ k, Matrix (n k) (n k) ℂ} {μ : Measure α} {Ω : Set α}
    {f : α → Matrix (Fin s) (Fin s) ℂ}
    (hXY : IsWeylZeroDistributed (fun k ↦ X k - Y k))
    (hherm : ∀ᶠ k in atTop, (X k).IsHermitian ∧ (Y k).IsHermitian) :
    IsWeylEigenvalueDist X μ Ω f ↔ IsWeylEigenvalueDist Y μ Ω f := by
  classical
  let Z : ∀ k, Matrix (n k) (n k) ℂ := fun k ↦
    if (X k).IsHermitian ∧ (Y k).IsHermitian then X k - Y k else 0
  have hZ_eq : ∀ᶠ k in atTop, Z k = X k - Y k := hherm.mono fun k hk ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot
  have hZ : IsWeylZeroDistributed Z :=
    ⟨hXY.1, fun ε hε ↦ (hXY.2 ε hε).congr' (hZ_eq.mono fun k hk ↦ by dsimp only; rw [hk])⟩
  obtain ⟨R, E, hRE, hR_herm, _, hR, hE⟩ :=
    hZ.exists_hermitian_splitting fun k ↦ by
      dsimp only [Z]; split_ifs with hk
      · exact hk.1.sub hk.2
      · ext i j; simp
  refine isWeylEigenvalueDist_iff_of_tendsto_sub Iff.rfl (tendsto_avg_sub_of_lipschitz_approx
    (fun F k ↦ weylEigenvalueAvg (X k) F) (fun F k ↦ weylEigenvalueAvg (Y k) F)
    (fun F G k ↦ weylEigenvalueAvg_sub_fun (X k) F G)
    (fun F G k ↦ weylEigenvalueAvg_sub_fun (Y k) F G)
    (fun H ε hε hH k ↦ abs_weylEigenvalueAvg_le (X k) hε.le hH)
    (fun H ε hε hH k ↦ abs_weylEigenvalueAvg_le (Y k) hε.le hH)
    fun (G : ℂ → ℝ) L C R₀ hL hC hR₀ hGlip hGbdd hGsupp ↦ by
      have h2' : Tendsto (fun k ↦ (2 * (2 * L * R₀ + C)) *
          ((R k).rank / ((Fintype.card (n k) : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa using hR.tendsto_div_nhds_zero.const_mul (2 * (2 * L * R₀ + C))
      have h2'' : Tendsto (fun k ↦ 2 * (2 * L * R₀ + C) *
          ((Fintype.card (n k) : ℕ) : ℝ)⁻¹ * ((R k).rank : ℝ)) atTop (𝓝 0) :=
        h2'.congr' (Eventually.of_forall fun _ ↦ by dsimp only; rw [div_eq_inv_mul]; ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (hE.const_mul L).add h2'')
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [hherm] with k ⟨hXk, hYk⟩
      have hsplit_k : X k - Y k = R k + E k := by
        have : Z k = X k - Y k := ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hXk, hYk⟩ hnot
        rw [← this, hRE k]
      exact abs_weylEigenvalueAvg_sub_le_of_isHermitian_lipschitz_splitting
        hXk hYk (hR_herm k) hsplit_k hL hC hR₀ hGlip hGbdd hGsupp)

end PerturbationInvariance

/-! ### Section 2: Cauchy Interlacing for Isometric Compressions -/

section CauchyInterlacing

/-- An isometric compression `Pᴴ * X * P` of a Hermitian matrix `X` is Hermitian. -/
theorem IsHermitian.conjTranspose_mul_self_mul {n m : Type*} [Fintype n]
    {X : Matrix n n ℂ} (hX : X.IsHermitian) (P : Matrix n m ℂ) :
    (Pᴴ * X * P).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, _root_.Matrix.mul_apply, star_sum, star_mul', Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : star (X a b) = X b a := congrFun (congrFun hX b) a
  rw [hba, star_star]; ring

/-- Any matrix `P : Matrix n m ℂ` with `Pᴴ * P = 1` satisfies `card m ≤ card n`. -/
theorem card_le_of_conjTranspose_mul_eq_one {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] {P : Matrix n m ℂ} (hP : Pᴴ * P = 1) : Fintype.card m ≤ Fintype.card n := by
  classical
  simpa only [finrank_euclideanSpace] using
    LinearMap.finrank_le_finrank_of_injective (isometryOfConjTransposeMulEqOne hP).injective

private lemma norm_adjoint_linearIsometry_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (ι : E →ₗᵢ[ℂ] F) (y : F) :
    ‖(LinearMap.adjoint ι.toLinearMap) y‖ ≤ 1 * ‖y‖ := by
  rw [one_mul]
  by_cases h0 : (LinearMap.adjoint ι.toLinearMap) y = 0
  · rw [h0, norm_zero]; exact norm_nonneg y
  · have hsq : ‖(LinearMap.adjoint ι.toLinearMap) y‖ ^ 2 ≤
        ‖y‖ * ‖(LinearMap.adjoint ι.toLinearMap) y‖ := by
      calc ‖(LinearMap.adjoint ι.toLinearMap) y‖ ^ 2
          = RCLike.re ⟪(LinearMap.adjoint ι.toLinearMap) y,
              (LinearMap.adjoint ι.toLinearMap) y⟫_ℂ := by rw [inner_self_eq_norm_sq]
        _ = RCLike.re ⟪ι ((LinearMap.adjoint ι.toLinearMap) y), y⟫_ℂ :=
            congrArg RCLike.re (LinearMap.adjoint_inner_right _ _ _)
        _ ≤ ‖⟪ι ((LinearMap.adjoint ι.toLinearMap) y), y⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖ι ((LinearMap.adjoint ι.toLinearMap) y)‖ * ‖y‖ := norm_inner_le_norm _ _
        _ = ‖y‖ * ‖(LinearMap.adjoint ι.toLinearMap) y‖ := by rw [ι.norm_map, mul_comm]
    rw [sq] at hsq; exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr h0)

private lemma inner_conjTranspose_mul_mul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (X : Matrix n n ℂ) {P : Matrix n m ℂ} (hP : Pᴴ * P = 1)
    (x : EuclideanSpace ℂ m) :
    ⟪(Pᴴ * X * P).toEuclideanLin x, x⟫_ℂ =
      ⟪X.toEuclideanLin (isometryOfConjTransposeMulEqOne hP x),
        isometryOfConjTransposeMulEqOne hP x⟫_ℂ := by
  have hadj : LinearMap.adjoint P.toEuclideanLin = Pᴴ.toEuclideanLin :=
    (toEuclideanLin_conjTranspose_eq_adjoint P).symm
  have hmul : (Pᴴ * X * P).toEuclideanLin x =
      Pᴴ.toEuclideanLin (X.toEuclideanLin (P.toEuclideanLin x)) := by ext i; simp [mulVec_mulVec]
  rw [hmul, ← hadj]; exact LinearMap.adjoint_inner_left _ _ _

/-- **Cauchy interlacing for isometric compressions, upper bound**: for Hermitian `X` and `P`
with `Pᴴ * P = 1`, `λ_k(Pᴴ * X * P) ≤ λ_k(X)`. -/
theorem IsHermitian.eigenvalues₀_compression_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {P : Matrix n m ℂ} (hP : Pᴴ * P = 1) (k : Fin (Fintype.card m)) :
    (IsHermitian.conjTranspose_mul_self_mul hX P).eigenvalues₀ k ≤
      hX.eigenvalues₀ (Fin.castLE (card_le_of_conjTranspose_mul_eq_one hP) k) :=
  (isSymmetric_toEuclideanLin_iff.mpr hX).eigenvalues_le_eigenvalues_of_isometry
    (isSymmetric_toEuclideanLin_iff.mpr (IsHermitian.conjTranspose_mul_self_mul hX P))
    finrank_euclideanSpace finrank_euclideanSpace (isometryOfConjTransposeMulEqOne hP)
    (inner_conjTranspose_mul_mul X hP) (card_le_of_conjTranspose_mul_eq_one hP) k

/-- **Cauchy interlacing for isometric compressions, lower bound**: for Hermitian `X` and `P`
with `Pᴴ * P = 1`, `λ_{k + (card n - card m)}(X) ≤ λ_k(Pᴴ * X * P)`. -/
theorem IsHermitian.le_eigenvalues₀_compression {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {X : Matrix n n ℂ} (hX : X.IsHermitian)
    {P : Matrix n m ℂ} (hP : Pᴴ * P = 1) (k : Fin (Fintype.card m)) :
    hX.eigenvalues₀ (Fin.cast (Nat.add_sub_of_le (card_le_of_conjTranspose_mul_eq_one hP))
        (k.addNat (Fintype.card n - Fintype.card m))) ≤
      (IsHermitian.conjTranspose_mul_self_mul hX P).eigenvalues₀ k :=
  (isSymmetric_toEuclideanLin_iff.mpr hX).eigenvalues_le_eigenvalues_of_isometry'
    (isSymmetric_toEuclideanLin_iff.mpr (IsHermitian.conjTranspose_mul_self_mul hX P))
    finrank_euclideanSpace finrank_euclideanSpace (isometryOfConjTransposeMulEqOne hP)
    (inner_conjTranspose_mul_mul X hP) (card_le_of_conjTranspose_mul_eq_one hP) k

/-- **Singular-value interlacing for two-sided isometric compressions, upper bound**: if
`P₁ᴴ * P₁ = 1` and `P₂ᴴ * P₂ = 1`, then `σ_k(P₁ᴴ * X * P₂) ≤ σ_k(X)`. -/
theorem singularValues_toEuclideanLin_compression_le {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (X : Matrix m n ℂ) {P₁ : Matrix m m' ℂ} (hP₁ : P₁ᴴ * P₁ = 1)
    {P₂ : Matrix n n' ℂ} (hP₂ : P₂ᴴ * P₂ = 1) (k : ℕ) :
    (toEuclideanLin (P₁ᴴ * X * P₂)).singularValues k ≤ (toEuclideanLin X).singularValues k := by
  classical
  let ι₁ := isometryOfConjTransposeMulEqOne hP₁; let ι₂ := isometryOfConjTransposeMulEqOne hP₂
  have hcomp : toEuclideanLin (P₁ᴴ * X * P₂) =
      (LinearMap.adjoint ι₁.toLinearMap) ∘ₗ (toEuclideanLin X ∘ₗ ι₂.toLinearMap) := by
    have hadj : LinearMap.adjoint P₁.toEuclideanLin = P₁ᴴ.toEuclideanLin :=
      (toEuclideanLin_conjTranspose_eq_adjoint P₁).symm
    ext x i
    change ((P₁ᴴ * X * P₂).toEuclideanLin x).ofLp i =
      (((LinearMap.adjoint P₁.toEuclideanLin) (X.toEuclideanLin (P₂.toEuclideanLin x))).ofLp i)
    rw [hadj]; simp [mulVec_mulVec]
  have h1 : (toEuclideanLin (P₁ᴴ * X * P₂)).singularValues k ≤
      1 * (toEuclideanLin X ∘ₗ ι₂.toLinearMap).singularValues k := by
    rw [hcomp]; exact LinearMap.singularValues_comp_le _ _ (norm_adjoint_linearIsometry_le ι₁) k
  have h2 : (toEuclideanLin X ∘ₗ ι₂.toLinearMap).singularValues k ≤
      1 * (toEuclideanLin X).singularValues k := by
    rw [← LinearMap.singularValues_adjoint, ← LinearMap.singularValues_adjoint (toEuclideanLin X),
      LinearMap.adjoint_comp]
    exact LinearMap.singularValues_comp_le _ _ (norm_adjoint_linearIsometry_le ι₂) k
  linarith

/-- **Singular-value interlacing for two-sided isometric compressions, lower bound**: if
`P₁ᴴ * P₁ = 1` and `P₂ᴴ * P₂ = 1`, then
`σ_{k + (card n - card n') + (card m - card m')}(X) ≤ σ_k(P₁ᴴ * X * P₂)`. -/
theorem le_singularValues_toEuclideanLin_compression {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (X : Matrix m n ℂ) {P₁ : Matrix m m' ℂ} (hP₁ : P₁ᴴ * P₁ = 1)
    {P₂ : Matrix n n' ℂ} (hP₂ : P₂ᴴ * P₂ = 1) (k : ℕ) :
    (toEuclideanLin X).singularValues
        (k + (Fintype.card n - Fintype.card n') + (Fintype.card m - Fintype.card m')) ≤
      (toEuclideanLin (P₁ᴴ * X * P₂)).singularValues k := by
  classical
  let ι₁ := isometryOfConjTransposeMulEqOne hP₁; let ι₂ := isometryOfConjTransposeMulEqOne hP₂
  have hstep1 : (toEuclideanLin X).singularValues
      ((k + (Fintype.card n - Fintype.card n')) + (Fintype.card m - Fintype.card m')) ≤
      (toEuclideanLin (P₁ᴴ * X)).singularValues (k + (Fintype.card n - Fintype.card n')) := by
    have hcomp1 : toEuclideanLin (P₁ᴴ * X) =
        (LinearMap.adjoint ι₁.toLinearMap) ∘ₗ toEuclideanLin X := by
      have hadj : LinearMap.adjoint P₁.toEuclideanLin = P₁ᴴ.toEuclideanLin :=
        (toEuclideanLin_conjTranspose_eq_adjoint P₁).symm
      ext x i
      change ((P₁ᴴ * X).toEuclideanLin x).ofLp i =
        (((LinearMap.adjoint P₁.toEuclideanLin) (X.toEuclideanLin x)).ofLp i)
      rw [hadj]; simp [mulVec_mulVec]
    rw [hcomp1]; simpa only [finrank_euclideanSpace] using
      singularValues_shift_le_adjoint_isometry_comp (toEuclideanLin X) ι₁
        (k + (Fintype.card n - Fintype.card n'))
  have hstep2 : (toEuclideanLin (P₁ᴴ * X)).singularValues (k + (Fintype.card n - Fintype.card n')) ≤
      (toEuclideanLin (P₁ᴴ * X * P₂)).singularValues k := by
    have hadj_map : LinearMap.adjoint (toEuclideanLin (P₁ᴴ * X * P₂)) =
        (LinearMap.adjoint ι₂.toLinearMap) ∘ₗ toEuclideanLin (P₁ᴴ * X)ᴴ := by
      have hadj2 : LinearMap.adjoint P₂.toEuclideanLin = P₂ᴴ.toEuclideanLin :=
        (toEuclideanLin_conjTranspose_eq_adjoint P₂).symm
      rw [(toEuclideanLin_conjTranspose_eq_adjoint (P₁ᴴ * X * P₂)).symm]
      ext x j
      change ((P₁ᴴ * X * P₂)ᴴ.toEuclideanLin x).ofLp j =
        (((LinearMap.adjoint P₂.toEuclideanLin) ((P₁ᴴ * X)ᴴ.toEuclideanLin x)).ofLp j)
      rw [hadj2, conjTranspose_mul]; simp [mulVec_mulVec]
    rw [← LinearMap.singularValues_adjoint (toEuclideanLin (P₁ᴴ * X * P₂)), hadj_map]
    conv_lhs =>
      rw [← LinearMap.singularValues_adjoint (toEuclideanLin (P₁ᴴ * X)),
        ← toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [finrank_euclideanSpace] using
      singularValues_shift_le_adjoint_isometry_comp (toEuclideanLin (P₁ᴴ * X)ᴴ) ι₂ k
  exact hstep1.trans hstep2

end CauchyInterlacing

end PaperLib.Matrix
