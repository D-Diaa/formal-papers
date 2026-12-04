/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Sets.Opens
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusAtOne
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusOperator
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.FrobeniusSolutions
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.Interlacing
public import PaperLib.NumberTheory.Transcendental.Hypergeometric.StarLinearODE

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import PaperLib.NumberTheory.Transcendental.Hypergeometric.BeukersHeckman

/-!
# Global Monodromy of Interlacing Hypergeometric ODEs

This module constructs the global monodromy representation of the generalized hypergeometric ODE
associated with an interlacing parameter datum `D : InterlacingPair` on `ℂ \ {0, 1}`, and proves
that its monodromy group is finite by combining the local Frobenius bases at `z = 0, 1, ∞` with the
Beukers–Heckman theorem (`PaperLib.Hypergeometric.finite_monodromy_closure`).

## Architecture

1. **Star-shaped open cover of `ℂ \ {0, 1}`**: we cover `ℂ \ {0, 1}` by three star-shaped slit
   domains `domMain`, `domNeg`, and `domInf` whose pairwise intersections equal `{Im(z) ≠ 0}`.
2. **Global monodromy operators**: analytic continuation across `(-∞, 0)` and `(1, ∞)` yields
   `ℂ`-linear automorphisms `monoZero` and `monoOne` of `HyperSol D`.
3. **Local Frobenius bases**: lifting the local Frobenius bases at `0`, `∞`, and `1` produces bases
   `basisZero`, `basisInf`, and `basisOne` of `HyperSol D` diagonalizing `monoZero`,
   `monoOne⁻¹ ∘ monoZero`, and `monoOne⁻¹` respectively.
4. **Finiteness of monodromy**: verifying `charpoly(M₀) = D.polyB`, `charpoly(M₁⁻¹ M₀) = D.polyA`,
   and `rank(M₁⁻¹ - I) = 1`, we apply `finite_monodromy_closure` to conclude
   `monodromyGroup_finite`.

## Main definitions and results

* `PaperLib.Hypergeometric.HyperSol`: global solution space on `domMain`.
* `PaperLib.Hypergeometric.extNeg`, `extInf`: analytic continuation to `domNeg` and `domInf`.
* `PaperLib.Hypergeometric.monoZero`, `monoOne`: monodromy automorphisms around `0` and `1`.
* `PaperLib.Hypergeometric.basisZero`, `basisInf`, `basisOne`: lifted local Frobenius bases, with
  diagonal actions `monoZero_basisZero`, `monoOne_symm_monoZero_basisInf`, and
  `monoOne_symm_basisOne`.
* `PaperLib.Hypergeometric.toGL`, `actGL`: representation in `GL(Fin D.m, ℂ)` via `basisZero`, with
  characteristic polynomials `toGL_monoZero_charpoly`, `toGL_monoInf_charpoly`, reflection
  factorization `toGL_monoOne_inv_sub_one_vecMulVec`, and `toGL_monoOne_inv_sub_one_rank`.
* `PaperLib.Hypergeometric.monodromyGroup_finite`: finiteness of the monodromy subgroup in
  `GL(Fin D.m, ℂ)`.

## References

* F. Beukers and G. Heckman, *Monodromy for the hypergeometric function ${}_n F_{n-1}$*,
  Invent. Math. 95 (1989), no. 2, 325–354. DOI: 10.1007/BF01393900.
* F. Rodriguez-Villegas, *Integral ratios of factorials and algebraic hypergeometric functions*,
  Oberwolfach Reports 2 (2005), 1814–1816.

## Tags

hypergeometric differential equation, monodromy group, finite monodromy, Frobenius basis
-/

public section

open Filter Metric Topology
open scoped Polynomial

namespace PaperLib.Hypergeometric

section Domains

/-- Main slit domain `ℂ \ ((-∞, 0] ∪ [1, ∞))`, star-shaped at `1 / 2`. -/
def domMain : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z.im ≠ 0 ∨ (0 < z.re ∧ z.re < 1)},
    (isOpen_ne_fun Complex.continuous_im continuous_const).union
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))⟩

/-- Negative-axis slit domain `ℂ \ [0, ∞) = {z | -z ∈ slitPlane}`, star-shaped at `-1`. -/
def domNeg : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | -z ∈ Complex.slitPlane}, Complex.isOpen_slitPlane.preimage continuous_neg⟩

/-- Positive-ray slit domain `ℂ \ (-∞, 1] = {z | z - 1 ∈ slitPlane}`, star-shaped at `2`. -/
def domInf : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z - 1 ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)⟩

/-- Upper half-plane `{z | 0 < z.im}`, star-shaped at `I`. -/
private def domUpper : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | 0 < z.im}, isOpen_lt continuous_const Complex.continuous_im⟩

/-- Lower half-plane `{z | z.im < 0}`, star-shaped at `-I`. -/
private def domLower : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z.im < 0}, isOpen_lt Complex.continuous_im continuous_const⟩

lemma mem_domMain_iff {z : ℂ} : z ∈ domMain ↔ z.im ≠ 0 ∨ (0 < z.re ∧ z.re < 1) := Iff.rfl

lemma mem_domNeg_iff {z : ℂ} : z ∈ domNeg ↔ -z ∈ Complex.slitPlane := Iff.rfl

lemma mem_domInf_iff {z : ℂ} : z ∈ domInf ↔ z - 1 ∈ Complex.slitPlane := Iff.rfl

lemma mem_domNeg_of_slit {z : ℂ} (hz : -z ∈ Complex.slitPlane) : z ∈ domNeg := hz

lemma mem_domInf_of_slit {z : ℂ} (hz : z - 1 ∈ Complex.slitPlane) : z ∈ domInf := hz

lemma two_mem_domInf : (2 : ℂ) ∈ domInf :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))

private lemma domMain_subset_compl : (domMain : Set ℂ) ⊆ ({0, 1}ᶜ : Set ℂ) := by
  intro z hz h01
  rcases h01 with rfl | rfl
  · rcases hz with h | ⟨h, _⟩ <;> simp at h
  · rcases hz with h | ⟨_, h⟩ <;> simp at h

private lemma domNeg_subset_compl : (domNeg : Set ℂ) ⊆ ({0, 1}ᶜ : Set ℂ) := by
  rintro z hz (rfl | rfl) <;> simp [domNeg, Complex.mem_slitPlane_iff] at hz; linarith

private lemma domInf_subset_compl : (domInf : Set ℂ) ⊆ ({0, 1}ᶜ : Set ℂ) := by
  rintro z hz (rfl | rfl) <;> simp [domInf, Complex.mem_slitPlane_iff] at hz; linarith

private lemma domUpper_subset_domMain : (domUpper : Set ℂ) ⊆ domMain :=
  fun z hz ↦ Or.inl (ne_of_gt (show 0 < z.im from hz))

private lemma domUpper_subset_domNeg : (domUpper : Set ℂ) ⊆ domNeg :=
  fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt (show 0 < z.im from hz)]))

private lemma domUpper_subset_domInf : (domUpper : Set ℂ) ⊆ domInf :=
  fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt (show 0 < z.im from hz)]))

private lemma domLower_subset_domMain : (domLower : Set ℂ) ⊆ domMain :=
  fun z hz ↦ Or.inl (ne_of_lt (show z.im < 0 from hz))

private lemma domLower_subset_domNeg : (domLower : Set ℂ) ⊆ domNeg :=
  fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt (show z.im < 0 from hz)]))

private lemma domLower_subset_domInf : (domLower : Set ℂ) ⊆ domInf :=
  fun z hz ↦ Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt (show z.im < 0 from hz)]))

private lemma isStarShapedAt_domMain : IsStarShapedAt (domMain : Set ℂ) (1 / 2 : ℂ) := by
  refine ⟨Or.inr ⟨by norm_num, by norm_num⟩, fun w hw t ht0 ht1 ↦ ?_⟩
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * (w - 1 / 2)).re = (1 - t) / 2 + t * w.re := by simp; ring
  have him : ((1 / 2 : ℂ) + (t : ℂ) * (w - 1 / 2)).im = t * w.im := by simp
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · right; rw [hre]; constructor <;> linarith
  · rcases hw with him_w | ⟨hre0, hre1⟩
    · left; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w
    · right; rw [hre]; constructor <;> nlinarith

private lemma isStarShapedAt_domNeg : IsStarShapedAt (domNeg : Set ℂ) (-1 : ℂ) := by
  refine ⟨Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)), fun w hw t ht0 ht1 ↦ ?_⟩
  change -((-1 : ℂ) + (t : ℂ) * (w - (-1 : ℂ))) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  have hre : (-((-1 : ℂ) + (t : ℂ) * (w - (-1 : ℂ)))).re = (1 - t) + t * (-w).re := by simp; ring
  have him : (-((-1 : ℂ) + (t : ℂ) * (w - (-1 : ℂ)))).im = t * (-w).im := by simp
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · left; rw [hre]; linarith
  · rcases Complex.mem_slitPlane_iff.mp hw with hre_w | him_w
    · left; rw [hre]; nlinarith
    · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w

private lemma isStarShapedAt_domInf : IsStarShapedAt (domInf : Set ℂ) (2 : ℂ) := by
  refine ⟨two_mem_domInf, fun w hw t ht0 ht1 ↦ ?_⟩
  change (2 : ℂ) + (t : ℂ) * (w - 2) - 1 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  have hre : ((2 : ℂ) + (t : ℂ) * (w - 2) - 1).re = (1 - t) + t * (w - 1).re := by simp; ring
  have him : ((2 : ℂ) + (t : ℂ) * (w - 2) - 1).im = t * (w - 1).im := by simp
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · left; rw [hre]; linarith
  · rcases Complex.mem_slitPlane_iff.mp hw with hre_w | him_w
    · left; rw [hre]; nlinarith
    · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w

private lemma isStarShapedAt_domUpper : IsStarShapedAt (domUpper : Set ℂ) Complex.I := by
  refine ⟨by change 0 < Complex.I.im; simp, fun w hw t ht0 ht1 ↦ ?_⟩
  change 0 < (Complex.I + (t : ℂ) * (w - Complex.I)).im
  have him : (Complex.I + (t : ℂ) * (w - Complex.I)).im = (1 - t) + t * w.im := by simp; ring
  have hw0 : 0 < w.im := hw
  rw [him]; rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> [linarith; nlinarith]

private lemma isStarShapedAt_domLower : IsStarShapedAt (domLower : Set ℂ) (-Complex.I) := by
  refine ⟨by change (-Complex.I).im < 0; simp, fun w hw t ht0 ht1 ↦ ?_⟩
  change (-Complex.I + (t : ℂ) * (w - (-Complex.I))).im < 0
  have him : (-Complex.I + (t : ℂ) * (w - (-Complex.I))).im = -(1 - t) + t * w.im := by simp; ring
  have hw0 : w.im < 0 := hw
  rw [him]; rcases eq_or_lt_of_le ht0 with rfl | ht_pos <;> [linarith; nlinarith]

lemma mem_domMain_or_domNeg_or_domInf {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    z ∈ domMain ∨ z ∈ domNeg ∨ z ∈ domInf := by
  by_cases him : z.im = 0
  · have hre0 : z.re ≠ 0 := fun h ↦ hz0 (Complex.ext h him)
    have hre1 : z.re ≠ 1 := fun h ↦ hz1 (Complex.ext h him)
    rcases lt_or_gt_of_ne hre0 with hlt0 | hgt0
    · right; left
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    · rcases lt_or_gt_of_ne hre1 with hlt1 | hgt1
      · left; exact Or.inr ⟨hgt0, hlt1⟩
      · right; right
        exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  · left; exact Or.inl him

lemma im_ne_zero_of_mem_domMain_domNeg {z : ℂ} (h1 : z ∈ domMain) (h2 : z ∈ domNeg) :
    z.im ≠ 0 := by
  intro him
  rcases h1 with h | ⟨hre0, _⟩
  · exact h him
  · rcases Complex.mem_slitPlane_iff.mp h2 with hre | him'
    · simp at hre; linarith
    · simp [him] at him'

lemma im_ne_zero_of_mem_domMain_domInf {z : ℂ} (h1 : z ∈ domMain) (h2 : z ∈ domInf) :
    z.im ≠ 0 := by
  intro him
  rcases h1 with h | ⟨_, hre1⟩
  · exact h him
  · rcases Complex.mem_slitPlane_iff.mp h2 with hre | him'
    · simp at hre; linarith
    · simp [him] at him'

lemma im_ne_zero_of_mem_domNeg_domInf {z : ℂ} (h1 : z ∈ domNeg) (h2 : z ∈ domInf) :
    z.im ≠ 0 := by
  intro him
  rcases Complex.mem_slitPlane_iff.mp h1 with hre1 | him1
  · rcases Complex.mem_slitPlane_iff.mp h2 with hre2 | him2
    · simp at hre1 hre2; linarith
    · simp [him] at him2
  · simp [him] at him1

end Domains

section MonodromySetup

/-- Solution space of the hypergeometric companion ODE on the main slit domain `domMain`. -/
abbrev HyperSol (D : InterlacingPair) :=
  LinearODESol domMain (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)))

private lemma hypergeomMatrix_diffOn_domMain (D : InterlacingPair) :
    MatrixDiffOn (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) domMain :=
  (hypergeomMatrix_diffOn (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))).mono domMain_subset_compl

private lemma hypergeomMatrix_diffOn_domNeg (D : InterlacingPair) :
    MatrixDiffOn (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) domNeg :=
  (hypergeomMatrix_diffOn (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))).mono domNeg_subset_compl

private lemma hypergeomMatrix_diffOn_domInf (D : InterlacingPair) :
    MatrixDiffOn (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) domInf :=
  (hypergeomMatrix_diffOn (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))).mono domInf_subset_compl

/-- Analytic continuation from `domMain` to `domNeg` agreeing on `domUpper`. -/
noncomputable def extNeg (D : InterlacingPair) :
    HyperSol D ≃ₗ[ℂ]
      LinearODESol domNeg (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) :=
  (LinearODESol.restrictEquiv domUpper_subset_domMain isStarShapedAt_domMain
    isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domMain D)).trans
    (LinearODESol.restrictEquiv domUpper_subset_domNeg isStarShapedAt_domNeg
      isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domNeg D)).symm

/-- Analytic continuation from `domMain` to `domInf` agreeing on `domUpper`. -/
noncomputable def extInf (D : InterlacingPair) :
    HyperSol D ≃ₗ[ℂ]
      LinearODESol domInf (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) :=
  (LinearODESol.restrictEquiv domUpper_subset_domMain isStarShapedAt_domMain
    isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domMain D)).trans
    (LinearODESol.restrictEquiv domUpper_subset_domInf isStarShapedAt_domInf
      isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domInf D)).symm

/-- Monodromy automorphism around `z = 0` (continuing across `(-∞, 0)` from `H_+` to `H_-`). -/
noncomputable def monoZero (D : InterlacingPair) : HyperSol D ≃ₗ[ℂ] HyperSol D :=
  ((extNeg D).trans
    (LinearODESol.restrictEquiv domLower_subset_domNeg isStarShapedAt_domNeg
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domNeg D))).trans
    (LinearODESol.restrictEquiv domLower_subset_domMain isStarShapedAt_domMain
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D)).symm

/-- Monodromy automorphism around `z = 1` (continuing across `(1, ∞)` from `H_+` to `H_-`). -/
noncomputable def monoOne (D : InterlacingPair) : HyperSol D ≃ₗ[ℂ] HyperSol D :=
  ((extInf D).trans
    (LinearODESol.restrictEquiv domLower_subset_domInf isStarShapedAt_domInf
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domInf D))).trans
    (LinearODESol.restrictEquiv domLower_subset_domMain isStarShapedAt_domMain
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D)).symm

lemma extNeg_apply_of_im_pos (D : InterlacingPair) (y : HyperSol D) {z : ℂ}
    (hz : 0 < z.im) : extNeg D y z = y z := by
  have hzU : z ∈ domUpper := hz
  have h1 := LinearODESol.restrictEquiv_apply_of_mem domUpper_subset_domNeg
    isStarShapedAt_domNeg isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domNeg D)
    (extNeg D y) hzU
  have h2 : LinearODESol.restrictEquiv domUpper_subset_domNeg isStarShapedAt_domNeg
      isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domNeg D) (extNeg D y) =
      LinearODESol.restrictEquiv domUpper_subset_domMain isStarShapedAt_domMain
        isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domMain D) y := by
    simp [extNeg]
  rw [h2] at h1
  simpa [hzU] using h1.symm

lemma extInf_apply_of_im_pos (D : InterlacingPair) (y : HyperSol D) {z : ℂ}
    (hz : 0 < z.im) : extInf D y z = y z := by
  have hzU : z ∈ domUpper := hz
  have h1 := LinearODESol.restrictEquiv_apply_of_mem domUpper_subset_domInf
    isStarShapedAt_domInf isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domInf D)
    (extInf D y) hzU
  have h2 : LinearODESol.restrictEquiv domUpper_subset_domInf isStarShapedAt_domInf
      isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domInf D) (extInf D y) =
      LinearODESol.restrictEquiv domUpper_subset_domMain isStarShapedAt_domMain
        isStarShapedAt_domUpper (hypergeomMatrix_diffOn_domMain D) y := by
    simp [extInf]
  rw [h2] at h1
  simpa [hzU] using h1.symm

lemma monoZero_apply_of_im_neg (D : InterlacingPair) (y : HyperSol D) {z : ℂ}
    (hz : z.im < 0) : monoZero D y z = extNeg D y z := by
  have hzL : z ∈ domLower := hz
  have h1 := LinearODESol.restrictEquiv_apply_of_mem domLower_subset_domMain
    isStarShapedAt_domMain isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D)
    (monoZero D y) hzL
  have h2 : LinearODESol.restrictEquiv domLower_subset_domMain isStarShapedAt_domMain
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D) (monoZero D y) =
      LinearODESol.restrictEquiv domLower_subset_domNeg isStarShapedAt_domNeg
        isStarShapedAt_domLower (hypergeomMatrix_diffOn_domNeg D) (extNeg D y) := by
    simp [monoZero]
  rw [h2] at h1
  simpa [hzL] using h1.symm

lemma monoOne_apply_of_im_neg (D : InterlacingPair) (y : HyperSol D) {z : ℂ}
    (hz : z.im < 0) : monoOne D y z = extInf D y z := by
  have hzL : z ∈ domLower := hz
  have h1 := LinearODESol.restrictEquiv_apply_of_mem domLower_subset_domMain
    isStarShapedAt_domMain isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D)
    (monoOne D y) hzL
  have h2 : LinearODESol.restrictEquiv domLower_subset_domMain isStarShapedAt_domMain
      isStarShapedAt_domLower (hypergeomMatrix_diffOn_domMain D) (monoOne D y) =
      LinearODESol.restrictEquiv domLower_subset_domInf isStarShapedAt_domInf
        isStarShapedAt_domLower (hypergeomMatrix_diffOn_domInf D) (extInf D y) := by
    simp [monoOne]
  rw [h2] at h1
  simpa [hzL] using h1.symm

/-- Scalar component of `LinearODESol.ofScalar` at a point in the domain. -/
private lemma ofScalar_toScalar {D : InterlacingPair} {Ω : TopologicalSpace.Opens ℂ}
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f Ω)
    (hode : ∀ z ∈ Ω, iteratedDeriv D.m f z =
      ∑ j : Fin D.m, hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) j z *
        iteratedDeriv j.1 f z)
    {z : ℂ} (hz : z ∈ Ω) :
    (LinearODESol.ofScalar f hf hode).toScalar D.hm z = f z := by
  rw [LinearODESol.toScalar_apply, LinearODESol.ofScalar_apply_of_mem f hf hode hz ⟨0, D.hm⟩,
    iteratedDeriv_zero]

/-- Scalar component at `z ∈ U` of a global solution lifted from `LinearODESol.ofScalar`. -/
private lemma restrictEquiv_symm_ofScalar_toScalar {D : InterlacingPair}
    (U : TopologicalSpace.Opens ℂ) (hU : (U : Set ℂ) ⊆ domMain) {p : ℂ}
    (hpU : IsStarShapedAt (U : Set ℂ) p) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U, iteratedDeriv D.m f z =
      ∑ j : Fin D.m, hypergeomCoeffs (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)) j z *
        iteratedDeriv j.1 f z)
    {z : ℂ} (hz : z ∈ U) :
    ((LinearODESol.restrictEquiv hU isStarShapedAt_domMain hpU
        (hypergeomMatrix_diffOn_domMain D)).symm
      (LinearODESol.ofScalar f hf hode)).toScalar D.hm z = f z := by
  let e := LinearODESol.restrictEquiv hU isStarShapedAt_domMain hpU
    (hypergeomMatrix_diffOn_domMain D)
  let s : LinearODESol U (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) :=
    LinearODESol.ofScalar f hf hode
  have h1 := LinearODESol.restrictEquiv_apply_of_mem hU isStarShapedAt_domMain hpU
    (hypergeomMatrix_diffOn_domMain D) (e.symm s) hz
  have h2 : e (e.symm s) = s := e.apply_symm_apply s
  change (e (e.symm s)) z = (e.symm s) z at h1
  rw [h2] at h1
  rw [LinearODESol.toScalar_apply, ← congrFun h1 ⟨0, D.hm⟩, ← ofScalar_toScalar f hf hode hz,
    LinearODESol.toScalar_apply]

/-- Scalar component of a finite linear combination of ODE solutions. -/
lemma sum_smul_toScalar {D : InterlacingPair} {Ω : TopologicalSpace.Opens ℂ} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ)
    (f : ι → LinearODESol Ω (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))))
    (z : ℂ) :
    (∑ i ∈ s, c i • f i).toScalar D.hm z = ∑ i ∈ s, c i * (f i).toScalar D.hm z := by
  induction s using Finset.cons_induction with
  | empty => simp [LinearODESol.toScalar_apply]
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    simp only [LinearODESol.toScalar_apply] at ih ⊢
    simp [ih]

/-- Identity theorem helper for scalar components of solutions on a preconnected open domain `Ω`. -/
private lemma eq_of_toScalar_eqOn_open {D : InterlacingPair} {Ω : TopologicalSpace.Opens ℂ}
    (hΩ_conn : IsPreconnected (Ω : Set ℂ)) {V : Set ℂ} (hV_open : IsOpen V) (hV_sub : V ⊆ Ω)
    (hV_ne : V.Nonempty)
    {y₁ y₂ : LinearODESol Ω (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)))}
    (h : ∀ z ∈ V, y₁.toScalar D.hm z = y₂.toScalar D.hm z) : y₁ = y₂ := by
  let U : TopologicalSpace.Opens ℂ := ⟨V, hV_open⟩
  have hinj := LinearODESol.restrict_injective_of_isPreconnected
    (A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ)))
    (U := U) (Ω := Ω) hV_sub hΩ_conn hV_ne
  apply hinj
  refine LinearODESol.ext_toScalar D.hm fun z hz ↦ ?_
  change (LinearODESol.restrict hV_sub y₁) z ⟨0, D.hm⟩ =
    (LinearODESol.restrict hV_sub y₂) z ⟨0, D.hm⟩
  simpa [LinearODESol.toScalar_apply, hz] using h z hz

/-- Build a basis of `HyperSol D` from a `ℂ`-linearly independent family of length `D.m`. -/
private noncomputable def basisOfLinearIndependent (D : InterlacingPair)
    {v : Fin D.m → HyperSol D} (hv : LinearIndependent ℂ v) :
    Module.Basis (Fin D.m) ℂ (HyperSol D) :=
  Module.Basis.mk hv (by
    let e : (Fin D.m → ℂ) ≃ₗ[ℂ] HyperSol D :=
      (LinearODESol.evalEquiv isStarShapedAt_domMain (hypergeomMatrix_diffOn_domMain D)).symm
    have hv' : LinearIndependent ℂ (e.symm ∘ v) :=
      hv.map' e.symm.toLinearMap (LinearEquiv.ker e.symm)
    have htop' : Submodule.span ℂ (Set.range (e.symm ∘ v)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hv', Fintype.card_fin, Module.finrank_fin_fun])
    intro y _
    have hy : e.symm y ∈ Submodule.span ℂ (Set.range (e.symm ∘ v)) := htop' ▸ Submodule.mem_top
    have hmem : e (e.symm y) ∈ Submodule.map e.toLinearMap
        (Submodule.span ℂ (Set.range (e.symm ∘ v))) := Submodule.mem_map_of_mem hy
    rw [LinearEquiv.apply_symm_apply, Submodule.map_span] at hmem
    have himg : (e.toLinearMap : (Fin D.m → ℂ) → HyperSol D) '' Set.range (e.symm ∘ v) =
        Set.range v := by
      ext w
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, by simp [Function.comp]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨e.symm (v i), ⟨i, rfl⟩, by simp⟩
    rwa [himg] at hmem)

/-- Unified star-shapedness for a slit disk `ball c r ∩ {s * (w - c) ∈ slitPlane}` (`s = ±1`). -/
private lemma isStarShapedAt_ball_slit {c s : ℂ} (hs : s = 1 ∨ s = -1) {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball c r ∩ {w : ℂ | s * (w - c) ∈ Complex.slitPlane})
      (c + s * ((r / 2 : ℝ) : ℂ)) := by
  have hs_norm : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  let p : ℂ := c + s * ((r / 2 : ℝ) : ℂ)
  have hp : p ∈ ball c r ∩ {w : ℂ | s * (w - c) ∈ Complex.slitPlane} := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p - c = s * ((r / 2 : ℝ) : ℂ) := by dsimp [p]; ring
      rw [hsub, norm_mul, hs_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · change s * (p - c) ∈ Complex.slitPlane
      have hmul : s * (p - c) = ((r / 2 : ℝ) : ℂ) := by
        dsimp [p]
        calc
          s * (c + s * ((r / 2 : ℝ) : ℂ) - c) = (s * s) * ((r / 2 : ℝ) : ℂ) := by ring
          _ = ((r / 2 : ℝ) : ℂ) := by rw [hs_sq, one_mul]
      rw [hmul, Complex.mem_slitPlane_iff]
      left; simp [hr]
  refine ⟨hp, fun w hw t ht0 ht1 ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hwR : ‖w - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
    have hpR : ‖p - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
    have hsub : p + (t : ℂ) * (w - p) - c =
        ((1 - t : ℝ) : ℂ) * (p - c) + (t : ℂ) * (w - c) := by
      push_cast; ring
    rw [hsub]
    calc
      ‖((1 - t : ℝ) : ℂ) * (p - c) + (t : ℂ) * (w - c)‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (p - c)‖ + ‖(t : ℂ) * (w - c)‖ := norm_add_le _ _
      _ = (1 - t) * ‖p - c‖ + t * ‖w - c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ < (1 - t) * r + t * r := by
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · simp [hpR]
        · have h1 := mul_le_mul_of_nonneg_left hpR.le (show (0 : ℝ) ≤ 1 - t by linarith)
          have h2 := mul_lt_mul_of_pos_left hwR ht_pos
          linarith
      _ = r := by ring
  · change s * (p + (t : ℂ) * (w - p) - c) ∈ Complex.slitPlane
    have hlin : s * (p + (t : ℂ) * (w - p) - c) =
        ((1 - t : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (s * (w - c)) := by
      dsimp [p]
      calc
        s * (c + s * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (w - (c + s * ((r / 2 : ℝ) : ℂ))) - c)
            = ((1 - (t : ℂ)) * (s * s)) * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (s * (w - c)) := by ring
        _ = ((1 - t : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (s * (w - c)) := by
          rw [hs_sq, mul_one]; push_cast; ring
    rw [hlin, Complex.mem_slitPlane_iff]
    have hre : (((1 - t : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (s * (w - c))).re =
        (1 - t) * (r / 2) + t * (s * (w - c)).re := by
      simp
    have him : (((1 - t : ℝ) : ℂ) * ((r / 2 : ℝ) : ℂ) + (t : ℂ) * (s * (w - c))).im =
        t * (s * (w - c)).im := by
      simp
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · left; rw [hre]; linarith
    · rcases Complex.mem_slitPlane_iff.mp hw.2 with hre_w | him_w
      · left; rw [hre]; nlinarith
      · right; rw [him]; exact mul_ne_zero (ne_of_gt ht_pos) him_w

private lemma isStarShapedAt_ball_zero_slit {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (0 : ℂ) r ∩ Complex.slitPlane) ((r / 2 : ℝ) : ℂ) := by
  simpa using isStarShapedAt_ball_slit (c := 0) (s := 1) (Or.inl rfl) hr

private lemma isStarShapedAt_ball_zero_neg_slit {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (0 : ℂ) r ∩ {w : ℂ | -w ∈ Complex.slitPlane}) (-((r / 2 : ℝ) : ℂ)) := by
  simpa using isStarShapedAt_ball_slit (c := 0) (s := -1) (Or.inr rfl) hr

private lemma isStarShapedAt_ball_one_left {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (1 : ℂ) r ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane})
      (1 - ((r / 2 : ℝ) : ℂ)) := by
  have h := isStarShapedAt_ball_slit (c := 1) (s := -1) (Or.inr rfl) hr
  have hset : {w : ℂ | (-1 : ℂ) * (w - 1) ∈ Complex.slitPlane} =
      {w : ℂ | 1 - w ∈ Complex.slitPlane} := by
    ext w; simp
  have hpt : (1 : ℂ) + (-1 : ℂ) * ((r / 2 : ℝ) : ℂ) = 1 - ((r / 2 : ℝ) : ℂ) := by ring
  rwa [hset, hpt] at h

private lemma isStarShapedAt_ball_one_right {r : ℝ} (hr : 0 < r) :
    IsStarShapedAt (ball (1 : ℂ) r ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane})
      (1 + ((r / 2 : ℝ) : ℂ)) := by
  simpa using isStarShapedAt_ball_slit (c := 1) (s := 1) (Or.inl rfl) hr

/-- Preconnectedness of `{‖z‖ > R} ∩ slitPlane` (image of `ball 0 (1/R) ∩ slitPlane` under inv). -/
private lemma isPreconnected_outer_slit {R : ℝ} (hR : 0 < R) :
    IsPreconnected ({w : ℂ | R < ‖w‖} ∩ Complex.slitPlane) := by
  have himg : (fun u : ℂ ↦ u⁻¹) '' (ball (0 : ℂ) (1 / R) ∩ Complex.slitPlane) =
      {w : ℂ | R < ‖w‖} ∩ Complex.slitPlane := by
    ext w
    constructor
    · rintro ⟨u, ⟨huB, huS⟩, rfl⟩
      have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero huS
      refine ⟨?_, ?_⟩
      · change R < ‖u⁻¹‖
        rw [norm_inv]
        simpa [one_div] using inv_strictAnti₀ (norm_pos_iff.mpr hu0) (mem_ball_zero_iff.mp huB)
      · rw [Complex.mem_slitPlane_iff] at huS ⊢
        have hns : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
        rcases huS with hre_u | him_u
        · left; rw [Complex.inv_re]; exact div_pos hre_u hns
        · right; rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr him_u) (ne_of_gt hns)
    · rintro ⟨hwR, hwS⟩
      have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hwS
      refine ⟨w⁻¹, ⟨?_, ?_⟩, inv_inv w⟩
      · rw [mem_ball_zero_iff, norm_inv, one_div]
        exact inv_strictAnti₀ hR hwR
      · rw [Complex.mem_slitPlane_iff] at hwS ⊢
        have hns : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw0
        rcases hwS with hre_w | him_w
        · left; rw [Complex.inv_re]; exact div_pos hre_w hns
        · right; rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr him_w) (ne_of_gt hns)
  rw [← himg]
  refine (isStarShapedAt_ball_zero_slit (div_pos one_pos hR)).isPreconnected.image _ ?_
  exact continuousOn_inv₀.mono fun _ hu ↦ Complex.slitPlane_ne_zero hu.2

/-- Preconnectedness of `{‖z‖ > R} ∩ {-z ∈ slitPlane}`. -/
private lemma isPreconnected_outer_neg_slit {R : ℝ} (hR : 0 < R) :
    IsPreconnected ({w : ℂ | R < ‖w‖} ∩ {w : ℂ | -w ∈ Complex.slitPlane}) := by
  have himg : (fun u : ℂ ↦ -u) '' ({w : ℂ | R < ‖w‖} ∩ Complex.slitPlane) =
      {w : ℂ | R < ‖w‖} ∩ {w : ℂ | -w ∈ Complex.slitPlane} := by
    ext w
    constructor
    · rintro ⟨u, ⟨huR, huS⟩, rfl⟩
      exact ⟨by simpa [norm_neg] using huR, by simpa using huS⟩
    · rintro ⟨hwR, hwS⟩
      exact ⟨-w, ⟨by simpa [norm_neg] using hwR, hwS⟩, neg_neg w⟩
  rw [← himg]
  exact (isPreconnected_outer_slit hR).image _ continuous_neg.continuousOn

end MonodromySetup

section LocalBases

/-! ### Local Frobenius bases at `z = 0`, `z = ∞`, and `z = 1` -/

private noncomputable def domZeroLocal (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane,
    isOpen_ball.inter Complex.isOpen_slitPlane⟩

private noncomputable def domZeroNegLocal (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨ball (0 : ℂ) (frobZeroRadius D) ∩ {w : ℂ | -w ∈ Complex.slitPlane},
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage continuous_neg)⟩

lemma domZeroLocal_subset_domMain (D : InterlacingPair) :
    ball (0 : ℂ) (frobZeroRadius D) ∩ Complex.slitPlane ⊆ domMain := by
  intro z ⟨hzB, hzS⟩
  rcases Complex.mem_slitPlane_iff.mp hzS with hre | him
  · right
    have hlt : ‖z‖ < frobZeroRadius D := mem_ball_zero_iff.mp hzB
    have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
    exact ⟨hre, by linarith [frobZeroRadius_lt_half D]⟩
  · left; exact him

private lemma domZeroNegLocal_subset_domNeg (D : InterlacingPair) :
    (domZeroNegLocal D : Set ℂ) ⊆ domNeg := fun _ hw ↦ hw.2

/-- Global lift `e₀ j ∈ HyperSol D` of the `j`-th Frobenius solution at `z = 0`. -/
noncomputable def frobZeroSol (D : InterlacingPair) (j : Fin D.m) : HyperSol D :=
  (LinearODESol.restrictEquiv (U := domZeroLocal D) (domZeroLocal_subset_domMain D)
    isStarShapedAt_domMain (isStarShapedAt_ball_zero_slit (frobZeroRadius_pos D))
    (hypergeomMatrix_diffOn_domMain D)).symm
    (LinearODESol.ofScalar (Ω := domZeroLocal D) (frobZeroFun D j) (frobZeroFun_diffOn D j)
      fun _ hz ↦ frobZeroFun_ode D j hz.1 hz.2)

lemma frobZeroSol_toScalar (D : InterlacingPair) (j : Fin D.m) {z : ℂ}
    (hzR : z ∈ ball (0 : ℂ) (frobZeroRadius D)) (hzs : z ∈ Complex.slitPlane) :
    (frobZeroSol D j).toScalar D.hm z = frobZeroFun D j z :=
  restrictEquiv_symm_ofScalar_toScalar (domZeroLocal D) (domZeroLocal_subset_domMain D)
    (isStarShapedAt_ball_zero_slit (frobZeroRadius_pos D)) (frobZeroFun D j)
    (frobZeroFun_diffOn D j) (fun _ hz ↦ frobZeroFun_ode D j hz.1 hz.2) ⟨hzR, hzs⟩

lemma extNeg_frobZeroSol_toScalar (D : InterlacingPair) (j : Fin D.m) {z : ℂ}
    (hzR : z ∈ ball (0 : ℂ) (frobZeroRadius D)) (hzs : -z ∈ Complex.slitPlane) :
    (extNeg D (frobZeroSol D j)).toScalar D.hm z = frobZeroContFun D j z := by
  let A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
  let y₁ : LinearODESol (domZeroNegLocal D) A :=
    LinearODESol.restrict (domZeroNegLocal_subset_domNeg D) (extNeg D (frobZeroSol D j))
  let y₂ : LinearODESol (domZeroNegLocal D) A :=
    LinearODESol.ofScalar (Ω := domZeroNegLocal D) (frobZeroContFun D j)
      (frobZeroContFun_diffOn D j) fun _ hw ↦ frobZeroContFun_ode D j hw.1 hw.2
  have heq : y₁ = y₂ := by
    refine eq_of_toScalar_eqOn_open (Ω := domZeroNegLocal D)
      (isStarShapedAt_ball_zero_neg_slit (frobZeroRadius_pos D)).isPreconnected
      (V := ball (0 : ℂ) (frobZeroRadius D) ∩ {w : ℂ | 0 < w.im})
      (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw ↦ ⟨hw.1, Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simp [ne_of_gt (show 0 < w.im from hw.2)]))⟩)
      ⟨((frobZeroRadius D / 2 : ℝ) : ℂ) * Complex.I, ?_, by
        change 0 < (((frobZeroRadius D / 2 : ℝ) : ℂ) * Complex.I).im
        simp [frobZeroRadius_pos D]⟩
      fun w hw ↦ ?_
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [frobZeroRadius_pos D])]
      linarith [frobZeroRadius_pos D]
    · have hw_pos : 0 < w.im := hw.2
      have hwU : w ∈ domZeroNegLocal D :=
        ⟨hw.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_pos]))⟩
      have hws : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_gt hw_pos))
      have h1 : y₁.toScalar D.hm w = (extNeg D (frobZeroSol D j)).toScalar D.hm w := by
        simp [y₁, LinearODESol.toScalar_apply, hwU]
      have h2 : (extNeg D (frobZeroSol D j)).toScalar D.hm w =
          (frobZeroSol D j).toScalar D.hm w := by
        simp [LinearODESol.toScalar_apply, extNeg_apply_of_im_pos D _ hw_pos]
      rw [h1, h2, frobZeroSol_toScalar D j hw.1 hws, ← frobZeroContFun_eq_of_im_pos D j hw_pos]
      exact (ofScalar_toScalar (Ω := domZeroNegLocal D) _ _ _ hwU).symm
  have hzU : z ∈ domZeroNegLocal D := ⟨hzR, hzs⟩
  have hval := congrArg (fun s : LinearODESol (domZeroNegLocal D) A ↦ s.toScalar D.hm z) heq
  have h1 : y₁.toScalar D.hm z = (extNeg D (frobZeroSol D j)).toScalar D.hm z := by
    simp [y₁, LinearODESol.toScalar_apply, hzU]
  have h2 : y₂.toScalar D.hm z = frobZeroContFun D j z :=
    ofScalar_toScalar (Ω := domZeroNegLocal D) _ _ _ hzU
  rw [← h1, hval, h2]

private lemma monoZero_frobZeroSol (D : InterlacingPair) (j : Fin D.m) :
    monoZero D (frobZeroSol D j) =
      Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ)) • frobZeroSol D j := by
  refine eq_of_toScalar_eqOn_open isStarShapedAt_domMain.isPreconnected
    (V := ball (0 : ℂ) (frobZeroRadius D) ∩ {w : ℂ | w.im < 0})
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
    (fun w hw ↦ Or.inl (ne_of_lt (show w.im < 0 from hw.2)))
    ⟨-((frobZeroRadius D / 2 : ℝ) : ℂ) * Complex.I, ?_, by
      change (-((frobZeroRadius D / 2 : ℝ) : ℂ) * Complex.I).im < 0
      simp [frobZeroRadius_pos D]⟩
    fun w hw ↦ ?_
  · rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [frobZeroRadius_pos D])]
    linarith [frobZeroRadius_pos D]
  · have hw_neg : w.im < 0 := hw.2
    have hws : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt hw_neg))
    have hws' : -w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt hw_neg]))
    have h1 : (monoZero D (frobZeroSol D j)).toScalar D.hm w =
        (extNeg D (frobZeroSol D j)).toScalar D.hm w := by
      simp [LinearODESol.toScalar_apply, monoZero_apply_of_im_neg D _ hw_neg]
    rw [h1, extNeg_frobZeroSol_toScalar D j hw.1 hws', frobZeroContFun_eq_of_im_neg D j hw_neg,
      ← frobZeroSol_toScalar D j hw.1 hws]
    simp [LinearODESol.toScalar_apply]

private lemma frobZeroSol_linearIndependent (D : InterlacingPair) :
    LinearIndependent ℂ (frobZeroSol D) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine frobZeroFun_linearIndependent D c fun z hz ↦ ?_
  have hval := congrArg (fun y : HyperSol D ↦ y.toScalar D.hm z) hc
  rw [sum_smul_toScalar] at hval
  have hsum : ∑ j : Fin D.m, c j * (frobZeroSol D j).toScalar D.hm z =
      ∑ j : Fin D.m, c j * frobZeroFun D j z :=
    Finset.sum_congr rfl fun j _ ↦ by rw [frobZeroSol_toScalar D j hz.1 hz.2]
  rw [hsum] at hval
  simpa [LinearODESol.toScalar_apply] using hval

/-- Basis of `HyperSol D` formed by the Frobenius solutions at `z = 0`. -/
noncomputable def basisZero (D : InterlacingPair) : Module.Basis (Fin D.m) ℂ (HyperSol D) :=
  basisOfLinearIndependent D (frobZeroSol_linearIndependent D)

lemma basisZero_apply (D : InterlacingPair) (j : Fin D.m) :
    basisZero D j = frobZeroSol D j := by
  simp [basisZero, basisOfLinearIndependent]

lemma monoZero_basisZero (D : InterlacingPair) (j : Fin D.m) :
    monoZero D (basisZero D j) =
      Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ)) • basisZero D j := by
  rw [basisZero_apply, monoZero_frobZeroSol]

/-! #### Local Frobenius basis at `z = ∞` -/

private noncomputable def domInfUpper (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | frobInfRadius D < z.im}, isOpen_lt continuous_const Complex.continuous_im⟩

private noncomputable def domInfLower (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | z.im < -frobInfRadius D}, isOpen_lt Complex.continuous_im continuous_const⟩

private noncomputable def domInfSlit (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | frobInfRadius D < ‖z‖} ∩ Complex.slitPlane,
    (isOpen_lt continuous_const continuous_norm).inter Complex.isOpen_slitPlane⟩

private noncomputable def domInfNegSlit (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨{z : ℂ | frobInfRadius D < ‖z‖} ∩ {z : ℂ | -z ∈ Complex.slitPlane},
    (isOpen_lt continuous_const continuous_norm).inter
      (Complex.isOpen_slitPlane.preimage continuous_neg)⟩

private lemma isStarShapedAt_domInfUpper (D : InterlacingPair) :
    IsStarShapedAt (domInfUpper D : Set ℂ) (((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I) := by
  let p : ℂ := ((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I
  refine ⟨by change frobInfRadius D < p.im; simp [p], fun w hw t ht0 ht1 ↦ ?_⟩
  change frobInfRadius D < (p + (t : ℂ) * (w - p)).im
  have him : (p + (t : ℂ) * (w - p)).im = (1 - t) * (frobInfRadius D + 1) + t * w.im := by
    simp [p]; ring
  rw [him]
  have hwR : frobInfRadius D < w.im := hw
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · nlinarith

private lemma domInfUpper_subset_domMain (D : InterlacingPair) :
    (domInfUpper D : Set ℂ) ⊆ domMain := fun z hz ↦
  Or.inl (ne_of_gt (lt_trans (frobInfRadius_pos D) (show frobInfRadius D < z.im from hz)))

private lemma domInfUpper_subset_domInfSlit (D : InterlacingPair) :
    (domInfUpper D : Set ℂ) ⊆ domInfSlit D := fun z hz ↦
  ⟨lt_of_lt_of_le (show frobInfRadius D < z.im from hz) (Complex.im_le_norm z),
    Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt (lt_trans (frobInfRadius_pos D) (show frobInfRadius D < z.im from hz))))⟩

private lemma domInfUpper_subset_domInfNegSlit (D : InterlacingPair) :
    (domInfUpper D : Set ℂ) ⊆ domInfNegSlit D := fun z hz ↦
  ⟨lt_of_lt_of_le (show frobInfRadius D < z.im from hz) (Complex.im_le_norm z),
    Complex.mem_slitPlane_iff.mpr (Or.inr (by
      simp [ne_of_gt (lt_trans (frobInfRadius_pos D) (show frobInfRadius D < z.im from hz))]))⟩

private lemma domInfLower_subset_domInfSlit (D : InterlacingPair) :
    (domInfLower D : Set ℂ) ⊆ domInfSlit D := fun z hz ↦ by
  have hz_im : z.im < -frobInfRadius D := hz
  have hz' : frobInfRadius D < -z.im := by linarith
  have hle : -z.im ≤ ‖z‖ := by
    have h1 := Complex.abs_im_le_norm z
    rw [abs_of_neg (by linarith [frobInfRadius_pos D])] at h1
    exact h1
  exact ⟨lt_of_lt_of_le hz' hle,
    Complex.mem_slitPlane_iff.mpr (Or.inr (ne_of_lt (by linarith [frobInfRadius_pos D])))⟩

private lemma domInfLower_subset_domInfNegSlit (D : InterlacingPair) :
    (domInfLower D : Set ℂ) ⊆ domInfNegSlit D := fun z hz ↦ by
  have hz_im : z.im < -frobInfRadius D := hz
  refine ⟨(domInfLower_subset_domInfSlit D hz).1, ?_⟩
  exact Complex.mem_slitPlane_iff.mpr
    (Or.inr (by simp [ne_of_lt (by linarith [frobInfRadius_pos D] : z.im < 0)]))

lemma domInfSlit_subset_domInf (D : InterlacingPair) :
    {z : ℂ | frobInfRadius D < ‖z‖} ∩ Complex.slitPlane ⊆ domInf := by
  intro z ⟨hzR, hzS⟩
  have hzR' : frobInfRadius D < ‖z‖ := hzR
  change z - 1 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff] at hzS ⊢
  rcases hzS with hre | him
  · by_cases him0 : z.im = 0
    · left
      have hnorm : ‖z‖ = z.re := by
        have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
        conv_lhs => rw [h1]
        rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
      simp only [Complex.sub_re, Complex.one_re]
      linarith [frobInfRadius_gt_two D]
    · right; simpa using him0
  · right; simpa using him

private lemma domInfNegSlit_subset_domNeg (D : InterlacingPair) :
    (domInfNegSlit D : Set ℂ) ⊆ domNeg := fun _ hz ↦ hz.2

/-- Global lift `e_∞ k ∈ HyperSol D` of the `k`-th Frobenius solution at `z = ∞`. -/
noncomputable def frobInfSol (D : InterlacingPair) (k : Fin D.m) : HyperSol D :=
  (LinearODESol.restrictEquiv (domInfUpper_subset_domMain D) isStarShapedAt_domMain
    (isStarShapedAt_domInfUpper D) (hypergeomMatrix_diffOn_domMain D)).symm
    (LinearODESol.ofScalar (Ω := domInfUpper D) (frobInfFun D k)
      ((frobInfFun_diffOn D k).mono (domInfUpper_subset_domInfSlit D))
      fun _ hz ↦ frobInfFun_ode D k (domInfUpper_subset_domInfSlit D hz).1
        (domInfUpper_subset_domInfSlit D hz).2)

private lemma frobInfSol_toScalar_upper (D : InterlacingPair) (k : Fin D.m) {z : ℂ}
    (hz : frobInfRadius D < z.im) :
    (frobInfSol D k).toScalar D.hm z = frobInfFun D k z :=
  restrictEquiv_symm_ofScalar_toScalar (domInfUpper D) (domInfUpper_subset_domMain D)
    (isStarShapedAt_domInfUpper D) (frobInfFun D k)
    ((frobInfFun_diffOn D k).mono (domInfUpper_subset_domInfSlit D))
    (fun _ h ↦ frobInfFun_ode D k (domInfUpper_subset_domInfSlit D h).1
      (domInfUpper_subset_domInfSlit D h).2)
    hz

lemma extInf_frobInfSol_toScalar (D : InterlacingPair) (k : Fin D.m) {z : ℂ}
    (hzR : frobInfRadius D < ‖z‖) (hzs : z ∈ Complex.slitPlane) :
    (extInf D (frobInfSol D k)).toScalar D.hm z = frobInfFun D k z := by
  let A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
  let y₁ : LinearODESol (domInfSlit D) A :=
    LinearODESol.restrict (U := domInfSlit D) (domInfSlit_subset_domInf D)
      (extInf D (frobInfSol D k))
  let y₂ : LinearODESol (domInfSlit D) A :=
    LinearODESol.ofScalar (Ω := domInfSlit D) (frobInfFun D k) (frobInfFun_diffOn D k)
      fun _ hw ↦ frobInfFun_ode D k hw.1 hw.2
  have heq : y₁ = y₂ := by
    refine eq_of_toScalar_eqOn_open (Ω := domInfSlit D)
      (isPreconnected_outer_slit (frobInfRadius_pos D))
      (V := domInfUpper D) (domInfUpper D).isOpen (domInfUpper_subset_domInfSlit D)
      ⟨((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I, (isStarShapedAt_domInfUpper D).1⟩
      fun w hw ↦ ?_
    have hwS : w ∈ domInfSlit D := domInfUpper_subset_domInfSlit D hw
    have hw_pos : 0 < w.im := lt_trans (frobInfRadius_pos D) (show frobInfRadius D < w.im from hw)
    have h1 : y₁.toScalar D.hm w = (extInf D (frobInfSol D k)).toScalar D.hm w :=
      congrFun (LinearODESol.restrict_apply_of_mem (U := domInfSlit D) (domInfSlit_subset_domInf D)
        (extInf D (frobInfSol D k)) hwS) ⟨0, D.hm⟩
    have h2 : (extInf D (frobInfSol D k)).toScalar D.hm w =
        (frobInfSol D k).toScalar D.hm w := by
      simp [LinearODESol.toScalar_apply, extInf_apply_of_im_pos D _ hw_pos]
    rw [h1, h2, frobInfSol_toScalar_upper D k hw]
    exact (ofScalar_toScalar (Ω := domInfSlit D) _ _ _ hwS).symm
  have hzS : z ∈ domInfSlit D := ⟨hzR, hzs⟩
  have hval := congrArg (fun s : LinearODESol (domInfSlit D) A ↦ s.toScalar D.hm z) heq
  have h1 : y₁.toScalar D.hm z = (extInf D (frobInfSol D k)).toScalar D.hm z :=
    congrFun (LinearODESol.restrict_apply_of_mem (U := domInfSlit D) (domInfSlit_subset_domInf D)
      (extInf D (frobInfSol D k)) hzS) ⟨0, D.hm⟩
  have h2 : y₂.toScalar D.hm z = frobInfFun D k z :=
    ofScalar_toScalar (Ω := domInfSlit D) _ _ _ hzS
  rw [← h1, hval, h2]

lemma extNeg_frobInfSol_toScalar (D : InterlacingPair) (k : Fin D.m) {z : ℂ}
    (hzR : frobInfRadius D < ‖z‖) (hzs : -z ∈ Complex.slitPlane) :
    (extNeg D (frobInfSol D k)).toScalar D.hm z = frobInfContFun D k z := by
  let A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
  let y₁ : LinearODESol (domInfNegSlit D) A :=
    LinearODESol.restrict (domInfNegSlit_subset_domNeg D) (extNeg D (frobInfSol D k))
  let y₂ : LinearODESol (domInfNegSlit D) A :=
    LinearODESol.ofScalar (Ω := domInfNegSlit D) (frobInfContFun D k) (frobInfContFun_diffOn D k)
      fun _ hw ↦ frobInfContFun_ode D k hw.1 hw.2
  have heq : y₁ = y₂ := by
    refine eq_of_toScalar_eqOn_open (Ω := domInfNegSlit D)
      (isPreconnected_outer_neg_slit (frobInfRadius_pos D))
      (V := domInfUpper D) (domInfUpper D).isOpen (domInfUpper_subset_domInfNegSlit D)
      ⟨((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I, (isStarShapedAt_domInfUpper D).1⟩
      fun w hw ↦ ?_
    have hwS : w ∈ domInfNegSlit D := domInfUpper_subset_domInfNegSlit D hw
    have hw_pos : 0 < w.im := lt_trans (frobInfRadius_pos D) (show frobInfRadius D < w.im from hw)
    have h1 : y₁.toScalar D.hm w = (extNeg D (frobInfSol D k)).toScalar D.hm w := by
      simp [y₁, LinearODESol.toScalar_apply, hwS]
    have h2 : (extNeg D (frobInfSol D k)).toScalar D.hm w =
        (frobInfSol D k).toScalar D.hm w := by
      simp [LinearODESol.toScalar_apply, extNeg_apply_of_im_pos D _ hw_pos]
    rw [h1, h2, frobInfSol_toScalar_upper D k hw, ← frobInfContFun_eq_of_im_pos D k hw_pos]
    exact (ofScalar_toScalar (Ω := domInfNegSlit D) _ _ _ hwS).symm
  have hzS : z ∈ domInfNegSlit D := ⟨hzR, hzs⟩
  have hval := congrArg (fun s : LinearODESol (domInfNegSlit D) A ↦ s.toScalar D.hm z) heq
  have h1 : y₁.toScalar D.hm z = (extNeg D (frobInfSol D k)).toScalar D.hm z := by
    simp [y₁, LinearODESol.toScalar_apply, hzS]
  have h2 : y₂.toScalar D.hm z = frobInfContFun D k z :=
    ofScalar_toScalar (Ω := domInfNegSlit D) _ _ _ hzS
  rw [← h1, hval, h2]

private lemma monoZero_eq_smul_monoOne_frobInfSol (D : InterlacingPair) (k : Fin D.m) :
    monoZero D (frobInfSol D k) =
      Complex.exp (-2 * Real.pi * Complex.I * (D.α k : ℂ)) • monoOne D (frobInfSol D k) := by
  refine eq_of_toScalar_eqOn_open isStarShapedAt_domMain.isPreconnected
    (V := domInfLower D) (domInfLower D).isOpen
    (fun w hw ↦ Or.inl (ne_of_lt (by
      have hw_im : w.im < -frobInfRadius D := hw
      linarith [frobInfRadius_pos D])))
    ⟨-((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I, by
      change (-((frobInfRadius D + 1 : ℝ) : ℂ) * Complex.I).im < -frobInfRadius D; simp⟩
    fun w hw ↦ ?_
  have hw_neg : w.im < 0 := by linarith [frobInfRadius_pos D, show w.im < -frobInfRadius D from hw]
  have hwS := domInfLower_subset_domInfSlit D hw
  have hwN := domInfLower_subset_domInfNegSlit D hw
  have h1 : (monoZero D (frobInfSol D k)).toScalar D.hm w =
      (extNeg D (frobInfSol D k)).toScalar D.hm w := by
    simp [LinearODESol.toScalar_apply, monoZero_apply_of_im_neg D _ hw_neg]
  have h2 : (monoOne D (frobInfSol D k)).toScalar D.hm w =
      (extInf D (frobInfSol D k)).toScalar D.hm w := by
    simp [LinearODESol.toScalar_apply, monoOne_apply_of_im_neg D _ hw_neg]
  rw [h1, extNeg_frobInfSol_toScalar D k hwN.1 hwN.2, frobInfContFun_eq_of_im_neg D k hw_neg,
    ← extInf_frobInfSol_toScalar D k hwS.1 hwS.2, ← h2]
  simp [LinearODESol.toScalar_apply]

private lemma frobInfSol_linearIndependent (D : InterlacingPair) :
    LinearIndependent ℂ (frobInfSol D) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hext : extInf D (∑ k : Fin D.m, c k • frobInfSol D k) = 0 := by rw [hc, map_zero]
  refine frobInfFun_linearIndependent D c fun z hz ↦ ?_
  have hval := congrArg (fun y : LinearODESol domInf
      (hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))) ↦ y.toScalar D.hm z) hext
  rw [map_sum] at hval
  simp only [map_smul] at hval
  rw [sum_smul_toScalar] at hval
  have hsum : ∑ k : Fin D.m, c k * (extInf D (frobInfSol D k)).toScalar D.hm z =
      ∑ k : Fin D.m, c k * frobInfFun D k z :=
    Finset.sum_congr rfl fun k _ ↦ by rw [extInf_frobInfSol_toScalar D k hz.1 hz.2]
  rw [hsum] at hval
  simpa [LinearODESol.toScalar_apply] using hval

/-- Basis of `HyperSol D` formed by the Frobenius solutions at `z = ∞`. -/
noncomputable def basisInf (D : InterlacingPair) : Module.Basis (Fin D.m) ℂ (HyperSol D) :=
  basisOfLinearIndependent D (frobInfSol_linearIndependent D)

lemma basisInf_apply (D : InterlacingPair) (k : Fin D.m) :
    basisInf D k = frobInfSol D k := by
  simp [basisInf, basisOfLinearIndependent]

lemma monoOne_symm_monoZero_basisInf (D : InterlacingPair) (k : Fin D.m) :
    (monoOne D).symm (monoZero D (basisInf D k)) =
      Complex.exp (-2 * Real.pi * Complex.I * (D.α k : ℂ)) • basisInf D k := by
  simp [basisInf_apply, monoZero_eq_smul_monoOne_frobInfSol]

/-! #### Local Frobenius basis at `z = 1` -/

private noncomputable def domOneLeft (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane},
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))⟩

private noncomputable def domOneRight (D : InterlacingPair) : TopologicalSpace.Opens ℂ :=
  ⟨ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | w - 1 ∈ Complex.slitPlane},
    isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const))⟩

lemma domOneLeft_subset_domMain (D : InterlacingPair) :
    ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane} ⊆ domMain := by
  intro z ⟨hzB, hzS⟩
  rcases Complex.mem_slitPlane_iff.mp hzS with hre | him
  · right
    have hlt : ‖z - 1‖ < frobOneRadius D := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
    have hre1 : z.re < 1 := by simp only [Complex.sub_re, Complex.one_re] at hre; linarith
    have hdist : 1 - z.re ≤ ‖z - 1‖ := by
      have h1 := Complex.re_le_norm (1 - z)
      rw [norm_sub_rev] at h1
      simpa using h1
    exact ⟨by linarith [frobOneRadius_lt_half D], hre1⟩
  · left
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] at him
    exact him

private lemma domOneRight_subset_domInf (D : InterlacingPair) :
    (domOneRight D : Set ℂ) ⊆ domInf := fun _ hw ↦ hw.2

/-- Global lift `e₁_holo j ∈ HyperSol D` of the `j`-th holomorphic solution at `z = 1`. -/
private noncomputable def frobOneHoloSol (D : InterlacingPair) (j : Fin (D.m - 1)) : HyperSol D :=
  (LinearODESol.restrictEquiv (U := domOneLeft D) (domOneLeft_subset_domMain D)
    isStarShapedAt_domMain (isStarShapedAt_ball_one_left (frobOneRadius_pos D))
    (hypergeomMatrix_diffOn_domMain D)).symm
    (LinearODESol.ofScalar (Ω := domOneLeft D) (frobOneHoloFun D j)
      ((frobOneHoloFun_diffOn D j).mono Set.inter_subset_left)
      fun _ hz ↦ frobOneHoloFun_ode D j hz.1
        (fun h1 ↦ Complex.slitPlane_ne_zero (by simpa [h1] using hz.2) rfl))

/-- Global lift `e₁_sing ∈ HyperSol D` of the `(1 - z)^{-1/2}`-branching solution at `z = 1`. -/
private noncomputable def frobOneSingSol (D : InterlacingPair) : HyperSol D :=
  (LinearODESol.restrictEquiv (U := domOneLeft D) (domOneLeft_subset_domMain D)
    isStarShapedAt_domMain (isStarShapedAt_ball_one_left (frobOneRadius_pos D))
    (hypergeomMatrix_diffOn_domMain D)).symm
    (LinearODESol.ofScalar (Ω := domOneLeft D) (frobOneSingFun D) (frobOneSingFun_diffOn D)
      fun _ hz ↦ frobOneSingFun_ode D hz.1 hz.2)

private lemma frobOneHoloSol_toScalar (D : InterlacingPair) (j : Fin (D.m - 1)) {z : ℂ}
    (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    (frobOneHoloSol D j).toScalar D.hm z = frobOneHoloFun D j z :=
  restrictEquiv_symm_ofScalar_toScalar (domOneLeft D) (domOneLeft_subset_domMain D)
    (isStarShapedAt_ball_one_left (frobOneRadius_pos D)) (frobOneHoloFun D j)
    ((frobOneHoloFun_diffOn D j).mono Set.inter_subset_left)
    (fun _ hz ↦ frobOneHoloFun_ode D j hz.1
      (fun h1 ↦ Complex.slitPlane_ne_zero (by simpa [h1] using hz.2) rfl))
    ⟨hzR, hzs⟩

private lemma frobOneSingSol_toScalar (D : InterlacingPair) {z : ℂ}
    (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    (frobOneSingSol D).toScalar D.hm z = frobOneSingFun D z :=
  restrictEquiv_symm_ofScalar_toScalar (domOneLeft D) (domOneLeft_subset_domMain D)
    (isStarShapedAt_ball_one_left (frobOneRadius_pos D)) (frobOneSingFun D)
    (frobOneSingFun_diffOn D) (fun _ hz ↦ frobOneSingFun_ode D hz.1 hz.2) ⟨hzR, hzs⟩

private lemma mem_ball_one_half_I (D : InterlacingPair) (s : ℝ) (hs : |s| = 1) :
    1 + ((s * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I ∈ ball (1 : ℂ) (frobOneRadius D) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : 1 + ((s * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I - 1 =
      ((s * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I := by ring
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs,
    one_mul, abs_of_pos (half_pos (frobOneRadius_pos D))]
  linarith [frobOneRadius_pos D]

private lemma extInf_frobOneHoloSol_toScalar (D : InterlacingPair) (j : Fin (D.m - 1)) {z : ℂ}
    (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : z - 1 ∈ Complex.slitPlane) :
    (extInf D (frobOneHoloSol D j)).toScalar D.hm z = frobOneHoloFun D j z := by
  let A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
  let y₁ : LinearODESol (domOneRight D) A :=
    LinearODESol.restrict (domOneRight_subset_domInf D) (extInf D (frobOneHoloSol D j))
  let y₂ : LinearODESol (domOneRight D) A :=
    LinearODESol.ofScalar (Ω := domOneRight D) (frobOneHoloFun D j)
      ((frobOneHoloFun_diffOn D j).mono Set.inter_subset_left)
      fun _ hw ↦ frobOneHoloFun_ode D j hw.1
        (fun h1 ↦ Complex.slitPlane_ne_zero (by simpa [h1] using hw.2) rfl)
  have heq : y₁ = y₂ := by
    refine eq_of_toScalar_eqOn_open (Ω := domOneRight D)
      (isStarShapedAt_ball_one_right (frobOneRadius_pos D)).isPreconnected
      (V := ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 0 < w.im})
      (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw ↦ ⟨hw.1, Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simp [ne_of_gt (show 0 < w.im from hw.2)]))⟩)
      ⟨1 + ((1 * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I,
        mem_ball_one_half_I D 1 (by norm_num), by
        change 0 < (1 + ((1 * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I).im
        simp [frobOneRadius_pos D]⟩
      fun w hw ↦ ?_
    have hw_pos : 0 < w.im := hw.2
    have hwU : w ∈ domOneRight D :=
      ⟨hw.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_pos]))⟩
    have hws : 1 - w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_pos]))
    have h1 : y₁.toScalar D.hm w = (extInf D (frobOneHoloSol D j)).toScalar D.hm w :=
      congrFun (LinearODESol.restrict_apply_of_mem (U := domOneRight D)
        (domOneRight_subset_domInf D) _ hwU) ⟨0, D.hm⟩
    have h2 : (extInf D (frobOneHoloSol D j)).toScalar D.hm w =
        (frobOneHoloSol D j).toScalar D.hm w := by
      simp [LinearODESol.toScalar_apply, extInf_apply_of_im_pos D _ hw_pos]
    rw [h1, h2, frobOneHoloSol_toScalar D j hw.1 hws]
    exact (ofScalar_toScalar (Ω := domOneRight D) _ _ _ hwU).symm
  have hzU : z ∈ domOneRight D := ⟨hzR, hzs⟩
  have hval := congrArg (fun s : LinearODESol (domOneRight D) A ↦ s.toScalar D.hm z) heq
  have h1 : y₁.toScalar D.hm z = (extInf D (frobOneHoloSol D j)).toScalar D.hm z :=
    congrFun (LinearODESol.restrict_apply_of_mem (U := domOneRight D)
      (domOneRight_subset_domInf D) _ hzU) ⟨0, D.hm⟩
  rw [← h1, hval]
  exact ofScalar_toScalar (Ω := domOneRight D) _ _ _ hzU

private lemma extInf_frobOneSingSol_toScalar (D : InterlacingPair) {z : ℂ}
    (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : z - 1 ∈ Complex.slitPlane) :
    (extInf D (frobOneSingSol D)).toScalar D.hm z = frobOneSingContFun D z := by
  let A := hypergeomMatrix (fun i ↦ (D.α i : ℂ)) (fun j ↦ (D.β j : ℂ))
  let y₁ : LinearODESol (domOneRight D) A :=
    LinearODESol.restrict (domOneRight_subset_domInf D) (extInf D (frobOneSingSol D))
  let y₂ : LinearODESol (domOneRight D) A :=
    LinearODESol.ofScalar (Ω := domOneRight D) (frobOneSingContFun D)
      (frobOneSingContFun_diffOn D) fun _ hw ↦ frobOneSingContFun_ode D hw.1 hw.2
  have heq : y₁ = y₂ := by
    refine eq_of_toScalar_eqOn_open (Ω := domOneRight D)
      (isStarShapedAt_ball_one_right (frobOneRadius_pos D)).isPreconnected
      (V := ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 0 < w.im})
      (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
      (fun w hw ↦ ⟨hw.1, Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simp [ne_of_gt (show 0 < w.im from hw.2)]))⟩)
      ⟨1 + ((1 * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I,
        mem_ball_one_half_I D 1 (by norm_num), by
        change 0 < (1 + ((1 * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I).im
        simp [frobOneRadius_pos D]⟩
      fun w hw ↦ ?_
    have hw_pos : 0 < w.im := hw.2
    have hwU : w ∈ domOneRight D :=
      ⟨hw.1, Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_pos]))⟩
    have hws : 1 - w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_gt hw_pos]))
    have h1 : y₁.toScalar D.hm w = (extInf D (frobOneSingSol D)).toScalar D.hm w :=
      congrFun (LinearODESol.restrict_apply_of_mem (U := domOneRight D)
        (domOneRight_subset_domInf D) _ hwU) ⟨0, D.hm⟩
    have h2 : (extInf D (frobOneSingSol D)).toScalar D.hm w =
        (frobOneSingSol D).toScalar D.hm w := by
      simp [LinearODESol.toScalar_apply, extInf_apply_of_im_pos D _ hw_pos]
    rw [h1, h2, frobOneSingSol_toScalar D hw.1 hws, ← frobOneSingContFun_eq_of_im_pos D hw_pos]
    exact (ofScalar_toScalar (Ω := domOneRight D) _ _ _ hwU).symm
  have hzU : z ∈ domOneRight D := ⟨hzR, hzs⟩
  have hval := congrArg (fun s : LinearODESol (domOneRight D) A ↦ s.toScalar D.hm z) heq
  have h1 : y₁.toScalar D.hm z = (extInf D (frobOneSingSol D)).toScalar D.hm z :=
    congrFun (LinearODESol.restrict_apply_of_mem (U := domOneRight D)
      (domOneRight_subset_domInf D) _ hzU) ⟨0, D.hm⟩
  rw [← h1, hval]
  exact ofScalar_toScalar (Ω := domOneRight D) _ _ _ hzU

private lemma monoOne_frobOneHoloSol (D : InterlacingPair) (j : Fin (D.m - 1)) :
    monoOne D (frobOneHoloSol D j) = frobOneHoloSol D j := by
  refine eq_of_toScalar_eqOn_open isStarShapedAt_domMain.isPreconnected
    (V := ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | w.im < 0})
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
    (fun w hw ↦ Or.inl (ne_of_lt (show w.im < 0 from hw.2)))
    ⟨1 + (((-1) * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I,
      mem_ball_one_half_I D (-1) (by norm_num), by
      change (1 + (((-1) * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I).im < 0
      simp [frobOneRadius_pos D]⟩
    fun w hw ↦ ?_
  have hw_neg : w.im < 0 := hw.2
  have hws1 : 1 - w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt hw_neg]))
  have hws2 : w - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt hw_neg]))
  have h1 : (monoOne D (frobOneHoloSol D j)).toScalar D.hm w =
      (extInf D (frobOneHoloSol D j)).toScalar D.hm w := by
    simp [LinearODESol.toScalar_apply, monoOne_apply_of_im_neg D _ hw_neg]
  rw [h1, extInf_frobOneHoloSol_toScalar D j hw.1 hws2, frobOneHoloSol_toScalar D j hw.1 hws1]

private lemma monoOne_frobOneSingSol (D : InterlacingPair) :
    monoOne D (frobOneSingSol D) = -(frobOneSingSol D) := by
  refine eq_of_toScalar_eqOn_open isStarShapedAt_domMain.isPreconnected
    (V := ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | w.im < 0})
    (isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const))
    (fun w hw ↦ Or.inl (ne_of_lt (show w.im < 0 from hw.2)))
    ⟨1 + (((-1) * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I,
      mem_ball_one_half_I D (-1) (by norm_num), by
      change (1 + (((-1) * (frobOneRadius D / 2) : ℝ) : ℂ) * Complex.I).im < 0
      simp [frobOneRadius_pos D]⟩
    fun w hw ↦ ?_
  have hw_neg : w.im < 0 := hw.2
  have hws1 : 1 - w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt hw_neg]))
  have hws2 : w - 1 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [ne_of_lt hw_neg]))
  have h1 : (monoOne D (frobOneSingSol D)).toScalar D.hm w =
      (extInf D (frobOneSingSol D)).toScalar D.hm w := by
    simp [LinearODESol.toScalar_apply, monoOne_apply_of_im_neg D _ hw_neg]
  rw [h1, extInf_frobOneSingSol_toScalar D hw.1 hws2, frobOneSingContFun_eq_of_im_neg D hw_neg,
    ← frobOneSingSol_toScalar D hw.1 hws1]
  simp [LinearODESol.toScalar_apply]

/-- Combined family of `m` Frobenius solutions at `z = 1` (`0..m-2` holomorphic, `m-1` singular). -/
noncomputable def frobOneSol (D : InterlacingPair) (i : Fin D.m) : HyperSol D :=
  if hi : i.1 < D.m - 1 then frobOneHoloSol D ⟨i.1, hi⟩ else frobOneSingSol D

lemma frobOneSol_toScalar_of_lt (D : InterlacingPair) {i : Fin D.m} (hi : i.1 < D.m - 1)
    {z : ℂ} (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    (frobOneSol D i).toScalar D.hm z = frobOneHoloFun D ⟨i.1, hi⟩ z := by
  simp only [frobOneSol, hi, ↓reduceDIte]
  exact frobOneHoloSol_toScalar D ⟨i.1, hi⟩ hzR hzs

lemma frobOneSol_toScalar_of_not_lt (D : InterlacingPair) {i : Fin D.m} (hi : ¬ i.1 < D.m - 1)
    {z : ℂ} (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : 1 - z ∈ Complex.slitPlane) :
    (frobOneSol D i).toScalar D.hm z = frobOneSingFun D z := by
  simp only [frobOneSol, hi, ↓reduceDIte]
  exact frobOneSingSol_toScalar D hzR hzs

lemma extInf_frobOneSol_toScalar_of_lt (D : InterlacingPair) {i : Fin D.m} (hi : i.1 < D.m - 1)
    {z : ℂ} (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D)) (hzs : z - 1 ∈ Complex.slitPlane) :
    (extInf D (frobOneSol D i)).toScalar D.hm z = frobOneHoloFun D ⟨i.1, hi⟩ z := by
  simp only [frobOneSol, hi, ↓reduceDIte]
  exact extInf_frobOneHoloSol_toScalar D ⟨i.1, hi⟩ hzR hzs

lemma extInf_frobOneSol_toScalar_of_not_lt (D : InterlacingPair) {i : Fin D.m}
    (hi : ¬ i.1 < D.m - 1) {z : ℂ} (hzR : z ∈ ball (1 : ℂ) (frobOneRadius D))
    (hzs : z - 1 ∈ Complex.slitPlane) :
    (extInf D (frobOneSol D i)).toScalar D.hm z = frobOneSingContFun D z := by
  simp only [frobOneSol, hi, ↓reduceDIte]
  exact extInf_frobOneSingSol_toScalar D hzR hzs

private lemma frobOneSol_linearIndependent (D : InterlacingPair) :
    LinearIndependent ℂ (frobOneSol D) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let last : Fin D.m := ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
  let cH : Fin (D.m - 1) → ℂ := fun j ↦ c ⟨j.1, by omega⟩
  have hzero : ∀ z ∈ ball (1 : ℂ) (frobOneRadius D) ∩ {w : ℂ | 1 - w ∈ Complex.slitPlane},
      (∑ j : Fin (D.m - 1), cH j * frobOneHoloFun D j z) + c last * frobOneSingFun D z = 0 := by
    intro z hz
    have hval := congrArg (fun y : HyperSol D ↦ y.toScalar D.hm z) hc
    rw [sum_smul_toScalar] at hval
    have hsum : ∑ i : Fin D.m, c i * (frobOneSol D i).toScalar D.hm z =
        (∑ j : Fin (D.m - 1), cH j * frobOneHoloFun D j z) + c last * frobOneSingFun D z := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm]
      congr 1
      · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
            have hne : i ≠ last := (Finset.mem_erase.mp hi).1
            have : i.1 ≠ D.m - 1 := fun h ↦ hne (Fin.ext h)
            omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro i₁ _ i₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin (D.m - 1) → ℕ) h)
        · intro j _
          refine ⟨⟨j.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩, rfl⟩
          have : j.1 = D.m - 1 := congrArg Fin.val h
          omega
        · intro i hi
          have hne : i ≠ last := (Finset.mem_erase.mp hi).1
          have hlt : i.1 < D.m - 1 := by
            have : i.1 ≠ D.m - 1 := fun h ↦ hne (Fin.ext h)
            omega
          rw [frobOneSol_toScalar_of_lt D hlt hz.1 hz.2]
      · have hnot : ¬ last.1 < D.m - 1 := by simp [last]
        rw [frobOneSol_toScalar_of_not_lt D hnot hz.1 hz.2]
    rw [hsum] at hval
    simpa [LinearODESol.toScalar_apply] using hval
  obtain ⟨hH, hS⟩ := frobOneFun_linearIndependent D cH (c last) hzero
  intro i
  by_cases hi : i.1 < D.m - 1
  · exact hH ⟨i.1, hi⟩
  · have : i = last := Fin.ext (by dsimp [last]; omega)
    rwa [this]

/-- Basis of `HyperSol D` formed by the Frobenius solutions at `z = 1`. -/
noncomputable def basisOne (D : InterlacingPair) : Module.Basis (Fin D.m) ℂ (HyperSol D) :=
  basisOfLinearIndependent D (frobOneSol_linearIndependent D)

lemma basisOne_apply (D : InterlacingPair) (i : Fin D.m) :
    basisOne D i = frobOneSol D i := by
  simp [basisOne, basisOfLinearIndependent]

lemma monoOne_symm_basisOne (D : InterlacingPair) (i : Fin D.m) :
    (monoOne D).symm (basisOne D i) =
      if i.1 < D.m - 1 then basisOne D i else -(basisOne D i) := by
  rw [basisOne_apply, frobOneSol]
  split_ifs with hi
  · simpa using congrArg (monoOne D).symm (monoOne_frobOneHoloSol D ⟨i.1, hi⟩).symm
  · have h' : -(monoOne D).symm (frobOneSingSol D) = frobOneSingSol D := by
      simpa [map_neg] using congrArg (monoOne D).symm (monoOne_frobOneSingSol D).symm
    exact neg_eq_iff_eq_neg.mp h'

end LocalBases

section MonodromyFiniteness

/-! ### Applying Beukers–Heckman monodromy finiteness -/

private lemma charpoly_diagonal {m : ℕ} (d : Fin m → ℂ) :
    (Matrix.diagonal d).charpoly = ∏ i : Fin m, (Polynomial.X - Polynomial.C (d i)) := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  have heq : Matrix.scalar (Fin m) Polynomial.X -
      (Polynomial.C.mapMatrix (Matrix.diagonal d)) =
      Matrix.diagonal fun i : Fin m ↦ Polynomial.X - Polynomial.C (d i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.scalar]
    · simp [Matrix.scalar, h]
  rw [heq, Matrix.det_diagonal]

private lemma prod_exp_neg_β_eq_polyB (D : InterlacingPair) :
    (∏ j : Fin D.m, (Polynomial.X -
        Polynomial.C (Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ))))) =
      D.polyB.map (Int.castRingHom ℂ) := by
  rw [D.polyB_eq_prod]
  let last : Fin D.m := ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
  let σ : Fin D.m → Fin D.m := fun j ↦
    if hj : j.1 + 1 < D.m then ⟨D.m - 2 - j.1, by omega⟩ else last
  refine Finset.prod_bij (fun j _ ↦ σ j) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ j _ hij
    dsimp only [σ] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
    · exfalso; have := congrArg Fin.val hij; dsimp [last] at this; omega
    · exfalso; have := congrArg Fin.val hij; dsimp [last] at this; omega
    · exact Fin.ext (by omega)
  · intro k _
    refine ⟨σ k, Finset.mem_univ _, ?_⟩
    dsimp only [σ]
    by_cases hk : k.1 + 1 < D.m
    · have hk' : (⟨D.m - 2 - k.1, by omega⟩ : Fin D.m).1 + 1 < D.m := by dsimp; omega
      simp only [hk, hk', ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
    · have hnot : ¬ last.1 + 1 < D.m := by dsimp [last]; omega
      simp only [hk, hnot, ↓reduceDIte]
      exact Fin.ext (by dsimp [last]; omega)
  · intro j _
    congr 2
    dsimp only [σ]
    split_ifs with hj
    · have hsym := D.β_symm j hj
      have hcast : (D.β ⟨D.m - 2 - j.1, by omega⟩ : ℂ) = 1 - (D.β j : ℂ) := by
        exact_mod_cast hsym
      rw [hcast]
      have hsplit : 2 * Real.pi * Complex.I * (1 - (D.β j : ℂ)) =
          2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I * (D.β j : ℂ)) := by ring
      rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    · have hjl : j = last := Fin.ext (by dsimp [last]; omega)
      subst hjl
      have h1 : (D.β last : ℂ) = 1 := by exact_mod_cast D.β_last
      rw [h1, mul_one, mul_one]
      have hneg : (-2 * Real.pi * Complex.I : ℂ) = -(2 * Real.pi * Complex.I) := by ring
      rw [hneg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private lemma prod_exp_neg_α_eq_polyA (D : InterlacingPair) :
    (∏ i : Fin D.m, (Polynomial.X -
        Polynomial.C (Complex.exp (-2 * Real.pi * Complex.I * (D.α i : ℂ))))) =
      D.polyA.map (Int.castRingHom ℂ) := by
  rw [D.polyA_eq_prod]
  let σ : Fin D.m → Fin D.m := fun i ↦ ⟨D.m - 1 - i.1, by omega⟩
  refine Finset.prod_bij (fun i _ ↦ σ i) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ j _ hij
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp [σ] at this; omega)
  · intro k _
    exact ⟨σ k, Finset.mem_univ _, Fin.ext (by dsimp [σ]; omega)⟩
  · intro i _
    congr 2
    have hsym := D.α_symm i
    have hcast : (D.α (σ i) : ℂ) = 1 - (D.α i : ℂ) := by exact_mod_cast hsym
    rw [hcast]
    have hsplit : 2 * Real.pi * Complex.I * (1 - (D.α i : ℂ)) =
        2 * Real.pi * Complex.I + (-2 * Real.pi * Complex.I * (D.α i : ℂ)) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]

/-- Convert a `ℂ`-linear automorphism of `HyperSol D` to `GL(Fin D.m, ℂ)` in basis `basisZero D`. -/
noncomputable def toGL (D : InterlacingPair) (T : HyperSol D ≃ₗ[ℂ] HyperSol D) :
    Matrix.GeneralLinearGroup (Fin D.m) ℂ :=
  { val := LinearMap.toMatrix (basisZero D) (basisZero D) T.toLinearMap
    inv := LinearMap.toMatrix (basisZero D) (basisZero D) T.symm.toLinearMap
    val_inv := by
      rw [← LinearMap.toMatrix_comp]
      have h : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, LinearMap.toMatrix_id]
    inv_val := by
      rw [← LinearMap.toMatrix_comp]
      have h : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, LinearMap.toMatrix_id] }

/-- Action of a matrix `g ∈ GL(Fin D.m, ℂ)` on `HyperSol D` via `basisZero D`. -/
noncomputable def actGL (D : InterlacingPair)
    (g : Matrix.GeneralLinearGroup (Fin D.m) ℂ) (y : HyperSol D) : HyperSol D :=
  Matrix.toLin (basisZero D) (basisZero D) (g : Matrix (Fin D.m) (Fin D.m) ℂ) y

@[simp]
lemma actGL_one (D : InterlacingPair) (y : HyperSol D) : actGL D 1 y = y := by
  simp [actGL]

lemma actGL_mul (D : InterlacingPair) (g h : Matrix.GeneralLinearGroup (Fin D.m) ℂ)
    (y : HyperSol D) : actGL D (g * h) y = actGL D g (actGL D h y) := by
  change Matrix.toLin (basisZero D) (basisZero D)
      ((g : Matrix (Fin D.m) (Fin D.m) ℂ) * (h : Matrix (Fin D.m) (Fin D.m) ℂ)) y = _
  rw [Matrix.toLin_mul (basisZero D) (basisZero D) (basisZero D)]
  rfl

lemma actGL_toGL (D : InterlacingPair) (T : HyperSol D ≃ₗ[ℂ] HyperSol D)
    (y : HyperSol D) : actGL D (toGL D T) y = T y := by
  change Matrix.toLin (basisZero D) (basisZero D)
      (LinearMap.toMatrix (basisZero D) (basisZero D) T.toLinearMap) y = T y
  rw [Matrix.toLin_toMatrix]
  rfl

private lemma toMatrix_change_basis {D : InterlacingPair}
    (b₁ b₂ : Module.Basis (Fin D.m) ℂ (HyperSol D)) (T : HyperSol D →ₗ[ℂ] HyperSol D) :
    LinearMap.toMatrix b₁ b₁ T =
      LinearMap.toMatrix b₂ b₁ LinearMap.id * LinearMap.toMatrix b₂ b₂ T *
        LinearMap.toMatrix b₁ b₂ LinearMap.id := by
  rw [← LinearMap.toMatrix_comp b₂ b₂ b₁ LinearMap.id T,
    ← LinearMap.toMatrix_comp b₁ b₂ b₁ (LinearMap.id ∘ₗ T) LinearMap.id]
  congr 1

/-- Characteristic polynomial of the local monodromy matrix around `0` in `basisZero D`. -/
lemma toGL_monoZero_charpoly (D : InterlacingPair) :
    ((toGL D (monoZero D) : Matrix (Fin D.m) (Fin D.m) ℂ)).charpoly =
      D.polyB.map (Int.castRingHom ℂ) := by
  have hdiag : LinearMap.toMatrix (basisZero D) (basisZero D) (monoZero D).toLinearMap =
      Matrix.diagonal (fun j : Fin D.m ↦
        Complex.exp (-2 * Real.pi * Complex.I * (D.β j : ℂ))) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, LinearEquiv.coe_toLinearMap,
      monoZero_basisZero, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  change (LinearMap.toMatrix (basisZero D) (basisZero D) (monoZero D).toLinearMap).charpoly = _
  rw [hdiag, charpoly_diagonal, prod_exp_neg_β_eq_polyB]

/-- Characteristic polynomial of the monodromy matrix around `∞` (`M₁⁻¹ M₀`) in `basisZero D`. -/
lemma toGL_monoInf_charpoly (D : InterlacingPair) :
    (((toGL D (monoOne D))⁻¹ * toGL D (monoZero D) :
        Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ).charpoly =
      D.polyA.map (Int.castRingHom ℂ) := by
  let Tinf : HyperSol D →ₗ[ℂ] HyperSol D :=
    (monoOne D).symm.toLinearMap.comp (monoZero D).toLinearMap
  have hmat : (((toGL D (monoOne D))⁻¹ * toGL D (monoZero D) :
        Matrix.GeneralLinearGroup (Fin D.m) ℂ) : Matrix (Fin D.m) (Fin D.m) ℂ) =
      LinearMap.toMatrix (basisZero D) (basisZero D) Tinf := by
    change LinearMap.toMatrix (basisZero D) (basisZero D) (monoOne D).symm.toLinearMap *
        LinearMap.toMatrix (basisZero D) (basisZero D) (monoZero D).toLinearMap = _
    rw [← LinearMap.toMatrix_comp]
  let P := LinearMap.toMatrix (basisInf D) (basisZero D) LinearMap.id
  let Q := LinearMap.toMatrix (basisZero D) (basisInf D) LinearMap.id
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp (basisInf D) (basisZero D) (basisInf D) LinearMap.id LinearMap.id]
    simp
  rw [hmat, toMatrix_change_basis (basisZero D) (basisInf D) Tinf, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  have hdiag : LinearMap.toMatrix (basisInf D) (basisInf D) Tinf =
      Matrix.diagonal (fun k : Fin D.m ↦
        Complex.exp (-2 * Real.pi * Complex.I * (D.α k : ℂ))) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hact : Tinf (basisInf D k) =
        Complex.exp (-2 * Real.pi * Complex.I * (D.α k : ℂ)) • basisInf D k := by
      simpa [Tinf] using monoOne_symm_monoZero_basisInf D k
    rw [hact, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hdiag, charpoly_diagonal, prod_exp_neg_α_eq_polyA]

/-- Explicit nonzero outer-product factorization `M₁⁻¹ - I = u ⊗ v` in `basisZero D`. -/
lemma toGL_monoOne_inv_sub_one_vecMulVec (D : InterlacingPair) :
    ∃ u v : Fin D.m → ℂ,
      (((toGL D (monoOne D))⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
          Matrix (Fin D.m) (Fin D.m) ℂ) - 1 = Matrix.vecMulVec u v ∧ u ≠ 0 ∧ v ≠ 0 := by
  let u₀ : Fin D.m → ℂ := fun i ↦ if i.1 = D.m - 1 then (-2 : ℂ) else 0
  let v₀ : Fin D.m → ℂ := fun j ↦ if j.1 = D.m - 1 then (1 : ℂ) else 0
  have hM1_one : LinearMap.toMatrix (basisOne D) (basisOne D) (monoOne D).symm.toLinearMap - 1 =
      Matrix.vecMulVec u₀ v₀ := by
    ext i j
    rw [Matrix.sub_apply, LinearMap.toMatrix_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      LinearEquiv.coe_toLinearMap, monoOne_symm_basisOne]
    by_cases hj : j.1 < D.m - 1
    · have hj_ne : j.1 ≠ D.m - 1 := by omega
      simp only [hj, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply, u₀, v₀, hj_ne,
        mul_zero]
      by_cases hji : i = j
      · subst hji; simp
      · simp [hji, Ne.symm hji]
    · have hj_eq : j.1 = D.m - 1 := by omega
      simp only [hj_eq, lt_self_iff_false, ↓reduceIte, map_neg, Finsupp.coe_neg, Pi.neg_apply,
        Module.Basis.repr_self, Finsupp.single_apply, u₀, v₀, mul_one]
      by_cases hji : i = j
      · subst hji; simp [hj_eq]; ring
      · have hi_ne : i.1 ≠ D.m - 1 := fun h ↦ hji (Fin.ext (by omega))
        simp [hji, Ne.symm hji, hi_ne]
  let P := LinearMap.toMatrix (basisOne D) (basisZero D) LinearMap.id
  let Q := LinearMap.toMatrix (basisZero D) (basisOne D) LinearMap.id
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix_comp (basisZero D) (basisOne D) (basisZero D)
      LinearMap.id LinearMap.id]
    simp
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix_comp (basisOne D) (basisZero D) (basisOne D)
      LinearMap.id LinearMap.id]
    simp
  have hconj : (((toGL D (monoOne D))⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
        Matrix (Fin D.m) (Fin D.m) ℂ) - 1 =
      P * (LinearMap.toMatrix (basisOne D) (basisOne D) (monoOne D).symm.toLinearMap - 1) * Q := by
    change LinearMap.toMatrix (basisZero D) (basisZero D) (monoOne D).symm.toLinearMap - 1 = _
    rw [toMatrix_change_basis (basisZero D) (basisOne D) (monoOne D).symm.toLinearMap,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ]
  refine ⟨P.mulVec u₀, Matrix.vecMul v₀ Q, ?_, ?_, ?_⟩
  · rw [hconj, hM1_one, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  · intro hu
    have h0 : u₀ = 0 := by
      calc u₀ = (1 : Matrix (Fin D.m) (Fin D.m) ℂ).mulVec u₀ := (Matrix.one_mulVec u₀).symm
        _ = (Q * P).mulVec u₀ := by rw [hQP]
        _ = Q.mulVec (P.mulVec u₀) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hu, Matrix.mulVec_zero]
    have hval := congrFun h0 ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
    simp [u₀] at hval
  · intro hv
    have h0 : v₀ = 0 := by
      calc v₀ = Matrix.vecMul v₀ (1 : Matrix (Fin D.m) (Fin D.m) ℂ) := (Matrix.vecMul_one v₀).symm
        _ = Matrix.vecMul v₀ (Q * P) := by rw [hQP]
        _ = Matrix.vecMul (Matrix.vecMul v₀ Q) P := (Matrix.vecMul_vecMul v₀ Q P).symm
        _ = 0 := by rw [hv, Matrix.zero_vecMul]
    have hval := congrFun h0 ⟨D.m - 1, Nat.sub_lt D.hm Nat.one_pos⟩
    simp [v₀] at hval

/-- The monodromy reflection deviation `M₁⁻¹ - I` in `basisZero D` has rank `1`. -/
lemma toGL_monoOne_inv_sub_one_rank (D : InterlacingPair) :
    ((((toGL D (monoOne D))⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
        Matrix (Fin D.m) (Fin D.m) ℂ) - 1).rank = 1 := by
  let A : Matrix (Fin D.m) (Fin D.m) ℂ :=
    (((toGL D (monoOne D))⁻¹ : Matrix.GeneralLinearGroup (Fin D.m) ℂ) :
      Matrix (Fin D.m) (Fin D.m) ℂ) - 1
  obtain ⟨u, v, huv, hu, hv⟩ := toGL_monoOne_inv_sub_one_vecMulVec D
  have hle : A.rank ≤ 1 := by dsimp only [A]; rw [huv]; exact Matrix.rank_vecMulVec_le u v
  have hne : A.rank ≠ 0 := by
    rw [Matrix.rank, ne_eq, Submodule.finrank_eq_zero]
    intro hbot
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hmem : A.mulVec (Pi.single j 1) ∈ A.mulVecLin.range := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have hzero : A i j = 0 := by simpa [Matrix.mulVec_single] using congrFun hmem i
    have hnz : A i j ≠ 0 := by
      dsimp only [A]; rw [huv, Matrix.vecMulVec_apply]; exact mul_ne_zero hi hj
    exact hnz hzero
  exact le_antisymm hle (Nat.pos_of_ne_zero hne)

/-- The monodromy subgroup `⟨M₀, M₁⟩ ⊆ GL(Fin D.m, ℂ)` is finite. -/
lemma monodromyGroup_finite (D : InterlacingPair) :
    (Subgroup.closure ({toGL D (monoZero D), toGL D (monoOne D)} :
      Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)) :
      Set (Matrix.GeneralLinearGroup (Fin D.m) ℂ)).Finite := by
  obtain ⟨u, v, huv, -, -⟩ := toGL_monoOne_inv_sub_one_vecMulVec D
  exact finite_monodromy_closure D (toGL D (monoZero D)) (toGL D (monoOne D)) u v
    (toGL_monoZero_charpoly D) (toGL_monoInf_charpoly D) huv

end MonodromyFiniteness

end PaperLib.Hypergeometric
