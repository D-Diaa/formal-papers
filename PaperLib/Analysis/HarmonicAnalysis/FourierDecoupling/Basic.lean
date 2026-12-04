/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Hypersurface Fourier Extension, Affine Rescaling, Ball Weights, and Slicing Inequalities

This module develops foundational Euclidean, analytic, and measure-theoretic infrastructure for
Fourier decoupling on hypersurface graphs in `EuclideanSpace ℝ (Fin (d + 1))`:

* **Coordinate splitting and insertion**: `splitLast`, `joinLast`, the linear isometry
  `splitLastLI`, and general coordinate insertion `insertCoord` / `insertCoordLI`, together with
  Lebesgue measure preservation (`measurePreserving_splitLast`, `measurePreserving_joinLast`,
  `measurePreserving_insertCoord`).
* **Hypersurface Fourier extension operator**: `graphExtension ψ Q g x` integrating
  `𝐞 (∑ i, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ` over a frequency region `Q`,
  with linearity, finite a.e.-disjoint additivity, `L¹ → L^∞` bound, continuity, and a.e.
  invariance.
* **Affine change of variables**: `affineFreqMap`, `affineSpaceMap`, `affineSpaceEquiv`,
  exact determinant `(∏ i, D i) * c⁻¹`, pointwise norm invariance `norm_graphExtension_affine`,
  and global / restricted `eLpNorm` scaling laws via `TauCeti.MeasureTheory.Function.Lp.Dilation`.
* **Polynomial ball weights**: `ballDecayWeight`, `ballWeight`, and `ballWeightMeasure`, with
  positivity, upper/lower bounds on balls, measurability, and the restricted ball comparison
  `eLpNorm_restrict_ball_le_ballWeightMeasure`.
* **Graph neighborhoods & `ℓ²(L^p)` inequalities**: `graphNeighborhood`, trivial `ℓ²` decoupling
  for `1 ≤ p` (`eLpNorm_finset_sum_le_sqrt_card_mul_l2`), Fubini–Minkowski coordinate slicing for
  `2 ≤ p < ∞` (`eLpNorm_le_of_slice_l2_bound`), and a concrete unit-cube non-vacuity witness
  `graphExtension_unitCube_one_zero`.

## Main declarations

* `PaperLib.MeasureTheory.splitLast`, `PaperLib.MeasureTheory.joinLast`,
  `PaperLib.MeasureTheory.splitLastLI`, `PaperLib.MeasureTheory.measurePreserving_splitLast`,
  `PaperLib.MeasureTheory.measurePreserving_joinLast`:
  last-coordinate splitting on `EuclideanSpace ℝ (Fin (d + 1))`.
* `PaperLib.MeasureTheory.insertCoord`, `PaperLib.MeasureTheory.insertCoordLI`,
  `PaperLib.MeasureTheory.measurePreserving_insertCoord`:
  coordinate insertion at `k : Fin (d + 1)`.
* `PaperLib.MeasureTheory.graphExtension`: hypersurface Fourier extension operator, with
  `graphExtension_union_aeDisjoint`, `graphExtension_biUnion_aeDisjoint`,
  `norm_graphExtension_le`, `continuous_graphExtension`, `aestronglyMeasurable_graphExtension`,
  and `graphExtension_congr_ae`.
* `PaperLib.MeasureTheory.affineFreqMap`, `PaperLib.MeasureTheory.affineSpaceMap`,
  `PaperLib.MeasureTheory.affineSpaceEquiv`, `PaperLib.MeasureTheory.det_affineSpaceEquiv`,
  `PaperLib.MeasureTheory.norm_graphExtension_affine`,
  `PaperLib.MeasureTheory.eLpNorm_graphExtension_affine`,
  `PaperLib.MeasureTheory.eLpNorm_graphExtension_affine_restrict`:
  affine rescaling of `graphExtension`.
* `PaperLib.MeasureTheory.ballDecayWeight`, `PaperLib.MeasureTheory.ballWeight`,
  `PaperLib.MeasureTheory.ballWeightMeasure`,
  `PaperLib.MeasureTheory.eLpNorm_restrict_ball_le_ballWeightMeasure`: polynomial ball weights and
  restricted ball comparison.
* `PaperLib.MeasureTheory.graphNeighborhood`,
  `PaperLib.MeasureTheory.eLpNorm_finset_sum_le_sqrt_card_mul_l2`,
  `PaperLib.MeasureTheory.eLpNorm_le_of_slice_l2_bound`,
  `PaperLib.MeasureTheory.graphExtension_unitCube_one_zero`:
  graph neighborhoods, trivial `ℓ²` decoupling, Fubini–Minkowski slicing, and non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal NNReal Real BigOperators

namespace PaperLib.MeasureTheory

/-! ### Coordinate splitting and insertion on Euclidean space -/

section Coordinates

variable {d : ℕ}

/-- Split a vector `x ∈ EuclideanSpace ℝ (Fin (d + 1))` into its first `d` coordinates and its
last coordinate. -/
def splitLast (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) × ℝ :=
  (WithLp.toLp 2 (fun i : Fin d ↦ x i.castSucc), x (Fin.last d))

theorem splitLast_def (x : EuclideanSpace ℝ (Fin (d + 1))) :
    splitLast x = (WithLp.toLp 2 (fun i : Fin d ↦ x i.castSucc), x (Fin.last d)) := by
  rfl

/-- Join a vector `x' ∈ EuclideanSpace ℝ (Fin d)` and a last coordinate `xn : ℝ` into a vector in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def joinLast (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ x' i) xn)

theorem joinLast_def (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    joinLast x' xn = WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ x' i) xn) := by
  rfl

@[simp, grind =]
theorem splitLast_fst_apply (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (splitLast x).1 i = x i.castSucc := by
  rfl

@[simp, grind =]
theorem splitLast_snd (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (splitLast x).2 = x (Fin.last d) := by
  rfl

@[simp, grind =]
theorem joinLast_castSucc (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) (i : Fin d) :
    joinLast x' xn i.castSucc = x' i := by
  simp [joinLast, Fin.snoc_castSucc]

@[simp, grind =]
theorem joinLast_last (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    joinLast x' xn (Fin.last d) = xn := by
  simp [joinLast, Fin.snoc_last]

@[simp, grind =]
theorem splitLast_joinLast (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    splitLast (joinLast x' xn) = (x', xn) := by
  ext i
  · exact joinLast_castSucc x' xn i
  · exact joinLast_last x' xn

@[grind =]
theorem joinLast_splitLast (x : EuclideanSpace ℝ (Fin (d + 1))) :
    joinLast (splitLast x).1 (splitLast x).2 = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · exact joinLast_last (splitLast x).1 (splitLast x).2
  · exact joinLast_castSucc (splitLast x).1 (splitLast x).2 i

/-- Squared Euclidean norm of `joinLast x' xn`. -/
theorem norm_sq_joinLast (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    ‖joinLast x' xn‖ ^ 2 = ‖x'‖ ^ 2 + xn ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [joinLast_castSucc, joinLast_last, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm expressed via `splitLast`. -/
theorem norm_sq_splitLast (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x‖ ^ 2 = ‖(splitLast x).1‖ ^ 2 + (splitLast x).2 ^ 2 := by
  conv_lhs => rw [← joinLast_splitLast x]
  exact norm_sq_joinLast (splitLast x).1 (splitLast x).2

/-- Linear isometry equivalence splitting off the last coordinate of
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def splitLastLI :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun x := WithLp.toLp 2 (splitLast x)
  invFun p := joinLast p.fst p.snd
  left_inv x := joinLast_splitLast x
  right_inv p := by
    apply WithLp.ofLp_injective 2
    exact splitLast_joinLast p.fst p.snd
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [splitLast]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [splitLast]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(splitLast x).1‖ ^ 2 + ‖(splitLast x).2‖ ^ 2 = ‖x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, norm_sq_splitLast]

@[simp, grind =]
theorem splitLastLI_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    splitLastLI x = WithLp.toLp 2 (splitLast x) := by
  rfl

@[simp, grind =]
theorem splitLastLI_symm_apply (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    splitLastLI.symm p = joinLast p.fst p.snd := by
  rfl

/-- `splitLast` preserves Lebesgue volume from `EuclideanSpace ℝ (Fin (d + 1))` to
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem measurePreserving_splitLast :
    MeasurePreserving (splitLast (d := d)) volume volume := by
  have h1 : MeasurePreserving (splitLastLI (d := d)) volume volume :=
    splitLastLI.measurePreserving
  have h2 : MeasurePreserving (@WithLp.ofLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) volume volume :=
    WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin d)) ℝ
  exact h2.comp h1

/-- `joinLast` (uncurried) preserves Lebesgue volume from `EuclideanSpace ℝ (Fin d) × ℝ` to
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem measurePreserving_joinLast :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ joinLast p.1 p.2) volume volume := by
  have h1 : MeasurePreserving (@WithLp.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) volume volume :=
    WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ
  have h2 : MeasurePreserving (splitLastLI (d := d)).symm volume volume :=
    splitLastLI.symm.measurePreserving
  exact h2.comp h1

/-- Insert a scalar coordinate `t` at index `k : Fin (d + 1)` into a vector
`y ∈ EuclideanSpace ℝ (Fin d)`. -/
def insertCoord (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (k.insertNth t (fun i : Fin d ↦ y i))

theorem insertCoord_def (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    insertCoord k y t = WithLp.toLp 2 (k.insertNth t (fun i : Fin d ↦ y i)) := by
  rfl

@[simp, grind =]
theorem insertCoord_self (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    insertCoord k y t k = t := by
  simp [insertCoord, Fin.insertNth_apply_same]

@[simp, grind =]
theorem insertCoord_succAbove (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (i : Fin d) :
    insertCoord k y t (k.succAbove i) = y i := by
  simp [insertCoord, Fin.insertNth_apply_succAbove]

/-- Remove coordinate `k : Fin (d + 1)` from `x ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
def removeCoord (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x (k.succAbove i))

theorem removeCoord_def (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    removeCoord k x = WithLp.toLp 2 (fun i : Fin d ↦ x (k.succAbove i)) := by
  rfl

@[simp, grind =]
theorem removeCoord_apply (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    removeCoord k x i = x (k.succAbove i) := by
  rfl

@[simp, grind =]
theorem removeCoord_insertCoord (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    removeCoord k (insertCoord k y t) = y := by
  ext i
  exact insertCoord_succAbove k y t i

@[simp, grind =]
theorem insertCoord_removeCoord (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    insertCoord k (removeCoord k x) (x k) = x := by
  ext j
  refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j
  · exact insertCoord_self k (removeCoord k x) (x k)
  · exact insertCoord_succAbove k (removeCoord k x) (x k) i

/-- Squared Euclidean norm of `insertCoord k y t`. -/
theorem norm_sq_insertCoord (k : Fin (d + 1)) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖insertCoord k y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
  simp [insertCoord_self, insertCoord_succAbove, Real.norm_eq_abs, sq_abs, add_comm]

/-- Linear isometry equivalence inserting coordinate `k : Fin (d + 1)`. -/
def insertCoordLI (k : Fin (d + 1)) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := insertCoord k p.fst p.snd
  invFun x := WithLp.toLp 2 (removeCoord k x, x k)
  left_inv p := by
    apply WithLp.ofLp_injective 2
    ext i
    · exact insertCoord_succAbove k p.fst p.snd i
    · exact insertCoord_self k p.fst p.snd
  right_inv x := insertCoord_removeCoord k x
  map_add' p q := by
    ext j
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp
  map_smul' c p := by
    ext j
    refine Fin.succAboveCases k ?_ (fun i ↦ ?_) j <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖insertCoord k p.fst p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
    rw [norm_sq_insertCoord, Real.norm_eq_abs, sq_abs]

@[simp, grind =]
theorem insertCoordLI_apply (k : Fin (d + 1)) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    insertCoordLI k p = insertCoord k p.fst p.snd := by
  rfl

@[simp, grind =]
theorem insertCoordLI_symm_apply (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (insertCoordLI k).symm x = WithLp.toLp 2 (removeCoord k x, x k) := by
  rfl

/-- Uncurried `insertCoord k` preserves Lebesgue volume from `EuclideanSpace ℝ (Fin d) × ℝ` to
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem measurePreserving_insertCoord (k : Fin (d + 1)) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ insertCoord k p.1 p.2)
      volume volume := by
  have h1 : MeasurePreserving (@WithLp.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) volume volume :=
    WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ
  have h2 : MeasurePreserving (insertCoordLI k) volume volume :=
    (insertCoordLI k).measurePreserving
  exact h2.comp h1

/-- Uncurried `insertCoord k` is a measurable embedding of `EuclideanSpace ℝ (Fin d) × ℝ` into
`EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem measurableEmbedding_insertCoord (k : Fin (d + 1)) :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ insertCoord k p.1 p.2) := by
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.trans
      (insertCoordLI k).toContinuousLinearEquiv
  exact e.toHomeomorph.measurableEmbedding

end Coordinates

/-! ### Hypersurface Fourier extension operator -/

section GraphExtension

variable {d : ℕ}

/-- The Fourier extension operator associated to the graph `ξ ↦ (ξ, ψ ξ)` over a frequency region
`Q ⊆ EuclideanSpace ℝ (Fin d)`:
`graphExtension ψ Q g x = ∫ ξ in Q, 𝐞 (∑ i, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ`. -/
def graphExtension (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℂ :=
  ∫ ξ in Q, Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ

theorem graphExtension_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q g x =
      ∫ ξ in Q, Real.fourierChar
        (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ := by
  rfl

@[simp, grind =]
theorem graphExtension_empty (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ ∅ g x = 0 := by
  simp [graphExtension]

@[simp, grind =]
theorem graphExtension_zero (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (0 : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 := by
  simp [graphExtension]

@[simp, grind =]
theorem graphExtension_smul (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (c : ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (c • g) x = c • graphExtension ψ Q g x := by
  simp only [graphExtension, Pi.smul_apply, Circle.smul_def, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  ring

theorem graphExtension_const_mul (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (c : ℂ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (fun ξ ↦ c * g ξ) x = c * graphExtension ψ Q g x :=
  graphExtension_smul ψ Q c g x

@[simp, grind =]
theorem graphExtension_neg (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (-g) x = -graphExtension ψ Q g x := by
  simpa using graphExtension_smul ψ Q (-1 : ℂ) g x

private lemma integrableOn_graphExtension_integrand {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : AEMeasurable ψ (volume.restrict Q)) (hg : IntegrableOn g Q volume)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    IntegrableOn
      (fun ξ ↦ Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ)
      Q volume := by
  have hlin : Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d, x i.castSucc * ξ i :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (EuclideanSpace.proj i).continuous.measurable
  have hphase : AEMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ)
      (volume.restrict Q) :=
    hlin.aemeasurable.add (aemeasurable_const.mul hψ)
  have hchar_cont : Continuous fun t : ℝ ↦ (Real.fourierChar t : ℂ) :=
    continuous_subtype_val.comp Real.continuous_fourierChar
  have hchar : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) : ℂ))
      (volume.restrict Q) :=
    (hchar_cont.measurable.comp_aemeasurable hphase).aestronglyMeasurable
  refine hg.norm.mono' ?_ (ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul])
  have hmul : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) : ℂ) * g ξ)
      (volume.restrict Q) :=
    hchar.mul hg.aestronglyMeasurable
  simpa only [Circle.smul_def, smul_eq_mul] using hmul

/-- Linearity of `graphExtension` under addition of integrable frequency profiles. -/
theorem graphExtension_add {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : AEMeasurable ψ (volume.restrict Q))
    (hg₁ : IntegrableOn g₁ Q volume) (hg₂ : IntegrableOn g₂ Q volume)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (g₁ + g₂) x = graphExtension ψ Q g₁ x + graphExtension ψ Q g₂ x := by
  simp only [graphExtension, Pi.add_apply, smul_add]
  exact integral_add (integrableOn_graphExtension_integrand hψ hg₁ x)
    (integrableOn_graphExtension_integrand hψ hg₂ x)

/-- Linearity of `graphExtension` under finite sums of integrable frequency profiles. -/
theorem graphExtension_finset_sum {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : Set (EuclideanSpace ℝ (Fin d))}
    {g : ι → EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : AEMeasurable ψ (volume.restrict Q))
    (hg : ∀ i ∈ S, IntegrableOn (g i) Q volume) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q (fun ξ ↦ ∑ i ∈ S, g i ξ) x = ∑ i ∈ S, graphExtension ψ Q (g i) x := by
  simp only [graphExtension, Finset.smul_sum]
  exact integral_finsetSum S fun i hi ↦ integrableOn_graphExtension_integrand hψ (hg i hi) x

/-- Finite additivity of `graphExtension` over two measurable sets with null intersection. -/
theorem graphExtension_union_aeDisjoint {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ₂ : MeasurableSet Q₂) (hdisj : volume (Q₁ ∩ Q₂) = 0)
    (hψ₁ : AEMeasurable ψ (volume.restrict Q₁)) (hψ₂ : AEMeasurable ψ (volume.restrict Q₂))
    (hg₁ : IntegrableOn g Q₁ volume) (hg₂ : IntegrableOn g Q₂ volume)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ (Q₁ ∪ Q₂) g x = graphExtension ψ Q₁ g x + graphExtension ψ Q₂ g x :=
  setIntegral_union₀ hdisj hQ₂.nullMeasurableSet
    (integrableOn_graphExtension_integrand hψ₁ hg₁ x)
    (integrableOn_graphExtension_integrand hψ₂ hg₂ x)

/-- Finite additivity of `graphExtension` over a finite family of measurable sets with pairwise
null intersections. -/
theorem graphExtension_biUnion_aeDisjoint {ι : Type*} (S : Finset ι)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {Q : ι → Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hQ : ∀ i ∈ S, MeasurableSet (Q i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → volume (Q i ∩ Q j) = 0)
    (hψ : ∀ i ∈ S, AEMeasurable ψ (volume.restrict (Q i)))
    (hg : ∀ i ∈ S, IntegrableOn g (Q i) volume) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ (⋃ i ∈ S, Q i) g x = ∑ i ∈ S, graphExtension ψ (Q i) g x := by
  classical
  have hψ_biUnion : ∀ T : Finset ι, (∀ i ∈ T, AEMeasurable ψ (volume.restrict (Q i))) →
      AEMeasurable ψ (volume.restrict (⋃ i ∈ T, Q i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hT
      rw [Finset.set_biUnion_insert]
      have ha' := hT a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      exact (ha'.add_measure hs').mono_measure (Measure.restrict_union_le _ _)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hQs : MeasurableSet (⋃ i ∈ s, Q i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi)
    have hdisj_as : volume (Q a ∩ ⋃ i ∈ s, Q i) = 0 := by
      rw [Set.inter_iUnion₂]
      refine le_antisymm ?_ (bot_le)
      refine (measure_biUnion_finset_le s _).trans ?_
      have hzero : ∀ i ∈ s, volume (Q a ∩ Q i) = 0 := fun i hi ↦
        hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
      simp [Finset.sum_eq_zero hzero]
    have hψs : AEMeasurable ψ (volume.restrict (⋃ i ∈ s, Q i)) :=
      hψ_biUnion s fun i hi ↦ hψ i (Finset.mem_insert_of_mem hi)
    have hgs : IntegrableOn g (⋃ i ∈ s, Q i) volume :=
      integrableOn_finset_iUnion.2 fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biUnion_insert,
      graphExtension_union_aeDisjoint hQs hdisj_as
        (hψ a (Finset.mem_insert_self a s)) hψs
        (hg a (Finset.mem_insert_self a s)) hgs x,
      Finset.sum_insert ha,
      ih (fun i hi ↦ hQ i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ hdisj i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hψ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))]

/-- Pointwise `L¹(Q) → L^∞` contraction bound for `graphExtension`. -/
theorem norm_graphExtension_le (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖graphExtension ψ Q g x‖ ≤ ∫ ξ in Q, ‖g ξ‖ := by
  calc ‖graphExtension ψ Q g x‖
      ≤ ∫ ξ in Q, ‖Real.fourierChar
          (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ ξ in Q, ‖g ξ‖ := by simp [Circle.norm_smul]

private lemma continuous_linearPhase (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b := by
  have heq : (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      ∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b) =
      fun x ↦ @inner ℝ _ _ (joinLast a b) x := by
    ext x
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]
    simp [joinLast_castSucc, joinLast_last]
  rw [heq]
  exact continuous_const.inner continuous_id

/-- Continuity of `graphExtension ψ Q g` on spacetime `EuclideanSpace ℝ (Fin (d + 1))` when `ψ` is
continuous on the measurable set `Q` and `g` is integrable on `Q`. -/
theorem continuous_graphExtension {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : ContinuousOn ψ Q) (hQ : MeasurableSet Q) (hg : IntegrableOn g Q volume) :
    Continuous (graphExtension ψ Q g) := by
  have hψm : AEMeasurable ψ (volume.restrict Q) := hψ.aemeasurable hQ
  have hcont_pt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ := by
    intro ξ
    have hchar : Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) : ℂ) :=
      continuous_subtype_val.comp
        (Real.continuous_fourierChar.comp (continuous_linearPhase ξ (ψ ξ)))
    have hmul : Continuous fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) : ℂ) * g ξ :=
      hchar.mul continuous_const
    simpa only [Circle.smul_def, smul_eq_mul] using hmul
  have hmeas : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ)
        (volume.restrict Q) := fun x ↦
    (integrableOn_graphExtension_integrand hψm hg x).aestronglyMeasurable
  have hbound : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      ∀ᵐ ξ ∂(volume.restrict Q),
        ‖Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ‖ ≤
          ‖g ξ‖ := fun x ↦
    ae_of_all _ fun ξ ↦ by simp [Circle.norm_smul]
  exact continuous_of_dominated hmeas hbound hg.norm (ae_of_all _ hcont_pt)

/-- Strong a.e. measurability of `graphExtension ψ Q g` when `ψ` is continuous on the measurable
set `Q` and `g` is integrable on `Q`. -/
theorem aestronglyMeasurable_graphExtension {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : ContinuousOn ψ Q) (hQ : MeasurableSet Q) (hg : IntegrableOn g Q volume) :
    AEStronglyMeasurable (graphExtension ψ Q g) volume :=
  (continuous_graphExtension hψ hQ hg).aestronglyMeasurable

/-- Congruence of `graphExtension` for frequency profiles agreeing almost everywhere on `Q`. -/
theorem graphExtension_congr_ae {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℂ}
    (h : g₁ =ᵐ[volume.restrict Q] g₂) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ Q g₁ x = graphExtension ψ Q g₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  rw [hξ]

/-- Concrete non-vacuity witness: on the unit cube `[0, 1]^d` with constant amplitude `1`,
`graphExtension` evaluates to `1` at the origin for any phase function `ψ`. -/
theorem graphExtension_unitCube_one_zero (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    graphExtension ψ ((WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1))
      (fun _ ↦ (1 : ℂ)) 0 = 1 := by
  let S : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  let Q : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' S
  have h0 : graphExtension ψ Q (fun _ ↦ (1 : ℂ)) 0 = ∫ _ in Q, (1 : ℂ) := by
    simp [graphExtension]
  rw [h0, setIntegral_const, Complex.real_smul, mul_one]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : Q = e ⁻¹' S := by
    ext ξ
    constructor
    · rintro ⟨η, hη, rfl⟩
      simpa [e] using hη
    · intro hξ
      exact ⟨e ξ, hξ, rfl⟩
  have hSm : NullMeasurableSet S volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  have hvol : volume Q = 1 := by
    rw [hpre, hmp.measure_preimage hSm, volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  simp [Measure.real, hvol]

end GraphExtension

/-! ### Affine change of variables for `graphExtension` -/

section AffineChangeOfVariables

variable {d : ℕ}

/-- Affine diagonal frequency map `η ↦ (a_i + D_i η_i)_i` on `EuclideanSpace ℝ (Fin d)`. -/
def affineFreqMap (a : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ a i + D i * η i)

theorem affineFreqMap_def (a : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) :
    affineFreqMap a D η = (WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ a i + D i * η i) := by
  rfl

@[simp, grind =]
theorem affineFreqMap_apply (a : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ)
    (η : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    affineFreqMap a D η i = a i + D i * η i := by
  rfl

/-- Diagonal linear automorphism `η ↦ (D_i η_i)_i` on `EuclideanSpace ℝ (Fin d)`. -/
private def diagFreqEquiv (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦ WithLp.toLp 2 (fun i ↦ D i * η i)
      invFun := fun ξ ↦ WithLp.toLp 2 (fun i ↦ (D i)⁻¹ * ξ i)
      left_inv := fun η ↦ by ext i; simp [inv_mul_cancel_left₀ (hD i)]
      right_inv := fun ξ ↦ by ext i; simp [mul_inv_cancel_left₀ (hD i)]
      map_add' := fun η₁ η₂ ↦ by ext i; simp [mul_add]
      map_smul' := fun r η ↦ by ext i; simp [mul_left_comm] }

private lemma det_diagFreqEquiv (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) :
    LinearMap.det ((diagFreqEquiv D hD : EuclideanSpace ℝ (Fin d) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = ∏ i : Fin d, D i := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      ((diagFreqEquiv D hD : EuclideanSpace ℝ (Fin d) ≃L[ℝ] _) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = Matrix.diagonal D := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      Matrix.diagonal_apply]
    change D i * EuclideanSpace.single j (1 : ℝ) i = if i = j then D i else 0
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

/-- Dual spacetime linear map associated to frequency scaling `D`, shear `v`, and vertical
rescaling `c`, sending `x` to
`(i ↦ D i * (x i.castSucc + x (Fin.last d) * v i), c⁻¹ * x (Fin.last d))`. -/
def affineSpaceMap (D : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        joinLast (WithLp.toLp 2 (fun i : Fin d ↦ D i * (x i.castSucc + x (Fin.last d) * v i)))
          (c⁻¹ * x (Fin.last d))
      map_add' := fun x y ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [mul_add]
        · simp; ring
      map_smul' := fun r x ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp; ring
        · simp; ring }

theorem affineSpaceMap_def (D : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    affineSpaceMap D v c x =
      joinLast (WithLp.toLp 2 (fun i : Fin d ↦ D i * (x i.castSucc + x (Fin.last d) * v i)))
        (c⁻¹ * x (Fin.last d)) := by
  rfl

@[simp, grind =]
theorem affineSpaceMap_castSucc (D : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    affineSpaceMap D v c x i.castSucc = D i * (x i.castSucc + x (Fin.last d) * v i) := by
  simp [affineSpaceMap]

@[simp, grind =]
theorem affineSpaceMap_last (D : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    affineSpaceMap D v c x (Fin.last d) = c⁻¹ * x (Fin.last d) := by
  simp [affineSpaceMap]

/-- Continuous linear automorphism version of `affineSpaceMap` when `∀ i, D i ≠ 0` and `c ≠ 0`. -/
def affineSpaceEquiv (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (affineSpaceMap D v c).toLinearMap
      invFun := fun y ↦
        joinLast (WithLp.toLp 2 (fun i : Fin d ↦ (D i)⁻¹ * y i.castSucc - c * y (Fin.last d) * v i))
          (c * y (Fin.last d))
      left_inv := fun x ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [mul_inv_cancel_left₀ hc]
        · simp [mul_inv_cancel_left₀ hc, inv_mul_cancel_left₀ (hD i)]
      right_inv := fun y ↦ by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [inv_mul_cancel_left₀ hc]
        · simp [mul_inv_cancel_left₀ (hD i)] }

@[simp, grind =]
theorem affineSpaceEquiv_apply (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    affineSpaceEquiv D hD v hc x = affineSpaceMap D v c x := by
  rfl

@[grind =]
theorem affineSpaceEquiv_castSucc (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin (d + 1)))
    (i : Fin d) :
    affineSpaceEquiv D hD v hc x i.castSucc = D i * (x i.castSucc + x (Fin.last d) * v i) :=
  affineSpaceMap_castSucc D v c x i

@[grind =]
theorem affineSpaceEquiv_last (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0)
    (v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    affineSpaceEquiv D hD v hc x (Fin.last d) = c⁻¹ * x (Fin.last d) :=
  affineSpaceMap_last D v c x

/-- The determinant of `affineSpaceEquiv D hD v hc` is `(∏ i, D i) * c⁻¹`. -/
theorem det_affineSpaceEquiv (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (v : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : c ≠ 0) :
    LinearMap.det ((affineSpaceEquiv D hD v hc : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] _) :
      EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) =
      (∏ i : Fin d, D i) * c⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    LinearMap.toMatrix b b
      ((affineSpaceEquiv D hD v hc : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] _) :
        EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
  have hupper : M.BlockTriangular id := by
    intro i j hij
    have hij' : j < i := hij
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change affineSpaceMap D v c (EuclideanSpace.single j (1 : ℝ)) i = 0
    refine Fin.lastCases (motive := fun i ↦ j < i →
        affineSpaceMap D v c (EuclideanSpace.single j (1 : ℝ)) i = 0)
      (fun hlt ↦ ?_) (fun i' hlt ↦ ?_) i hij'
    · have hj_ne : Fin.last d ≠ j := ne_of_gt hlt
      rw [affineSpaceMap_last]
      simp [hj_ne]
    · have hj_ne_last : Fin.last d ≠ j := ne_of_gt (lt_of_lt_of_le hlt (Fin.le_last _))
      have hj_ne_i : i'.castSucc ≠ j := ne_of_gt hlt
      rw [affineSpaceMap_castSucc]
      simp [hj_ne_i, hj_ne_last]
  rw [Matrix.det_of_isUpperTriangular hupper, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change affineSpaceMap D v c (EuclideanSpace.single i.castSucc (1 : ℝ)) i.castSucc = D i
    rw [affineSpaceMap_castSucc]
    have hne : Fin.last d ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    simp [hne]
  · simp only [M, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change affineSpaceMap D v c (EuclideanSpace.single (Fin.last d) (1 : ℝ)) (Fin.last d) = c⁻¹
    rw [affineSpaceMap_last]
    simp

/-- Exact phase-factorized affine change-of-variables identity for `graphExtension`. -/
private lemma graphExtension_affine_eq (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a v : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (b : ℝ)
    {c : ℝ} (hc : c ≠ 0) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    graphExtension ψ (affineFreqMap a D '' Q) g x =
      (|∏ i : Fin d, D i| : ℝ) •
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b) •
          graphExtension
            (fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))
            Q (g ∘ affineFreqMap a D) (affineSpaceEquiv D hD v hc x)) := by
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := diagFreqEquiv D hD
  let Llin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] _)
  have hdetL : LinearMap.det Llin = ∏ i : Fin d, D i := det_diagFreqEquiv D hD
  have hdet_ne : LinearMap.det Llin ≠ 0 := by
    rw [hdetL]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hD i
  let T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    L.toHomeomorph.trans (Homeomorph.addLeft a)
  have hT_eq : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = affineFreqMap a D := by
    ext η i
    simp [T, L, diagFreqEquiv, affineFreqMap]
  have hmapL : Measure.map (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) volume =
      ENNReal.ofReal |(∏ i : Fin d, D i)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hdet_ne
    rw [hdetL] at h
    exact h
  have hmapT : Measure.map (affineFreqMap a D) volume =
      ENNReal.ofReal |(∏ i : Fin d, D i)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [← hT_eq]
    have hcomp : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        (fun y ↦ a + y) ∘ (L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add a) L.continuous.measurable, hmapL,
      Measure.map_smul _ (measurable_const_add a).aemeasurable, map_add_left_eq_self volume a]
  have hmp : MeasurePreserving (affineFreqMap a D) volume
      (ENNReal.ofReal |(∏ i : Fin d, D i)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    ⟨by rw [← hT_eq]; exact T.continuous.measurable, hmapT⟩
  have hemb : MeasurableEmbedding (affineFreqMap a D) := by
    rw [← hT_eq]
    exact T.measurableEmbedding
  have hphase : ∀ η : EuclideanSpace ℝ (Fin d),
      (∑ i : Fin d, x i.castSucc * affineFreqMap a D η i +
          x (Fin.last d) * ψ (affineFreqMap a D η)) =
        (∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b) +
          (∑ i : Fin d, affineSpaceEquiv D hD v hc x i.castSucc * η i +
            affineSpaceEquiv D hD v hc x (Fin.last d) *
              (c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))) := by
    intro η
    simp only [affineFreqMap_apply, affineSpaceEquiv_castSucc, affineSpaceEquiv_last]
    have hcancel : c⁻¹ * x (Fin.last d) *
        (c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i))) =
        x (Fin.last d) * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)) := by
      have hc' : c⁻¹ * x (Fin.last d) * c = x (Fin.last d) := by
        rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      rw [← mul_assoc, hc']
    rw [hcancel]
    have hsum1 : ∑ i : Fin d, x i.castSucc * (a i + D i * η i) =
        (∑ i : Fin d, x i.castSucc * a i) + ∑ i : Fin d, x i.castSucc * (D i * η i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsum2 : ∑ i : Fin d, D i * (x i.castSucc + x (Fin.last d) * v i) * η i =
        (∑ i : Fin d, x i.castSucc * (D i * η i)) +
          x (Fin.last d) * ∑ i : Fin d, v i * (D i * η i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum1, hsum2]
    ring
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    Real.fourierChar (∑ i : Fin d, x i.castSucc * ξ i + x (Fin.last d) * ψ ξ) • g ξ
  have hint_ch : ∫ ξ in affineFreqMap a D '' Q, F ξ ∂volume =
      |∏ i : Fin d, D i| • ∫ η in Q, F (affineFreqMap a D η) ∂volume := by
    have h := hmp.setIntegral_image_emb hemb F Q
    rw [Measure.restrict_smul, integral_smul_measure] at h
    have hpos : 0 < |∏ i : Fin d, D i| := abs_pos.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hD i)
    have htoReal : (ENNReal.ofReal |(∏ i : Fin d, D i)⁻¹|).toReal = |∏ i : Fin d, D i|⁻¹ := by
      rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]
    rw [htoReal] at h
    have hsmul := congrArg (|∏ i : Fin d, D i| • ·) h
    simp only [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hsmul
    exact hsmul
  have hphase_int : ∫ η in Q, F (affineFreqMap a D η) ∂volume =
      Real.fourierChar (∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b) •
        graphExtension
          (fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))
          Q (g ∘ affineFreqMap a D) (affineSpaceEquiv D hD v hc x) := by
    have hrew : ∀ η, F (affineFreqMap a D η) =
        (Real.fourierChar (∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b) : ℂ) *
          (Real.fourierChar
            (∑ i : Fin d, affineSpaceEquiv D hD v hc x i.castSucc * η i +
              affineSpaceEquiv D hD v hc x (Fin.last d) *
                (c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))) •
            (g ∘ affineFreqMap a D) η) := by
      intro η
      dsimp only [F, Function.comp_apply]
      rw [hphase η, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
    simp_rw [hrew]
    rw [integral_const_mul]
    simp only [graphExtension, Circle.smul_def, smul_eq_mul]
  change ∫ ξ in affineFreqMap a D '' Q, F ξ ∂volume = _
  rw [hint_ch, hphase_int]

/-- Pointwise norm invariance of `graphExtension` under affine frequency rescaling and vertical
shearing: with `ψ̃ η = c * (ψ (affineFreqMap a D η) - b - ∑ i, v i * (D i * η i))`, the norm of
`graphExtension ψ (affineFreqMap a D '' Q) g x` equals
`|∏ i, D i| * ‖graphExtension ψ̃ Q (g ∘ affineFreqMap a D) (affineSpaceEquiv D hD v hc x)‖`. -/
theorem norm_graphExtension_affine (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a v : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (b : ℝ)
    {c : ℝ} (hc : c ≠ 0) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖graphExtension ψ (affineFreqMap a D '' Q) g x‖ =
      |∏ i : Fin d, D i| *
        ‖graphExtension
          (fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))
          Q (g ∘ affineFreqMap a D) (affineSpaceEquiv D hD v hc x)‖ := by
  rw [graphExtension_affine_eq ψ a v D hD b hc Q g x, norm_smul, Real.norm_eq_abs, abs_abs,
    Circle.norm_smul]

/-- Restricted `eLpNorm` affine rescaling law for `graphExtension` on `L ⁻¹' s` vs `s`. -/
theorem eLpNorm_graphExtension_affine_restrict (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a v : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (b : ℝ)
    {c : ℝ} (hc : c ≠ 0) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (p : ℝ≥0∞)
    (s : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    eLpNorm (graphExtension ψ (affineFreqMap a D '' Q) g) p
        (volume.restrict (affineSpaceEquiv D hD v hc ⁻¹' s)) =
      ENNReal.ofReal |∏ i : Fin d, D i| *
        ENNReal.ofReal |((∏ i : Fin d, D i) * c⁻¹)⁻¹| ^ (1 / p).toReal *
        eLpNorm (graphExtension
          (fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))
          Q (g ∘ affineFreqMap a D)) p (volume.restrict s) := by
  let ψ' : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i))
  let L : EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    affineSpaceEquiv D hD v hc
  let μ : Measure (EuclideanSpace ℝ (Fin (d + 1))) := volume.restrict (L ⁻¹' s)
  let φ : EuclideanSpace ℝ (Fin (d + 1)) → Circle :=
    fun x ↦ Real.fourierChar (∑ i : Fin d, x i.castSucc * a i + x (Fin.last d) * b)
  let hbase : EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
    (|∏ i : Fin d, D i| : ℝ) • (graphExtension ψ' Q (g ∘ affineFreqMap a D) ∘ L)
  have hφ_cont : Continuous φ :=
    Real.continuous_fourierChar.comp (continuous_linearPhase a b)
  have hfun : graphExtension ψ (affineFreqMap a D '' Q) g = fun x ↦ φ x • hbase x := by
    ext x
    simp only [φ, hbase, Pi.smul_apply, Function.comp_apply,
      graphExtension_affine_eq ψ a v D hD b hc Q g x]
    rw [smul_comm]
  have hmeas_iff : AEStronglyMeasurable (graphExtension ψ (affineFreqMap a D '' Q) g) μ ↔
      AEStronglyMeasurable hbase μ := by
    rw [hfun]
    exact aestronglyMeasurable_fun_smul_iff hφ_cont.aestronglyMeasurable
  have heq_base : eLpNorm (graphExtension ψ (affineFreqMap a D '' Q) g) p μ =
      eLpNorm hbase p μ := by
    by_cases hm : AEStronglyMeasurable hbase μ
    · refine eLpNorm_congr_norm_ae (hmeas_iff.2 hm) hm (ae_of_all _ fun x ↦ ?_)
      rw [hfun]
      exact Circle.norm_smul (φ x) (hbase x)
    · have hm' : ¬ AEStronglyMeasurable (graphExtension ψ (affineFreqMap a D '' Q) g) μ :=
        fun h ↦ hm (hmeas_iff.1 h)
      rw [eLpNorm_of_not_aestronglyMeasurable hm', eLpNorm_of_not_aestronglyMeasurable hm]
  rw [heq_base, eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv_restrict_preimage volume _ L p (s := s),
    det_affineSpaceEquiv D hD v hc, ← ofReal_norm, Real.norm_eq_abs, abs_abs, mul_assoc]

/-- Global `eLpNorm` affine rescaling law for `graphExtension`. -/
theorem eLpNorm_graphExtension_affine (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (a v : EuclideanSpace ℝ (Fin d)) (D : Fin d → ℝ) (hD : ∀ i, D i ≠ 0) (b : ℝ)
    {c : ℝ} (hc : c ≠ 0) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (p : ℝ≥0∞) :
    eLpNorm (graphExtension ψ (affineFreqMap a D '' Q) g) p volume =
      ENNReal.ofReal |∏ i : Fin d, D i| *
        ENNReal.ofReal |((∏ i : Fin d, D i) * c⁻¹)⁻¹| ^ (1 / p).toReal *
        eLpNorm (graphExtension
          (fun η ↦ c * (ψ (affineFreqMap a D η) - b - ∑ i : Fin d, v i * (D i * η i)))
          Q (g ∘ affineFreqMap a D)) p volume := by
  simpa using eLpNorm_graphExtension_affine_restrict ψ a v D hD b hc Q g p Set.univ

end AffineChangeOfVariables

/-! ### Standard polynomial ball weights -/

section BallWeights

variable {n : ℕ}

/-- Polynomial decay weight centered at `x₀` of radius `R` and exponent `N`:
`ballDecayWeight N x₀ R x = (1 + ‖x - x₀‖ / R) ^ (-N)`. -/
def ballDecayWeight (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖x - x₀‖ / R) ^ (-N)

theorem ballDecayWeight_def (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballDecayWeight N x₀ R x = (1 + ‖x - x₀‖ / R) ^ (-N) := by
  rfl

@[simp, grind =]
theorem ballDecayWeight_apply (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballDecayWeight N x₀ R x = (1 + ‖x - x₀‖ / R) ^ (-N) := by
  rfl

@[grind =]
theorem ballDecayWeight_self (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ballDecayWeight N x₀ R x₀ = 1 := by
  simp [ballDecayWeight]

/-- Positivity of `ballDecayWeight N x₀ R x` for `0 ≤ R`. -/
theorem ballDecayWeight_pos (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < ballDecayWeight N x₀ R x := by
  have hbase : 0 < 1 + ‖x - x₀‖ / R := by positivity
  exact Real.rpow_pos_of_pos hbase (-N)

/-- Nonnegativity of `ballDecayWeight N x₀ R x` for `0 ≤ R`. -/
theorem ballDecayWeight_nonneg (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ballDecayWeight N x₀ R x :=
  (ballDecayWeight_pos N x₀ hR x).le

/-- Upper bound `ballDecayWeight N x₀ R x ≤ 1` for `0 ≤ N` and `0 ≤ R`. -/
theorem ballDecayWeight_le_one {N : ℝ} (hN : 0 ≤ N) (x₀ : EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    ballDecayWeight N x₀ R x ≤ 1 := by
  have h1 : 1 ≤ 1 + ‖x - x₀‖ / R := by linarith [div_nonneg (norm_nonneg (x - x₀)) hR]
  rw [ballDecayWeight_apply]
  calc (1 + ‖x - x₀‖ / R) ^ (-N)
      ≤ (1 + ‖x - x₀‖ / R) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (neg_nonpos.2 hN)
    _ = 1 := Real.rpow_zero _

/-- Continuity of `ballDecayWeight N x₀ R` for `0 ≤ R`. -/
theorem continuous_ballDecayWeight (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (ballDecayWeight N x₀ R) := by
  refine Continuous.rpow_const
    (continuous_const.add ((continuous_norm.comp (continuous_id.sub continuous_const)).div_const R))
    fun x ↦ Or.inl ?_
  positivity

/-- Measurability of `ballDecayWeight N x₀ R` for `0 ≤ R`. -/
theorem measurable_ballDecayWeight (N : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (ballDecayWeight N x₀ R) :=
  (continuous_ballDecayWeight N x₀ hR).measurable

/-- Standard polynomial ball weight of exponent `100 * n` on `EuclideanSpace ℝ (Fin n)`. -/
def ballWeight (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ballDecayWeight (100 * (n : ℝ)) x₀ R x

theorem ballWeight_def (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballWeight n x₀ R x = ballDecayWeight (100 * (n : ℝ)) x₀ R x := by
  rfl

@[simp, grind =]
theorem ballWeight_apply (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballWeight n x₀ R x = (1 + ‖x - x₀‖ / R) ^ (-(100 * (n : ℝ))) := by
  rfl

/-- Positivity of `ballWeight n x₀ R x` for `0 ≤ R`. -/
theorem ballWeight_pos (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < ballWeight n x₀ R x :=
  ballDecayWeight_pos (100 * (n : ℝ)) x₀ hR x

/-- Upper bound `ballWeight n x₀ R x ≤ 1` for `0 ≤ R`. -/
theorem ballWeight_le_one (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballWeight n x₀ R x ≤ 1 :=
  ballDecayWeight_le_one (by positivity) x₀ hR x

/-- Lower bound `2 ^ (-(100 * n)) ≤ ballWeight n x₀ R x` on `Metric.ball x₀ R` for `0 < R`. -/
theorem ballWeight_ge_on_ball (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball x₀ R) :
    (2 : ℝ) ^ (-(100 * (n : ℝ))) ≤ ballWeight n x₀ R x := by
  have hdist : ‖x - x₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hle : 1 + ‖x - x₀‖ / R ≤ 2 := by
    have hdiv : ‖x - x₀‖ / R ≤ 1 := (div_le_one hR).2 hdist.le
    linarith
  have hpos : 0 < 1 + ‖x - x₀‖ / R := by positivity
  rw [ballWeight_apply, Real.rpow_neg hpos.le, Real.rpow_neg zero_le_two]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2
    (Real.rpow_le_rpow hpos.le hle (by positivity))

/-- Weighted Lebesgue measure `ballWeight n x₀ R · dx` on `EuclideanSpace ℝ (Fin n)`. -/
def ballWeightMeasure (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (ballWeight n x₀ R x))

theorem ballWeightMeasure_def (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ballWeightMeasure n x₀ R =
      volume.withDensity (fun x ↦ ENNReal.ofReal (ballWeight n x₀ R x)) := by
  rfl

/-- Comparing `eLpNorm` on `Metric.ball x₀ R` with `eLpNorm` against `ballWeightMeasure n x₀ R`:
for `0 < R` and `0 < p < ∞`, the restricted ball `eLpNorm` is at most
`ENNReal.ofReal (2 ^ (100 * n / p.toReal)) * eLpNorm f p (ballWeightMeasure n x₀ R)`. -/
theorem eLpNorm_restrict_ball_le_ballWeightMeasure {G : Type*} [TopologicalSpace G]
    [ContinuousENorm G] (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (f : EuclideanSpace ℝ (Fin n) → G) :
    eLpNorm f p (volume.restrict (Metric.ball x₀ R)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (100 * (n : ℝ) / p.toReal)) *
        eLpNorm f p (ballWeightMeasure n x₀ R) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(100 * (n : ℝ))))
  have hc_pos : c ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos zero_lt_two _)).ne'
  have hle_meas : c • volume.restrict (Metric.ball x₀ R) ≤ ballWeightMeasure n x₀ R := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hs,
      ballWeightMeasure, withDensity_apply _ hs]
    calc c * volume (s ∩ Metric.ball x₀ R)
        = ∫⁻ _ in s ∩ Metric.ball x₀ R, c ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ x in s ∩ Metric.ball x₀ R, ENNReal.ofReal (ballWeight n x₀ R x) ∂volume := by
            refine setLIntegral_mono' (hs.inter Metric.isOpen_ball.measurableSet) fun x hx ↦ ?_
            exact ENNReal.ofReal_le_ofReal (ballWeight_ge_on_ball n x₀ hR hx.2)
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (ballWeight n x₀ R x) ∂volume :=
            lintegral_mono_set Set.inter_subset_left
  have h1 : eLpNorm f p (c • volume.restrict (Metric.ball x₀ R)) ≤
      eLpNorm f p (ballWeightMeasure n x₀ R) :=
    eLpNorm_mono_measure f hle_meas
  rw [eLpNorm_smul_measure_of_ne_zero hc_pos] at h1
  have hinv_eq :
      ENNReal.ofReal ((2 : ℝ) ^ (100 * (n : ℝ) / p.toReal)) * c ^ (1 / p.toReal) = 1 := by
    have hc_rpow : c ^ (1 / p.toReal) =
        ENNReal.ofReal (((2 : ℝ) ^ (-(100 * (n : ℝ)))) ^ (1 / p.toReal)) :=
      (ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos zero_lt_two _))
    rw [hc_rpow, ← Real.rpow_mul zero_le_two,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), ← Real.rpow_add zero_lt_two]
    have hexp : 100 * (n : ℝ) / p.toReal + -(100 * (n : ℝ)) * (1 / p.toReal) = 0 := by ring
    rw [hexp, Real.rpow_zero, ENNReal.ofReal_one]
  calc eLpNorm f p (volume.restrict (Metric.ball x₀ R))
      = (ENNReal.ofReal ((2 : ℝ) ^ (100 * (n : ℝ) / p.toReal)) * c ^ (1 / p.toReal)) *
          eLpNorm f p (volume.restrict (Metric.ball x₀ R)) := by
            rw [hinv_eq, one_mul]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (100 * (n : ℝ) / p.toReal)) *
          (c ^ (1 / p.toReal) * eLpNorm f p (volume.restrict (Metric.ball x₀ R))) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (100 * (n : ℝ) / p.toReal)) *
          eLpNorm f p (ballWeightMeasure n x₀ R) := by
            gcongr
            simpa only [smul_eq_mul, one_div, ENNReal.toReal_inv] using h1

end BallWeights

/-! ### Graph neighborhoods and `ℓ²(L^p)` decoupling / slicing inequalities -/

section GraphNeighborhoodAndSlicing

variable {d : ℕ}

/-- Vertical `δ`-neighborhood of the graph `{(ξ', ψ ξ') | ξ' ∈ Q}` in
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def graphNeighborhood (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Set (EuclideanSpace ℝ (Fin d)))
    (δ : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {ξ | (splitLast ξ).1 ∈ Q ∧ |(splitLast ξ).2 - ψ (splitLast ξ).1| ≤ δ}

theorem graphNeighborhood_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    graphNeighborhood ψ Q δ =
      {ξ | (splitLast ξ).1 ∈ Q ∧ |(splitLast ξ).2 - ψ (splitLast ξ).1| ≤ δ} := by
  rfl

@[simp, grind =]
theorem mem_graphNeighborhood (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    ξ ∈ graphNeighborhood ψ Q δ ↔
      (splitLast ξ).1 ∈ Q ∧ |(splitLast ξ).2 - ψ (splitLast ξ).1| ≤ δ := by
  exact Iff.rfl

/-- Monotonicity of `graphNeighborhood` in the base frequency set `Q`. -/
theorem graphNeighborhood_mono_set (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    {Q₁ Q₂ : Set (EuclideanSpace ℝ (Fin d))} (hQ : Q₁ ⊆ Q₂) (δ : ℝ) :
    graphNeighborhood ψ Q₁ δ ⊆ graphNeighborhood ψ Q₂ δ :=
  fun _ hξ ↦ ⟨hQ hξ.1, hξ.2⟩

/-- Monotonicity of `graphNeighborhood` in the vertical thickness `δ`. -/
theorem graphNeighborhood_mono_radius (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : Set (EuclideanSpace ℝ (Fin d))) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    graphNeighborhood ψ Q δ₁ ⊆ graphNeighborhood ψ Q δ₂ :=
  fun _ hξ ↦ ⟨hξ.1, hξ.2.trans hδ⟩

/-- **Trivial `ℓ²` decoupling (`1 ≤ p`)**: by the triangle inequality in `L^p` and Cauchy–Schwarz,
`eLpNorm (fun x ↦ ∑ i ∈ S, f i x) p μ ≤ √(#S) * (∑ i ∈ S, (eLpNorm (f i) p μ) ^ 2) ^ (1 / 2)`. -/
theorem eLpNorm_finset_sum_le_sqrt_card_mul_l2 {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset ι) (f : ι → α → ℂ) :
    eLpNorm (fun x ↦ ∑ i ∈ S, f i x) p μ ≤
      ENNReal.ofReal (Real.sqrt (S.card : ℝ)) *
        (∑ i ∈ S, (eLpNorm (f i) p μ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have htri : eLpNorm (fun x ↦ ∑ i ∈ S, f i x) p μ ≤ ∑ i ∈ S, eLpNorm (f i) p μ := by
    have hsum : (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, f i := by
      ext x
      simp
    rw [hsum]
    exact eLpNorm_sum_le hp
  refine htri.trans ?_
  by_cases htop : ∃ i ∈ S, eLpNorm (f i) p μ = ∞
  · rcases htop with ⟨i, hiS, hi_top⟩
    have hpos_card : 0 < S.card := Finset.card_pos.2 ⟨i, hiS⟩
    have hsqrt_ne : ENNReal.ofReal (Real.sqrt (S.card : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hpos_card))).ne'
    have hsum_top : ∑ j ∈ S, (eLpNorm (f j) p μ) ^ (2 : ℝ) = ∞ :=
      top_unique <| (by simp [hi_top] : (∞ : ℝ≥0∞) ≤ (eLpNorm (f i) p μ) ^ (2 : ℝ)).trans
        (Finset.single_le_sum (f := fun j ↦ (eLpNorm (f j) p μ) ^ (2 : ℝ))
          (fun _ _ ↦ bot_le) hiS)
    rw [hsum_top, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hsqrt_ne]
    exact le_top
  · push Not at htop
    let a : ι → ℝ := fun i ↦ (eLpNorm (f i) p μ).toReal
    have ha_nn : ∀ i ∈ S, 0 ≤ a i := fun _ _ ↦ ENNReal.toReal_nonneg
    have hcs : (∑ i ∈ S, a i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, a i ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) a
      simpa using h
    have hcs_sqrt : ∑ i ∈ S, a i ≤ Real.sqrt (S.card : ℝ) * (∑ i ∈ S, a i ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg S.card)]
      exact Real.le_sqrt_of_sq_le hcs
    have hlhs : ∑ i ∈ S, eLpNorm (f i) p μ = ENNReal.ofReal (∑ i ∈ S, a i) := by
      rw [ENNReal.ofReal_sum_of_nonneg ha_nn]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact (ENNReal.ofReal_toReal (htop i hi)).symm
    have hrhs : ENNReal.ofReal (Real.sqrt (S.card : ℝ)) *
        (∑ i ∈ S, (eLpNorm (f i) p μ) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) =
        ENNReal.ofReal (Real.sqrt (S.card : ℝ) * (∑ i ∈ S, a i ^ 2) ^ ((1 : ℝ) / 2)) := by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      have hsq : ∑ i ∈ S, (eLpNorm (f i) p μ) ^ (2 : ℝ) = ENNReal.ofReal (∑ i ∈ S, a i ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg (a i)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← ENNReal.ofReal_toReal (htop i hi),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
        norm_cast
      rw [hsq, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))
        (by positivity)]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hcs_sqrt

/-- **Fubini–Minkowski coordinate slicing inequality (`2 ≤ p < ∞`)**: if a uniform `ℓ²(L^p)` bound
holds on every codimension-1 slice `y ↦ F (insertCoord k y t)` for `t : ℝ`, then the same bound
holds globally on `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem eLpNorm_le_of_slice_l2_bound {ι : Type*} (k : Fin (d + 1)) (S : Finset ι)
    {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hp_top : p ≠ ∞)
    (F : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (F_i : ι → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hF : AEStronglyMeasurable F volume)
    (hFi : ∀ i ∈ S, AEStronglyMeasurable (F_i i) volume)
    (C : ℝ≥0∞)
    (hslice : ∀ t : ℝ,
      eLpNorm (fun y ↦ F (insertCoord k y t)) p volume ≤
        C * (∑ i ∈ S, (eLpNorm (fun y ↦ F_i i (insertCoord k y t)) p volume) ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2)) :
    eLpNorm F p volume ≤
      C * (∑ i ∈ S, (eLpNorm (F_i i) p volume) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp2)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hp2_real : (2 : ℝ) ≤ p.toReal := by
    have h2 : (2 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hp2
    simpa using h2
  have hr_ge : (1 : ℝ) ≤ p.toReal / 2 := by linarith
  have hr_pos : 0 < p.toReal / 2 := by linarith
  have hmp := measurePreserving_insertCoord k
  have hemb := measurableEmbedding_insertCoord k
  have hFi_prod : ∀ i ∈ S, AEMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ‖F_i i (insertCoord k q.1 q.2)‖ₑ ^ p.toReal) (volume.prod volume) := fun i hi ↦
    ((hFi i hi).comp_measurePreserving hmp).eNorm.pow_const p.toReal
  -- Express `eLpNorm G p volume ^ p.toReal` as `∫⁻ t, eLpNorm (slice t) p volume ^ p.toReal`.
  have hslice_int : ∀ (G : EuclideanSpace ℝ (Fin (d + 1)) → ℂ),
      AEStronglyMeasurable G volume →
      eLpNorm G p volume ^ p.toReal =
        ∫⁻ t : ℝ, eLpNorm (fun y ↦ G (insertCoord k y t)) p volume ^ p.toReal ∂volume := by
    intro G hG
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
    have hG_comp : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        G (insertCoord k q.1 q.2)) (volume.prod volume) :=
      hG.comp_measurePreserving hmp
    have hchg : ∫⁻ x, ‖G x‖ₑ ^ p.toReal ∂volume =
        ∫⁻ q : EuclideanSpace ℝ (Fin d) × ℝ, ‖G (insertCoord k q.1 q.2)‖ₑ ^ p.toReal
          ∂(volume.prod volume) :=
      (hmp.lintegral_comp_emb hemb fun x ↦ ‖G x‖ₑ ^ p.toReal).symm
    rw [hchg, lintegral_prod_symm _ (hG_comp.eNorm.pow_const p.toReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [hG_comp.prodMk_right] with t ht
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one]
  -- Define `g i t = eLpNorm (fun y ↦ F_i i (insertCoord k y t)) p volume ^ 2`.
  let g : ι → ℝ → ℝ≥0∞ := fun i t ↦
    eLpNorm (fun y ↦ F_i i (insertCoord k y t)) p volume ^ (2 : ℝ)
  have hg_meas : ∀ i ∈ S, AEMeasurable (g i) volume := by
    intro i hi
    have hcomp : AEStronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        F_i i (insertCoord k q.1 q.2)) (volume.prod volume) :=
      (hFi i hi).comp_measurePreserving hmp
    have h1 : AEMeasurable
        (fun t : ℝ ↦ (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖F_i i (insertCoord k y t)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) volume :=
      ((hFi_prod i hi).lintegral_prod_left').pow_const (2 / p.toReal)
    have hcongr : (fun t : ℝ ↦ (∫⁻ y : EuclideanSpace ℝ (Fin d),
        ‖F_i i (insertCoord k y t)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal)) =ᵐ[volume] g i := by
      filter_upwards [hcomp.prodMk_right] with t ht
      change (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ‖F_i i (insertCoord k y t)‖ₑ ^ p.toReal ∂volume) ^ (2 / p.toReal) =
        eLpNorm (fun y ↦ F_i i (insertCoord k y t)) p volume ^ (2 : ℝ)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht, ← ENNReal.rpow_mul,
        one_div_mul_eq_div]
    exact h1.congr hcongr
  -- Raise the slice bound to the `p.toReal`-th power and integrate in `t`.
  have hstep1 : eLpNorm F p volume ^ p.toReal ≤
      C ^ p.toReal * ∫⁻ t : ℝ, (∑ i ∈ S, g i t) ^ (p.toReal / 2) ∂volume := by
    rw [hslice_int F hF, ← lintegral_const_mul'']
    · refine lintegral_mono fun t ↦ ?_
      have ht := ENNReal.rpow_le_rpow (hslice t) hp_pos.le
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul] at ht
      simpa only [g, one_div_mul_eq_div] using ht
    · exact (Finset.aemeasurable_fun_sum S fun i hi ↦ hg_meas i hi).pow_const (p.toReal / 2)
  -- Apply Minkowski's inequality in `L^{p/2}(ℝ)` over the finite sum `∑ i ∈ S, g i t`.
  have hmink : ∀ T : Finset ι, (∀ i ∈ T, AEMeasurable (g i) volume) →
      (∫⁻ t : ℝ, (∑ i ∈ T, g i t) ^ (p.toReal / 2) ∂volume) ^ (1 / (p.toReal / 2)) ≤
        ∑ i ∈ T, (∫⁻ t : ℝ, g i t ^ (p.toReal / 2) ∂volume) ^ (1 / (p.toReal / 2)) := by
    classical
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp [hr_pos, hp_pos]
    | @insert a s ha ih =>
      intro hT
      have hga : AEMeasurable (g a) volume := hT a (Finset.mem_insert_self a s)
      have hgs : AEMeasurable (fun t : ℝ ↦ ∑ i ∈ s, g i t) volume :=
        Finset.aemeasurable_fun_sum s fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
      have hrew : ∀ t : ℝ, ∑ i ∈ insert a s, g i t = g a t + ∑ i ∈ s, g i t :=
        fun t ↦ Finset.sum_insert ha
      simp_rw [hrew]
      rw [Finset.sum_insert ha]
      have hadd := ENNReal.lintegral_Lp_add_le hga hgs hr_ge
      exact hadd.trans (add_le_add le_rfl (ih fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)))
  have hminkS := hmink S hg_meas
  -- Identify each term `(∫⁻ t, g i t ^ (p/2)) ^ (2/p)` with `eLpNorm (F_i i) p volume ^ 2`.
  have hterm : ∀ i ∈ S,
      (∫⁻ t : ℝ, g i t ^ (p.toReal / 2) ∂volume) ^ (1 / (p.toReal / 2)) =
        eLpNorm (F_i i) p volume ^ (2 : ℝ) := by
    intro i hi
    have hpow : ∀ t : ℝ, g i t ^ (p.toReal / 2) =
        eLpNorm (fun y ↦ F_i i (insertCoord k y t)) p volume ^ p.toReal := by
      intro t
      simp only [g, ← ENNReal.rpow_mul]
      congr 1
      ring
    simp_rw [hpow, ← hslice_int (F_i i) (hFi i hi), ← ENNReal.rpow_mul]
    congr 1
    field_simp [hp_pos.ne']
  have hminkS' : (∫⁻ t : ℝ, (∑ i ∈ S, g i t) ^ (p.toReal / 2) ∂volume) ^ (1 / (p.toReal / 2)) ≤
      ∑ i ∈ S, eLpNorm (F_i i) p volume ^ (2 : ℝ) := by
    refine hminkS.trans_eq ?_
    exact Finset.sum_congr rfl hterm
  -- Raise `hminkS'` to `p / 2`, combine with `hstep1`, and take the `1 / p` root.
  have hstep2 : ∫⁻ t : ℝ, (∑ i ∈ S, g i t) ^ (p.toReal / 2) ∂volume ≤
      (∑ i ∈ S, eLpNorm (F_i i) p volume ^ (2 : ℝ)) ^ (p.toReal / 2) := by
    have h := ENNReal.rpow_le_rpow hminkS' hr_pos.le
    rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one] at h
  have hcomb : eLpNorm F p volume ^ p.toReal ≤
      (C * (∑ i ∈ S, eLpNorm (F_i i) p volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ p.toReal := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    exact hstep1.trans (mul_le_mul_right hstep2 _)
  have hfin := ENNReal.rpow_le_rpow hcomb (one_div_pos.2 hp_pos).le
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hfin

end GraphNeighborhoodAndSlicing

end PaperLib.MeasureTheory
