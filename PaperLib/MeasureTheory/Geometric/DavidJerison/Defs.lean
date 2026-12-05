/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Definitions and Euclidean Preliminaries for the David--Jerison Theorem

This module provides the foundational definitions and elementary Euclidean lemmas for the
David--Jerison theorem (1990) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. Quantitative and existential two-sided corkscrew conditions
   (`PaperLib.MeasureTheory.HasTwoSidedCorkscrewWith`,
   `PaperLib.MeasureTheory.HasTwoSidedCorkscrew`).
2. Global quantitative and existential $d$-Ahlfors--David regularity for closed subsets in terms
   of open balls and Hausdorff measure $\mathcal{H}^d$
   (`PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith`,
   `PaperLib.MeasureTheory.IsGlobalAhlforsRegular`).
3. Rotated $M$-Lipschitz graphs and Big Pieces of Lipschitz Graphs (BPLG)
   (`PaperLib.MeasureTheory.IsRotatedLipschitzGraph`,
   `PaperLib.MeasureTheory.HasBigPiecesLipschitzGraphsWith`,
   `PaperLib.MeasureTheory.HasBigPiecesLipschitzGraphs`).
4. Quantitative and qualitative uniform $d$-rectifiability via Big Pieces of Lipschitz Images (BPLI)
   (`PaperLib.MeasureTheory.IsUniformlyRectifiableWith`,
   `PaperLib.MeasureTheory.IsUniformlyRectifiable`).
5. Coordinate splitting (`euclidProj`, `euclidPair`, `eLast`), nested Euclidean ball distance
   bounds, a priori bounds from ADR boundary and two-sided corkscrew, and Haar proportionality
   with ball measures on $\mathbb{R}^n$.

## Main definitions

- `PaperLib.MeasureTheory.HasTwoSidedCorkscrewWith`,
  `PaperLib.MeasureTheory.HasTwoSidedCorkscrew`
- `PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith`,
  `PaperLib.MeasureTheory.IsGlobalAhlforsRegular`
- `PaperLib.MeasureTheory.euclidProj`, `PaperLib.MeasureTheory.euclidPair`,
  `PaperLib.MeasureTheory.eLast`
- `PaperLib.MeasureTheory.IsRotatedLipschitzGraph`,
  `PaperLib.MeasureTheory.HasBigPiecesLipschitzGraphsWith`,
  `PaperLib.MeasureTheory.HasBigPiecesLipschitzGraphs`
- `PaperLib.MeasureTheory.IsUniformlyRectifiableWith`,
  `PaperLib.MeasureTheory.IsUniformlyRectifiable`
- `PaperLib.MeasureTheory.euclidUnitBallVol`, `PaperLib.MeasureTheory.euclidHaarRatio`

## Main results

- `PaperLib.MeasureTheory.norm_sub_add_le_of_ball_subset`
- `PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith.ediam_pos`,
  `PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith.one_le_const`,
  `PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith.nonempty_open_and_compl_closure`,
  `PaperLib.MeasureTheory.IsGlobalAhlforsRegularWith.corkscrew_le_half`
- `PaperLib.MeasureTheory.euclideanSpace_volume_eq_smul_hausdorffMeasure`,
  `PaperLib.MeasureTheory.euclideanSpace_volume_apply`,
  `PaperLib.MeasureTheory.euclideanSpace_volume_ball`,
  `PaperLib.MeasureTheory.euclideanSpace_volume_closedBall`

## References

- G. David and D. Jerison, "Lipschitz approximation to hypersurfaces, harmonic measure, and
  singular integrals", *Indiana Univ. Math. J.* **39** (1990), no. 3, 831–845.
- S. Semmes, "Analysis vs. geometry on a class of rectifiable hypersurfaces in $\mathbb{R}^n$",
  *Indiana Univ. Math. J.* **39** (1990), 1005–1035.
- G. David and S. Semmes, *Analysis of and on Uniformly Rectifiable Sets*, Mathematical Surveys
  and Monographs **38**, American Mathematical Society (1993), `doi:10.1090/surv/038`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press (1995), `doi:10.1017/cbo9780511623813`,
  ISBN 0-521-46576-1.
-/

public section

open Filter MeasureTheory Module Metric Set
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### Two-Sided Corkscrew and Global Ahlfors--David Regularity -/

section MetricDefs

variable {X : Type*} [MetricSpace X]

/-- A subset `Ω` of a metric space `X` satisfies the *quantitative two-sided corkscrew condition
with constant `c`* if `0 < c` and for every boundary point `x ∈ frontier Ω` and every scale
`0 < r ≤ diam (frontier Ω)`, both `Ω ∩ ball x r` and `(closure Ω)ᶜ ∩ ball x r` contain an open
ball of radius `c * r`. -/
@[expose]
def HasTwoSidedCorkscrewWith (c : ℝ) (Ω : Set X) : Prop :=
  0 < c ∧ ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam (frontier Ω) →
    (∃ yPlus : X, Metric.ball yPlus (c * r) ⊆ Ω ∩ Metric.ball x r) ∧
    (∃ yMinus : X, Metric.ball yMinus (c * r) ⊆ (closure Ω)ᶜ ∩ Metric.ball x r)

/-- Definitional unfolding of `HasTwoSidedCorkscrewWith`. -/
theorem hasTwoSidedCorkscrewWith_def (c : ℝ) (Ω : Set X) :
    HasTwoSidedCorkscrewWith c Ω =
      (0 < c ∧ ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam (frontier Ω) →
        (∃ yPlus : X, Metric.ball yPlus (c * r) ⊆ Ω ∩ Metric.ball x r) ∧
        (∃ yMinus : X, Metric.ball yMinus (c * r) ⊆ (closure Ω)ᶜ ∩ Metric.ball x r)) :=
  rfl

/-- Characterization of `HasTwoSidedCorkscrewWith`. -/
theorem hasTwoSidedCorkscrewWith_iff {c : ℝ} {Ω : Set X} :
    HasTwoSidedCorkscrewWith c Ω ↔
      0 < c ∧ ∀ x ∈ frontier Ω, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam (frontier Ω) →
        (∃ yPlus : X, Metric.ball yPlus (c * r) ⊆ Ω ∩ Metric.ball x r) ∧
        (∃ yMinus : X, Metric.ball yMinus (c * r) ⊆ (closure Ω)ᶜ ∩ Metric.ball x r) :=
  Iff.rfl

/-- Strict positivity of the corkscrew constant `c`. -/
theorem HasTwoSidedCorkscrewWith.c_pos {c : ℝ} {Ω : Set X}
    (h : HasTwoSidedCorkscrewWith c Ω) : 0 < c :=
  h.1

/-- Extract interior and exterior corkscrew balls at `(x, r)`. -/
theorem HasTwoSidedCorkscrewWith.exists_balls {c : ℝ} {Ω : Set X}
    (h : HasTwoSidedCorkscrewWith c Ω) {x : X} (hx : x ∈ frontier Ω) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam (frontier Ω)) :
    (∃ yPlus : X, Metric.ball yPlus (c * r) ⊆ Ω ∩ Metric.ball x r) ∧
      (∃ yMinus : X, Metric.ball yMinus (c * r) ⊆ (closure Ω)ᶜ ∩ Metric.ball x r) :=
  h.2 x hx r hr hrd

/-- A subset `Ω` of a metric space `X` satisfies the *(qualitative) two-sided corkscrew condition*
if there exists `c > 0` such that `HasTwoSidedCorkscrewWith c Ω`. -/
@[expose]
def HasTwoSidedCorkscrew (Ω : Set X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasTwoSidedCorkscrewWith c Ω

/-- Definitional unfolding of `HasTwoSidedCorkscrew`. -/
theorem hasTwoSidedCorkscrew_def (Ω : Set X) :
    HasTwoSidedCorkscrew Ω = (∃ c : ℝ, 0 < c ∧ HasTwoSidedCorkscrewWith c Ω) :=
  rfl

/-- Characterization of `HasTwoSidedCorkscrew`. -/
theorem hasTwoSidedCorkscrew_iff {Ω : Set X} :
    HasTwoSidedCorkscrew Ω ↔ ∃ c : ℝ, 0 < c ∧ HasTwoSidedCorkscrewWith c Ω :=
  Iff.rfl

end MetricDefs

section MeasureDefs

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subset `E` of a metric Borel space `X` is *globally `(d, C)`-Ahlfors--David regular*
if `E` is closed, `μH[d] E ≠ 0`, `0 < C`, and for every `x ∈ E` and `0 < r ≤ diam E`,
`C⁻¹ * r ^ d ≤ μH[d] (E ∩ ball x r) ≤ C * r ^ d`. -/
@[expose]
def IsGlobalAhlforsRegularWith (d : ℕ) (C : ℝ) (E : Set X) : Prop :=
  IsClosed E ∧ μH[(d : ℝ)] E ≠ 0 ∧ 0 < C ∧
    ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
      ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[(d : ℝ)] (E ∩ Metric.ball x r) ∧
        μH[(d : ℝ)] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)

/-- Definitional unfolding of `IsGlobalAhlforsRegularWith`. -/
theorem isGlobalAhlforsRegularWith_def (d : ℕ) (C : ℝ) (E : Set X) :
    IsGlobalAhlforsRegularWith d C E =
      (IsClosed E ∧ μH[(d : ℝ)] E ≠ 0 ∧ 0 < C ∧
        ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[(d : ℝ)] (E ∩ Metric.ball x r) ∧
            μH[(d : ℝ)] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d)) :=
  rfl

/-- Characterization of `IsGlobalAhlforsRegularWith`. -/
theorem isGlobalAhlforsRegularWith_iff {d : ℕ} {C : ℝ} {E : Set X} :
    IsGlobalAhlforsRegularWith d C E ↔
      IsClosed E ∧ μH[(d : ℝ)] E ≠ 0 ∧ 0 < C ∧
        ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ Metric.ediam E →
          ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[(d : ℝ)] (E ∩ Metric.ball x r) ∧
            μH[(d : ℝ)] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) :=
  Iff.rfl

/-- Closedness of a globally `(d, C)`-ADR set. -/
theorem IsGlobalAhlforsRegularWith.isClosed {d : ℕ} {C : ℝ} {E : Set X}
    (h : IsGlobalAhlforsRegularWith d C E) : IsClosed E :=
  h.1

/-- Non-nullness of `μH[d] E` for a globally `(d, C)`-ADR set. -/
theorem IsGlobalAhlforsRegularWith.hausdorffMeasure_ne_zero {d : ℕ} {C : ℝ} {E : Set X}
    (h : IsGlobalAhlforsRegularWith d C E) : μH[(d : ℝ)] E ≠ 0 :=
  h.2.1

/-- Positivity of the regularity constant `C`. -/
theorem IsGlobalAhlforsRegularWith.const_pos {d : ℕ} {C : ℝ} {E : Set X}
    (h : IsGlobalAhlforsRegularWith d C E) : 0 < C :=
  h.2.2.1

/-- Lower Ahlfors--David bound on `E ∩ ball x r`. -/
theorem IsGlobalAhlforsRegularWith.le_hausdorffMeasure {d : ℕ} {C : ℝ} {E : Set X}
    (h : IsGlobalAhlforsRegularWith d C E) {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam E) :
    ENNReal.ofReal (C⁻¹ * r ^ d) ≤ μH[(d : ℝ)] (E ∩ Metric.ball x r) :=
  (h.2.2.2 x hx r hr hrd).1

/-- Upper Ahlfors--David bound on `E ∩ ball x r`. -/
theorem IsGlobalAhlforsRegularWith.hausdorffMeasure_le {d : ℕ} {C : ℝ} {E : Set X}
    (h : IsGlobalAhlforsRegularWith d C E) {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 < r)
    (hrd : ENNReal.ofReal r ≤ Metric.ediam E) :
    μH[(d : ℝ)] (E ∩ Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ d) :=
  (h.2.2.2 x hx r hr hrd).2

/-- A subset `E` of a metric Borel space `X` is *globally `d`-Ahlfors--David regular* if
there exists `C > 0` such that `IsGlobalAhlforsRegularWith d C E`. -/
@[expose]
def IsGlobalAhlforsRegular (d : ℕ) (E : Set X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ IsGlobalAhlforsRegularWith d C E

/-- Definitional unfolding of `IsGlobalAhlforsRegular`. -/
theorem isGlobalAhlforsRegular_def (d : ℕ) (E : Set X) :
    IsGlobalAhlforsRegular d E = (∃ C : ℝ, 0 < C ∧ IsGlobalAhlforsRegularWith d C E) :=
  rfl

/-- Characterization of `IsGlobalAhlforsRegular`. -/
theorem isGlobalAhlforsRegular_iff {d : ℕ} {E : Set X} :
    IsGlobalAhlforsRegular d E ↔ ∃ C : ℝ, 0 < C ∧ IsGlobalAhlforsRegularWith d C E :=
  Iff.rfl

end MeasureDefs

/-! ### Euclidean Coordinate Splitting, BPLG, and Uniform Rectifiability -/

section EuclideanSplitting

/-- Orthogonal coordinate projection `π : ℝⁿ⁺¹ →L[ℝ] ℝⁿ` forgetting the `(n + 1)`-st coordinate. -/
@[expose]
noncomputable def euclidProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)) ?_
    refine continuous_pi fun i ↦ ?_
    exact (EuclideanSpace.proj i.castSucc).continuous

/-- Coordinate evaluation of `euclidProj`. -/
@[simp]
theorem euclidProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclidProj n x i = x i.castSucc :=
  rfl

/-- Pair `(u, t) ∈ ℝⁿ⁺¹` formed by appending `t : ℝ` as the `(n + 1)`-st coordinate of `u`. -/
@[expose]
noncomputable def euclidPair (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc u t)

/-- Evaluating `euclidPair` at a `castSucc` index recovers `u`. -/
@[simp]
theorem euclidPair_castSucc (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    euclidPair n u t i.castSucc = u i := by
  simp [euclidPair, Fin.snoc_castSucc]

/-- Evaluating `euclidPair` at `Fin.last n` recovers `t`. -/
@[simp]
theorem euclidPair_last (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidPair n u t (Fin.last n) = t := by
  simp [euclidPair, Fin.snoc_last]

/-- Projecting `euclidPair n u t` recovers `u`. -/
@[simp]
theorem euclidProj_euclidPair (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidProj n (euclidPair n u t) = u := by
  ext i
  simp

/-- Reconstructing a point in `ℝⁿ⁺¹` from its projection and last coordinate. -/
@[simp]
theorem euclidPair_eta (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    euclidPair n (euclidProj n x) (x (Fin.last n)) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- `euclidPair` is injective in `(u, t)`. -/
theorem euclidPair_injective (n : ℕ) :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidPair n p.1 p.2) := by
  intro p q hpq
  ext i
  · have h := congrArg (euclidProj n) hpq
    simpa using congrArg (fun v ↦ v i) h
  · simpa using congrArg (fun v ↦ v (Fin.last n)) hpq

/-- Additivity of `euclidPair`. -/
@[simp]
theorem euclidPair_add (n : ℕ) (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    euclidPair n (u₁ + u₂) (t₁ + t₂) = euclidPair n u₁ t₁ + euclidPair n u₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Subtraction of `euclidPair`. -/
@[simp]
theorem euclidPair_sub (n : ℕ) (u₁ u₂ : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ) :
    euclidPair n (u₁ - u₂) (t₁ - t₂) = euclidPair n u₁ t₁ - euclidPair n u₂ t₂ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Scalar multiplication of `euclidPair`. -/
@[simp]
theorem euclidPair_smul (n : ℕ) (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidPair n (a • u) (a * t) = a • euclidPair n u t := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [smul_eq_mul]

/-- The `(n + 1)`-st standard basis vector `e_{n+1} = (0, 1) ∈ ℝⁿ⁺¹`. -/
@[expose]
noncomputable def eLast (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (Fin.last n) (1 : ℝ)

/-- `euclidPair n 0 1 = eLast n`. -/
theorem euclidPair_zero_one (n : ℕ) : euclidPair n 0 1 = eLast n := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [eLast]
  · simp [eLast, Fin.castSucc_ne_last]

/-- `eLast n` is a unit vector. -/
@[simp]
theorem norm_eLast (n : ℕ) : ‖eLast n‖ = 1 := by
  simp [eLast]

/-- Squared Euclidean norm of `euclidPair n u t`. -/
theorem norm_sq_euclidPair (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖euclidPair n u t‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

/-- `euclidProj n` is norm-nonincreasing. -/
theorem norm_euclidProj_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖euclidProj n x‖ ≤ ‖x‖ := by
  have hsq : ‖euclidProj n x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    conv_rhs => rw [← euclidPair_eta n x, norm_sq_euclidPair]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `euclidProj n` is `1`-Lipschitz. -/
theorem lipschitzWith_euclidProj (n : ℕ) : LipschitzWith 1 (euclidProj n) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_euclidProj_le n (x - y)

/-- Continuity of `euclidPair n` in `(u, t)`. -/
theorem continuous_euclidPair (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidPair n p.1 p.2) := by
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) ↦ ℝ)) ?_
  refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa [Fin.snoc_last] using continuous_snd
  · have h : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1 j) :=
      (EuclideanSpace.proj j).continuous.comp continuous_fst
    simpa [Fin.snoc_castSucc] using h

/-- Splitting off the last coordinate carries `volume.prod volume` on `ℝⁿ × ℝ` to `volume` on
`ℝⁿ⁺¹`. -/
theorem measurePreserving_euclidPair (n : ℕ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidPair n p.1 p.2)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.2, WithLp.ofLp p.1))
      (volume.prod volume) (volume.prod volume) :=
    (Measure.measurePreserving_swap).comp ((PiLp.volume_preserving_ofLp (Fin n)).prod
      (MeasurePreserving.id volume))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
        (Fin.last n)).symm
  convert ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp h2).comp h1 using 1
  funext p
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

/-- Splitting off the last coordinate as a `MeasurableEmbedding`. -/
theorem measurableEmbedding_euclidPair (n : ℕ) :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ euclidPair n p.1 p.2) := by
  let hhomeo : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p ↦ euclidPair n p.1 p.2
      invFun := fun x ↦ (euclidProj n x, x (Fin.last n))
      left_inv := fun p ↦ Prod.ext (euclidProj_euclidPair n p.1 p.2) (euclidPair_last n p.1 p.2)
      right_inv := fun x ↦ euclidPair_eta n x
      continuous_toFun := continuous_euclidPair n
      continuous_invFun :=
        (euclidProj n).continuous.prodMk (EuclideanSpace.proj (Fin.last n)).continuous }
  change MeasurableEmbedding hhomeo
  exact hhomeo.measurableEmbedding

end EuclideanSplitting

section BPLGAndUR

/-- A subset `Γ ⊆ ℝⁿ⁺¹` is a *rotated `M`-Lipschitz graph* if there exist a linear isometry
equivalence `T : ℝⁿ⁺¹ ≃ₗᵢ[ℝ] ℝⁿ⁺¹` and a globally `M`-Lipschitz function `φ : ℝⁿ → ℝ` such that
`Γ = T '' {(u, φ u) | u : ℝⁿ}`. -/
@[expose]
def IsRotatedLipschitzGraph (n : ℕ) (M : ℝ≥0)
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ),
    LipschitzWith M φ ∧ Γ = T '' Set.range (fun u ↦ euclidPair n u (φ u))

/-- Definitional unfolding of `IsRotatedLipschitzGraph`. -/
theorem isRotatedLipschitzGraph_def (n : ℕ) (M : ℝ≥0)
    (Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsRotatedLipschitzGraph n M Γ =
      (∃ (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        LipschitzWith M φ ∧ Γ = T '' Set.range (fun u ↦ euclidPair n u (φ u))) :=
  rfl

/-- Characterization of `IsRotatedLipschitzGraph`. -/
theorem isRotatedLipschitzGraph_iff {n : ℕ} {M : ℝ≥0}
    {Γ : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    IsRotatedLipschitzGraph n M Γ ↔
      ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        LipschitzWith M φ ∧ Γ = T '' Set.range (fun u ↦ euclidPair n u (φ u)) :=
  Iff.rfl

/-- A subset `E ⊆ ℝⁿ⁺¹` satisfies *quantitative Big Pieces of Lipschitz Graphs* with constants
`(C, ε, M)` if `E` is globally `(n, C)`-ADR, `0 < ε`, `0 < M`, and for every `x₀ ∈ E` and every
`0 < R ≤ diam E`, there is a rotated `M`-Lipschitz graph `Γ` with
`ε * R ^ n ≤ μH[n] (E ∩ ball x₀ R ∩ Γ)`. -/
@[expose]
def HasBigPiecesLipschitzGraphsWith (n : ℕ) (C ε : ℝ) (M : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsGlobalAhlforsRegularWith n C E ∧ 0 < ε ∧ 0 < M ∧
    ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
      ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraph n M Γ ∧
        ENNReal.ofReal (ε * R ^ n) ≤ μH[(n : ℝ)] (E ∩ Metric.ball x₀ R ∩ Γ)

/-- Definitional unfolding of `HasBigPiecesLipschitzGraphsWith`. -/
theorem hasBigPiecesLipschitzGraphsWith_def (n : ℕ) (C ε : ℝ) (M : ℝ≥0)
    (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasBigPiecesLipschitzGraphsWith n C ε M E =
      (IsGlobalAhlforsRegularWith n C E ∧ 0 < ε ∧ 0 < M ∧
        ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
          ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraph n M Γ ∧
            ENNReal.ofReal (ε * R ^ n) ≤ μH[(n : ℝ)] (E ∩ Metric.ball x₀ R ∩ Γ)) :=
  rfl

/-- Characterization of `HasBigPiecesLipschitzGraphsWith`. -/
theorem hasBigPiecesLipschitzGraphsWith_iff {n : ℕ} {C ε : ℝ} {M : ℝ≥0}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBigPiecesLipschitzGraphsWith n C ε M E ↔
      IsGlobalAhlforsRegularWith n C E ∧ 0 < ε ∧ 0 < M ∧
        ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
          ∃ Γ : Set (EuclideanSpace ℝ (Fin (n + 1))), IsRotatedLipschitzGraph n M Γ ∧
            ENNReal.ofReal (ε * R ^ n) ≤ μH[(n : ℝ)] (E ∩ Metric.ball x₀ R ∩ Γ) :=
  Iff.rfl

/-- A subset `E ⊆ ℝⁿ⁺¹` has *Big Pieces of Lipschitz Graphs* (BPLG) if it satisfies
`HasBigPiecesLipschitzGraphsWith n C ε M E` for some `C, ε, M`. -/
@[expose]
def HasBigPiecesLipschitzGraphs (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (C ε : ℝ) (M : ℝ≥0), HasBigPiecesLipschitzGraphsWith n C ε M E

/-- Definitional unfolding of `HasBigPiecesLipschitzGraphs`. -/
theorem hasBigPiecesLipschitzGraphs_def (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    HasBigPiecesLipschitzGraphs n E =
      (∃ (C ε : ℝ) (M : ℝ≥0), HasBigPiecesLipschitzGraphsWith n C ε M E) :=
  rfl

/-- Characterization of `HasBigPiecesLipschitzGraphs`. -/
theorem hasBigPiecesLipschitzGraphs_iff {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} :
    HasBigPiecesLipschitzGraphs n E ↔
      ∃ (C ε : ℝ) (M : ℝ≥0), HasBigPiecesLipschitzGraphsWith n C ε M E :=
  Iff.rfl

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subset `E` of a metric Borel space `X` is *uniformly `d`-rectifiable with parameters
`(C, ε, M')`* if `E` is globally `(d, C)`-ADR, `0 < ε`, `0 < M'`, and for every `x₀ ∈ E` and
`0 < R ≤ diam E`, there exists `g : ℝᵈ → X` that is `M'`-Lipschitz on `ball 0 R` with
`ε * R ^ d ≤ μH[d] (E ∩ ball x₀ R ∩ g '' ball 0 R)`. -/
@[expose]
def IsUniformlyRectifiableWith (d : ℕ) (C ε : ℝ) (M' : ℝ≥0) (E : Set X) : Prop :=
  IsGlobalAhlforsRegularWith d C E ∧ 0 < ε ∧ 0 < M' ∧
    ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
      ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M' g (Metric.ball 0 R) ∧
        ENNReal.ofReal (ε * R ^ d) ≤ μH[(d : ℝ)] (E ∩ Metric.ball x₀ R ∩ g '' Metric.ball 0 R)

/-- Definitional unfolding of `IsUniformlyRectifiableWith`. -/
theorem isUniformlyRectifiableWith_def (d : ℕ) (C ε : ℝ) (M' : ℝ≥0) (E : Set X) :
    IsUniformlyRectifiableWith d C ε M' E =
      (IsGlobalAhlforsRegularWith d C E ∧ 0 < ε ∧ 0 < M' ∧
        ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
          ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M' g (Metric.ball 0 R) ∧
            ENNReal.ofReal (ε * R ^ d) ≤
              μH[(d : ℝ)] (E ∩ Metric.ball x₀ R ∩ g '' Metric.ball 0 R)) :=
  rfl

/-- Characterization of `IsUniformlyRectifiableWith`. -/
theorem isUniformlyRectifiableWith_iff {d : ℕ} {C ε : ℝ} {M' : ℝ≥0} {E : Set X} :
    IsUniformlyRectifiableWith d C ε M' E ↔
      IsGlobalAhlforsRegularWith d C E ∧ 0 < ε ∧ 0 < M' ∧
        ∀ x₀ ∈ E, ∀ R : ℝ, 0 < R → ENNReal.ofReal R ≤ Metric.ediam E →
          ∃ g : EuclideanSpace ℝ (Fin d) → X, LipschitzOnWith M' g (Metric.ball 0 R) ∧
            ENNReal.ofReal (ε * R ^ d) ≤
              μH[(d : ℝ)] (E ∩ Metric.ball x₀ R ∩ g '' Metric.ball 0 R) :=
  Iff.rfl

/-- A subset `E` of a metric Borel space `X` is *uniformly `d`-rectifiable* if it is
uniformly `d`-rectifiable with some parameters `(C, ε, M')`. -/
@[expose]
def IsUniformlyRectifiable (d : ℕ) (E : Set X) : Prop :=
  ∃ (C ε : ℝ) (M' : ℝ≥0), IsUniformlyRectifiableWith d C ε M' E

/-- Definitional unfolding of `IsUniformlyRectifiable`. -/
theorem isUniformlyRectifiable_def (d : ℕ) (E : Set X) :
    IsUniformlyRectifiable d E =
      (∃ (C ε : ℝ) (M' : ℝ≥0), IsUniformlyRectifiableWith d C ε M' E) :=
  rfl

/-- Characterization of `IsUniformlyRectifiable`. -/
theorem isUniformlyRectifiable_iff {d : ℕ} {E : Set X} :
    IsUniformlyRectifiable d E ↔
      ∃ (C ε : ℝ) (M' : ℝ≥0), IsUniformlyRectifiableWith d C ε M' E :=
  Iff.rfl

end BPLGAndUR

/-! ### Nested Euclidean Balls and A Priori Bounds -/

section ElementaryBounds

/-- Distance bound for nested Euclidean balls: in `ℝᵈ` (`d ≥ 1`), if `ball y s ⊆ ball x r` with
`r, s > 0`, then `‖y - x‖ + s ≤ r`. -/
theorem norm_sub_add_le_of_ball_subset {d : ℕ} (hd : 1 ≤ d)
    {x y : EuclideanSpace ℝ (Fin d)} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsub : Metric.ball y s ⊆ Metric.ball x r) : ‖y - x‖ + s ≤ r := by
  have hd0 : 0 < d := hd
  let i₀ : Fin d := ⟨0, hd0⟩
  rcases eq_or_ne y x with rfl | hyx
  · rw [sub_self, norm_zero, zero_add]
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    by_cases hηs : η < s
    · let z : EuclideanSpace ℝ (Fin d) := y + (s - η) • e
      have hz_y : z ∈ Metric.ball y s := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hz_x := hsub hz_y
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
        Real.norm_of_nonneg (by linarith)] at hz_x
      linarith
    · linarith
  · have hyx_ball : ‖y - x‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hsub (Metric.mem_ball_self hs)
    have hnorm : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    let e : EuclideanSpace ℝ (Fin d) := (‖y - x‖⁻¹) • (y - x)
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ hnorm.ne']
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    by_cases hηs : η < s
    · let z : EuclideanSpace ℝ (Fin d) := y + (s - η) • e
      have hz_y : z ∈ Metric.ball y s := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      have hz_x := hsub hz_y
      have hzx_eq : z - x = (1 + (s - η) * ‖y - x‖⁻¹) • (y - x) := by
        dsimp [z, e]
        rw [add_sub_assoc, add_smul, one_smul, smul_smul]
        abel_nf
      have hpos_coeff : 0 ≤ 1 + (s - η) * ‖y - x‖⁻¹ := by positivity
      have hzx_norm : ‖z - x‖ = ‖y - x‖ + (s - η) := by
        rw [hzx_eq, norm_smul, Real.norm_of_nonneg hpos_coeff, add_mul, one_mul,
          mul_assoc, inv_mul_cancel₀ hnorm.ne', mul_one]
      rw [Metric.mem_ball, dist_eq_norm, hzx_norm] at hz_x
      linarith
    · linarith

/-- A globally `(n, C)`-ADR set in `ℝⁿ⁺¹` (`n ≥ 1`) has strictly positive extended diameter. -/
theorem IsGlobalAhlforsRegularWith.ediam_pos {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsGlobalAhlforsRegularWith n C E) :
    0 < Metric.ediam E := by
  by_contra h0
  rw [not_lt, le_zero_iff] at h0
  have hsub : E.Subsingleton := Metric.ediam_eq_zero_iff.mp h0
  have hnull : μH[(n : ℝ)] E = 0 := by
    rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · exact measure_empty
    · exact (Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (n + 1)))
        (by positivity : (0 : ℝ) < n)).measure_singleton x
  exact hE.hausdorffMeasure_ne_zero hnull

/-- Any globally `(n, C)`-ADR set in `ℝⁿ⁺¹` (`n ≥ 1`) satisfies `1 ≤ C`. -/
theorem IsGlobalAhlforsRegularWith.one_le_const {n : ℕ} (hn : 1 ≤ n) {C : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsGlobalAhlforsRegularWith n C E) :
    1 ≤ C := by
  have hdiam : 0 < Metric.ediam E := hE.ediam_pos hn
  have hne : E.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hdiam
  obtain ⟨x, hx⟩ := hne
  let r₁ : ℝ := if Metric.ediam E = ⊤ then 1 else (Metric.ediam E).toReal
  have hr₁_pos : 0 < r₁ := by
    dsimp [r₁]
    split_ifs with htop
    · exact one_pos
    · exact ENNReal.toReal_pos hdiam.ne' htop
  have hr₁_le : ENNReal.ofReal r₁ ≤ Metric.ediam E := by
    dsimp [r₁]
    split_ifs with htop
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_toReal htop]
  have hlo := hE.le_hausdorffMeasure hx hr₁_pos hr₁_le
  have hhi := hE.hausdorffMeasure_le hx hr₁_pos hr₁_le
  have hle : ENNReal.ofReal (C⁻¹ * r₁ ^ n) ≤ ENNReal.ofReal (C * r₁ ^ n) := hlo.trans hhi
  have hrpow_pos : 0 < r₁ ^ n := pow_pos hr₁_pos n
  have hC_pos : 0 < C := hE.const_pos
  have hreal : C⁻¹ * r₁ ^ n ≤ C * r₁ ^ n :=
    (ENNReal.ofReal_le_ofReal_iff (mul_pos hC_pos hrpow_pos).le).mp hle
  have hinv_le : C⁻¹ ≤ C := le_of_mul_le_mul_right hreal hrpow_pos
  have h1_le_sq : 1 ≤ C * C := by
    calc 1 = C * C⁻¹ := (mul_inv_cancel₀ hC_pos.ne').symm
    _ ≤ C * C := mul_le_mul_of_nonneg_left hinv_le hC_pos.le
  nlinarith

/-- If `Ω ⊆ ℝⁿ⁺¹` (`n ≥ 1`) has `(n, C)`-ADR frontier and satisfies the two-sided corkscrew
condition with constant `c`, then both `Ω` and `(closure Ω)ᶜ` are nonempty (in particular
`Ω ≠ Set.univ`). -/
theorem IsGlobalAhlforsRegularWith.nonempty_open_and_compl_closure {n : ℕ} (hn : 1 ≤ n)
    {C c : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsGlobalAhlforsRegularWith n C (frontier Ω))
    (hcork : HasTwoSidedCorkscrewWith c Ω) :
    Ω.Nonempty ∧ (closure Ω)ᶜ.Nonempty := by
  have hdiam : 0 < Metric.ediam (frontier Ω) := hADR.ediam_pos hn
  have hne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.ediam_empty] at hdiam
    exact lt_irrefl 0 hdiam
  obtain ⟨x₀, hx₀⟩ := hne
  let r₀ : ℝ := if Metric.ediam (frontier Ω) = ⊤ then 1 else (Metric.ediam (frontier Ω)).toReal
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    split_ifs with htop
    · exact one_pos
    · exact ENNReal.toReal_pos hdiam.ne' htop
  have hr₀_le : ENNReal.ofReal r₀ ≤ Metric.ediam (frontier Ω) := by
    dsimp [r₀]
    split_ifs with htop
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_toReal htop]
  obtain ⟨⟨yPlus, hyPlus⟩, ⟨yMinus, hyMinus⟩⟩ := hcork.exists_balls hx₀ hr₀_pos hr₀_le
  have hcr : 0 < c * r₀ := mul_pos hcork.c_pos hr₀_pos
  exact ⟨⟨yPlus, (hyPlus (Metric.mem_ball_self hcr)).1⟩,
    ⟨yMinus, (hyMinus (Metric.mem_ball_self hcr)).1⟩⟩

/-- If `Ω ⊆ ℝⁿ⁺¹` (`n ≥ 1`) has `(n, C)`-ADR frontier and satisfies the two-sided corkscrew
condition with constant `c`, then `c ≤ 1 / 2`. -/
theorem IsGlobalAhlforsRegularWith.corkscrew_le_half {n : ℕ} (hn : 1 ≤ n)
    {C c : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsGlobalAhlforsRegularWith n C (frontier Ω))
    (hcork : HasTwoSidedCorkscrewWith c Ω) : c ≤ 1 / 2 := by
  have hdiam : 0 < Metric.ediam (frontier Ω) := hADR.ediam_pos hn
  have hne : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Metric.ediam_empty] at hdiam
    exact lt_irrefl 0 hdiam
  obtain ⟨x₀, hx₀⟩ := hne
  let r₀ : ℝ := if Metric.ediam (frontier Ω) = ⊤ then 1 else (Metric.ediam (frontier Ω)).toReal
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    split_ifs with htop
    · exact one_pos
    · exact ENNReal.toReal_pos hdiam.ne' htop
  have hr₀_le : ENNReal.ofReal r₀ ≤ Metric.ediam (frontier Ω) := by
    dsimp [r₀]
    split_ifs with htop
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_toReal htop]
  obtain ⟨⟨yPlus, hyPlus⟩, ⟨yMinus, hyMinus⟩⟩ := hcork.exists_balls hx₀ hr₀_pos hr₀_le
  have hcr : 0 < c * r₀ := mul_pos hcork.c_pos hr₀_pos
  have hplus_dist : ‖yPlus - x₀‖ + c * r₀ ≤ r₀ :=
    norm_sub_add_le_of_ball_subset (by omega) hr₀_pos hcr
      (hyPlus.trans Set.inter_subset_right)
  have hminus_dist : ‖yMinus - x₀‖ + c * r₀ ≤ r₀ :=
    norm_sub_add_le_of_ball_subset (by omega) hr₀_pos hcr
      (hyMinus.trans Set.inter_subset_right)
  by_contra hc_gt
  rw [not_le] at hc_gt
  have hlt : (1 - c) * r₀ < c * r₀ := by nlinarith
  have hx_plus : x₀ ∈ Metric.ball yPlus (c * r₀) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    linarith
  have hx_minus : x₀ ∈ Metric.ball yMinus (c * r₀) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    linarith
  have hΩ : x₀ ∈ Ω := (hyPlus hx_plus).1
  have hcompl : x₀ ∈ (closure Ω)ᶜ := (hyMinus hx_minus).1
  exact hcompl (subset_closure hΩ)

end ElementaryBounds

/-! ### Haar Proportionality and Ball Measures on $\mathbb{R}^n$ -/

section HaarAndBalls

/-- The `n`-dimensional Lebesgue volume `ωₙ` of the open unit ball in `ℝⁿ`. -/
noncomputable def euclidUnitBallVol (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- The proportionality constant `αₙ = ωₙ / μH[n] (ball 0 1)` between Lebesgue volume and
`n`-dimensional Hausdorff measure on `ℝⁿ`. -/
noncomputable def euclidHaarRatio (n : ℕ) : ℝ :=
  euclidUnitBallVol n / (μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Positivity of `euclidUnitBallVol n`. -/
theorem euclidUnitBallVol_pos (n : ℕ) : 0 < euclidUnitBallVol n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne

/-- `ENNReal.ofReal (euclidUnitBallVol n)` equals `volume (ball 0 1)`. -/
theorem ofReal_euclidUnitBallVol (n : ℕ) :
    ENNReal.ofReal (euclidUnitBallVol n) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.ofReal_toReal measure_ball_lt_top.ne

/-- On `ℝⁿ`, `μH[n] (ball 0 1) = 2 ^ n`. -/
theorem hausdorffMeasure_unitBall_eq_two_pow (n : ℕ) :
    μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = (2 : ℝ≥0∞) ^ n := by
  have hvol := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦
    μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (EuclideanSpace.volume_eq_smul_hausdorffMeasure n)
  rw [smul_apply, smul_eq_mul] at hvol
  have hω0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 one_pos).ne'
  have hωtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have h2pow0 : (2 : ℝ≥0∞) ^ n ≠ 0 := by simp
  have h2pow_top : (2 : ℝ≥0∞) ^ n ≠ ∞ := by simp
  have hdiv0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hω0, h2pow_top⟩
  have hdiv_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n ≠ ∞ :=
    ENNReal.div_ne_top hωtop h2pow0
  calc
    μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n)⁻¹ *
            ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n) *
              μH[(n : ℝ)] (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hdiv0 hdiv_top, one_mul]
    _ = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n)⁻¹ *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
          rw [← hvol]
    _ = (2 : ℝ≥0∞) ^ n := by
          rw [ENNReal.inv_div (Or.inr hωtop) (Or.inr hω0), div_eq_mul_inv, mul_assoc,
            ENNReal.inv_mul_cancel hω0 hωtop, mul_one]

/-- Exact formula `αₙ = ωₙ / 2 ^ n`. -/
theorem euclidHaarRatio_eq_div_two_pow (n : ℕ) :
    euclidHaarRatio n = euclidUnitBallVol n / 2 ^ n := by
  rw [euclidHaarRatio, hausdorffMeasure_unitBall_eq_two_pow n]
  simp

/-- Positivity of `euclidHaarRatio n`. -/
theorem euclidHaarRatio_pos (n : ℕ) : 0 < euclidHaarRatio n := by
  rw [euclidHaarRatio_eq_div_two_pow]
  exact div_pos (euclidUnitBallVol_pos n) (by positivity)

/-- `ENNReal.ofReal (euclidHaarRatio n) = volume (ball 0 1) / 2 ^ n`. -/
theorem ofReal_euclidHaarRatio (n : ℕ) :
    ENNReal.ofReal (euclidHaarRatio n) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞) ^ n := by
  rw [euclidHaarRatio_eq_div_two_pow, div_eq_mul_inv,
    ENNReal.ofReal_mul (euclidUnitBallVol_pos n).le, ofReal_euclidUnitBallVol,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp [div_eq_mul_inv]

/-- Haar proportionality as Borel measures on `ℝⁿ`: `volume = ENNReal.ofReal αₙ • μH[n]`. -/
theorem euclideanSpace_volume_eq_smul_hausdorffMeasure (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (euclidHaarRatio n) • μH[(n : ℝ)] := by
  rw [ofReal_euclidHaarRatio]
  exact EuclideanSpace.volume_eq_smul_hausdorffMeasure n

/-- Haar proportionality on all subsets `A ⊆ ℝⁿ` (measurable or not). -/
theorem euclideanSpace_volume_apply (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume A = ENNReal.ofReal (euclidHaarRatio n) * μH[(n : ℝ)] A := by
  have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ A)
    (euclideanSpace_volume_eq_smul_hausdorffMeasure n)
  simpa [smul_apply, smul_eq_mul] using h

/-- Normalized `n`-dimensional Euclidean Hausdorff measure `μHE[n]` equals `αₙ • μH[n]` on any
extended metric Borel space. -/
theorem euclideanHausdorffMeasure_eq_euclidHaarRatio_smul {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    (μHE[n] : Measure X) = ENNReal.ofReal (euclidHaarRatio n) • μH[(n : ℝ)] := by
  rw [ofReal_euclidHaarRatio]
  exact TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure n

/-- Volume of an open ball in `ℝⁿ`: `volume (ball u r) = ENNReal.ofReal (ωₙ * r ^ n)`. -/
theorem euclideanSpace_volume_ball (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball u r) = ENNReal.ofReal (euclidUnitBallVol n * r ^ n) := by
  rw [Measure.addHaar_ball_of_pos volume u hr, finrank_euclideanSpace_fin,
    ← ofReal_euclidUnitBallVol n, ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_comm]

/-- Volume of a closed ball in `ℝⁿ`: `volume (closedBall u r) = ENNReal.ofReal (ωₙ * r ^ n)`. -/
theorem euclideanSpace_volume_closedBall (n : ℕ) (u : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall u r) = ENNReal.ofReal (euclidUnitBallVol n * r ^ n) := by
  rw [Measure.addHaar_closedBall' volume u hr.le, finrank_euclideanSpace_fin]
  have hcb_eq_b : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
        refine ⟨fun x y ↦ ?_⟩
        ext i
        exact Fin.elim0 i
      congr 1
      ext x
      simp [Subsingleton.elim x 0]
    · have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, by
          intro h
          have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
          simp at this⟩⟩
      exact Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1
  rw [hcb_eq_b, ← ofReal_euclidUnitBallVol n,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_comm]

end HaarAndBalls

end PaperLib.MeasureTheory
