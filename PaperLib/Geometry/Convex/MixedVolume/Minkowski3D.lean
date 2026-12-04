/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.MeasureTheory.Geometric.SubspaceBall
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula
import PaperLib.Geometry.Convex.Tomography.ConstantWidthApprox
import TauCeti.Analysis.Convex.Measure

/-!
# Three-Dimensional Quadratic Minkowski Inequality and Ball Equality Rigidity

This module packages closed line segments as convex bodies (`ConvexBody.segmentBody`), establishes
the general-dimension bridge between the rank-`1` Grassmannian Hausdorff projection integral and
the spherical support-function integral (`grassmannProjIntegral_one_eq_integral_innerSupportFun`),
proves the unconditional three-dimensional quadratic Minkowski inequality
`12 * π * volume.real K ≤ (3 * Q₁(K)) * (3 * Q₂(K))` for every
`K : ConvexBody (EuclideanSpace ℝ (Fin 3))` (where `Q_k(K)` is the Kubota–Grassmannian projection
quermassintegral) under standard Lean axioms, characterizes equality for convex bodies with nonempty
interior as closed Euclidean balls of positive radius, and provides concrete ball, strict-capsule,
and degenerate empty-interior sharpness witnesses.

## Main definitions

- `ConvexBody.segmentBody`, `ConvexBody.segmentBody_def`, `ConvexBody.coe_segmentBody`,
  `ConvexBody.mem_segmentBody`: closed line segment `segment ℝ x y` packaged as a `ConvexBody E`.

## Main results

- `ConvexBody.grassmannProjIntegral_one_eq_integral_innerSupportFun`: identification of the rank-`1`
  Grassmannian Hausdorff projection integral with `(1 / n) * ∫_{S^{n-1}} h_K(u) dσ(u)` for `2 ≤ n`.
- `ConvexBody.four_pi_div_three_mul_volume_real_le_quermassintegral_fin_three`,
  `ConvexBody.twelve_pi_mul_volume_real_le_quermassintegral_fin_three`: unconditional 3D quadratic
  Minkowski inequalities on Grassmannian projection quermassintegrals.
- `ConvexBody.twelve_pi_mul_volume_real_eq_iff_isClosedBall_fin_three`: closed-ball equality
  rigidity for 3D convex bodies with nonempty interior.
- `ConvexBody.minkowski3D_unitBall_witness`,
  `ConvexBody.minkowski3D_strict_capsule_witness`,
  `ConvexBody.minkowski3D_degenerate_segment_witness`: positive, strict, and empty-interior
  sharpness witnesses.

## References

- H. Minkowski, *Volumen und Oberfläche*, Math. Ann. **57** (1903), 447–495; reprinted in
  *Teubner-Archiv zur Mathematik*, Springer, 1989, `doi:10.1007/978-3-7091-9536-9_7`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd expanded ed., Encyclopedia of
  Mathematics and its Applications **151**, Cambridge University Press, 2014,
  `ISBN 978-1-107-60101-7`, `doi:10.1017/cbo9781139003858`.
- Yu. D. Burago and V. A. Zalgaller, *Geometric Inequalities*, Springer, 1988,
  `ISBN 978-3-642-05724-3`, `doi:10.1007/978-3-662-07441-1`.
- R. Osserman, *The isoperimetric inequality*, Bull. Amer. Math. Soc. **84** (1978), no. 6,
  1182–1238, `doi:10.1090/s0002-9904-1978-14553-4`.
-/

public section

noncomputable section

open MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

local notation "E3" => EuclideanSpace ℝ (Fin 3)

section SegmentAndQuermassBridge

/-- The closed line segment `segment ℝ x y` between `x` and `y` in a real normed space `E`,
packaged as a `ConvexBody E`. -/
@[expose] def segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    ConvexBody E where
  carrier := segment ℝ x y
  convex' := convex_segment x y
  isCompact' := by
    rw [segment_eq_image ℝ x y]
    exact (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  nonempty' := ⟨x, left_mem_segment ℝ x y⟩

/-- Definitional unfolding of the carrier of `ConvexBody.segmentBody`. -/
theorem segmentBody_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    (segmentBody x y : Set E) = segment ℝ x y := rfl

/-- Coercion of `ConvexBody.segmentBody x y` to `Set E`. -/
@[simp, grind =]
theorem coe_segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    (segmentBody x y : Set E) = segment ℝ x y := rfl

/-- Membership in `ConvexBody.segmentBody x y`. -/
@[simp, grind =]
theorem mem_segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y z : E} :
    z ∈ segmentBody x y ↔ z ∈ segment ℝ x y := Iff.rfl

private lemma segmentBody_neg_self_eq_symmSegment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) :
    segmentBody (-v) v = symmSegment v := by
  apply SetLike.coe_injective
  ext z
  rw [coe_segmentBody, segment_eq_image ℝ (-v) v, coe_symmSegment]
  simp only [Set.mem_image, Set.mem_Icc]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨2 * θ - 1, ⟨by linarith, by linarith⟩, ?_⟩
    module
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨(1 + s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    module

private lemma closedBall_zero_one_eq_unitBall (n : ℕ) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one = unitBall n := by
  apply SetLike.coe_injective
  rw [coe_closedBall, coe_unitBall]

private lemma unitBallVol_eq_unitBallVolume (r : ℕ) :
    unitBallVol r = EuclideanSpace.unitBallVolume r := by
  rw [unitBallVol_eq_closedBall, measureReal_def,
    EuclideanSpace.volume_closedBall_toReal_eq r zero_le_one, one_pow, mul_one]

private lemma projVol_eq_hausdorff {n j : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) j) :
    K.projVol P =
      (Measure.euclideanHausdorffMeasure j
        (P.1 '' (K : Set (EuclideanSpace ℝ (Fin n))))).toReal := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range P.1.toLinearMap
  have hfin : Module.finrank ℝ W = j := finrank_range_of_mem_projectionGrassmannian P.2
  have hvol : (volume : Measure W) = (Measure.euclideanHausdorffMeasure j : Measure W) := by
    convert (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := W)).symm
    exact hfin.symm
  have hinter :
      P.1 '' (K : Set (EuclideanSpace ℝ (Fin n))) ∩
        Set.range (Subtype.val : W → EuclideanSpace ℝ (Fin n)) =
      P.1 '' (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Set.inter_eq_left.mpr fun _ ⟨x, _, hxy⟩ ↦ ⟨⟨P.1 x, ⟨x, rfl⟩⟩, hxy⟩
  rw [projVol_def, measureReal_def, hvol,
    isometry_subtype_coe.euclideanHausdorffMeasure_preimage, hinter]

private lemma quermassintegralMixed_sub_eq_grassmann {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j)
    (hjn : j ≤ n - 1) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - j) K =
      (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume j) *
        ∫ P, (Measure.euclideanHausdorffMeasure j
          (P.1 '' (K : Set (EuclideanSpace ℝ (Fin n))))).toReal
          ∂(grassmannianMeasure n j (by omega)) := by
  rw [kubota_formula hn j hj1 hjn K, unitBallVol_eq_unitBallVolume n,
    unitBallVol_eq_unitBallVolume j]
  simp_rw [projVol_eq_hausdorff K]

/-- For every dimension `2 ≤ n` and convex body `K` in `ℝ^n`, the rank-`1` Kubota–Grassmannian
Hausdorff projection integral equals the spherical support-function integral
`(1 / n) * ∫_{S^{n-1}} h_K(u) dσ(u)`. -/
theorem grassmannProjIntegral_one_eq_integral_innerSupportFun {n : ℕ} (hn : 2 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume 1) *
        ∫ P, (Measure.euclideanHausdorffMeasure 1
          (P.1 '' (K : Set (EuclideanSpace ℝ (Fin n))))).toReal
          ∂(grassmannianMeasure n 1 (by omega)) =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [← quermassintegralMixed_sub_eq_grassmann hn le_rfl (by omega) K,
    quermassintegralMixed_pred_eq_integral (by omega) K]

private lemma mixedQuermassintegral_unitBall_right {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k K (unitBall n) = quermassintegralMixed (k + 1) K := by
  rw [mixedQuermassintegral_def, quermassintegralMixed_def]
  congr 1; funext r
  rw [ite_self, Nat.add_assoc]

end SegmentAndQuermassBridge

section MinkowskiInequality3D

private lemma unitBallVol_three_eq : unitBallVol 3 = 4 * Real.pi / 3 := by
  rw [unitBallVol_eq_closedBall 3, volume_real_closedBall_fin_three 0 zero_le_one]
  ring

private lemma coe_vadd_smul_unitBall (c : E3) {r : ℝ} (hr : 0 < r) :
    ((c +ᵥ (r • unitBall 3) : ConvexBody E3) : Set E3) = Metric.closedBall c r := by
  ext x
  rw [coe_vadd, coe_smul, coe_unitBall, Set.mem_vadd_set, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hz
    change ‖(c + r • z) - c‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  · intro hx
    refine ⟨r • (r⁻¹ • (x - c)), ⟨r⁻¹ • (x - c), ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_iff₀ hr).mpr (by simpa using hx)
    · change c + r • (r⁻¹ • (x - c)) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

private lemma quermassintegralMixed_zero_mul_self_le_one_mul_two_fin_three (K : ConvexBody E3) :
    quermassintegralMixed 0 K * quermassintegralMixed 3 K ≤
      quermassintegralMixed 1 K * quermassintegralMixed 2 K := by
  have h1 := quermassintegralMixed_genMinkowski (n := 3) (i := 3) (by decide) le_rfl K (unitBall 3)
  have h2 := quermassintegralMixed_genMinkowski (n := 3) (i := 2) (by decide) (by decide) K
    (unitBall 3)
  simp only [Nat.sub_self, Nat.reduceSub, pow_one, quermassintegralMixed_unitBall,
    mixedQuermassintegral_unitBall_right, zero_add] at h1 h2
  rw [quermassintegralMixed_self]
  set W₀ : ℝ := quermassintegralMixed 0 K
  set W₁ : ℝ := quermassintegralMixed 1 K
  set W₂ : ℝ := quermassintegralMixed 2 K
  set κ₃ : ℝ := unitBallVol 3
  have hW₁_nn : 0 ≤ W₁ := quermassintegralMixed_nonneg 1 K
  have hW₂_nn : 0 ≤ W₂ := quermassintegralMixed_nonneg 2 K
  have hκ_pos : 0 < κ₃ := unitBallVol_pos 3
  have hsq : (W₀ * κ₃) ^ 2 ≤ (W₁ * W₂) ^ 2 := by
    calc (W₀ * κ₃) ^ 2 = κ₃ * (W₀ ^ 2 * κ₃) := by ring
      _ ≤ κ₃ * W₁ ^ 3 := mul_le_mul_of_nonneg_left h1 hκ_pos.le
      _ = W₁ ^ 2 * (W₁ * κ₃) := by ring
      _ ≤ W₁ ^ 2 * W₂ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg W₁)
      _ = (W₁ * W₂) ^ 2 := by ring
  nlinarith [mul_nonneg hW₁_nn hW₂_nn]

/-- **Three-dimensional quadratic Minkowski inequality (unscaled Grassmannian form)**: every convex
body `K : ConvexBody (EuclideanSpace ℝ (Fin 3))` satisfies
`(4 * π / 3) * volume.real K ≤ Q₂(K) * Q₁(K)`. -/
theorem four_pi_div_three_mul_volume_real_le_quermassintegral_fin_three (K : ConvexBody E3) :
    (4 * Real.pi / 3) * volume.real (K : Set E3) ≤
      ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
        ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (K : Set E3))).toReal
          ∂(grassmannianMeasure 3 2 (by decide))) *
      ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
        ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (K : Set E3))).toReal
          ∂(grassmannianMeasure 3 1 (by decide))) := by
  have h := quermassintegralMixed_zero_mul_self_le_one_mul_two_fin_three K
  have h1 := quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 2) (by decide) (by decide)
    (by decide) K
  have h2 := quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 1) (by decide) (by decide)
    (by decide) K
  rw [quermassintegralMixed_zero (by decide) K, quermassintegralMixed_self, unitBallVol_three_eq,
    h1, h2, mul_comm] at h
  exact h

/-- **Three-dimensional quadratic Minkowski inequality (`12 π V ≤ M S` form)**: every convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 3))` satisfies
`12 * π * volume.real K ≤ (3 * Q₁(K)) * (3 * Q₂(K))`. -/
theorem twelve_pi_mul_volume_real_le_quermassintegral_fin_three (K : ConvexBody E3) :
    12 * Real.pi * volume.real (K : Set E3) ≤
      (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
        ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (K : Set E3))).toReal
          ∂(grassmannianMeasure 3 1 (by decide)))) *
      (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
        ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (K : Set E3))).toReal
          ∂(grassmannianMeasure 3 2 (by decide)))) := by
  linarith [four_pi_div_three_mul_volume_real_le_quermassintegral_fin_three K]

/-- **Three-dimensional quadratic Minkowski ball equality characterization**: a convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 3))` with nonempty interior satisfies
`12 * π * volume.real K = (3 * Q₁(K)) * (3 * Q₂(K))`
if and only if `K` is a closed Euclidean ball `Metric.closedBall c r` of positive radius `r > 0`. -/
theorem twelve_pi_mul_volume_real_eq_iff_isClosedBall_fin_three (K : ConvexBody E3)
    (hK : (interior (K : Set E3)).Nonempty) :
    12 * Real.pi * volume.real (K : Set E3) =
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
          ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (K : Set E3))).toReal
            ∂(grassmannianMeasure 3 1 (by decide)))) *
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (K : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)))) ↔
      ∃ (c : E3) (r : ℝ), 0 < r ∧ (K : Set E3) = Metric.closedBall c r := by
  have hQ2 := quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 2) (by decide) (by decide)
    (by decide) K
  have hQ1 := quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 1) (by decide) (by decide)
    (by decide) K
  constructor
  · intro heq
    have h1 := quermassintegralMixed_genMinkowski (n := 3) (i := 3) (by decide) le_rfl K
      (unitBall 3)
    have h2 := quermassintegralMixed_genMinkowski (n := 3) (i := 2) (by decide) (by decide) K
      (unitBall 3)
    simp only [Nat.sub_self, Nat.reduceSub, pow_one, quermassintegralMixed_unitBall,
      mixedQuermassintegral_unitBall_right, zero_add] at h1 h2
    rw [← quermassintegralMixed_zero (by decide) K, ← hQ1, ← hQ2] at heq
    set W₀ : ℝ := quermassintegralMixed 0 K
    set W₁ : ℝ := quermassintegralMixed 1 K
    set W₂ : ℝ := quermassintegralMixed 2 K
    set κ₃ : ℝ := unitBallVol 3
    have hκ_eq : κ₃ = 4 * Real.pi / 3 := unitBallVol_three_eq
    have hκ_pos : 0 < κ₃ := unitBallVol_pos 3
    have hprod : W₀ * κ₃ = W₁ * W₂ := by
      have : 9 * (W₀ * (4 * Real.pi / 3)) = 9 * (W₁ * W₂) := by linarith
      rw [← hκ_eq] at this; linarith
    have hsq_eq : κ₃ * (W₀ ^ 2 * κ₃) = W₁ ^ 2 * W₂ ^ 2 := by
      calc κ₃ * (W₀ ^ 2 * κ₃) = (W₀ * κ₃) ^ 2 := by ring
        _ = (W₁ * W₂) ^ 2 := by rw [hprod]
        _ = W₁ ^ 2 * W₂ ^ 2 := by ring
    have hstep2 : κ₃ * W₁ ^ 3 ≤ W₁ ^ 2 * W₂ ^ 2 := by
      calc κ₃ * W₁ ^ 3 = W₁ ^ 2 * (W₁ * κ₃) := by ring
        _ ≤ W₁ ^ 2 * W₂ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg W₁)
    have h1_eq : W₁ ^ 3 = W₀ ^ 2 * κ₃ := by
      have hκ_mul : κ₃ * (W₀ ^ 2 * κ₃) = κ₃ * W₁ ^ 3 :=
        le_antisymm (mul_le_mul_of_nonneg_left h1 hκ_pos.le) (hstep2.trans_eq hsq_eq.symm)
      exact ((mul_right_inj' hκ_pos.ne').mp hκ_mul).symm
    have hgen_eq :
        mixedQuermassintegral (3 - 3) K (unitBall 3) ^ 3 =
          quermassintegralMixed (3 - 3) K ^ (3 - 1) *
            quermassintegralMixed (3 - 3) (unitBall 3) := by
      simpa [W₀, W₁, κ₃, quermassintegralMixed_unitBall, mixedQuermassintegral_unitBall_right]
        using h1_eq
    have hhom : PaperLib.Convex.IsHomotheticSet (K : Set E3) (unitBall 3 : Set E3) :=
      (quermassintegralMixed_genMinkowski_eq_iff (n := 3) (i := 3) (by decide) le_rfl
        hK (interior_unitBall_nonempty 3)).mp hgen_eq
    obtain ⟨r, c, hr_pos, hK_vadd⟩ := isHomotheticSet_coe_iff.mp hhom
    exact ⟨c, r, hr_pos, by rw [hK_vadd, coe_vadd_smul_unitBall c hr_pos]⟩
  · rintro ⟨c, r, hr_pos, hK_eq⟩
    have hK_body : K = c +ᵥ (r • unitBall 3) :=
      SetLike.coe_injective (hK_eq.trans (coe_vadd_smul_unitBall c hr_pos).symm)
    have hV : volume.real (K : Set E3) = (4 * Real.pi / 3) * r ^ 3 := by
      rw [hK_eq, volume_real_closedBall_fin_three c hr_pos.le]
    have hW1 : quermassintegralMixed 1 K = (4 * Real.pi / 3) * r ^ 2 := by
      rw [hK_body, quermassintegralMixed_vadd, quermassintegralMixed_smul (by decide) hr_pos.le,
        quermassintegralMixed_unitBall, unitBallVol_three_eq]; ring
    have hW2 : quermassintegralMixed 2 K = (4 * Real.pi / 3) * r := by
      rw [hK_body, quermassintegralMixed_vadd, quermassintegralMixed_smul (by decide) hr_pos.le,
        quermassintegralMixed_unitBall, unitBallVol_three_eq]; ring
    rw [← hQ1, ← hQ2, hV, hW1, hW2]; ring

end MinkowskiInequality3D

section Witnesses

/-- Positive 3D Minkowski witness: the closed unit ball `closedBall 0 1 zero_le_one` has nonempty
interior, `volume.real = Q₁ = Q₂ = 4 * π / 3`, and attains equality
`12 * π * V = (3 Q₁) * (3 Q₂) = 16 * π ^ 2`. -/
theorem minkowski3D_unitBall_witness :
    let B : ConvexBody E3 := closedBall (0 : E3) 1 zero_le_one
    (interior (B : Set E3)).Nonempty ∧
      volume.real (B : Set E3) = 4 * Real.pi / 3 ∧
      (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
          ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (B : Set E3))).toReal
            ∂(grassmannianMeasure 3 1 (by decide)) = 4 * Real.pi / 3 ∧
      (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (B : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)) = 4 * Real.pi / 3 ∧
      12 * Real.pi * volume.real (B : Set E3) =
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
          ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (B : Set E3))).toReal
            ∂(grassmannianMeasure 3 1 (by decide)))) *
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (B : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)))) := by
  intro B
  have hB_eq : B = unitBall 3 := closedBall_zero_one_eq_unitBall 3
  have hint : (interior (B : Set E3)).Nonempty := by
    rw [hB_eq]; exact interior_unitBall_nonempty 3
  have hV : volume.real (B : Set E3) = 4 * Real.pi / 3 := by
    rw [hB_eq, volume_real_unitBall_eq 3, unitBallVol_three_eq]
  have hQ1 : (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
      ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (B : Set E3))).toReal
        ∂(grassmannianMeasure 3 1 (by decide)) = 4 * Real.pi / 3 := by
    rw [← quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 1) (by decide) (by decide)
      (by decide) B, hB_eq, quermassintegralMixed_unitBall, unitBallVol_three_eq]
  have hQ2 : (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
      ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (B : Set E3))).toReal
        ∂(grassmannianMeasure 3 2 (by decide)) = 4 * Real.pi / 3 := by
    rw [← quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 2) (by decide) (by decide)
      (by decide) B, hB_eq, quermassintegralMixed_unitBall, unitBallVol_three_eq]
  exact ⟨hint, hV, hQ1, hQ2, by rw [hV, hQ1, hQ2]; ring⟩

/-- Strict 3D Minkowski witness: the capsule `closedBall 0 1 + segmentBody (-e₀) e₀` has nonempty
interior, is not a closed Euclidean ball, and satisfies the strict inequality
`12 * π * volume.real L < (3 * Q₁(L)) * (3 * Q₂(L))`. -/
theorem minkowski3D_strict_capsule_witness :
    let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let L : ConvexBody E3 := closedBall (0 : E3) 1 zero_le_one + segmentBody (-e₀) e₀
    (interior (L : Set E3)).Nonempty ∧
      (¬ ∃ (c : E3) (r : ℝ), 0 < r ∧ (L : Set E3) = Metric.closedBall c r) ∧
      12 * Real.pi * volume.real (L : Set E3) <
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
          ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (L : Set E3))).toReal
            ∂(grassmannianMeasure 3 1 (by decide)))) *
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (L : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)))) := by
  intro e₀ L
  have hL_eq : L = unitBall 3 + symmSegment e₀ := by
    change closedBall (0 : E3) 1 zero_le_one + segmentBody (-e₀) e₀ = _
    rw [closedBall_zero_one_eq_unitBall 3, segmentBody_neg_self_eq_symmSegment e₀]
  let e₁ : E3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hsub : unitBall 3 ≤ L := fun z hz ↦ by
    rw [← SetLike.mem_coe, hL_eq, coe_add]
    exact Set.mem_add.mpr
      ⟨z, hz, 0, mem_symmSegment.mpr ⟨0, by norm_num, zero_smul ℝ e₀⟩, add_zero z⟩
  have hint : (interior (L : Set E3)).Nonempty :=
    ⟨0, interior_mono (SetLike.coe_subset_coe.mpr hsub) (zero_mem_interior_unitBall 3)⟩
  have hnot_ball : ¬ ∃ (c : E3) (r : ℝ), 0 < r ∧ (L : Set E3) = Metric.closedBall c r := by
    rintro ⟨c, r, hr_pos, hL_ball⟩
    have hpos2 : (2 : ℝ) • e₀ ∈ (L : Set E3) := by
      rw [hL_eq, coe_add]
      exact Set.mem_add.mpr ⟨e₀, mem_unitBall.mpr he₀_norm.le, e₀,
        mem_symmSegment.mpr ⟨1, by norm_num, one_smul ℝ e₀⟩, (two_smul ℝ e₀).symm⟩
    have hneg2 : (-2 : ℝ) • e₀ ∈ (L : Set E3) := by
      rw [hL_eq, coe_add]
      exact Set.mem_add.mpr ⟨-e₀, mem_unitBall.mpr (by rw [norm_neg]; exact he₀_norm.le), -e₀,
        mem_symmSegment.mpr ⟨-1, by norm_num, by simp⟩, by module⟩
    rw [hL_ball, Metric.mem_closedBall] at hpos2 hneg2
    have hdist4 : dist ((2 : ℝ) • e₀) ((-2 : ℝ) • e₀) = 4 := by
      rw [dist_eq_norm, show (2 : ℝ) • e₀ - (-2 : ℝ) • e₀ = (4 : ℝ) • e₀ by module,
        norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
    have hr_ge_two : 2 ≤ r := by
      linarith [dist_triangle ((2 : ℝ) • e₀) c ((-2 : ℝ) • e₀), dist_comm c ((-2 : ℝ) • e₀)]
    have hcoord1 : ∀ z ∈ (L : Set E3), |z 1| ≤ 1 := by
      intro z hz
      rw [hL_eq, coe_add] at hz
      rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      rcases mem_symmSegment.mp hy with ⟨s, _, rfl⟩
      have hx_norm : ‖x‖ ≤ 1 := mem_unitBall.mp hx
      have hy1 : (s • e₀) 1 = 0 := by simp [e₀]
      have hx1 : |x 1| ≤ 1 := by
        have hle := PiLp.norm_apply_le x 1
        rw [Real.norm_eq_abs] at hle
        exact hle.trans hx_norm
      simpa [Pi.add_apply, hy1] using hx1
    have hc_plus : c + r • e₁ ∈ (L : Set E3) := by
      rw [hL_ball, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he₁_norm,
        mul_one, Real.norm_of_nonneg hr_pos.le]
    have hc_minus : c - r • e₁ ∈ (L : Set E3) := by
      rw [hL_ball, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        he₁_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hb1 : |c 1 + r| ≤ 1 := by simpa [e₁] using hcoord1 (c + r • e₁) hc_plus
    have hb2 : |c 1 - r| ≤ 1 := by simpa [e₁] using hcoord1 (c - r • e₁) hc_minus
    linarith [abs_le.mp hb1, abs_le.mp hb2]
  have hne := fun heq ↦
    hnot_ball ((twelve_pi_mul_volume_real_eq_iff_isClosedBall_fin_three L hint).mp heq)
  exact ⟨hint, hnot_ball,
    lt_of_le_of_ne (twelve_pi_mul_volume_real_le_quermassintegral_fin_three L) hne⟩

/-- Sharpness witness for `hK : (interior K).Nonempty` in
`ConvexBody.twelve_pi_mul_volume_real_eq_iff_isClosedBall_fin_three`: the 1D segment
`segmentBody (-e₀) e₀` in `ℝ³` has empty interior, zero volume, and zero rank-`2` Grassmannian
quermassintegral, so it attains `12 * π * V = (3 Q₁) * (3 Q₂) = 0`, yet it is neither a closed ball
of positive radius nor a singleton. -/
theorem minkowski3D_degenerate_segment_witness :
    let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let S : ConvexBody E3 := segmentBody (-e₀) e₀
    interior (S : Set E3) = ∅ ∧
      volume.real (S : Set E3) = 0 ∧
      (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (S : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)) = 0 ∧
      12 * Real.pi * volume.real (S : Set E3) =
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 1) *
          ∫ P, (Measure.euclideanHausdorffMeasure 1 (P.1 '' (S : Set E3))).toReal
            ∂(grassmannianMeasure 3 1 (by decide)))) *
        (3 * ((EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
          ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (S : Set E3))).toReal
            ∂(grassmannianMeasure 3 2 (by decide)))) ∧
      (¬ ∃ (c : E3) (r : ℝ), 0 < r ∧ (S : Set E3) = Metric.closedBall c r) ∧
      (∀ x : E3, (S : Set E3) ≠ {x}) := by
  intro e₀ S
  have hS_eq : S = symmSegment e₀ := segmentBody_neg_self_eq_symmSegment e₀
  have hsub_span : (S : Set E3) ⊆ ((ℝ ∙ e₀ : Submodule ℝ E3) : Set E3) := by
    rintro x hx; rw [hS_eq] at hx
    rcases mem_symmSegment.mp hx with ⟨s, _, rfl⟩
    exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self e₀)
  have hspan_ne_top : (ℝ ∙ e₀ : Submodule ℝ E3) ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ (ℝ ∙ e₀ : Submodule ℝ E3) :=
      htop ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congrArg (fun v : E3 ↦ v 1) hc
    simp [e₀] at h1
  have hvol0 : volume (S : Set E3) = 0 :=
    measure_mono_null hsub_span (Measure.addHaar_submodule volume _ hspan_ne_top)
  have hInt : interior (S : Set E3) = ∅ :=
    S.convex.addHaar_eq_zero_iff_interior_eq_empty.mp hvol0
  have hV : volume.real (S : Set E3) = 0 := by
    rw [measureReal_def, hvol0, ENNReal.toReal_zero]
  have hproj0 : ∀ P : projectionGrassmannian E3 2, S.projVol P = 0 := fun P ↦ by
    let W : Submodule ℝ E3 := LinearMap.range P.1.toLinearMap
    let w : W := ⟨P.1 e₀, ⟨e₀, rfl⟩⟩
    have hsubW : (Subtype.val ⁻¹' (P.1 '' (S : Set E3)) : Set W) ⊆
        ((ℝ ∙ w : Submodule ℝ W) : Set W) := by
      rintro y ⟨x, hx, hxy⟩; rw [hS_eq] at hx
      rcases mem_symmSegment.mp hx with ⟨s, _, rfl⟩
      have hyw : y = s • w := Subtype.ext (by rw [← hxy, map_smul]; rfl)
      exact hyw ▸ Submodule.smul_mem _ s (Submodule.mem_span_singleton_self w)
    have hW_ne_top : (ℝ ∙ w : Submodule ℝ W) ≠ ⊤ := fun htop ↦ by
      classical
      have hle := finrank_span_le_card (R := ℝ) ({w} : Set W)
      simp only [Set.toFinset_singleton, Finset.card_singleton] at hle
      have hdimW : Module.finrank ℝ W = 2 := finrank_range_of_mem_projectionGrassmannian P.2
      rw [htop, finrank_top, hdimW] at hle; omega
    have hm0 : (volume : Measure W) (Subtype.val ⁻¹' (P.1 '' (S : Set E3))) = 0 :=
      measure_mono_null hsubW (Measure.addHaar_submodule volume _ hW_ne_top)
    rw [projVol_def, measureReal_def, hm0, ENNReal.toReal_zero]
  have hQ2 : (EuclideanSpace.unitBallVolume 3 / EuclideanSpace.unitBallVolume 2) *
      ∫ P, (Measure.euclideanHausdorffMeasure 2 (P.1 '' (S : Set E3))).toReal
        ∂(grassmannianMeasure 3 2 (by decide)) = 0 := by
    rw [← quermassintegralMixed_sub_eq_grassmann (n := 3) (j := 2) (by decide) (by decide)
      (by decide) S, kubota_formula (n := 3) (by decide) 2 (by decide) (by decide) S]
    simp_rw [hproj0]; simp
  have hnot_ball : ¬ ∃ (c : E3) (r : ℝ), 0 < r ∧ (S : Set E3) = Metric.closedBall c r := by
    rintro ⟨c, r, hr_pos, hS_ball⟩
    have hne : (interior (S : Set E3)).Nonempty :=
      ⟨c, hS_ball.symm ▸ Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr_pos)⟩
    exact hne.ne_empty hInt
  have hnot_sing : ∀ x : E3, (S : Set E3) ≠ {x} := fun x hSx ↦ by
    have h0 : (0 : E3) ∈ (S : Set E3) := by
      rw [hS_eq]; exact mem_symmSegment.mpr ⟨0, by norm_num, zero_smul ℝ e₀⟩
    have h1 : e₀ ∈ (S : Set E3) := by
      rw [hS_eq]; exact mem_symmSegment.mpr ⟨1, by norm_num, one_smul ℝ e₀⟩
    rw [hSx, Set.mem_singleton_iff] at h0 h1
    have he₀_0 : e₀ 0 = 1 := by simp [e₀]
    rw [h1.trans h0.symm] at he₀_0; norm_num at he₀_0
  exact ⟨hInt, hV, hQ2, by rw [hV, hQ2]; ring, hnot_ball, hnot_sing⟩

end Witnesses

end ConvexBody
