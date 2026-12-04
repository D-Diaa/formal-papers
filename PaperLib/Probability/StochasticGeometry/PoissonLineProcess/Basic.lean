/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import PaperLib.Geometry.Integral.BuffonNeedle

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Normal-Offset Planar Lines and the Cauchy–Crofton Chord-Length Identity

This module develops the normal-offset arc-length isometric parameterization `planarLineParam`,
affine line carrier `planarLineCarrier`, polar frame measurable equivalence `polarFrameEquiv`, and
the planar Cauchy–Crofton chord-length identity `lintegral_planarChordLengthENN` /
`integral_planarChordLength` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Geometry.planarLineParam`, `PaperLib.Geometry.isometry_planarLineParam`,
  `PaperLib.Geometry.planarLineCarrier`: normal-offset arc-length isometric parameterization
  $v \mapsto r(\cos\theta, \sin\theta) + v(-\sin\theta, \cos\theta)$ and the affine line
  $\{x \in \mathbb{R}^2 \mid \langle u(\theta), x \rangle = r\}$.
- `PaperLib.Geometry.polarFrameEquiv`, `PaperLib.Geometry.measurePreserving_polarFrameEquiv`:
  Borel measurable equivalence $\mathbb{R} \times \mathbb{R} \simeq_{\mathrm{m}} \mathbb{R}^2$
  induced by the polar orthonormal frame and preservation of planar Lebesgue volume.
- `PaperLib.Geometry.planarChordLengthENN`, `PaperLib.Geometry.planarChordLength`,
  `PaperLib.Geometry.planarChordLengthENN_eq_hausdorffMeasure_one`: extended and real chord lengths
  of `planarLineCarrier θ r ∩ S` via one-dimensional Lebesgue and Hausdorff measures.
- `PaperLib.Geometry.lintegral_planarChordLengthENN`,
  `PaperLib.Geometry.integral_planarChordLength`: planar Cauchy–Crofton identity
  $\int_0^{2\pi} \int_0^\infty |L(\theta, r) \cap S|_1 \,dr\,d\theta = \pi\,\mathrm{Area}(S)$
  for measurable subsets $S \subseteq \mathbb{R}^2$.
- `PaperLib.Geometry.planarChordLengthENN_closedBall`,
  `PaperLib.Geometry.lintegral_planarChordLengthENN_closedBall`: closed-disk benchmark evaluation
  and nontrivial chord-length separation witnesses.

## References

- R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
  DOI `10.1007/978-3-540-78859-1`.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, 2nd ed., Cambridge University
  Press, 2004, DOI `10.1017/cbo9780511617331`.
- S. N. Chiu, D. Stoyan, W. S. Kendall, and J. Mecke, *Stochastic Geometry and its Applications*,
  Wiley, 2013, DOI `10.1002/9781118658222`.
- R. E. Miles, *Random Polygons Determined by Random Lines in a Plane*, PNAS 52 (1964), 901–907,
  DOI `10.1073/pnas.52.4.901`, and *The various aggregates of random polygons determined by random
  lines in a plane*, Adv. Math. 10 (1973), 256–290, DOI `10.1016/0001-8708(73)90110-2`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Geometry

section NormalOffsetLines

/-- Normal-offset parameterization $\gamma_{\theta, r}(v) = r(\cos\theta, \sin\theta) +
v(-\sin\theta, \cos\theta)$ of an affine line in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarLineParam (θ r v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • polarUnitVec θ + v • polarOrthVec θ

/-- Definitional equation for `PaperLib.Geometry.planarLineParam`. -/
lemma planarLineParam_def (θ r v : ℝ) :
    planarLineParam θ r v = r • polarUnitVec θ + v • polarOrthVec θ := rfl

/-- First Cartesian coordinate of `PaperLib.Geometry.planarLineParam`. -/
@[simp, grind =]
theorem planarLineParam_apply_zero (θ r v : ℝ) :
    planarLineParam θ r v 0 = r * Real.cos θ - v * Real.sin θ := by
  simp only [planarLineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_zero, polarOrthVec_apply_zero]
  ring

/-- Second Cartesian coordinate of `PaperLib.Geometry.planarLineParam`. -/
@[simp, grind =]
theorem planarLineParam_apply_one (θ r v : ℝ) :
    planarLineParam θ r v 1 = r * Real.sin θ + v * Real.cos θ := by
  simp only [planarLineParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    polarUnitVec_apply_one, polarOrthVec_apply_one]

/-- Squared Euclidean norm of `PaperLib.Geometry.planarLineParam θ r v` equals $r^2 + v^2$. -/
@[simp, grind =]
theorem norm_sq_planarLineParam (θ r v : ℝ) :
    ‖planarLineParam θ r v‖ ^ 2 = r ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, planarLineParam_apply_zero,
    planarLineParam_apply_one]
  linear_combination (r ^ 2 + v ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Normal inner-product coordinate of `PaperLib.Geometry.planarLineParam θ r v` along
`polarUnitVec θ`. -/
@[simp, grind =]
theorem inner_polarUnitVec_planarLineParam (θ r v : ℝ) :
    ⟪polarUnitVec θ, planarLineParam θ r v⟫ = r := by
  have hself : ⟪polarUnitVec θ, polarUnitVec θ⟫ = 1 :=
    OrientedLine.inner_dir_self (⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩, 0)
  have horth : ⟪polarUnitVec θ, polarOrthVec θ⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_polarOrthVec_polarUnitVec θ
  rw [planarLineParam_def, inner_add_right, inner_smul_right, inner_smul_right, hself, horth,
    mul_one, mul_zero, add_zero]

/-- Tangent inner-product coordinate of `PaperLib.Geometry.planarLineParam θ r v` along
`polarOrthVec θ`. -/
@[simp, grind =]
theorem inner_polarOrthVec_planarLineParam (θ r v : ℝ) :
    ⟪polarOrthVec θ, planarLineParam θ r v⟫ = v := by
  have hself : ⟪polarOrthVec θ, polarOrthVec θ⟫ = 1 :=
    OrientedLine.inner_dir_self (⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩, 0)
  rw [planarLineParam_def, inner_add_right, inner_smul_right, inner_smul_right,
    inner_polarOrthVec_polarUnitVec, hself, mul_zero, mul_one, zero_add]

private lemma polarUnitVec_add_pi (θ : ℝ) :
    polarUnitVec (θ + Real.pi) = -polarUnitVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma polarOrthVec_add_pi (θ : ℝ) :
    polarOrthVec (θ + Real.pi) = -polarOrthVec θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Antipodal symmetry $\gamma_{\theta + \pi, -r}(-v) = \gamma_{\theta, r}(v)$. -/
@[simp, grind =]
theorem planarLineParam_add_pi (θ r v : ℝ) :
    planarLineParam (θ + Real.pi) (-r) (-v) = planarLineParam θ r v := by
  rw [planarLineParam_def, polarUnitVec_add_pi, polarOrthVec_add_pi, smul_neg, neg_smul, neg_neg,
    smul_neg, neg_smul, neg_neg, ← planarLineParam_def]

/-- Joint continuity of $(\theta, r, v) \mapsto \gamma_{\theta, r}(v)$. -/
@[continuity, fun_prop]
theorem continuous_planarLineParam :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  (continuous_fst.comp continuous_snd).smul (continuous_polarUnitVec.comp continuous_fst) |>.add
    ((continuous_snd.comp continuous_snd).smul (continuous_polarOrthVec.comp continuous_fst))

/-- Joint Borel measurability of $(\theta, r, v) \mapsto \gamma_{\theta, r}(v)$. -/
@[fun_prop]
theorem measurable_planarLineParam :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ planarLineParam p.1 p.2.1 p.2.2) :=
  continuous_planarLineParam.measurable

/-- `PaperLib.Geometry.planarLineParam θ r` is an `Isometry` from $\mathbb{R}$ into
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_planarLineParam (θ r : ℝ) : Isometry (planarLineParam θ r) := by
  refine Isometry.of_dist_eq fun v₁ v₂ ↦ ?_
  rw [dist_eq_norm, Real.dist_eq]
  have hdiff : planarLineParam θ r v₁ - planarLineParam θ r v₂ =
      (v₁ - v₂) • polarOrthVec θ := by
    rw [planarLineParam_def, planarLineParam_def, sub_smul]
    abel
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_polarOrthVec, mul_one]

/-- Affine line $L(\theta, r) = \{x \in \mathbb{R}^2 \mid \langle u(\theta), x \rangle = r\}$. -/
@[expose] def planarLineCarrier (θ r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ⟪polarUnitVec θ, x⟫ = r}

/-- Definitional equation for `PaperLib.Geometry.planarLineCarrier`. -/
lemma planarLineCarrier_def (θ r : ℝ) :
    planarLineCarrier θ r = {x | ⟪polarUnitVec θ, x⟫ = r} := rfl

/-- Cartesian coordinate characterization $x_0 \cos\theta + x_1 \sin\theta = r$ for
`PaperLib.Geometry.planarLineCarrier`. -/
@[simp, grind =]
theorem mem_planarLineCarrier_iff {θ r : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarLineCarrier θ r ↔ x 0 * Real.cos θ + x 1 * Real.sin θ = r := by
  rw [planarLineCarrier_def, Set.mem_ofPred_eq, ← polarCoordProjUnit_def, polarCoordProjUnit_eq]

/-- Range representation $L(\theta, r) = \mathrm{range}(\gamma_{\theta, r})$. -/
theorem planarLineCarrier_eq_range (θ r : ℝ) :
    planarLineCarrier θ r = Set.range (planarLineParam θ r) := by
  ext x
  constructor
  · intro hx
    refine ⟨⟪polarOrthVec θ, x⟫, ?_⟩
    rw [planarLineParam_def, ← hx, ← polarCoordProjUnit_def, ← polarCoordProjOrth_def,
      polarCoordProjUnit_smul_add_polarCoordProjOrth_smul]
  · rintro ⟨v, rfl⟩
    rw [planarLineCarrier_def, Set.mem_ofPred_eq, inner_polarUnitVec_planarLineParam]

/-- Identification of `PaperLib.Geometry.planarLineCarrier θ r` with
`(needleOrientedLine θ r).carrier`. -/
theorem planarLineCarrier_eq_carrier_needleOrientedLine (θ r : ℝ) :
    planarLineCarrier θ r = (needleOrientedLine θ r).carrier := by
  rw [planarLineCarrier_eq_range]
  ext x
  rw [OrientedLine.mem_carrier_iff, orthBase_needleOrientedLine, dir_needleOrientedLine]
  simp only [Set.mem_range, planarLineParam_def, eq_comm]

/-- Identification of `PaperLib.Geometry.planarLineCarrier θ r` with the Euclidean image of
`orthNeedleLine θ r`. -/
theorem planarLineCarrier_eq_image_orthNeedleLine (θ r : ℝ) :
    planarLineCarrier θ r = complexEuclideanEquiv '' orthNeedleLine θ r := by
  rw [planarLineCarrier_eq_carrier_needleOrientedLine, carrier_needleOrientedLine]

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is closed in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_planarLineCarrier (θ r : ℝ) : IsClosed (planarLineCarrier θ r) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

/-- Every affine line `PaperLib.Geometry.planarLineCarrier θ r` is Borel measurable. -/
theorem measurableSet_planarLineCarrier (θ r : ℝ) : MeasurableSet (planarLineCarrier θ r) :=
  (isClosed_planarLineCarrier θ r).measurableSet

/-- Antipodal invariance $L(\theta + \pi, -r) = L(\theta, r)$. -/
@[simp, grind =]
theorem planarLineCarrier_add_pi (θ r : ℝ) :
    planarLineCarrier (θ + Real.pi) (-r) = planarLineCarrier θ r := by
  ext x
  rw [planarLineCarrier_def, planarLineCarrier_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    polarUnitVec_add_pi, inner_neg_left, neg_inj]

end NormalOffsetLines

section CauchyCrofton

/-- Polar orthonormal frame measurable equivalence $(r, v) \mapsto \gamma_{\theta, r}(v)$ from
$\mathbb{R} \times \mathbb{R}$ to `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def polarFrameEquiv (θ : ℝ) : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun p := planarLineParam θ p.1 p.2
  invFun x := (⟪polarUnitVec θ, x⟫, ⟪polarOrthVec θ, x⟫)
  left_inv p := by
    ext <;> simp
  right_inv x := by
    simp only [planarLineParam_def, ← polarCoordProjUnit_def, ← polarCoordProjOrth_def,
      polarCoordProjUnit_smul_add_polarCoordProjOrth_smul]
  measurable_toFun :=
    (continuous_planarLineParam.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).measurable
  measurable_invFun :=
    ((continuous_const.inner continuous_id).prodMk
      (continuous_const.inner continuous_id)).measurable

/-- Definitional forward evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
lemma polarFrameEquiv_def (θ : ℝ) :
    (polarFrameEquiv θ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ planarLineParam θ p.1 p.2 := rfl

/-- Forward evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
@[simp, grind =]
theorem polarFrameEquiv_apply (θ : ℝ) (p : ℝ × ℝ) :
    polarFrameEquiv θ p = planarLineParam θ p.1 p.2 := rfl

/-- Inverse evaluation of `PaperLib.Geometry.polarFrameEquiv`. -/
@[simp, grind =]
theorem polarFrameEquiv_symm_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (polarFrameEquiv θ).symm x = (⟪polarUnitVec θ, x⟫, ⟪polarOrthVec θ, x⟫) := rfl

private noncomputable def polarFrameComplexBridge (θ : ℝ) :
    ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  Complex.measurableEquivRealProd.symm.trans
    ((unitDirLinearIsometryEquiv θ).toMeasurableEquiv.trans
      complexEuclideanEquiv.toMeasurableEquiv)

private lemma polarFrameEquiv_eq_bridge (θ : ℝ) :
    polarFrameEquiv θ = polarFrameComplexBridge θ := by
  ext ⟨r, v⟩ i
  have hsymm : Complex.measurableEquivRealProd.symm (r, v) = (r : ℂ) + (v : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  change planarLineParam θ r v i =
    complexEuclideanEquiv (unitDirLinearIsometryEquiv θ
      (Complex.measurableEquivRealProd.symm (r, v))) i
  rw [hsymm, unitDirLinearIsometryEquiv_apply, mul_add,
    show unitDir θ * (r : ℂ) = r • unitDir θ by rw [Complex.real_smul, mul_comm],
    show unitDir θ * ((v : ℂ) * Complex.I) = v • (Complex.I * unitDir θ) by
      rw [Complex.real_smul]; ring,
    map_add, map_smul, map_smul, complexEuclideanEquiv_unitDir, complexEuclideanEquiv_I_mul_unitDir,
    ← planarLineParam_def]

/-- For every angle $\theta \in \mathbb{R}$, `PaperLib.Geometry.polarFrameEquiv θ` preserves
planar Lebesgue volume `volume.prod volume` to `volume` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_polarFrameEquiv (θ : ℝ) :
    MeasurePreserving (polarFrameEquiv θ) (volume.prod volume) volume := by
  rw [polarFrameEquiv_eq_bridge]
  exact Complex.volume_preserving_equiv_real_prod.symm.trans
    ((unitDirLinearIsometryEquiv θ).measurePreserving.trans measurePreserving_complexEuclideanEquiv)

/-- Extended chord length $\ell_S(\theta, r) = \lambda_1(\gamma_{\theta, r}^{-1}(S)) \in
[0, \infty]$ of the affine line $L(\theta, r)$ inside $S \subseteq \mathbb{R}^2$. -/
@[expose] def planarChordLengthENN (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) : ℝ≥0∞ :=
  volume ((planarLineParam θ r) ⁻¹' S)

/-- Definitional equation for `PaperLib.Geometry.planarChordLengthENN`. -/
lemma planarChordLengthENN_def (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S θ r = volume ((planarLineParam θ r) ⁻¹' S) := rfl

/-- Real-valued chord length $(\ell_S(\theta, r)).\mathrm{toReal} \in \mathbb{R}$ of
$L(\theta, r)$ inside $S \subseteq \mathbb{R}^2$. -/
@[expose] def planarChordLength (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) : ℝ :=
  (planarChordLengthENN S θ r).toReal

/-- Definitional equation for `PaperLib.Geometry.planarChordLength`. -/
lemma planarChordLength_def (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLength S θ r = (planarChordLengthENN S θ r).toReal := rfl

/-- The extended chord length $\ell_S(\theta, r)$ coincides with the one-dimensional Hausdorff
measure $\mathcal{H}^1(L(\theta, r) \cap S)$ for every subset $S \subseteq \mathbb{R}^2$. -/
theorem planarChordLengthENN_eq_hausdorffMeasure_one
    (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S θ r = μH[1] (planarLineCarrier θ r ∩ S) := by
  rw [planarChordLengthENN_def, ← hausdorffMeasure_real,
    ← (isometry_planarLineParam θ r).hausdorffMeasure_image (Or.inl zero_le_one),
    Set.image_preimage_eq_inter_range, planarLineCarrier_eq_range, Set.inter_comm]

/-- Antipodal symmetry $\ell_S(\theta + \pi, -r) = \ell_S(\theta, r)$ of extended chord lengths. -/
@[simp, grind =]
theorem planarChordLengthENN_add_pi (S : Set (EuclideanSpace ℝ (Fin 2))) (θ r : ℝ) :
    planarChordLengthENN S (θ + Real.pi) (-r) = planarChordLengthENN S θ r := by
  rw [planarChordLengthENN_def, planarChordLengthENN_def]
  have hpre : (planarLineParam (θ + Real.pi) (-r)) ⁻¹' S =
      Neg.neg ⁻¹' ((planarLineParam θ r) ⁻¹' S) := by
    ext v
    have h := planarLineParam_add_pi θ r (-v)
    rw [neg_neg] at h
    simp only [Set.mem_preimage, h]
  rw [hpre, (Measure.measurePreserving_neg volume).measure_preimage_emb measurableEmbedding_neg]

/-- Joint Borel measurability of $(\theta, r) \mapsto \ell_S(\theta, r)$ for any Borel set
$S \subseteq \mathbb{R}^2$. -/
@[fun_prop]
theorem measurable_planarChordLengthENN {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) := by
  have hind : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (planarLineParam q.1.1 q.1.2 q.2)) :=
    (measurable_one.indicator hS).comp
      (measurable_planarLineParam.comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have heq : (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) =
      fun p : ℝ × ℝ ↦ ∫⁻ v : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (planarLineParam p.1 p.2 v) := by
    ext p
    rw [planarChordLengthENN_def]
    have hp : Measurable (planarLineParam p.1 p.2) :=
      measurable_planarLineParam.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [← lintegral_indicator_one (hp hS)]
    rfl
  exact heq ▸ hind.lintegral_prod_right'

/-- Fixed-angle Fubini slice identity $\int_{\mathbb{R}} \ell_S(\theta, r)\,dr = \lambda_2(S)$ for
every Borel set $S \subseteq \mathbb{R}^2$ and every $\theta \in \mathbb{R}$. -/
theorem lintegral_planarChordLengthENN_univ_right {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (θ : ℝ) :
    ∫⁻ r : ℝ, planarChordLengthENN S θ r = volume S := by
  have hm : AEMeasurable
      (fun p : ℝ × ℝ ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (polarFrameEquiv θ p))
      (volume.prod volume) :=
    ((measurable_one.indicator hS).comp (polarFrameEquiv θ).measurable).aemeasurable
  rw [← lintegral_indicator_one hS,
    ← (measurePreserving_polarFrameEquiv θ).lintegral_comp_emb
      (polarFrameEquiv θ).measurableEmbedding,
    lintegral_prod
      (fun p : ℝ × ℝ ↦ S.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (polarFrameEquiv θ p)) hm]
  refine lintegral_congr fun r ↦ ?_
  rw [planarChordLengthENN_def,
    ← lintegral_indicator_one ((isometry_planarLineParam θ r).continuous.measurable hS)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : planarLineParam θ r v ∈ S <;> simp [hv]

/-- **Planar Cauchy–Crofton chord-length identity** (extended-real form): for every Borel subset
$S \subseteq \mathbb{R}^2$,
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_S(\theta, r)\,dr\,d\theta = \pi\,\lambda_2(S)$. -/
theorem lintegral_planarChordLengthENN {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) :
    (∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
      ENNReal.ofReal Real.pi * volume S := by
  have hsplit_theta : Set.Ico 0 (2 * Real.pi) =
      Set.Ico 0 Real.pi ∪ Set.Ico Real.pi (2 * Real.pi) := by
    have h1 : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have h2 : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
    exact (Set.Ico_union_Ico_eq_Ico h1 h2).symm
  have hdisj_theta : Disjoint (Set.Ico (0 : ℝ) Real.pi) (Set.Ico Real.pi (2 * Real.pi)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]
  rw [hsplit_theta, lintegral_union measurableSet_Ico hdisj_theta]
  have hsecond : (∫⁻ θ in Set.Ico Real.pi (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
      ∫⁻ θ in Set.Ico 0 Real.pi, ∫⁻ r in Set.Iio 0, planarChordLengthENN S θ r := by
    have himg : Set.Ico Real.pi (2 * Real.pi) =
        (fun x : ℝ ↦ x + Real.pi) '' Set.Ico 0 Real.pi := by
      rw [Set.image_add_const_Ico, zero_add, two_mul]
    have hmp := (measurePreserving_add_right volume Real.pi).setLIntegral_comp_emb
      (measurableEmbedding_addRight Real.pi)
      (fun θ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) (Set.Ico 0 Real.pi)
    rw [himg, ← hmp]
    refine setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ ?_
    have himg_r : Set.Iio (0 : ℝ) = Neg.neg '' Set.Ioi (0 : ℝ) := by
      ext r
      simp
    have hmp_r := (Measure.measurePreserving_neg volume).setLIntegral_comp_emb
      (measurableEmbedding_neg (α := ℝ)) (fun r ↦ planarChordLengthENN S θ r) (Set.Ioi 0)
    rw [himg_r, ← hmp_r]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simpa using planarChordLengthENN_add_pi S θ (-r)
  have hm_r : Measurable (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) := by
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S p.1 y) p.2) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) :=
        measurable_planarChordLengthENN hS
      have h2 : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
        MeasurableSet.univ.prod measurableSet_Ioi
      have heq1 : (fun p : ℝ × ℝ ↦
          (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S p.1 y) p.2) =
          ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
            (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) := by
        ext p
        by_cases hp : p.2 ∈ Set.Ioi (0 : ℝ) <;> simp [hp]
      exact heq1 ▸ h1.indicator h2
    have heq : (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
        fun θ : ℝ ↦ ∫⁻ r : ℝ,
          (Set.Ioi (0 : ℝ)).indicator (fun y ↦ planarChordLengthENN S θ y) r :=
      funext fun θ ↦ (lintegral_indicator (f := fun y ↦ planarChordLengthENN S θ y)
        measurableSet_Ioi).symm
    exact heq ▸ hm_pair.lintegral_prod_right'
  rw [hsecond, ← lintegral_add_left hm_r]
  have hcomb : ∀ θ : ℝ, (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) +
      (∫⁻ r in Set.Iio 0, planarChordLengthENN S θ r) = volume S := fun θ ↦ by
    have hdisj_r : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ lt_asymm hx1 hx2
    rw [← lintegral_union measurableSet_Iio hdisj_r]
    have hae : (Set.Ioi (0 : ℝ) ∪ Set.Iio 0 : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [Set.Ioi_union_Iio]
      exact ae_iff.mpr (by simp)
    rw [setLIntegral_congr hae, Measure.restrict_univ]
    exact lintegral_planarChordLengthENN_univ_right hS θ
  rw [setLIntegral_congr_fun measurableSet_Ico fun θ _ ↦ hcomb θ, setLIntegral_const,
    Real.volume_Ico, sub_zero, mul_comm]

/-- **Planar Cauchy–Crofton chord-length identity** (real-valued form): for every finite-volume
Borel subset $S \subseteq \mathbb{R}^2$,
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_S^{\mathbb{R}}(\theta, r)\,dr\,d\theta =
\pi\,\lambda_2^{\mathbb{R}}(S)$. -/
theorem integral_planarChordLength {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤) :
    (∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioi 0, planarChordLength S θ r) =
      Real.pi * volume.real S := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) :=
    measurable_planarChordLengthENN hS
  have hlt : (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
      ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) ≠ ⊤ := by
    rw [lintegral_planarChordLengthENN hS]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hm_outer : Measurable (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) := by
    have heq : (fun θ : ℝ ↦ ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) =
        fun θ : ℝ ↦ ∫⁻ r : ℝ, ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)).indicator
          (fun p : ℝ × ℝ ↦ planarChordLengthENN S p.1 p.2) (θ, r) := by
      ext θ
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Set.Ioi (0 : ℝ) <;> simp [hr]
    exact heq ▸
      (hmeas.indicator ((MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ)).prod
        measurableSet_Ioi)).lintegral_prod_right'
  have hae_fin : ∀ᵐ θ ∂volume.restrict (Set.Ico 0 (2 * Real.pi)),
      (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r) < ⊤ :=
    MeasureTheory.ae_lt_top hm_outer hlt
  have htoReal : (∫ θ in Set.Ico 0 (2 * Real.pi), ∫ r in Set.Ioi 0, planarChordLength S θ r) =
      (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r).toReal := by
    have hinner : (fun θ ↦ ∫ r in Set.Ioi 0, planarChordLength S θ r) =ᵐ[
        volume.restrict (Set.Ico 0 (2 * Real.pi))]
        fun θ ↦ (∫⁻ r in Set.Ioi 0, planarChordLengthENN S θ r).toReal := by
      filter_upwards [hae_fin] with θ hθ
      exact integral_toReal (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (MeasureTheory.ae_lt_top (hmeas.comp (measurable_const.prodMk measurable_id)) hθ.ne)
    rw [integral_congr_ae hinner, integral_toReal hm_outer.aemeasurable hae_fin]
  rw [htoReal, lintegral_planarChordLengthENN hS, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le, measureReal_def]

/-- Exact chord length of the horizontal line $\theta = \pi / 2$ at offset $r \in [0, R]$ inside
the closed disk $\overline{B}(0, R) \subseteq \mathbb{R}^2$. -/
theorem planarChordLengthENN_closedBall {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    planarChordLengthENN (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) (Real.pi / 2) r =
      ENNReal.ofReal (2 * Real.sqrt (R ^ 2 - r ^ 2)) := by
  rw [planarChordLengthENN_def]
  set s : ℝ := Real.sqrt (R ^ 2 - r ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hR0 : 0 ≤ R := le_trans hr0 hrR
  have hsq : r ^ 2 + s ^ 2 = R ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hpre : (planarLineParam (Real.pi / 2) r) ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R = Set.Icc (-s) s := by
    ext v
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, Set.mem_Icc,
      ← sq_le_sq₀ (norm_nonneg _) hR0, norm_sq_planarLineParam, ← hsq]
    constructor <;> intro hv
    · have hv2 : v ^ 2 ≤ s ^ 2 := by linarith
      exact abs_le.mp ((sq_le_sq₀ (abs_nonneg v) hs0).mp (by simpa [sq_abs] using hv2))
    · have hv2 : |v| ≤ s := abs_le.mpr hv
      have hvsq : v ^ 2 ≤ s ^ 2 := by
        simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg v) hs0).mpr hv2
      linarith
  rw [hpre, Real.volume_Icc, sub_neg_eq_add, two_mul]

/-- Closed-disk benchmark for the planar Cauchy–Crofton chord-length integral: on
$\overline{B}(0, R)$ ($R \ge 0$),
$\int_{[0, 2\pi)} \int_{(0, \infty)} \ell_{\overline{B}(0, R)}(\theta, r)\,dr\,d\theta =
\pi^2 R^2$. -/
theorem lintegral_planarChordLengthENN_closedBall {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ θ in Set.Ico 0 (2 * Real.pi),
        ∫⁻ r in Set.Ioi 0,
          planarChordLengthENN (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) θ r) =
      ENNReal.ofReal (Real.pi ^ 2 * R ^ 2) := by
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [EuclideanSpace.volume_closedBall_fin_two 0 R, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hR]
  rw [lintegral_planarChordLengthENN measurableSet_closedBall, hvol,
    ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  ring

end CauchyCrofton

end PaperLib.Geometry
