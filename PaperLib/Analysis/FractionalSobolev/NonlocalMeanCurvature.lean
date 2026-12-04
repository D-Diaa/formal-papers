module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Fractional Sobolev Seminorms on Hypersurfaces and Nonlocal Mean Curvature

This module defines the fractional Gagliardo--Sobolev seminorm on a hypersurface
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` with respect to the `n`-dimensional Euclidean Hausdorff
measure `μHE[n]`, together with the nonlocal `α`-mean curvature `nonlocalMeanCurvature` of a
domain `Ω ⊆ EuclideanSpace ℝ (Fin (n + 1))`.

For an open convex set `Ω`, `0 < α`, and a boundary point `x ∈ frontier Ω`, point reflection
`y ↦ 2 • x - y` pairs `Ω` with a disjoint subset of `Ωᶜ`, converting the principal-value
truncated integral into a nonnegative monotone integral over `Ωᶜ ∩ ((2 • x - ·) '' Ωᶜ)`.
As a result, the principal-value limit exists in `ℝ≥0∞`, agrees with the manifestly measurable
symmetric form `nonlocalMeanCurvatureSymm`, and satisfies scaling, translation, and two
geometric bounds used in fractional Hardy--Sobolev inequalities on convex hypersurfaces:
a curvature lower bound from small interior volume density, and an interior-volume upper bound
by boundary surface area via orthogonal projection onto a supporting hyperplane.

## Main declarations

* `PaperLib.MeasureTheory.gagliardoEnergy`, `PaperLib.MeasureTheory.gagliardoSeminorm`,
  `PaperLib.MeasureTheory.MemFractionalSobolev`: fractional Gagliardo energy, seminorm, and
  `W^{s,p}(M)` membership on a hypersurface `M ⊆ EuclideanSpace ℝ (Fin (n + 1))`, together
  with contraction under `|·|` and truncation, scaling, and translation formulas.
* `PaperLib.MeasureTheory.nonlocalMeanCurvatureTrunc`,
  `PaperLib.MeasureTheory.nonlocalMeanCurvatureSymm`,
  `PaperLib.MeasureTheory.nonlocalMeanCurvature`: truncated principal-value integral, symmetrized
  nonnegative `ℝ≥0∞`-valued form, and principal-value nonlocal `α`-mean curvature.
* `PaperLib.MeasureTheory.nonlocalMeanCurvatureTrunc_eq_symm_of_convex`,
  `PaperLib.MeasureTheory.tendsto_nonlocalMeanCurvatureTrunc_of_convex`,
  `PaperLib.MeasureTheory.nonlocalMeanCurvature_eq_symm_of_convex`: symmetrization, monotonicity,
  and existence of the principal-value limit for open convex sets.
* `PaperLib.MeasureTheory.nonlocalMeanCurvature_smul`,
  `PaperLib.MeasureTheory.nonlocalMeanCurvature_translate`,
  `PaperLib.MeasureTheory.measurable_nonlocalMeanCurvatureSymm`,
  `PaperLib.MeasureTheory.aemeasurable_nonlocalMeanCurvature`: scaling, translation invariance,
  and measurability.
* `PaperLib.MeasureTheory.nonlocalMeanCurvature_ge_of_volume_inter_ball_le`,
  `PaperLib.MeasureTheory.volume_inter_ball_le_mul_hausdorffMeasure_frontier_inter_ball`:
  geometric volume-density and projection-area bounds for open convex sets.
* `PaperLib.MeasureTheory.nonlocalMeanCurvature_halfSpace_zero`,
  `PaperLib.MeasureTheory.nonlocalMeanCurvature_unitBall_pos`: non-vacuity witnesses on a
  half-space and the unit ball.

## Implementation notes

All definitions and theorems in this module are formalized under standard Lean axioms.

## References

* L. Caffarelli, J.-M. Roquejoffre, and O. Savin, *Nonlocal minimal surfaces*, Communications on
  Pure and Applied Mathematics (2010), DOI `10.1002/cpa.20331`.
* Luis Caffarelli and Enrico Valdinoci, *Uniform estimates and limiting arguments for nonlocal
  minimal surfaces*, Calculus of Variations and Partial Differential Equations (2010),
  DOI `10.1007/s00526-010-0359-6`.
* Eleonora Di Nezza, Giampiero Palatucci, and Enrico Valdinoci, *Hitchhiker's guide to the
  fractional Sobolev spaces*, Bulletin des Sciences Mathématiques (2011),
  DOI `10.1016/j.bulsci.2011.12.004`.
* Luis Caffarelli and Enrico Valdinoci, *Regularity properties of nonlocal minimal surfaces via
  limiting arguments*, Advances in Mathematics (2013), DOI `10.1016/j.aim.2013.08.007`.
* Rolf Schneider, *Convex Bodies: The Brunn-Minkowski Theory*, Cambridge University Press, 2013,
  DOI `10.1017/cbo9781139003858`.
* Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions*,
  Chapman and Hall/CRC, 2025, DOI `10.1201/9781003583004`.
-/

public section

noncomputable section

namespace PaperLib.MeasureTheory

open Filter _root_.MeasureTheory _root_.MeasureTheory.Measure Metric Module Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Helper lemmas for ENNReal powers and Euclidean scaling -/

private theorem ennreal_rpow_ne_zero {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ) :
    a ^ z ≠ 0 :=
  (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'

private theorem ennreal_mul_rpow_of_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ℝ≥0∞) (z : ℝ) : (a * b) ^ z = a ^ z * b ^ z := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [mul_zero]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [ENNReal.zero_rpow_of_neg hz, ENNReal.mul_top (ennreal_rpow_ne_zero ha0 hat z)]
    · simp
    · simp [ENNReal.zero_rpow_of_pos hz]
  · by_cases hbt : b = ⊤
    · subst hbt
      rw [ENNReal.mul_top ha0]
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [ENNReal.top_rpow_of_neg hz]
      · simp
      · rw [ENNReal.top_rpow_of_pos hz, ENNReal.mul_top (ennreal_rpow_ne_zero ha0 hat z)]
    · exact ENNReal.mul_rpow_of_ne_top hat hbt z

private theorem ennreal_div_mul_left {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (x y : ℝ≥0∞) : x / (a * y) = a⁻¹ * (x / y) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  ring

private theorem setLIntegral_hausdorff_smul {n : ℕ} {r : ℝ} (hr : 0 < r)
    (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in r • M, f x ∂μHE[n] = (ENNReal.ofReal r) ^ n * ∫⁻ x in M, f (r • x) ∂μHE[n] := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hmap : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (r • M) =
      ((ENNReal.ofReal r) ^ n) • ((μHE[n].restrict M).map e) := by
    ext s hs
    rw [Measure.restrict_apply hs, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply e.continuous.measurable hs,
      Measure.restrict_apply (e.continuous.measurable hs)]
    have hpre : s ∩ r • M = r • (e ⁻¹' s ∩ M) := by
      ext y
      constructor
      · rintro ⟨hys, z, hzM, rfl⟩
        exact ⟨z, ⟨hys, hzM⟩, rfl⟩
      · rintro ⟨z, ⟨hzs, hzM⟩, rfl⟩
        exact ⟨hzs, z, hzM, rfl⟩
    rw [hpre, Measure.euclideanHausdorffMeasure_smul₀ n hr.ne', ENNReal.smul_def, smul_eq_mul]
    congr 1
    simp [ENNReal.ofReal_eq_coe_nnreal hr.le, Real.nnNorm_of_nonneg hr.le]
  rw [hmap, lintegral_smul_measure, smul_eq_mul, e.measurableEmbedding.lintegral_map]
  rfl

private theorem setLIntegral_hausdorff_translate {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1)))
    (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞) :
    ∫⁻ x in (· + v) '' M, f x ∂μHE[n] = ∫⁻ x in M, f (x + v) ∂μHE[n] := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    Homeomorph.addRight v
  have hmap : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict ((· + v) '' M) =
      (μHE[n].restrict M).map e := by
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply e.continuous.measurable hs,
      Measure.restrict_apply (e.continuous.measurable hs)]
    have hpre : s ∩ (· + v) '' M = (IsometryEquiv.addRight v) '' (e ⁻¹' s ∩ M) := by
      ext y
      constructor
      · rintro ⟨hys, z, hzM, rfl⟩
        exact ⟨z, ⟨hys, hzM⟩, rfl⟩
      · rintro ⟨z, ⟨hzs, hzM⟩, rfl⟩
        exact ⟨hzs, z, hzM, rfl⟩
    rw [hpre, (IsometryEquiv.addRight v).isometry.euclideanHausdorffMeasure_image]
  rw [hmap, e.measurableEmbedding.lintegral_map]
  rfl

/-! ### Fractional Sobolev seminorm on a hypersurface -/

section FractionalSobolev

/-- The `p`-th power of the fractional Gagliardo seminorm `[u]_{W^{s,p}(M)}^p` on a hypersurface
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` with respect to the `n`-dimensional Euclidean Hausdorff
measure `μHE[n]`. -/
def gagliardoEnergy (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in M, ∫⁻ y in M,
    (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
    ∂μHE[n] ∂μHE[n]

/-- Unfolding lemma for `gagliardoEnergy`. -/
theorem gagliardoEnergy_def (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n M s p u =
      ∫⁻ x in M, ∫⁻ y in M,
        (ENNReal.ofReal |u x - u y|) ^ p / (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)
        ∂μHE[n] ∂μHE[n] := by
  rfl

/-- The fractional Gagliardo seminorm `[u]_{W^{s,p}(M)}` on a hypersurface
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))` with respect to `μHE[n]`. -/
def gagliardoSeminorm (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ≥0∞ :=
  (gagliardoEnergy n M s p u) ^ (1 / p)

/-- Unfolding lemma for `gagliardoSeminorm`. -/
theorem gagliardoSeminorm_def (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoSeminorm n M s p u = (gagliardoEnergy n M s p u) ^ (1 / p) := by
  rfl

/-- Membership in the fractional Sobolev space `W^{s,p}(M)` on a hypersurface
`M ⊆ EuclideanSpace ℝ (Fin (n + 1))`: `u` is `μHE[n].restrict M`-almost everywhere measurable,
belongs to `L^p(M)`, and has finite Gagliardo energy. -/
def MemFractionalSobolev (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin (n + 1)))) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  AEMeasurable u (μHE[n].restrict M) ∧
    eLpNorm u (ENNReal.ofReal p) (μHE[n].restrict M) < ⊤ ∧
    gagliardoEnergy n M s p u < ⊤

@[grind =]
theorem memFractionalSobolev_iff {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} :
    MemFractionalSobolev n M s p u ↔
      AEMeasurable u (μHE[n].restrict M) ∧
        eLpNorm u (ENNReal.ofReal p) (μHE[n].restrict M) < ⊤ ∧
        gagliardoEnergy n M s p u < ⊤ := by
  rfl

/-- Constant functions have zero Gagliardo energy when `0 < p`. -/
theorem gagliardoEnergy_const {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 < p) (c : ℝ) :
    gagliardoEnergy n M s p (fun _ ↦ c) = 0 := by
  simp [gagliardoEnergy_def, ENNReal.zero_rpow_of_pos hp]

@[simp]
theorem gagliardoEnergy_zero {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 < p) :
    gagliardoEnergy n M s p 0 = 0 :=
  gagliardoEnergy_const hp 0

@[simp]
theorem gagliardoSeminorm_zero {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 < p) :
    gagliardoSeminorm n M s p 0 = 0 := by
  rw [gagliardoSeminorm_def, gagliardoEnergy_zero hp, ENNReal.zero_rpow_of_pos (by positivity)]

/-- Monotonicity of `gagliardoEnergy` with respect to the hypersurface set `M`. -/
theorem gagliardoEnergy_mono {n : ℕ} {M₁ M₂ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hM : M₁ ⊆ M₂) (s p : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n M₁ s p u ≤ gagliardoEnergy n M₂ s p u :=
  (lintegral_mono_set hM).trans (lintegral_mono fun _ ↦ lintegral_mono_set hM)

/-- Taking the pointwise absolute value does not increase `gagliardoEnergy` when `0 ≤ p`. -/
theorem gagliardoEnergy_abs_le {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 ≤ p) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n M s p (fun x ↦ |u x|) ≤ gagliardoEnergy n M s p u :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.div_le_div_right
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le (u x) (u y))) hp) _

/-- Truncating a function above at any constant `c` does not increase `gagliardoEnergy`
when `0 ≤ p`. -/
theorem gagliardoEnergy_min_const_le {n : ℕ} {M : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s p : ℝ} (hp : 0 ≤ p) (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (c : ℝ) :
    gagliardoEnergy n M s p (fun x ↦ min (u x) c) ≤ gagliardoEnergy n M s p u := by
  refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ?_
  have hlip : |min (u x) c - min (u y) c| ≤ |u x - u y| := by
    rcases le_total (u x) c with hx | hx <;> rcases le_total (u y) c with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlip) hp) _

/-- Scaling law for `gagliardoEnergy` under dilation `M ↦ r • M` and rescaling
`u ↦ c * u (r⁻¹ • ·)` for `0 < r`, `0 ≤ c`, and `0 ≤ p`. -/
theorem gagliardoEnergy_smul {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {s p r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n (r • M) s p (fun x ↦ c * u (r⁻¹ • x)) =
      (ENNReal.ofReal c) ^ p * (ENNReal.ofReal r) ^ ((n : ℝ) - s * p) *
        gagliardoEnergy n M s p u := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrp0 : (ENNReal.ofReal r) ^ ((n : ℝ) + s * p) ≠ 0 := ennreal_rpow_ne_zero hr0 hrt _
  have hrpt : (ENNReal.ofReal r) ^ ((n : ℝ) + s * p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hr0 hrt
  rw [gagliardoEnergy_def, setLIntegral_hausdorff_smul hr]
  simp_rw [setLIntegral_hausdorff_smul hr, lintegral_const_mul' _ _ (ENNReal.pow_ne_top hrt)]
  have hpt : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)),
      (ENNReal.ofReal |c * u (r⁻¹ • (r • x)) - c * u (r⁻¹ • (r • y))|) ^ p /
          (ENNReal.ofReal ‖r • x - r • y‖) ^ ((n : ℝ) + s * p) =
        ((ENNReal.ofReal c) ^ p * ((ENNReal.ofReal r) ^ ((n : ℝ) + s * p))⁻¹) *
          ((ENNReal.ofReal |u x - u y|) ^ p /
            (ENNReal.ofReal ‖x - y‖) ^ ((n : ℝ) + s * p)) := by
    intro x y
    rw [inv_smul_smul₀ hr.ne', inv_smul_smul₀ hr.ne', ← mul_sub, abs_mul, abs_of_nonneg hc,
      ENNReal.ofReal_mul hc, ENNReal.mul_rpow_of_nonneg _ _ hp, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le,
      ennreal_mul_rpow_of_ne_zero_ne_top hr0 hrt, ennreal_div_mul_left hrp0 hrpt, mul_div_assoc]
    ring
  simp_rw [hpt]
  have hconst_ne_top :
      (ENNReal.ofReal c) ^ p * ((ENNReal.ofReal r) ^ ((n : ℝ) + s * p))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr hrp0)
  simp_rw [lintegral_const_mul' _ _ hconst_ne_top]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, gagliardoEnergy_def]
  congr 1
  have hpow :
      (ENNReal.ofReal r) ^ n * (ENNReal.ofReal r) ^ n *
          ((ENNReal.ofReal r) ^ ((n : ℝ) + s * p))⁻¹ =
        (ENNReal.ofReal r) ^ ((n : ℝ) - s * p) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
      ← ENNReal.rpow_add _ _ hr0 hrt, ← ENNReal.rpow_add _ _ hr0 hrt]
    congr 1
    ring
  calc
    (ENNReal.ofReal r) ^ n * (ENNReal.ofReal r) ^ n * (ENNReal.ofReal c) ^ p *
        ((ENNReal.ofReal r) ^ ((n : ℝ) + s * p))⁻¹
      = (ENNReal.ofReal c) ^ p *
          ((ENNReal.ofReal r) ^ n * (ENNReal.ofReal r) ^ n *
            ((ENNReal.ofReal r) ^ ((n : ℝ) + s * p))⁻¹) := by ring
    _ = (ENNReal.ofReal c) ^ p * (ENNReal.ofReal r) ^ ((n : ℝ) - s * p) := by rw [hpow]

/-- Translation invariance of `gagliardoEnergy`. -/
theorem gagliardoEnergy_translate {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (s p : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    gagliardoEnergy n ((· + v) '' M) s p (fun x ↦ u (x - v)) =
      gagliardoEnergy n M s p u := by
  rw [gagliardoEnergy_def, setLIntegral_hausdorff_translate]
  simp_rw [setLIntegral_hausdorff_translate, add_sub_cancel_right, add_sub_add_right_eq_sub]
  rfl

/-- The zero function belongs to `W^{s,p}(M)` for every `0 < p`. -/
theorem memFractionalSobolev_zero {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin (n + 1))))
    {s p : ℝ} (hp : 0 < p) :
    MemFractionalSobolev n M s p 0 := by
  refine ⟨aemeasurable_const, ?_, ?_⟩
  · simp [eLpNorm_zero]
  · simp [gagliardoEnergy_zero hp]

/-- A nonzero constant function does not belong to `W^{s,p}(Set.univ)` for `0 < p`, providing a
negative non-vacuity witness on the nontrivial Euclidean space `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem not_memFractionalSobolev_const_univ {n : ℕ} {s p c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    ¬ MemFractionalSobolev n Set.univ s p (fun _ ↦ c) := by
  intro hmem
  have hlt := hmem.2.1
  have hmeas : μHE[n] (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ⊤ := by
    rcases Measure.euclideanHausdorffMeasure_zero_or_top
        (X := EuclideanSpace ℝ (Fin (n + 1))) (Nat.lt_succ_self n) Set.univ with h0 | htop
    · exfalso
      simp [Nat.succ_eq_add_one, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h0
    · exact htop
  have hμne : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ≠ 0 := by
    intro h0
    have : μHE[n] (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) = 0 := by simp [h0]
    rw [hmeas] at this
    exact ENNReal.top_ne_zero this
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  rw [Measure.restrict_univ, eLpNorm_const c hp0 hμne] at hlt
  have hpos : 0 < (1 / (ENNReal.ofReal p).toReal) := by
    rw [ENNReal.toReal_ofReal hp.le]
    positivity
  rw [hmeas, ENNReal.top_rpow_of_pos hpos, ENNReal.mul_top (by simp [hc])] at hlt
  exact lt_irrefl ⊤ hlt

end FractionalSobolev

/-! ### Nonlocal `α`-mean curvature -/

section NonlocalMeanCurvature

/-- Truncated principal-value integral defining the nonlocal `α`-mean curvature of `Ω` at `x`
at cutoff scale `ε`. -/
def nonlocalMeanCurvatureTrunc {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (α / 2) * ∫ y in (Metric.ball x ε)ᶜ,
    (Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - Ω.indicator 1 y) /
      ‖y - x‖ ^ ((n + 1 : ℝ) + α)

/-- Unfolding lemma for `nonlocalMeanCurvatureTrunc`. -/
theorem nonlocalMeanCurvatureTrunc_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α ε : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvatureTrunc Ω α ε x =
      (α / 2) * ∫ y in (Metric.ball x ε)ᶜ,
        (Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - Ω.indicator 1 y) /
          ‖y - x‖ ^ ((n + 1 : ℝ) + α) := by
  rfl

/-- Symmetrized nonnegative `ℝ≥0∞`-valued form of the nonlocal `α`-mean curvature of `Ω` at `x`. -/
def nonlocalMeanCurvatureSymm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
  ENNReal.ofReal (α / 2) *
    ∫⁻ y in Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ),
      (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α))

/-- Unfolding lemma for `nonlocalMeanCurvatureSymm`. -/
theorem nonlocalMeanCurvatureSymm_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvatureSymm Ω α x =
      ENNReal.ofReal (α / 2) *
        ∫⁻ y in Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ),
          (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) := by
  rfl

/-- Principal-value nonlocal `α`-mean curvature `H_α[Ω](x)` as the `liminf` in `ℝ≥0∞` of the
truncated integrals as `ε → 0⁺`. -/
def nonlocalMeanCurvature {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ≥0∞ :=
  Filter.liminf (fun ε ↦ ENNReal.ofReal (nonlocalMeanCurvatureTrunc Ω α ε x))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Unfolding lemma for `nonlocalMeanCurvature`. -/
theorem nonlocalMeanCurvature_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (α : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvature Ω α x =
      Filter.liminf (fun ε ↦ ENNReal.ofReal (nonlocalMeanCurvatureTrunc Ω α ε x))
        (nhdsWithin 0 (Set.Ioi 0)) := by
  rfl

/-- Point reflection `z ↦ 2 • x - z` as an isometry equivalence of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
private def pointReflect {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun z := (2 : ℝ) • x - z
  invFun z := (2 : ℝ) • x - z
  left_inv z := sub_sub_cancel ((2 : ℝ) • x) z
  right_inv z := sub_sub_cancel ((2 : ℝ) • x) z
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    simp only [dist_eq_norm]
    have h : ((2 : ℝ) • x - a) - ((2 : ℝ) • x - b) = -(a - b) := by abel
    rw [h, norm_neg]

private theorem pointReflect_image_eq_preimage {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    (fun z ↦ (2 : ℝ) • x - z) '' A = pointReflect x ⁻¹' A := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [pointReflect] using hz
  · intro hy
    exact ⟨pointReflect x y, hy, by simp [pointReflect]⟩

private theorem measurableSet_symmCompl {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : MeasurableSet Ω)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    MeasurableSet (Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)) := by
  rw [pointReflect_image_eq_preimage]
  exact hΩ.compl.inter (hΩ.compl.preimage (pointReflect x).continuous.measurable)

private theorem measurePreserving_pointReflect {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    MeasurePreserving (pointReflect x) volume volume := by
  have hfun : (pointReflect x : EuclideanSpace ℝ (Fin (n + 1)) → _) =
      (fun y ↦ y + (2 : ℝ) • x) ∘ Neg.neg := by
    ext z
    simp [pointReflect, sub_eq_neg_add]
  rw [hfun]
  exact (measurePreserving_add_right volume ((2 : ℝ) • x)).comp
    (Measure.measurePreserving_neg volume)

private theorem norm_pointReflect_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖pointReflect x y - x‖ = ‖y - x‖ := by
  have h : pointReflect x y - x = -(y - x) := by
    simp only [pointReflect, IsometryEquiv.coe_mk, Equiv.coe_fn_mk, two_smul]
    abel
  rw [h, norm_neg]

private theorem pointReflect_preimage_compl_ball {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))
    (ε : ℝ) : pointReflect x ⁻¹' (Metric.ball x ε)ᶜ = (Metric.ball x ε)ᶜ := by
  ext y
  simp only [mem_preimage, mem_compl_iff, mem_ball, dist_eq_norm, norm_pointReflect_sub]

private theorem integrableOn_norm_rpow_compl_ball {n : ℕ}
    (x : EuclideanSpace ℝ (Fin (n + 1))) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y - x‖ ^ (-((n + 1 : ℝ) + α)))
      (Metric.ball x ε)ᶜ volume := by
  have h0 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ (-((n + 1 : ℝ) + α)))
      (Metric.ball 0 ε)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl]
    have hEq : (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε)ᶜ.indicator
        (fun y ↦ ‖y‖ ^ (-((n + 1 : ℝ) + α))) =
        fun y ↦ (Set.Ici ε).indicator (fun t : ℝ ↦ t ^ (-((n + 1 : ℝ) + α))) ‖y‖ := by
      ext y
      by_cases hy : ε ≤ ‖y‖
      · have hy' : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε)ᶜ := by
          simp [mem_ball, not_lt.mpr hy]
        simp [hy, hy']
      · have hy' : y ∉ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ε)ᶜ := by
          simp [mem_ball, lt_of_not_ge hy]
        simp [hy, hy']
    rw [hEq, integrable_fun_norm_addHaar (μ := volume)]
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1 = n := by simp
    rw [hdim]
    have hIci : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 + α))) (Set.Ici ε) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) hε)
    have hInd : Integrable ((Set.Ici ε).indicator (fun t : ℝ ↦ t ^ (-(1 + α)))) volume :=
      (integrable_indicator_iff measurableSet_Ici).mpr hIci
    refine hInd.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    by_cases hte : ε ≤ t
    · have hmem : t ∈ Set.Ici ε := hte
      simp only [indicator_of_mem hmem, smul_eq_mul]
      rw [← Real.rpow_natCast t n, ← Real.rpow_add ht]
      congr 1
      ring
    · simp [hte]
  have hcomp := (measurePreserving_sub_right volume x).integrableOn_comp_preimage
    (Homeomorph.subRight x).measurableEmbedding (s := (Metric.ball 0 ε)ᶜ)
    (f := fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖y‖ ^ (-((n + 1 : ℝ) + α)))
  have hpre : (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y - x) ⁻¹' (Metric.ball 0 ε)ᶜ =
      (Metric.ball x ε)ᶜ := by
    ext y
    simp [mem_ball, dist_eq_norm]
  rw [hpre] at hcomp
  exact hcomp.mpr h0

private theorem disjoint_pointReflect_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    Disjoint Ω ((fun z ↦ (2 : ℝ) • x - z) '' Ω) := by
  rw [Set.disjoint_left]
  rintro y hyΩ ⟨z, hzΩ, hyz⟩
  have hx_not : x ∉ Ω := by
    have h := hx.2
    rwa [hΩ_open.interior_eq] at h
  have hx_eq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
    rw [← hyz, smul_sub, smul_smul]
    norm_num
  exact hx_not (hx_eq ▸ hΩ_conv hyΩ hzΩ (by positivity) (by positivity) (by norm_num))

/-- For an open convex set `Ω`, `0 < α`, `x ∈ frontier Ω`, and `0 < ε`, the truncated
principal-value integral equals the symmetrized integral over
`(Metric.ball x ε)ᶜ ∩ (Ωᶜ ∩ ((2 • x - ·) '' Ωᶜ))`. -/
theorem nonlocalMeanCurvatureTrunc_eq_symm_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    nonlocalMeanCurvatureTrunc Ω α ε x =
      (α / 2) * ∫ y in (Metric.ball x ε)ᶜ ∩ (Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)),
        ‖y - x‖ ^ (-((n + 1 : ℝ) + α)) := by
  rw [nonlocalMeanCurvatureTrunc_def]
  congr 1
  set B : Set (EuclideanSpace ℝ (Fin (n + 1))) := (Metric.ball x ε)ᶜ
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ (Ωᶜ.indicator 1 y - Ω.indicator 1 y) / ‖y - x‖ ^ ((n + 1 : ℝ) + α)
  have hf_meas : AEStronglyMeasurable f (volume.restrict B) := by
    have h1 : Measurable (Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
      measurable_const.indicator hΩ_open.measurableSet.compl
    have h2 : Measurable (Ω.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)) :=
      measurable_const.indicator hΩ_open.measurableSet
    have h3 : Measurable (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖y - x‖ ^ ((n + 1 : ℝ) + α)) :=
      ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable).pow_const _
    exact ((h1.sub h2).div h3).aestronglyMeasurable.restrict
  have hf_int : IntegrableOn f B volume := by
    refine (integrableOn_norm_rpow_compl_ball x hα hε).mono' hf_meas (ae_of_all _ fun y ↦ ?_)
    have hnum :
        |Ωᶜ.indicator (1 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) y - Ω.indicator 1 y| = 1 := by
      by_cases hy : y ∈ Ω <;> simp [hy]
    rw [Real.norm_eq_abs, abs_div, hnum, Real.rpow_neg (norm_nonneg _), inv_eq_one_div,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hrefl : ∫ y in B, f y = ∫ y in B, f (pointReflect x y) := by
    have hmp := (measurePreserving_pointReflect x).setIntegral_preimage_emb
      (pointReflect x).toHomeomorph.measurableEmbedding f B
    rw [pointReflect_preimage_compl_ball] at hmp
    exact hmp.symm
  have hfr_int : IntegrableOn (fun y ↦ f (pointReflect x y)) B volume := by
    have h := (measurePreserving_pointReflect x).integrableOn_comp_preimage
      (pointReflect x).toHomeomorph.measurableEmbedding (f := f) (s := B)
    rw [pointReflect_preimage_compl_ball] at h
    exact h.mpr hf_int
  have havg : ∫ y in B, f y = ∫ y in B, (1 / 2 : ℝ) * (f y + f (pointReflect x y)) := by
    rw [integral_const_mul, integral_add hf_int hfr_int, ← hrefl]
    ring
  rw [havg]
  have hS_meas : MeasurableSet S := measurableSet_symmCompl hΩ_open.measurableSet x
  have hdisj := disjoint_pointReflect_of_convex hΩ_open hΩ_conv hx
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      (1 / 2 : ℝ) * (f y + f (pointReflect x y)) =
        S.indicator (fun z ↦ ‖z - x‖ ^ (-((n + 1 : ℝ) + α))) y := by
    intro y
    have hRmem : pointReflect x y ∈ Ω ↔ y ∈ (fun z ↦ (2 : ℝ) • x - z) '' Ω := by
      rw [pointReflect_image_eq_preimage]; rfl
    have hRcmem : pointReflect x y ∈ Ωᶜ ↔ y ∈ (fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ := by
      rw [pointReflect_image_eq_preimage]; rfl
    simp only [f, norm_pointReflect_sub]
    by_cases hy : y ∈ Ω
    · have hRy : pointReflect x y ∉ Ω := fun h ↦ Set.disjoint_left.mp hdisj hy (hRmem.mp h)
      have hyS : y ∉ S := fun h ↦ h.1 hy
      simp [hy, hRy, hyS, div_eq_mul_inv]
    · by_cases hRy : pointReflect x y ∈ Ω
      · have hyS : y ∉ S := fun h ↦ (hRcmem.mpr h.2) hRy
        simp [hy, hRy, hyS, div_eq_mul_inv]
      · have hyS : y ∈ S := ⟨hy, hRcmem.mp hRy⟩
        have hyc : y ∈ Ωᶜ := hy
        have hRyc : pointReflect x y ∈ Ωᶜ := hRy
        simp only [indicator_of_mem hyS, indicator_of_mem hyc, indicator_of_mem hRyc,
          indicator_of_notMem hy, indicator_of_notMem hRy, Pi.one_apply, sub_zero]
        rw [Real.rpow_neg (norm_nonneg _), inv_eq_one_div]
        ring
  simp_rw [hpt]
  rw [integral_indicator hS_meas, Measure.restrict_restrict hS_meas, inter_comm]

/-- For an open convex set `Ω`, `0 < α`, and `x ∈ frontier Ω`, the truncated nonlocal mean
curvature converges in `ℝ≥0∞` as `ε → 0⁺` to `nonlocalMeanCurvatureSymm Ω α x`. -/
theorem tendsto_nonlocalMeanCurvatureTrunc_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    Tendsto (fun ε ↦ ENNReal.ofReal (nonlocalMeanCurvatureTrunc Ω α ε x))
      (𝓝[>] 0) (𝓝 (nonlocalMeanCurvatureSymm Ω α x)) := by
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun y ↦ (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α))
  have hS_meas : MeasurableSet S := measurableSet_symmCompl hΩ_open.measurableSet x
  have hg_meas : Measurable g :=
    (((continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable).ennreal_ofReal).pow_const _
  have h_eq : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (nonlocalMeanCurvatureTrunc Ω α ε x) =
        ENNReal.ofReal (α / 2) * ∫⁻ y in (Metric.ball x ε)ᶜ ∩ S, g y := by
    intro ε hε
    rw [nonlocalMeanCurvatureTrunc_eq_symm_of_convex hΩ_open hΩ_conv hα hε hx,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hInt : IntegrableOn (fun y ↦ ‖y - x‖ ^ (-((n + 1 : ℝ) + α)))
        ((Metric.ball x ε)ᶜ ∩ S) volume :=
      (integrableOn_norm_rpow_compl_ball x hα hε).mono_set inter_subset_left
    rw [ofReal_integral_eq_lintegral_ofReal hInt
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine setLIntegral_congr_fun (measurableSet_ball.compl.inter hS_meas) fun y hy ↦ ?_
    have hpos : 0 < ‖y - x‖ := hε.trans_le (by simpa [mem_ball, dist_eq_norm] using hy.1)
    exact (ENNReal.ofReal_rpow_of_pos hpos).symm
  let A : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun k ↦ (Metric.ball x (((k : ℝ) + 1)⁻¹))ᶜ ∩ S
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.compl.inter hS_meas
  have hA_mono : Monotone A := by
    intro k₁ k₂ hk y hy
    refine ⟨?_, hy.2⟩
    have hy1 : ((k₁ : ℝ) + 1)⁻¹ ≤ dist y x := by simpa [A, mem_ball] using hy.1
    have hle : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact by simpa [mem_ball] using hle.trans hy1
  have hL : ∫⁻ y in S, g y = ⨆ k : ℕ, ∫⁻ y in A k, g y := by
    have hdiff : S \ {x} = ⋃ k : ℕ, A k := by
      ext y
      simp only [A, Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_compl_iff,
        mem_ball, not_lt, dist_eq_norm]
      constructor
      · rintro ⟨hyS, hyx⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
        rw [one_div] at hk
        exact ⟨k, hk.le, hyS⟩
      · rintro ⟨k, hk, hyS⟩
        refine ⟨hyS, fun hyx ↦ ?_⟩
        rw [hyx, sub_self, norm_zero] at hk
        linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    have h_ae : S =ᵐ[volume] ⋃ k : ℕ, A k := by
      rw [← hdiff]
      exact (sdiff_ae_eq_self.mpr (measure_mono_null (by simp) (measure_singleton x))).symm
    rw [setLIntegral_congr h_ae, ← lintegral_indicator (MeasurableSet.iUnion hA_meas)]
    have h_iSup : (⋃ k : ℕ, A k).indicator g = fun y ↦ ⨆ k : ℕ, (A k).indicator g y := by
      ext y
      by_cases hy : y ∈ ⋃ k : ℕ, A k
      · rw [indicator_of_mem hy]
        obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hy
        exact le_antisymm (le_iSup_of_le k₀ (by rw [indicator_of_mem hk₀]))
          (iSup_le fun k ↦ indicator_le_self _ _ y)
      · rw [indicator_of_notMem hy]
        have hall : ∀ k : ℕ, (A k).indicator g y = 0 := fun k ↦
          indicator_of_notMem (fun hk ↦ hy (mem_iUnion.mpr ⟨k, hk⟩)) g
        simp [hall]
    have h_mono : Monotone fun k : ℕ ↦ (A k).indicator g := fun _ _ hk y ↦
      indicator_le_indicator_of_subset (hA_mono hk) (fun _ ↦ zero_le) y
    rw [h_iSup, lintegral_iSup (fun k ↦ hg_meas.indicator (hA_meas k)) h_mono]
    congr 1
    ext k
    exact lintegral_indicator (hA_meas k) g
  have hF : Tendsto (fun ε : ℝ ↦ ∫⁻ y in (Metric.ball x ε)ᶜ ∩ S, g y)
      (𝓝[>] 0) (𝓝 (∫⁻ y in S, g y)) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · rw [hL, lt_iSup_iff] at ha
      obtain ⟨k, hk⟩ := ha
      filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)] with ε hε
      refine hk.trans_le (lintegral_mono_set fun y hy ↦ ⟨?_, hy.2⟩)
      have hy1 : ((k : ℝ) + 1)⁻¹ ≤ dist y x := by simpa [A, mem_ball] using hy.1
      exact by simpa [mem_ball] using hε.2.le.trans hy1
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (lintegral_mono_set inter_subset_right).trans_lt hb
  have hmul : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (α / 2) * ∫⁻ y in (Metric.ball x ε)ᶜ ∩ S, g y)
      (𝓝[>] 0) (𝓝 (nonlocalMeanCurvatureSymm Ω α x)) := by
    rw [nonlocalMeanCurvatureSymm_def]
    exact ENNReal.Tendsto.const_mul hF (Or.inr ENNReal.ofReal_ne_top)
  exact hmul.congr' (eventually_nhdsWithin_of_forall fun ε hε ↦ (h_eq ε hε).symm)

/-- For an open convex set `Ω`, `0 < α`, and `x ∈ frontier Ω`, the nonlocal `α`-mean curvature
equals its symmetrized `ℝ≥0∞`-valued form `nonlocalMeanCurvatureSymm Ω α x`. -/
theorem nonlocalMeanCurvature_eq_symm_of_convex {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    nonlocalMeanCurvature Ω α x = nonlocalMeanCurvatureSymm Ω α x :=
  (tendsto_nonlocalMeanCurvatureTrunc_of_convex hΩ_open hΩ_conv hα hx).liminf_eq

/-- Scaling law for `nonlocalMeanCurvatureSymm` under positive dilation `r • Ω`. -/
theorem nonlocalMeanCurvatureSymm_smul {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α : ℝ)
    {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvatureSymm (r • Ω) α (r • x) =
      ENNReal.ofReal (r ^ (-α)) * nonlocalMeanCurvatureSymm Ω α x := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
  have hS_smul : (r • Ω)ᶜ ∩ ((fun z ↦ (2 : ℝ) • (r • x) - z) '' (r • Ω)ᶜ) = r • S := by
    ext y
    constructor
    · rintro ⟨hy1, z, hz1, hyz⟩
      refine ⟨r⁻¹ • y, ⟨fun h ↦ hy1 ⟨r⁻¹ • y, h, smul_inv_smul₀ hr.ne' y⟩, ?_⟩,
        smul_inv_smul₀ hr.ne' y⟩
      refine ⟨r⁻¹ • z, fun h ↦ hz1 ⟨r⁻¹ • z, h, smul_inv_smul₀ hr.ne' z⟩, ?_⟩
      rw [← hyz, smul_sub, smul_comm (r⁻¹) (2 : ℝ), inv_smul_smul₀ hr.ne']
    · rintro ⟨w, ⟨hw1, u, hu1, hwu⟩, rfl⟩
      refine ⟨fun ⟨v, hv, hrv⟩ ↦ hw1 ((smul_right_injective _ hr.ne' hrv) ▸ hv),
        r • u, fun ⟨v, hv, hrv⟩ ↦ hu1 ((smul_right_injective _ hr.ne' hrv) ▸ hv), ?_⟩
      dsimp only
      rw [← hwu, smul_sub, smul_comm r (2 : ℝ)]
  rw [nonlocalMeanCurvatureSymm_def, nonlocalMeanCurvatureSymm_def, hS_smul]
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    Homeomorph.smulOfNeZero r hr.ne'
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (r • S) =
      ((ENNReal.ofReal r) ^ (n + 1)) • ((volume.restrict S).map e) := by
    ext A hA
    rw [Measure.restrict_apply hA, _root_.smul_apply, smul_eq_mul,
      Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (e.continuous.measurable hA)]
    have hpre : A ∩ r • S = r • (e ⁻¹' A ∩ S) := by
      ext y
      constructor
      · rintro ⟨hyA, z, hzS, rfl⟩
        exact ⟨z, ⟨hyA, hzS⟩, rfl⟩
      · rintro ⟨z, ⟨hzA, hzS⟩, rfl⟩
        exact ⟨hzA, z, hzS, rfl⟩
    rw [hpre, Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr.le]
  rw [hmap, lintegral_smul_measure, smul_eq_mul, e.measurableEmbedding.lintegral_map]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      (ENNReal.ofReal ‖e y - r • x‖) ^ (-((n + 1 : ℝ) + α)) =
        (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) *
          (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) := by
    intro y
    change (ENNReal.ofReal ‖r • y - r • x‖) ^ (-((n + 1 : ℝ) + α)) = _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le,
      ennreal_mul_rpow_of_ne_zero_ne_top hr0 hrt]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hr0 hrt)]
  have hcomb : (ENNReal.ofReal r) ^ (n + 1) * (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) =
      ENNReal.ofReal (r ^ (-α)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hr0 hrt, ← ENNReal.ofReal_rpow_of_pos hr]
    congr 1
    push_cast
    ring
  calc
    ENNReal.ofReal (α / 2) *
        ((ENNReal.ofReal r) ^ (n + 1) *
          ((ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) *
            ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α))))
      = ((ENNReal.ofReal r) ^ (n + 1) * (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α))) *
          (ENNReal.ofReal (α / 2) *
            ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α))) := by ring
    _ = ENNReal.ofReal (r ^ (-α)) *
          (ENNReal.ofReal (α / 2) *
            ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α))) := by rw [hcomb]

/-- Translation invariance of `nonlocalMeanCurvatureSymm`. -/
theorem nonlocalMeanCurvatureSymm_translate {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) (α : ℝ)
    (x v : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvatureSymm ((· + v) '' Ω) α (x + v) =
      nonlocalMeanCurvatureSymm Ω α x := by
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
  have hS_tr : ((· + v) '' Ω)ᶜ ∩ ((fun z ↦ (2 : ℝ) • (x + v) - z) '' ((· + v) '' Ω)ᶜ) =
      (· + v) '' S := by
    ext y
    constructor
    · rintro ⟨hy1, z, hz1, hyz⟩
      refine ⟨y - v, ⟨fun h ↦ hy1 ⟨y - v, h, sub_add_cancel y v⟩, ?_⟩, sub_add_cancel y v⟩
      refine ⟨z - v, fun h ↦ hz1 ⟨z - v, h, sub_add_cancel z v⟩, ?_⟩
      dsimp only at hyz ⊢
      rw [← hyz, smul_add]
      module
    · rintro ⟨w, ⟨hw1, u, hu1, hwu⟩, rfl⟩
      refine ⟨fun ⟨z, hz, hzv⟩ ↦ hw1 ((add_left_injective v hzv) ▸ hz),
        u + v, fun ⟨z, hz, hzv⟩ ↦ hu1 ((add_left_injective v hzv) ▸ hz), ?_⟩
      dsimp only
      rw [← hwu, smul_add]
      module
  rw [nonlocalMeanCurvatureSymm_def, nonlocalMeanCurvatureSymm_def, hS_tr]
  congr 1
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    Homeomorph.addRight v
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict ((· + v) '' S) =
      (volume.restrict S).map e := by
    ext A hA
    rw [Measure.restrict_apply hA, Measure.map_apply e.continuous.measurable hA,
      Measure.restrict_apply (e.continuous.measurable hA)]
    have hpre : A ∩ (· + v) '' S = e.toMeasurableEquiv.symm ⁻¹' (e ⁻¹' A ∩ S) := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_preimage, Homeomorph.toMeasurableEquiv_symm_coe,
        e, Homeomorph.coe_addRight, Homeomorph.addRight_symm]
      constructor
      · rintro ⟨hyA, z, hzS, rfl⟩
        exact ⟨by simpa [sub_add_cancel] using hyA, by simpa using hzS⟩
      · rintro ⟨hyA, hyS⟩
        exact ⟨by simpa [sub_add_cancel] using hyA, y + (-v), hyS, by abel⟩
    rw [hpre]
    have hmp : MeasurePreserving e.toMeasurableEquiv volume volume :=
      measurePreserving_add_right volume v
    exact hmp.symm.measure_preimage_equiv (e ⁻¹' A ∩ S)
  rw [hmap, e.measurableEmbedding.lintegral_map]
  simp [e, S]

/-- Scaling law for `nonlocalMeanCurvature` under positive dilation `r • Ω` of an open convex
set. -/
theorem nonlocalMeanCurvature_smul {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    nonlocalMeanCurvature (r • Ω) α (r • x) =
      ENNReal.ofReal (r ^ (-α)) * nonlocalMeanCurvature Ω α x := by
  have hopen' : IsOpen (r • Ω) := (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ hΩ_open
  have hconv' : Convex ℝ (r • Ω) := hΩ_conv.smul r
  have hx' : r • x ∈ frontier (r • Ω) := by
    have himg : (Homeomorph.smulOfNeZero r hr.ne') '' Ω = r • Ω := rfl
    rw [← himg, ← (Homeomorph.smulOfNeZero r hr.ne').image_frontier Ω]
    exact ⟨x, hx, rfl⟩
  rw [nonlocalMeanCurvature_eq_symm_of_convex hopen' hconv' hα hx',
    nonlocalMeanCurvature_eq_symm_of_convex hΩ_open hΩ_conv hα hx,
    nonlocalMeanCurvatureSymm_smul Ω α hr x]

/-- Translation invariance of `nonlocalMeanCurvature` for open convex sets. -/
theorem nonlocalMeanCurvature_translate {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    nonlocalMeanCurvature ((· + v) '' Ω) α (x + v) = nonlocalMeanCurvature Ω α x := by
  have hopen' : IsOpen ((· + v) '' Ω) := (Homeomorph.addRight v).isOpenMap _ hΩ_open
  have hconv' : Convex ℝ ((· + v) '' Ω) := by
    simpa [add_comm] using hΩ_conv.translate v
  have hx' : x + v ∈ frontier ((· + v) '' Ω) := by
    have himg : (Homeomorph.addRight v) '' Ω = (· + v) '' Ω := rfl
    rw [← himg, ← (Homeomorph.addRight v).image_frontier Ω]
    exact ⟨x, hx, rfl⟩
  rw [nonlocalMeanCurvature_eq_symm_of_convex hopen' hconv' hα hx',
    nonlocalMeanCurvature_eq_symm_of_convex hΩ_open hΩ_conv hα hx,
    nonlocalMeanCurvatureSymm_translate Ω α x v]

/-- For any measurable set `Ω`, `x ↦ nonlocalMeanCurvatureSymm Ω α x` is Borel measurable. -/
theorem measurable_nonlocalMeanCurvatureSymm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : MeasurableSet Ω) (α : ℝ) :
    Measurable (nonlocalMeanCurvatureSymm Ω α) := by
  let P : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    {p | p.2 ∈ Ωᶜ ∧ (2 : ℝ) • p.1 - p.2 ∈ Ωᶜ}
  have hP : MeasurableSet P :=
    (hΩ.compl.preimage measurable_snd).inter
      (hΩ.compl.preimage
        (((continuous_const (y := (2 : ℝ))).smul continuous_fst).sub continuous_snd).measurable)
  let F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    P.indicator (fun p ↦ (ENNReal.ofReal ‖p.2 - p.1‖) ^ (-((n + 1 : ℝ) + α)))
  have hF : Measurable F :=
    (((continuous_norm.comp
      (continuous_snd.sub continuous_fst)).measurable.ennreal_ofReal).pow_const _).indicator hP
  have heq : nonlocalMeanCurvatureSymm Ω α =
      fun x ↦ ENNReal.ofReal (α / 2) * ∫⁻ y, F (x, y) := by
    ext x
    rw [nonlocalMeanCurvatureSymm_def]
    congr 1
    set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
    rw [← lintegral_indicator (measurableSet_symmCompl hΩ x)]
    congr 1
    ext y
    have hmem : y ∈ S ↔ (x, y) ∈ P := by
      simp only [S, P, mem_inter_iff, mem_ofPred_eq, pointReflect_image_eq_preimage]
      rfl
    by_cases hy : y ∈ S
    · dsimp only [F]
      rw [indicator_of_mem hy, indicator_of_mem (hmem.mp hy)]
    · dsimp only [F]
      rw [indicator_of_notMem hy, indicator_of_notMem (mt hmem.mpr hy)]
  rw [heq]
  exact measurable_const.mul hF.lintegral_prod_right'

/-- For an open convex set `Ω` and `0 < α`, `nonlocalMeanCurvature Ω α` is almost everywhere
measurable on `frontier Ω` with respect to `μHE[n].restrict (frontier Ω)`. -/
theorem aemeasurable_nonlocalMeanCurvature {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α : ℝ} (hα : 0 < α) :
    AEMeasurable (nonlocalMeanCurvature Ω α) (μHE[n].restrict (frontier Ω)) := by
  refine (measurable_nonlocalMeanCurvatureSymm hΩ_open.measurableSet α).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
  exact (nonlocalMeanCurvature_eq_symm_of_convex hΩ_open hΩ_conv hα hx).symm

end NonlocalMeanCurvature

/-! ### Geometric bounds for open convex sets -/

section GeometricBounds

/-- **Low-volume curvature lower bound.** If an open convex set `Ω` occupies at most one quarter of
the volume of `Metric.ball x r` around `x ∈ frontier Ω`, then `nonlocalMeanCurvature Ω α x` is
bounded below by `(α / 4) * ω_{n+1} * r^(-α)`. -/
theorem nonlocalMeanCurvature_ge_of_volume_inter_ball_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) {α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω)
    (hvol : volume (Ω ∩ Metric.ball x r) ≤ (1 / 4 : ℝ≥0∞) * volume (Metric.ball x r)) :
    ENNReal.ofReal (α / 4) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        ENNReal.ofReal (r ^ (-α)) ≤
      nonlocalMeanCurvature Ω α x := by
  rw [nonlocalMeanCurvature_eq_symm_of_convex hΩ_open hΩ_conv hα hx, nonlocalMeanCurvatureSymm_def]
  set S : Set (EuclideanSpace ℝ (Fin (n + 1))) := Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • x - z) '' Ωᶜ)
  have hcov : Metric.ball x r ⊆
      (S ∩ Metric.ball x r) ∪ (Ω ∩ Metric.ball x r) ∪
        (((fun z ↦ (2 : ℝ) • x - z) '' Ω) ∩ Metric.ball x r) := by
    intro y hy
    by_cases h1 : y ∈ Ω
    · exact Or.inl (Or.inr ⟨h1, hy⟩)
    · by_cases h2 : y ∈ (fun z ↦ (2 : ℝ) • x - z) '' Ω
      · exact Or.inr ⟨h2, hy⟩
      · refine Or.inl (Or.inl ⟨⟨h1, ?_⟩, hy⟩)
        rw [pointReflect_image_eq_preimage] at h2 ⊢
        exact h2
  have hrefl_vol : volume (((fun z ↦ (2 : ℝ) • x - z) '' Ω) ∩ Metric.ball x r) =
      volume (Ω ∩ Metric.ball x r) := by
    have hpre : pointReflect x ⁻¹' (Ω ∩ Metric.ball x r) =
        ((fun z ↦ (2 : ℝ) • x - z) '' Ω) ∩ Metric.ball x r := by
      ext y
      simp only [mem_preimage, mem_inter_iff, mem_ball, dist_eq_norm, norm_pointReflect_sub,
        pointReflect_image_eq_preimage]
    rw [← hpre, (measurePreserving_pointReflect x).measure_preimage
      (hΩ_open.measurableSet.inter measurableSet_ball).nullMeasurableSet]
  have hS_vol : (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) ≤ volume (S ∩ Metric.ball x r) := by
    have h1 := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
    have h2 := h1.trans (add_le_add (measure_union_le
      (S ∩ Metric.ball x r) (Ω ∩ Metric.ball x r)) le_rfl)
    rw [hrefl_vol, add_assoc] at h2
    have h14 : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
        show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    have h12 : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
          rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num
    have hhalf : volume (Ω ∩ Metric.ball x r) + volume (Ω ∩ Metric.ball x r) ≤
        (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) := by
      calc
        volume (Ω ∩ Metric.ball x r) + volume (Ω ∩ Metric.ball x r)
          ≤ (1 / 4 : ℝ≥0∞) * volume (Metric.ball x r) +
              (1 / 4 : ℝ≥0∞) * volume (Metric.ball x r) := add_le_add hvol hvol
        _ = ((1 / 4 : ℝ≥0∞) + 1 / 4) * volume (Metric.ball x r) := by ring
        _ = (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) := by rw [h14]
    have hsum : (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) +
        (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) ≤
        volume (S ∩ Metric.ball x r) + (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) := by
      rw [← add_mul, h12, one_mul]
      exact h2.trans (add_le_add le_rfl hhalf)
    have hne : (1 / 2 : ℝ≥0∞) * volume (Metric.ball x r) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) (by simp)) measure_ball_lt_top.ne
    exact (ENNReal.add_le_add_iff_right hne).mp hsum
  have hint_ge : (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) * volume (S ∩ Metric.ball x r) ≤
      ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) := by
    calc
      (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) * volume (S ∩ Metric.ball x r)
        = ∫⁻ _ in S ∩ Metric.ball x r, (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in S ∩ Metric.ball x r, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) := by
          refine setLIntegral_mono'
            ((measurableSet_symmCompl hΩ_open.measurableSet x).inter measurableSet_ball)
            fun y hy ↦ ?_
          have hlt : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy.2
          rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
          exact ENNReal.inv_le_inv.mpr
            (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hlt.le) (by positivity))
      _ ≤ ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) :=
          lintegral_mono_set inter_subset_left
  have hball : volume (Metric.ball x r) =
      (ENNReal.ofReal r) ^ (n + 1) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [Measure.addHaar_ball volume x hr.le, finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le]
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrt : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_comb : (ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) * (ENNReal.ofReal r) ^ (n + 1) =
      ENNReal.ofReal (r ^ (-α)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hr0 hrt, ← ENNReal.ofReal_rpow_of_pos hr]
    congr 1
    push_cast
    ring
  have hα4 : ENNReal.ofReal (α / 2) * (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (α / 4) := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  calc
    ENNReal.ofReal (α / 4) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        ENNReal.ofReal (r ^ (-α))
      = ENNReal.ofReal (α / 2) * ((ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) *
          ((1 / 2 : ℝ≥0∞) * volume (Metric.ball x r))) := by
        rw [hball, ← hα4, ← hr_comb]
        ring
    _ ≤ ENNReal.ofReal (α / 2) *
          ((ENNReal.ofReal r) ^ (-((n + 1 : ℝ) + α)) * volume (S ∩ Metric.ball x r)) := by
        gcongr
    _ ≤ ENNReal.ofReal (α / 2) *
          ∫⁻ y in S, (ENNReal.ofReal ‖y - x‖) ^ (-((n + 1 : ℝ) + α)) := by
        gcongr

/-- Supporting unit outward normal at a boundary point of a nonempty open convex set. -/
private theorem exists_supporting_unit_vector {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hne : Ω.Nonempty)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) :
    ∃ v : EuclideanSpace ℝ (Fin (n + 1)), ‖v‖ = 1 ∧ ∀ y ∈ Ω, ⟪y - x, v⟫ < 0 := by
  have hx_not : x ∉ Ω := by
    have h := hx.2
    rwa [hΩ_open.interior_eq] at h
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ_conv hΩ_open hx_not
  set w : EuclideanSpace ℝ (Fin (n + 1)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm f
  have hfw (y : EuclideanSpace ℝ (Fin (n + 1))) : f y = ⟪w, y⟫ :=
    InnerProductSpace.toDual_symm_apply.symm
  have hw : w ≠ 0 := by
    intro hw0
    obtain ⟨y₀, hy₀⟩ := hne
    simpa [hfw, hw0] using hf y₀ hy₀
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw, fun y hy ↦ ?_⟩
  have hlt : ⟪y, w⟫ < ⟪x, w⟫ := by
    rw [real_inner_comm w y, real_inner_comm w x, ← hfw, ← hfw]
    exact hf y hy
  rw [real_inner_smul_right, inner_sub_left]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hw)) (sub_neg.mpr hlt)

/-- Orthogonal projection of `Ω ∩ Metric.ball x r` onto `(ℝ ∙ v)ᗮ` is contained in the projection
of `frontier Ω ∩ Metric.ball x r` whenever `v` is a supporting unit vector at `x`. -/
private theorem projection_inter_ball_subset_frontier {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ_open : IsOpen Ω)
    {x v : EuclideanSpace ℝ (Fin (n + 1))} (hv_norm : ‖v‖ = 1)
    (hsep : ∀ y ∈ Ω, ⟪y - x, v⟫ < 0) (r : ℝ) :
    (fun y ↦ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (y - x)) '' (Ω ∩ Metric.ball x r) ⊆
      (fun y ↦ (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (y - x)) '' (frontier Ω ∩ Metric.ball x r) := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ v)ᗮ
  rintro _ ⟨y, ⟨hyΩ, hyB⟩, rfl⟩
  set u : H := H.orthogonalProjectionOnto (y - x)
  set t₀ : ℝ := ⟪y - x, v⟫
  have hu_orth : ⟪(u : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.2
  have hy_decomp : y - x = (u : EuclideanSpace ℝ (Fin (n + 1))) + t₀ • v := by
    have hsum := H.starProjection_add_starProjection_orthogonal (y - x)
    have hmem : (Hᗮ.starProjection (y - x) : EuclideanSpace ℝ (Fin (n + 1))) ∈ ℝ ∙ v :=
      (Submodule.orthogonal_orthogonal (ℝ ∙ v)).le (Submodule.coe_mem _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hinner : ⟪(Hᗮ.starProjection (y - x) : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = t₀ := by
      have h2 := congrArg (fun z ↦ ⟪z, v⟫) hsum
      have h1 : ⟪(H.starProjection (y - x) : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.coe_mem _)
      rw [inner_add_left, h1, zero_add] at h2
      exact h2
    rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at hinner
    have h1 : (H.starProjection (y - x) : EuclideanSpace ℝ (Fin (n + 1))) = u := rfl
    rw [← hsum, h1, ← hc, hinner]
  have hy_eq : x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t₀ • v = y := by
    rw [add_assoc, ← hy_decomp, add_sub_cancel]
  have ht_neg_of_mem : ∀ t : ℝ, x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v ∈ Ω → t < 0 := by
    intro t ht
    have hlt := hsep _ ht
    have hsub : x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v - x =
        (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v := by abel
    rwa [hsub, inner_add_left, hu_orth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one] at hlt
  let A : Set ℝ := {t : ℝ | t₀ ≤ t ∧ x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v ∈ Ω}
  have hA_ne : A.Nonempty := ⟨t₀, le_rfl, hy_eq.symm ▸ hyΩ⟩
  have hA_bdd : BddAbove A := ⟨0, fun t ht ↦ (ht_neg_of_mem t ht.2).le⟩
  set tStar : ℝ := sSup A
  have ht₀_le : t₀ ≤ tStar := le_csSup hA_bdd ⟨le_rfl, hy_eq.symm ▸ hyΩ⟩
  have htStar_le : tStar ≤ 0 := csSup_le hA_ne fun t ht ↦ (ht_neg_of_mem t ht.2).le
  set yStar : EuclideanSpace ℝ (Fin (n + 1)) := x + (u : EuclideanSpace ℝ (Fin (n + 1))) + tStar • v
  have hyStar_π : H.orthogonalProjectionOnto (yStar - x) = u := by
    have hsub : yStar - x = (u : EuclideanSpace ℝ (Fin (n + 1))) + tStar • v := by
      dsimp only [yStar]; abel
    rw [hsub, map_add]
    have hv0 : H.orthogonalProjectionOnto (tStar • v) = 0 := by
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    rw [hv0, add_zero, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hyStar_ball : yStar ∈ Metric.ball x r := by
    rw [mem_ball, dist_eq_norm] at hyB ⊢
    have hnorm_sq : ∀ t : ℝ, ‖(u : EuclideanSpace ℝ (Fin (n + 1))) + t • v‖ ^ 2 =
        ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + t ^ 2 := fun t ↦ by
      rw [norm_add_sq_real, real_inner_smul_right, hu_orth, mul_zero, mul_zero, add_zero,
        norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hsub : yStar - x = (u : EuclideanSpace ℝ (Fin (n + 1))) + tStar • v := by
      dsimp only [yStar]; abel
    have hle_sq : ‖yStar - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [hsub, hy_decomp, hnorm_sq, hnorm_sq]
      nlinarith [hsep y hyΩ]
    exact lt_of_le_of_lt ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq) hyB
  have hyStar_fr : yStar ∈ frontier Ω := by
    refine ⟨Metric.mem_closure_iff.mpr fun δ hδ ↦ ?_, ?_⟩
    · obtain ⟨t, htA, ht_gt⟩ := exists_lt_of_lt_csSup hA_ne (sub_lt_self tStar hδ)
      refine ⟨x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v, htA.2, ?_⟩
      have hsub : yStar - (x + (u : EuclideanSpace ℝ (Fin (n + 1))) + t • v) = (tStar - t) • v := by
        dsimp only [yStar]; rw [sub_smul]; abel
      rw [dist_eq_norm, hsub, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr (le_csSup hA_bdd htA))]
      linarith
    · rw [hΩ_open.interior_eq]
      intro hyStar_mem
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open yStar hyStar_mem
      have ht'_mem : x + (u : EuclideanSpace ℝ (Fin (n + 1))) + (tStar + δ / 2) • v ∈ Ω := by
        refine hδ_sub ?_
        have hsub : x + (u : EuclideanSpace ℝ (Fin (n + 1))) + (tStar + δ / 2) • v - yStar =
            (δ / 2) • v := by
          dsimp only [yStar]; rw [add_smul]; abel
        rw [mem_ball, dist_eq_norm, hsub, norm_smul, hv_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have := le_csSup hA_bdd (show tStar + δ / 2 ∈ A from ⟨by linarith, ht'_mem⟩)
      linarith
  exact ⟨yStar, ⟨hyStar_fr, hyStar_ball⟩, hyStar_π⟩

/-- **Volume-to-boundary-area projection bound.** For an open convex set `Ω`, `x ∈ frontier Ω`,
and `r : ℝ`, the volume of `Ω ∩ Metric.ball x r` is at most `ENNReal.ofReal r` times the
`n`-dimensional Euclidean Hausdorff measure of `frontier Ω ∩ Metric.ball x r`. -/
theorem volume_inter_ball_le_mul_hausdorffMeasure_frontier_inter_ball {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier Ω) (r : ℝ) :
    volume (Ω ∩ Metric.ball x r) ≤
      ENNReal.ofReal r * μHE[n] (frontier Ω ∩ Metric.ball x r) := by
  by_cases hne : Ω.Nonempty
  · obtain ⟨v, hv_norm, hsep⟩ := exists_supporting_unit_vector hΩ_open hΩ_conv hne hx
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) := (ℝ ∙ v)ᗮ
    have hfinH : Module.finrank ℝ H = n := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      exact Submodule.finrank_orthogonal_span_singleton hv_ne
    let π : EuclideanSpace ℝ (Fin (n + 1)) → H := fun y ↦ H.orthogonalProjectionOnto (y - x)
    have hπ_lip : LipschitzWith 1 π := LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, π, ← map_sub, sub_sub_sub_cancel_right]
      exact Submodule.norm_starProjection_apply_le H (a - b)
    let U : Set H := π '' (Ω ∩ Metric.ball x r)
    let I : Set Hᗮ := {w : Hᗮ | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫ ∈ Set.Ioo (-r) 0}
    have hsub_prod : (H.measurableEquivProd x) '' (Ω ∩ Metric.ball x r) ⊆ U ×ˢ I := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy, by simp [π]⟩, ?_⟩
      simp only [Submodule.measurableEquivProd_apply, vsub_eq_sub]
      change ⟪(Hᗮ.orthogonalProjectionOnto (y - x) : EuclideanSpace ℝ (Fin (n + 1))), v⟫ ∈
        Set.Ioo (-r) 0
      have hinner :
          ⟪(Hᗮ.orthogonalProjectionOnto (y - x) : EuclideanSpace ℝ (Fin (n + 1))), v⟫ =
            ⟪y - x, v⟫ := by
        have h2 := congrArg (fun z ↦ ⟪z, v⟫)
          (H.starProjection_add_starProjection_orthogonal (y - x))
        have h1 : ⟪(H.starProjection (y - x) : EuclideanSpace ℝ (Fin (n + 1))), v⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.coe_mem _)
        rw [inner_add_left, h1, zero_add] at h2
        exact h2
      rw [hinner]
      have hlt : ‖y - x‖ < r := by simpa [mem_ball, dist_eq_norm] using hy.2
      have hcs : |⟪y - x, v⟫| ≤ ‖y - x‖ := by
        simpa [hv_norm] using abs_real_inner_le_norm (y - x) v
      exact ⟨by linarith [(abs_le.mp hcs).1], hsep y hy.1⟩
    have hI_vol : volume I = ENNReal.ofReal r := by
      have hv_mem : v ∈ Hᗮ := by
        rw [Submodule.orthogonal_orthogonal]
        exact Submodule.mem_span_singleton_self v
      let e : ℝ ≃ₗᵢ[ℝ] Hᗮ :=
        { toFun := fun t ↦ ⟨t • v, Submodule.smul_mem _ _ hv_mem⟩
          map_add' := fun a b ↦ Subtype.ext (add_smul a b v)
          map_smul' := fun a b ↦ Subtype.ext (mul_smul a b v)
          invFun := fun w ↦ ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫
          left_inv := fun t ↦ by simp [real_inner_smul_left, hv_norm]
          right_inv := fun w ↦ Subtype.ext <| by
            have hw' : (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ ℝ ∙ v := by
              rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v)]
              exact w.2
            obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw'
            simp [← hc, real_inner_smul_left, hv_norm]
          norm_map' := fun t ↦ by
            change ‖t • v‖ = ‖t‖
            rw [norm_smul, hv_norm, mul_one] }
      have hpre : e ⁻¹' I = Set.Ioo (-r) 0 := by
        ext t
        simp [I, e, real_inner_smul_left, hv_norm]
      have hI_meas : MeasurableSet I :=
        measurableSet_Ioo.preimage
          ((continuous_id.subtype_val.inner continuous_const).measurable)
      have hmp_e : MeasurePreserving e volume volume := e.measurePreserving
      rw [← hmp_e.measure_preimage hI_meas.nullMeasurableSet, hpre, Real.volume_Ioo]
      simp
    have hmp : MeasurePreserving (H.measurableEquivProd x)
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) volume := by
      have h := H.measurePreserving_measurableEquivProd x
      rwa [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
    have hvol_le : volume (Ω ∩ Metric.ball x r) ≤ volume U * ENNReal.ofReal r := by
      have h1 : volume (Ω ∩ Metric.ball x r) =
          volume ((H.measurableEquivProd x) '' (Ω ∩ Metric.ball x r)) := by
        rw [← hmp.measure_preimage_equiv]
        congr 1
        exact ((H.measurableEquivProd x).preimage_image _).symm
      rw [h1]
      calc
        volume ((H.measurableEquivProd x) '' (Ω ∩ Metric.ball x r))
          ≤ volume (U ×ˢ I) := measure_mono hsub_prod
        _ = volume U * volume I := by rw [Measure.volume_eq_prod, Measure.prod_prod]
        _ = volume U * ENNReal.ofReal r := by rw [hI_vol]
    have hU_le : volume U ≤ μHE[n] (frontier Ω ∩ Metric.ball x r) := by
      calc
        volume U ≤ volume (π '' (frontier Ω ∩ Metric.ball x r)) :=
          measure_mono (projection_inter_ball_subset_frontier hΩ_open hv_norm hsep r)
        _ = μHE[n] (π '' (frontier Ω ∩ Metric.ball x r)) := by
          rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := H), hfinH]
        _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ n * μHE[n] (frontier Ω ∩ Metric.ball x r) :=
          hπ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n
        _ = μHE[n] (frontier Ω ∩ Metric.ball x r) := by simp
    calc
      volume (Ω ∩ Metric.ball x r)
        ≤ volume U * ENNReal.ofReal r := hvol_le
      _ ≤ μHE[n] (frontier Ω ∩ Metric.ball x r) * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal r * μHE[n] (frontier Ω ∩ Metric.ball x r) := mul_comm _ _
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

end GeometricBounds

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- The open half-space `{x | x 0 < 0}` in `EuclideanSpace ℝ (Fin (n + 1))` has `0` in its
frontier and vanishing nonlocal `α`-mean curvature at `0` for every `0 < α`. -/
theorem nonlocalMeanCurvature_halfSpace_zero {n : ℕ} {α : ℝ} (hα : 0 < α) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        frontier {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} ∧
      nonlocalMeanCurvature {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 < 0} α 0 = 0 := by
  set Ω : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x | x 0 < 0}
  have hopen : IsOpen Ω :=
    isOpen_lt (EuclideanSpace.proj (0 : Fin (n + 1))).continuous continuous_const
  have hconv : Convex ℝ Ω := convex_halfSpace_lt (EuclideanSpace.proj (0 : Fin (n + 1))).isLinear 0
  have hfr : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ frontier Ω := by
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by rw [hopen.interior_eq]; simp [Ω]⟩
    refine ⟨(-(ε / 2)) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), ?_, ?_⟩
    · change ((-(ε / 2)) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 < 0
      simp [hε]
    · rw [dist_zero_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      linarith
  refine ⟨hfr, ?_⟩
  rw [nonlocalMeanCurvature_eq_symm_of_convex hopen hconv hα hfr, nonlocalMeanCurvatureSymm_def]
  have hS : Ωᶜ ∩ ((fun z ↦ (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin (n + 1))) - z) '' Ωᶜ) =
      {y : EuclideanSpace ℝ (Fin (n + 1)) | ⟪y, EuclideanSpace.single 0 1⟫ = 0} := by
    ext y
    simp only [Ω, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_lt, smul_zero, zero_sub,
      mem_image, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
    constructor
    · rintro ⟨hy1, z, hz, hyz⟩
      have hy2 : y 0 ≤ 0 := by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w 0) hyz
        simp only [PiLp.neg_apply] at this
        linarith
      linarith
    · intro hy0
      refine ⟨hy0.ge, -y, ?_, by simp⟩
      simp [hy0]
  rw [hS]
  have hnull : volume {y : EuclideanSpace ℝ (Fin (n + 1)) |
      ⟪y, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫ = 0} = 0 := by
    refine Measure.addHaar_setOf_inner_eq volume (ν := EuclideanSpace.single 0 1) ?_ 0
    intro h
    have := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦ w 0) h
    simp at this
  rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure, mul_zero]

/-- The open unit ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin (n + 1))` has the first standard
basis vector in its frontier and strictly positive nonlocal `α`-mean curvature there for every
`0 < α`. -/
theorem nonlocalMeanCurvature_unitBall_pos {n : ℕ} {α : ℝ} (hα : 0 < α) :
    EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈
        frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      0 < nonlocalMeanCurvature (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) α
        (EuclideanSpace.single 0 1) := by
  set x₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hfr : x₀ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero, mem_sphere_zero_iff_norm]
    simp [x₀]
  refine ⟨hfr, ?_⟩
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∩ Metric.ball x₀ 4) ≤
      (1 / 4 : ℝ≥0∞) * volume (Metric.ball x₀ 4) := by
    calc
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∩ Metric.ball x₀ 4)
        ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
          measure_mono inter_subset_left
      _ = (1 / 4 : ℝ≥0∞) *
            ((4 : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
          rw [← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), one_mul]
      _ ≤ (1 / 4 : ℝ≥0∞) *
            ((ENNReal.ofReal 4) ^ (n + 1) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
          gcongr
          rw [show (4 : ℝ≥0∞) = (ENNReal.ofReal 4) ^ 1 by simp]
          exact pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
      _ = (1 / 4 : ℝ≥0∞) * volume (Metric.ball x₀ 4) := by
          rw [Measure.addHaar_ball volume x₀ (by norm_num), finrank_euclideanSpace_fin,
            ENNReal.ofReal_pow (by norm_num)]
  have hge := nonlocalMeanCurvature_ge_of_volume_inter_ball_le Metric.isOpen_ball
    (convex_ball 0 1) hα (by norm_num : (0 : ℝ) < 4) hfr hvol
  refine lt_of_lt_of_le ?_ hge
  refine ENNReal.mul_pos (ENNReal.mul_pos ?_ ?_).ne' ?_
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) one_pos).ne'
  · exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) (-α))).ne'

end Witnesses

end PaperLib.MeasureTheory

end
