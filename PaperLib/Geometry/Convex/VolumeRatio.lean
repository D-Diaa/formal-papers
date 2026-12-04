module

public import PaperLib.Geometry.Convex.JohnEllipsoid.Basic
public import PaperLib.Geometry.Convex.Polar

import PaperLib.Geometry.AffineIsoperimetric.BlaschkeSantalo
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Volume Ratio and Outer Volume Ratio of Convex Bodies

This module defines the **volume ratio** (`ConvexBody.volumeRatio`, $\mathrm{vr}(K)$) and
**outer volume ratio** (`ConvexBody.outerVolumeRatio`, $\mathrm{ovr}(K)$) of convex bodies
$K \subset \mathbb{R}^n$ (`ConvexBody (EuclideanSpace ℝ (Fin n))`), via the supremum volume
of inscribed ellipsoids (`ConvexBody.johnEllipsoidVolume`) and the infimum volume of
circumscribed ellipsoids (`ConvexBody.lownerEllipsoidVolume`).

## Main declarations

* `ConvexBody.johnEllipsoidVolume`, `ConvexBody.johnEllipsoidVolume_def`,
  `ConvexBody.johnEllipsoidVolume_eq_of_isJohnEllipsoid`,
  `ConvexBody.johnEllipsoidVolume_pos`, `ConvexBody.johnEllipsoidVolume_le_volumeReal`.
* `ConvexBody.lownerEllipsoidVolume`, `ConvexBody.lownerEllipsoidVolume_def`,
  `ConvexBody.lownerEllipsoidVolume_eq_of_isLownerEllipsoid`,
  `ConvexBody.lownerEllipsoidVolume_pos`, `ConvexBody.lownerEllipsoidVolume_le_of_le`,
  `ConvexBody.volumeReal_le_lownerEllipsoidVolume`.
* `ConvexBody.volumeRatio`, `ConvexBody.volumeRatio_def`,
  `ConvexBody.volumeRatio_eq_of_isJohnEllipsoid`, `ConvexBody.volumeRatio_nonneg`,
  `ConvexBody.one_le_volumeRatio`, `ConvexBody.volumeRatio_le_of_le`,
  `ConvexBody.volumeRatio_ellipsoid_eq_one`, `ConvexBody.volumeRatio_closedBall`,
  `ConvexBody.volumeRatio_mapAffine`.
* `ConvexBody.outerVolumeRatio`, `ConvexBody.outerVolumeRatio_def`,
  `ConvexBody.outerVolumeRatio_eq_of_isLownerEllipsoid`, `ConvexBody.outerVolumeRatio_nonneg`,
  `ConvexBody.one_le_outerVolumeRatio`, `ConvexBody.outerVolumeRatio_le_of_le`,
  `ConvexBody.outerVolumeRatio_ellipsoid_eq_one`, `ConvexBody.outerVolumeRatio_closedBall`,
  `ConvexBody.outerVolumeRatio_mapAffine`.
* `ConvexBody.volumeRatio_le_outerVolumeRatio_polarBody`: Blaschke--Santaló comparison
  $\mathrm{vr}(K) \le \mathrm{ovr}(K^\circ)$ for origin-symmetric bodies with
  $0 \in \mathrm{int}(K)$.
* Non-vacuity and strictness witnesses: `ConvexBody.exists_one_lt_volumeRatio_fin_two`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace ConvexBody

section Definitions

variable {n : ℕ}

/-- Supremum of `volume.real ℰ.toSet` over all ellipsoids `ℰ` inscribed in `K`.
When `K` has empty interior, the admissible set is empty and `sSup ∅ = 0`. -/
def johnEllipsoidVolume (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup { v : ℝ | ∃ ℰ : Ellipsoid n, ℰ.toConvexBody ≤ K ∧ volume.real ℰ.toSet = v }

/-- Definitional unfolding of `ConvexBody.johnEllipsoidVolume`. -/
theorem johnEllipsoidVolume_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.johnEllipsoidVolume =
      sSup { v : ℝ | ∃ ℰ : Ellipsoid n, ℰ.toConvexBody ≤ K ∧ volume.real ℰ.toSet = v } := by
  rfl

/-- Infimum of `volume.real ℰ.toSet` over all ellipsoids `ℰ` containing `K`. -/
def lownerEllipsoidVolume (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf { v : ℝ | ∃ ℰ : Ellipsoid n, K ≤ ℰ.toConvexBody ∧ volume.real ℰ.toSet = v }

/-- Definitional unfolding of `ConvexBody.lownerEllipsoidVolume`. -/
theorem lownerEllipsoidVolume_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.lownerEllipsoidVolume =
      sInf { v : ℝ | ∃ ℰ : Ellipsoid n, K ≤ ℰ.toConvexBody ∧ volume.real ℰ.toSet = v } := by
  rfl

/-- **Volume ratio** of a convex body `K ⊆ EuclideanSpace ℝ (Fin n)`:
$\mathrm{vr}(K) = (|K| / |E_K|)^{1/n}$, where $|E_K|$ is the John ellipsoid volume. -/
def volumeRatio (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / K.johnEllipsoidVolume) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `ConvexBody.volumeRatio`. -/
theorem volumeRatio_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.volumeRatio =
      (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) /
        K.johnEllipsoidVolume) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- **Outer volume ratio** of a convex body `K ⊆ EuclideanSpace ℝ (Fin n)`:
$\mathrm{ovr}(K) = (|E_K^{\mathrm{out}}| / |K|)^{1/n}$, where $|E_K^{\mathrm{out}}|$ is the
Löwner ellipsoid volume. -/
def outerVolumeRatio (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (K.lownerEllipsoidVolume / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) ^ ((n : ℝ)⁻¹)

/-- Definitional unfolding of `ConvexBody.outerVolumeRatio`. -/
theorem outerVolumeRatio_def (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.outerVolumeRatio =
      (K.lownerEllipsoidVolume /
        volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) ^ ((n : ℝ)⁻¹) := by
  rfl

end Definitions

section BasicAPI

variable {n : ℕ}

private theorem volumeReal_unitClosedBall_pos (n : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hle : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    measure_mono Metric.ball_subset_closedBall
  have htop : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top.ne
  exact ENNReal.toReal_pos (hball.trans_le hle).ne' htop

private theorem volumeReal_ellipsoid_pos (ℰ : Ellipsoid n) : 0 < volume.real ℰ.toSet := by
  rw [ℰ.volumeReal_toSet]
  exact mul_pos ℰ.det_pos (volumeReal_unitClosedBall_pos n)

private theorem volumeReal_convexBody_pos {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hopen : 0 < volume (interior (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    isOpen_interior.measure_pos _ hK
  have hle : volume (interior (K : Set (EuclideanSpace ℝ (Fin n)))) ≤
      volume (K : Set (EuclideanSpace ℝ (Fin n))) :=
    measure_mono interior_subset
  have htop : volume (K : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  exact ENNReal.toReal_pos (hopen.trans_le hle).ne' htop

private theorem exists_ellipsoid_superset (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ ℰ : Ellipsoid n, K ≤ ℰ.toConvexBody := by
  obtain ⟨R, hR⟩ := K.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let r : ℝ := max R 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  refine ⟨Ellipsoid.ball 0 hr, ?_⟩
  intro x hx
  rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_ball]
  exact Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx)

private theorem coe_subset_coe_of_ellipsoid_le {ℰ : Ellipsoid n}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hℰ : ℰ.toConvexBody ≤ K) :
    ℰ.toSet ⊆ (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [← Ellipsoid.coe_toConvexBody]
  exact SetLike.coe_subset_coe.mpr hℰ

private theorem coe_subset_coe_of_le_ellipsoid {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K ≤ ℰ.toConvexBody) :
    (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ ℰ.toSet := by
  rw [← Ellipsoid.coe_toConvexBody]
  exact SetLike.coe_subset_coe.mpr hℰ

private theorem bddAbove_johnEllipsoidVolume (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    BddAbove
      { v : ℝ | ∃ ℰ : Ellipsoid n, ℰ.toConvexBody ≤ K ∧ volume.real ℰ.toSet = v } := by
  refine ⟨volume.real (K : Set (EuclideanSpace ℝ (Fin n))), ?_⟩
  rintro v ⟨ℰ, hℰ, rfl⟩
  exact measureReal_mono (coe_subset_coe_of_ellipsoid_le hℰ) K.isCompact.measure_lt_top.ne

private theorem bddBelow_lownerEllipsoidVolume (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    BddBelow
      { v : ℝ | ∃ ℰ : Ellipsoid n, K ≤ ℰ.toConvexBody ∧ volume.real ℰ.toSet = v } := by
  refine ⟨0, ?_⟩
  rintro v ⟨ℰ, -, rfl⟩
  exact MeasureTheory.measureReal_nonneg

theorem johnEllipsoidVolume_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ K.johnEllipsoidVolume := by
  rw [johnEllipsoidVolume_def]
  exact Real.sSup_nonneg (by rintro v ⟨ℰ, -, rfl⟩; exact MeasureTheory.measureReal_nonneg)

theorem lownerEllipsoidVolume_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ K.lownerEllipsoidVolume := by
  rw [lownerEllipsoidVolume_def]
  exact Real.sInf_nonneg (by rintro v ⟨ℰ, -, rfl⟩; exact MeasureTheory.measureReal_nonneg)

theorem johnEllipsoidVolume_le_volumeReal (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    K.johnEllipsoidVolume ≤ volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [johnEllipsoidVolume_def]
  by_cases hne :
      { v : ℝ | ∃ ℰ : Ellipsoid n, ℰ.toConvexBody ≤ K ∧ volume.real ℰ.toSet = v }.Nonempty
  · refine csSup_le hne ?_
    rintro v ⟨ℰ, hℰ, rfl⟩
    exact measureReal_mono (coe_subset_coe_of_ellipsoid_le hℰ) K.isCompact.measure_lt_top.ne
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact MeasureTheory.measureReal_nonneg

theorem volumeReal_le_lownerEllipsoidVolume (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) ≤ K.lownerEllipsoidVolume := by
  obtain ⟨ℰ₀, hℰ₀⟩ := exists_ellipsoid_superset K
  rw [lownerEllipsoidVolume_def]
  refine le_csInf ⟨volume.real ℰ₀.toSet, ℰ₀, hℰ₀, rfl⟩ ?_
  rintro v ⟨ℰ, hℰ, rfl⟩
  have htop : volume ℰ.toSet ≠ ⊤ := by
    rw [← Ellipsoid.coe_toConvexBody]
    exact ℰ.toConvexBody.isCompact.measure_lt_top.ne
  exact measureReal_mono (coe_subset_coe_of_le_ellipsoid hℰ) htop

theorem le_johnEllipsoidVolume_of_le {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : ℰ.toConvexBody ≤ K) :
    volume.real ℰ.toSet ≤ K.johnEllipsoidVolume := by
  rw [johnEllipsoidVolume_def]
  exact le_csSup (bddAbove_johnEllipsoidVolume K) ⟨ℰ, hℰ, rfl⟩

theorem lownerEllipsoidVolume_le_of_le {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K ≤ ℰ.toConvexBody) :
    K.lownerEllipsoidVolume ≤ volume.real ℰ.toSet := by
  rw [lownerEllipsoidVolume_def]
  exact csInf_le (bddBelow_lownerEllipsoidVolume K) ⟨ℰ, hℰ, rfl⟩

theorem johnEllipsoidVolume_eq_of_isJohnEllipsoid {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K.IsJohnEllipsoid ℰ) :
    K.johnEllipsoidVolume = volume.real ℰ.toSet := by
  rw [isJohnEllipsoid_iff] at hℰ
  refine le_antisymm ?_ (le_johnEllipsoidVolume_of_le hℰ.1)
  rw [johnEllipsoidVolume_def]
  refine csSup_le ⟨volume.real ℰ.toSet, ℰ, hℰ.1, rfl⟩ ?_
  rintro v ⟨ℰ', hℰ', rfl⟩
  exact hℰ.2 ℰ' hℰ'

theorem lownerEllipsoidVolume_eq_of_isLownerEllipsoid {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K.IsLownerEllipsoid ℰ) :
    K.lownerEllipsoidVolume = volume.real ℰ.toSet := by
  rw [isLownerEllipsoid_iff] at hℰ
  refine le_antisymm (lownerEllipsoidVolume_le_of_le hℰ.1) ?_
  rw [lownerEllipsoidVolume_def]
  refine le_csInf ⟨volume.real ℰ.toSet, ℰ, hℰ.1, rfl⟩ ?_
  rintro v ⟨ℰ', hℰ', rfl⟩
  exact hℰ.2 ℰ' hℰ'

theorem johnEllipsoidVolume_pos {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < K.johnEllipsoidVolume := by
  obtain ⟨ℰ, hℰ⟩ := K.exists_isJohnEllipsoid hK
  rw [johnEllipsoidVolume_eq_of_isJohnEllipsoid hℰ]
  exact volumeReal_ellipsoid_pos ℰ

theorem lownerEllipsoidVolume_pos {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < K.lownerEllipsoidVolume :=
  lt_of_lt_of_le (volumeReal_convexBody_pos hK) (volumeReal_le_lownerEllipsoidVolume K)

theorem volumeRatio_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ K.volumeRatio := by
  rw [volumeRatio_def]
  exact Real.rpow_nonneg
    (div_nonneg MeasureTheory.measureReal_nonneg (johnEllipsoidVolume_nonneg K)) _

theorem outerVolumeRatio_nonneg (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ K.outerVolumeRatio := by
  rw [outerVolumeRatio_def]
  exact Real.rpow_nonneg
    (div_nonneg (lownerEllipsoidVolume_nonneg K) MeasureTheory.measureReal_nonneg) _

theorem volumeRatio_eq_of_isJohnEllipsoid {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K.IsJohnEllipsoid ℰ) :
    K.volumeRatio =
      (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) /
        volume.real ℰ.toSet) ^ ((n : ℝ)⁻¹) := by
  rw [volumeRatio_def, johnEllipsoidVolume_eq_of_isJohnEllipsoid hℰ]

theorem outerVolumeRatio_eq_of_isLownerEllipsoid {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K.IsLownerEllipsoid ℰ) :
    K.outerVolumeRatio =
      (volume.real ℰ.toSet /
        volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) ^ ((n : ℝ)⁻¹) := by
  rw [outerVolumeRatio_def, lownerEllipsoidVolume_eq_of_isLownerEllipsoid hℰ]

theorem one_le_volumeRatio {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    1 ≤ K.volumeRatio := by
  rw [volumeRatio_def]
  exact Real.one_le_rpow
    ((one_le_div (johnEllipsoidVolume_pos hK)).mpr (johnEllipsoidVolume_le_volumeReal K))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem one_le_outerVolumeRatio {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    1 ≤ K.outerVolumeRatio := by
  rw [outerVolumeRatio_def]
  exact Real.one_le_rpow
    ((one_le_div (volumeReal_convexBody_pos hK)).mpr (volumeReal_le_lownerEllipsoidVolume K))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem volumeRatio_le_of_le {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : ℰ.toConvexBody ≤ K) :
    K.volumeRatio ≤
      (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) /
        volume.real ℰ.toSet) ^ ((n : ℝ)⁻¹) := by
  rw [volumeRatio_def]
  refine Real.rpow_le_rpow
    (div_nonneg MeasureTheory.measureReal_nonneg (johnEllipsoidVolume_nonneg K))
    (div_le_div_of_nonneg_left MeasureTheory.measureReal_nonneg (volumeReal_ellipsoid_pos ℰ)
      (le_johnEllipsoidVolume_of_le hℰ))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem outerVolumeRatio_le_of_le {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    {ℰ : Ellipsoid n} (hℰ : K ≤ ℰ.toConvexBody) :
    K.outerVolumeRatio ≤
      (volume.real ℰ.toSet /
        volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) ^ ((n : ℝ)⁻¹) := by
  rw [outerVolumeRatio_def]
  refine Real.rpow_le_rpow
    (div_nonneg (lownerEllipsoidVolume_nonneg K) MeasureTheory.measureReal_nonneg)
    (div_le_div_of_nonneg_right (lownerEllipsoidVolume_le_of_le hℰ)
      MeasureTheory.measureReal_nonneg)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

@[simp]
theorem volumeRatio_ellipsoid_eq_one (ℰ : Ellipsoid n) :
    ℰ.toConvexBody.volumeRatio = 1 := by
  rw [volumeRatio_eq_of_isJohnEllipsoid ℰ.isJohnEllipsoid_self, Ellipsoid.coe_toConvexBody,
    div_self (volumeReal_ellipsoid_pos ℰ).ne', Real.one_rpow]

@[simp]
theorem outerVolumeRatio_ellipsoid_eq_one (ℰ : Ellipsoid n) :
    ℰ.toConvexBody.outerVolumeRatio = 1 := by
  rw [outerVolumeRatio_eq_of_isLownerEllipsoid ℰ.isLownerEllipsoid_self, Ellipsoid.coe_toConvexBody,
    div_self (volumeReal_ellipsoid_pos ℰ).ne', Real.one_rpow]

@[simp]
theorem volumeRatio_closedBall (n : ℕ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).volumeRatio = 1 := by
  rw [← Ellipsoid.toConvexBody_unitBall]
  exact volumeRatio_ellipsoid_eq_one (Ellipsoid.unitBall n)

@[simp]
theorem outerVolumeRatio_closedBall (n : ℕ) :
    (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 zero_le_one).outerVolumeRatio = 1 := by
  rw [← Ellipsoid.toConvexBody_unitBall]
  exact outerVolumeRatio_ellipsoid_eq_one (Ellipsoid.unitBall n)

end BasicAPI

section AffineInvariance

variable {n : ℕ}

private theorem det_affineEquiv_ne_zero
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det e.linear.toLinearMap ≠ 0 := by
  have hmul : LinearMap.det e.linear.toLinearMap *
      LinearMap.det e.linear.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : e.linear.toLinearMap.comp e.linear.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  exact left_ne_zero_of_mul_eq_one hmul

private theorem det_affineEquiv_symm
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det e.symm.linear.toLinearMap = (LinearMap.det e.linear.toLinearMap)⁻¹ := by
  have hmul : LinearMap.det e.linear.toLinearMap *
      LinearMap.det e.symm.linear.toLinearMap = 1 := by
    rw [← LinearMap.det_comp, e.linear_symm]
    have hcomp : e.linear.toLinearMap.comp e.linear.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  exact eq_inv_of_mul_eq_one_right hmul

private theorem volumeReal_image_affineEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (e '' s) = |LinearMap.det e.linear.toLinearMap| * volume.real s := by
  have he : ∀ x, e x = e 0 + e.linear.toLinearMap x := fun x ↦ by
    have h := e.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    exact h.trans (add_comm _ _)
  have himg : e '' s = (fun z ↦ e 0 + z) '' (e.linear.toLinearMap '' s) := by
    rw [← image_comp]
    congr 1
    exact funext he
  rw [himg, image_add_left]
  simp only [Measure.real, measure_preimage_add volume (-e 0),
    Measure.addHaar_image_linearMap volume e.linear.toLinearMap s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem johnEllipsoidVolume_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (K.mapAffine e).johnEllipsoidVolume =
      |LinearMap.det e.linear.toLinearMap| * K.johnEllipsoidVolume := by
  have hc : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr (det_affineEquiv_ne_zero e)
  refine le_antisymm ?_ ?_
  · rw [johnEllipsoidVolume_def]
    by_cases hne :
        { v : ℝ | ∃ ℰ : Ellipsoid n,
          ℰ.toConvexBody ≤ K.mapAffine e ∧ volume.real ℰ.toSet = v }.Nonempty
    · refine csSup_le hne ?_
      rintro v ⟨ℰ, hℰ, rfl⟩
      have hℰ' : (ℰ.mapAffine e.symm).toConvexBody ≤ K := by
        intro x hx
        rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_mapAffine] at hx
        rcases hx with ⟨y, hy, rfl⟩
        have hy' : y ∈ K.mapAffine e := hℰ (Ellipsoid.mem_toConvexBody_iff.mpr hy)
        rw [mem_mapAffine_iff] at hy'
        rcases hy' with ⟨z, hz, hzy⟩
        rwa [← hzy, e.symm_apply_apply]
      have hvol : volume.real ℰ.toSet =
          |LinearMap.det e.linear.toLinearMap| * volume.real (ℰ.mapAffine e.symm).toSet := by
        rw [Ellipsoid.toSet_mapAffine, volumeReal_image_affineEquiv, det_affineEquiv_symm,
          abs_inv, mul_inv_cancel_left₀ hc.ne']
      rw [hvol]
      exact mul_le_mul_of_nonneg_left (le_johnEllipsoidVolume_of_le hℰ') hc.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact mul_nonneg hc.le (johnEllipsoidVolume_nonneg K)
  · rw [← le_inv_mul_iff₀ hc, johnEllipsoidVolume_def]
    by_cases hne :
        { v : ℝ | ∃ ℰ : Ellipsoid n, ℰ.toConvexBody ≤ K ∧ volume.real ℰ.toSet = v }.Nonempty
    · refine csSup_le hne ?_
      rintro v ⟨ℰ, hℰ, rfl⟩
      have hℰ' : (ℰ.mapAffine e).toConvexBody ≤ K.mapAffine e := by
        intro y hy
        rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_mapAffine] at hy
        rcases hy with ⟨x, hx, rfl⟩
        exact mem_mapAffine_iff.mpr ⟨x, hℰ (Ellipsoid.mem_toConvexBody_iff.mpr hx), rfl⟩
      have hvol : volume.real ℰ.toSet =
          |LinearMap.det e.linear.toLinearMap|⁻¹ * volume.real (ℰ.mapAffine e).toSet := by
        rw [Ellipsoid.toSet_mapAffine, volumeReal_image_affineEquiv,
          inv_mul_cancel_left₀ hc.ne']
      rw [hvol]
      exact mul_le_mul_of_nonneg_left (le_johnEllipsoidVolume_of_le hℰ') (inv_nonneg.mpr hc.le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact mul_nonneg (inv_nonneg.mpr hc.le) (johnEllipsoidVolume_nonneg _)

theorem lownerEllipsoidVolume_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (K.mapAffine e).lownerEllipsoidVolume =
      |LinearMap.det e.linear.toLinearMap| * K.lownerEllipsoidVolume := by
  have hc : 0 < |LinearMap.det e.linear.toLinearMap| := abs_pos.mpr (det_affineEquiv_ne_zero e)
  refine le_antisymm ?_ ?_
  · rw [← inv_mul_le_iff₀ hc, lownerEllipsoidVolume_def]
    obtain ⟨ℰ₀, hℰ₀⟩ := exists_ellipsoid_superset K
    refine le_csInf ⟨volume.real ℰ₀.toSet, ℰ₀, hℰ₀, rfl⟩ ?_
    rintro v ⟨ℰ, hℰ, rfl⟩
    have hℰ' : K.mapAffine e ≤ (ℰ.mapAffine e).toConvexBody := by
      intro y hy
      rw [mem_mapAffine_iff] at hy
      rcases hy with ⟨x, hx, rfl⟩
      rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_mapAffine]
      exact ⟨x, Ellipsoid.mem_toConvexBody_iff.mp (hℰ hx), rfl⟩
    have hvol : volume.real ℰ.toSet =
        |LinearMap.det e.linear.toLinearMap|⁻¹ * volume.real (ℰ.mapAffine e).toSet := by
      rw [Ellipsoid.toSet_mapAffine, volumeReal_image_affineEquiv, inv_mul_cancel_left₀ hc.ne']
    rw [hvol]
    exact mul_le_mul_of_nonneg_left (lownerEllipsoidVolume_le_of_le hℰ') (inv_nonneg.mpr hc.le)
  · rw [lownerEllipsoidVolume_def]
    obtain ⟨ℰ₀, hℰ₀⟩ := exists_ellipsoid_superset (K.mapAffine e)
    refine le_csInf ⟨volume.real ℰ₀.toSet, ℰ₀, hℰ₀, rfl⟩ ?_
    rintro v ⟨ℰ, hℰ, rfl⟩
    have hℰ' : K ≤ (ℰ.mapAffine e.symm).toConvexBody := by
      intro x hx
      rw [Ellipsoid.mem_toConvexBody_iff, Ellipsoid.toSet_mapAffine]
      have hex : e x ∈ K.mapAffine e := mem_mapAffine_iff.mpr ⟨x, hx, rfl⟩
      exact ⟨e x, Ellipsoid.mem_toConvexBody_iff.mp (hℰ hex), e.symm_apply_apply x⟩
    have hvol : volume.real ℰ.toSet =
        |LinearMap.det e.linear.toLinearMap| * volume.real (ℰ.mapAffine e.symm).toSet := by
      rw [Ellipsoid.toSet_mapAffine, volumeReal_image_affineEquiv, det_affineEquiv_symm,
        abs_inv, mul_inv_cancel_left₀ hc.ne']
    rw [hvol]
    exact mul_le_mul_of_nonneg_left (lownerEllipsoidVolume_le_of_le hℰ') hc.le

@[simp]
theorem volumeRatio_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (K.mapAffine e).volumeRatio = K.volumeRatio := by
  have hc : |LinearMap.det e.linear.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (det_affineEquiv_ne_zero e)
  rw [volumeRatio_def, volumeRatio_def, coe_mapAffine, volumeReal_image_affineEquiv,
    johnEllipsoidVolume_mapAffine, mul_div_mul_left _ _ hc]

@[simp]
theorem outerVolumeRatio_mapAffine
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (K.mapAffine e).outerVolumeRatio = K.outerVolumeRatio := by
  have hc : |LinearMap.det e.linear.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (det_affineEquiv_ne_zero e)
  rw [outerVolumeRatio_def, outerVolumeRatio_def, coe_mapAffine, volumeReal_image_affineEquiv,
    lownerEllipsoidVolume_mapAffine, mul_div_mul_left _ _ hc]

end AffineInvariance

section PolarDuality

variable {n : ℕ}

/-- **Blaschke--Santaló comparison for volume ratios**: for every origin-symmetric convex body
`K ⊆ EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K`,
$\mathrm{vr}(K) \le \mathrm{ovr}(K^\circ)$. -/
theorem volumeRatio_le_outerVolumeRatio_polarBody {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hSym : K.IsOriginSymmetric)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    K.volumeRatio ≤ (K.polarBody h0).outerVolumeRatio := by
  obtain ⟨ℰ, hℰ⟩ := K.exists_isJohnEllipsoid ⟨0, h0⟩
  have hcen : ℰ.center = 0 := hℰ.center_eq_zero_of_isOriginSymmetric hSym
  have hL : (K.polarBody h0).IsLownerEllipsoid (ℰ.polar hcen) :=
    (isJohnEllipsoid_iff_isLownerEllipsoid_polarBody hSym h0 hcen).mp hℰ
  rw [volumeRatio_eq_of_isJohnEllipsoid hℰ, outerVolumeRatio_eq_of_isLownerEllipsoid hL]
  refine Real.rpow_le_rpow
    (div_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)
    ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hK0pos : 0 < volume.real (K.polarBody h0 : Set (EuclideanSpace ℝ (Fin n))) :=
    volumeReal_convexBody_pos ⟨0, K.zero_mem_interior_polarBody h0⟩
  have hEpos : 0 < volume.real ℰ.toSet := volumeReal_ellipsoid_pos ℰ
  have hbs := ConvexBody.volume_mul_volume_polarBody_le hSym h0
  have heps := Ellipsoid.volumeReal_mul_volumeReal_polar ℰ hcen
  rw [div_le_div_iff₀ hEpos hK0pos]
  calc
    volume.real (K : Set (EuclideanSpace ℝ (Fin n))) *
        volume.real (K.polarBody h0 : Set (EuclideanSpace ℝ (Fin n)))
      ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ^ 2 := hbs
    _ = volume.real ℰ.toSet * volume.real (ℰ.polar hcen).toSet := heps.symm
    _ = volume.real (ℰ.polar hcen).toSet * volume.real ℰ.toSet := mul_comm _ _

end PolarDuality

section Witnesses

private def unitCubeFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1}
  convex' := by
    intro x hx y hy a b ha hb hab i
    calc |((a • x + b • y) i)|
        = |a * x i + b * y i| := rfl
      _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hx i
          · exact hy i
      _ = 1 := by linarith
  isCompact' := by
    have hbox : {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, |x i| ≤ 1} =
        (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.univ.pi fun _ ↦ Icc (-1 : ℝ) 1) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, abs_le]
      rfl
    rw [hbox]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  nonempty' := ⟨0, fun _ ↦ by simp⟩

private theorem closedBall_subset_unitCubeFinTwo :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro x hx i
  have h1 : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  have h2 : ‖x‖ ≤ 1 := by simpa using hx
  exact h1.trans h2

private theorem ball_corner_subset_unitCubeFinTwo_sdiff_closedBall :
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 / 4 : ℝ))
    Metric.ball c (1 / 20) ⊆
      (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) \ Metric.closedBall 0 1 := by
  intro c x hx
  have hx' : ‖x - c‖ < 1 / 20 := Metric.mem_ball.mp hx
  constructor
  · intro i
    have hdiff : |x i - c i| ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) i
    have hc : c i = 3 / 4 := rfl
    rw [hc] at hdiff
    have hbounds := abs_le.mp (hdiff.trans hx'.le)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hcb
    have hle : ‖x‖ ≤ 1 := by simpa using hcb
    have hc_gt : (21 / 20 : ℝ) < ‖c‖ := by
      rw [EuclideanSpace.norm_eq]
      simp only [c, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have htri : ‖c‖ ≤ ‖x‖ + ‖x - c‖ := by
      calc ‖c‖ = ‖x - (x - c)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le x (x - c)
    linarith

private theorem volumeReal_ellipsoid_subset_unitCubeFinTwo_le
    {ℰ : Ellipsoid 2} (hℰ : ℰ.toConvexBody ≤ unitCubeFinTwo) :
    volume.real ℰ.toSet ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  rw [ℰ.volumeReal_toSet]
  refine mul_le_of_le_one_left MeasureTheory.measureReal_nonneg ?_
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hnorm_le : ∀ i : Fin 2, ‖ℰ.linear (EuclideanSpace.single i 1)‖ ≤ 1 := by
    intro i
    let u := ℰ.linear (EuclideanSpace.single i 1)
    by_cases hu : u = 0
    · simp [u, hu]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let x : EuclideanSpace ℝ (Fin 2) := (‖u‖⁻¹) • u
      have hxnorm : ‖x‖ = 1 := by
        simp [x, norm_smul, inv_mul_cancel₀ hun.ne']
      have hxp : ℰ.center + ℰ.linear x ∈ unitCubeFinTwo :=
        hℰ (Ellipsoid.mem_toConvexBody_iff.mpr (Ellipsoid.mem_toSet_iff.mpr
          ⟨x, by simp [hxnorm], rfl⟩))
      have hxm : ℰ.center + ℰ.linear (-x) ∈ unitCubeFinTwo :=
        hℰ (Ellipsoid.mem_toConvexBody_iff.mpr (Ellipsoid.mem_toSet_iff.mpr
          ⟨-x, by simp [hxnorm], rfl⟩))
      have hinner : ℰ.linear x i = ‖u‖ := by
        have h1 : ℰ.linear x i = ⟪EuclideanSpace.single i 1, ℰ.linear x⟫ := by
          simp [EuclideanSpace.inner_single_left]
        rw [h1, ← ℰ.isSymmetric (EuclideanSpace.single i 1) x]
        change ⟪u, ‖u‖⁻¹ • u⟫ = ‖u‖
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, mul_comm ‖u‖⁻¹ _,
          mul_assoc, mul_inv_cancel₀ hun.ne', mul_one]
      have hpos := abs_le.mp (hxp i)
      have hneg := abs_le.mp (hxm i)
      have hneg' : (ℰ.center + ℰ.linear (-x)) i = ℰ.center i - ‖u‖ := by
        simp [sub_eq_add_neg, hinner]
      have hpos' : (ℰ.center + ℰ.linear x) i = ℰ.center i + ‖u‖ := by
        simp [hinner]
      rw [hpos'] at hpos
      rw [hneg'] at hneg
      linarith
  have hdet_mat : LinearMap.det ℰ.linear =
      ℰ.linear e0 0 * ℰ.linear e1 1 - ℰ.linear e0 1 * ℰ.linear e1 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ℰ.linear,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      e0, e1]
    ring
  have hcs : |ℰ.linear e0 0 * ℰ.linear e1 1 - ℰ.linear e0 1 * ℰ.linear e1 0| ≤
      ‖ℰ.linear e0‖ * ‖ℰ.linear e1‖ := by
    let v0 : EuclideanSpace ℝ (Fin 2) := ℰ.linear e0
    let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ℰ.linear e1 1, -(ℰ.linear e1 0)]
    have hdot : ⟪v0, v1⟫ = ℰ.linear e0 0 * ℰ.linear e1 1 - ℰ.linear e0 1 * ℰ.linear e1 0 := by
      simp [v0, v1, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
      ring
    have hv1 : ‖v1‖ = ‖ℰ.linear e1‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [v1, Fin.sum_univ_two]
      ring_nf
    rw [← hdot, ← hv1]
    exact abs_real_inner_le_norm v0 v1
  calc LinearMap.det ℰ.linear
      ≤ |LinearMap.det ℰ.linear| := le_abs_self _
    _ ≤ ‖ℰ.linear e0‖ * ‖ℰ.linear e1‖ := by rw [hdet_mat]; exact hcs
    _ ≤ 1 * 1 := mul_le_mul (hnorm_le 0) (hnorm_le 1) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Non-triviality witness: there exists an origin-symmetric convex body in `ℝ²` containing `0`
in its interior whose volume ratio is strictly greater than `1`. -/
theorem exists_one_lt_volumeRatio_fin_two :
    ∃ K : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      K.IsOriginSymmetric ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      1 < K.volumeRatio := by
  refine ⟨unitCubeFinTwo, ?_, ?_, ?_⟩
  · rw [isOriginSymmetric_iff]
    intro x hx i
    simpa [abs_neg] using hx i
  · rw [mem_interior]
    refine ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
    exact Metric.ball_subset_closedBall.trans closedBall_subset_unitCubeFinTwo
  · let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (3 / 4 : ℝ))
    have hball_pos : 0 < volume (Metric.ball c (1 / 20)) :=
      Metric.isOpen_ball.measure_pos _ ⟨c, Metric.mem_ball_self (by norm_num)⟩
    have hsub := ball_corner_subset_unitCubeFinTwo_sdiff_closedBall
    have hdisj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (Metric.ball c (1 / 20)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ (hsub h2).2 h1
    have hunion : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪ Metric.ball c (1 / 20) ⊆
        (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
      Set.union_subset closedBall_subset_unitCubeFinTwo (fun x hx ↦ (hsub hx).1)
    have hlt_vol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) <
        volume (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
      calc volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
          < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) +
              volume (Metric.ball c (1 / 20)) :=
            ENNReal.lt_add_right
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).measure_lt_top.ne
              hball_pos.ne'
        _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∪
              Metric.ball c (1 / 20)) := by
            rw [measure_union hdisj measurableSet_ball]
        _ ≤ volume (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := measure_mono hunion
    have hlt_real : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) <
        volume.real (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
      ENNReal.toReal_strict_mono unitCubeFinTwo.isCompact.measure_lt_top.ne hlt_vol
    obtain ⟨ℰ, hℰ⟩ := unitCubeFinTwo.exists_isJohnEllipsoid
      ⟨0, mem_interior.mpr ⟨Metric.ball 0 1,
        Metric.ball_subset_closedBall.trans closedBall_subset_unitCubeFinTwo,
        Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩⟩
    have hjohn_le : unitCubeFinTwo.johnEllipsoidVolume ≤
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [johnEllipsoidVolume_eq_of_isJohnEllipsoid hℰ]
      exact volumeReal_ellipsoid_subset_unitCubeFinTwo_le (isJohnEllipsoid_iff.mp hℰ).1
    have hjohn_pos : 0 < unitCubeFinTwo.johnEllipsoidVolume := by
      rw [johnEllipsoidVolume_eq_of_isJohnEllipsoid hℰ]
      exact volumeReal_ellipsoid_pos ℰ
    have hquot : 1 < volume.real (unitCubeFinTwo : Set (EuclideanSpace ℝ (Fin 2))) /
        unitCubeFinTwo.johnEllipsoidVolume :=
      (one_lt_div hjohn_pos).mpr (hjohn_le.trans_lt hlt_real)
    rw [volumeRatio_def]
    exact Real.one_lt_rpow hquot (by norm_num)

end Witnesses

end ConvexBody
