module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Symmetrization.Basic
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import PaperLib.MeasureTheory.Geometric.SubspaceBall

import PaperLib.Geometry.Symmetrization.MeanWidthBounds
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# Quermassintegrals via Kubota's Formula and Convex-Body Geometric Bounds

This module develops Kubota's integral formula for the $(n-k)$-th quermassintegral of a convex
body in `EuclideanSpace ℝ (Fin n)` using the canonical $O(n)$-invariant Grassmannian probability
measure `MeasureTheory.grassmannianMeasure`, together with its structural properties, exact
evaluations, unit-ball volume asymptotics, and unconditional base cases of Brunn--Minkowski,
Alexandrov--Urysohn, and Milman--Yehudayoff inequalities under standard Lean axioms.

## Main declarations

- `PaperLib.EuclideanSpace.unitBallVolume_rpow_inv_le`: Stirling-type upper bound
  `ω_n ^ (1 / n) ≤ Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n` for `n ≥ 1`.
- `PaperLib.ConvexBody.mapCLM`, `PaperLib.ConvexBody.coe_mapCLM`,
  `PaperLib.ConvexBody.mapCLM_id`, `PaperLib.ConvexBody.mapCLM_comp`,
  `PaperLib.ConvexBody.mapCLM_smul`, `PaperLib.ConvexBody.volume_real_mapCLM`:
  continuous linear image of a convex body and its Lebesgue volume change-of-variables formula.
- `PaperLib.ConvexBody.exists_closedBall_subset_of_volume_pos`: a convex body of positive Lebesgue
  volume contains a closed Euclidean ball of strictly positive radius.
- `PaperLib.ConvexBody.projVolumeReal`: $k$-dimensional Euclidean Hausdorff volume
  $\lambda_k(P_H(A))$ of the orthogonal projection of a convex body `A` onto the range of
  `P ∈ projectionGrassmannian`, with upper semicontinuity, measurability, integrability, uniform
  lower bounds under positive volume, and exact evaluations on balls, singletons, rank-$1$
  projections, and $k = n$.
- `PaperLib.ConvexBody.quermassintegral`: Kubota's formula
  `W_{n-k}(A) = (ω_n / ω_k) * ∫ P, λ_k(P(A)) ∂ν_{n,k}(P)`.
- `PaperLib.ConvexBody.quermassintegral_nonneg`, `PaperLib.ConvexBody.quermassintegral_mono`,
  `PaperLib.ConvexBody.quermassintegral_smul_of_nonneg`,
  `PaperLib.ConvexBody.quermassintegral_translate`,
  `PaperLib.ConvexBody.quermassintegral_map_linearIsometryEquiv`,
  `PaperLib.ConvexBody.quermassintegral_closedBall`,
  `PaperLib.ConvexBody.quermassintegral_singleton`,
  `PaperLib.ConvexBody.quermassintegral_pos_of_volume_pos`,
  `PaperLib.ConvexBody.quermassintegral_top`: core geometric properties and exact evaluations.
- `PaperLib.ConvexBody.quermassintegral_one_eq_mul_meanRadius`: identification of $W_{n-1}(A)$ with
  `ω_n * A.meanRadius` for $n \ge 1$.
- `PaperLib.ConvexBody.quermassintegral_one_add`,
  `PaperLib.ConvexBody.quermassintegral_top_brunnMinkowski`,
  `PaperLib.ConvexBody.quermassintegral_top_urysohn`,
  `PaperLib.ConvexBody.integral_projVolumeReal_top_rpow_neg`: unconditional base cases of the
  Brunn--Minkowski, Alexandrov--Urysohn, and Milman--Yehudayoff inequalities.

## References

- R. Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, 2nd ed., Cambridge University Press,
  2014, DOI `10.1017/cbo9781139003858`.
- H. Hadwiger, *Vorlesungen über Inhalt, Oberfläche und Isoperimetrie*, Springer, 1957,
  DOI `10.1007/978-3-642-94702-5`.
- L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511617331`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace PaperLib

namespace EuclideanSpace

open _root_.EuclideanSpace

/-- Elementary Stirling-type upper bound on the $n$-th root of the Euclidean unit ball volume:
for every $n \ge 1$, $\omega_n^{1/n} \le \sqrt{2 \pi e} / \sqrt{n}$. -/
theorem unitBallVolume_rpow_inv_le {n : ℕ} (hn : 1 ≤ n) :
    (unitBallVolume n) ^ (1 / (n : ℝ)) ≤
      Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hω_pos : 0 < unitBallVolume n := unitBallVolume_pos n
  have hRHS_pos : 0 < Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hn_pos)
  suffices hpow : unitBallVolume n ≤
      (Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n) ^ n by
    calc (unitBallVolume n) ^ (1 / (n : ℝ))
        ≤ ((Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hω_pos.le hpow (by positivity)
      _ = Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hRHS_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hRHS_eq : (Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n) ^ n =
      Real.pi ^ ((n : ℝ) / 2) / ((n : ℝ) / (2 * Real.exp 1)) ^ ((n : ℝ) / 2) := by
    have h1 : Real.sqrt (2 * Real.pi * Real.exp 1) / Real.sqrt n =
        Real.sqrt (Real.pi / ((n : ℝ) / (2 * Real.exp 1))) := by
      rw [← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi * Real.exp 1)]
      congr 1
      field_simp [hn_pos.ne']
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.div_rpow Real.pi_pos.le (by positivity)]
    ring_nf
  rw [unitBallVolume_def, hRHS_eq]
  refine div_le_div_of_nonneg_left (Real.rpow_pos_of_pos Real.pi_pos _).le (by positivity) ?_
  set x : ℝ := (n : ℝ) / 2
  have hx : 0 < x := by positivity
  have hx_div : (n : ℝ) / (2 * Real.exp 1) = x / Real.exp 1 := by
    simp only [x]; ring
  rw [hx_div]
  have hGamma : Real.Gamma (x + 1) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ x := by
    rw [Real.Gamma_eq_integral (by linarith)]
    congr 1; ext t; rw [add_sub_cancel_right]
  rw [hGamma]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ x) (Ioi 0) := by
    simpa [add_sub_cancel_right] using Real.GammaIntegral_convergent (s := x + 1) (by linarith)
  have hint_x : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * x ^ x) (Ioi x) :=
    (integrableOn_exp_neg_Ioi x).mul_const (x ^ x)
  have h1 : (x / Real.exp 1) ^ x = ∫ t in Ioi x, Real.exp (-t) * x ^ x := by
    rw [integral_mul_const, integral_exp_neg_Ioi,
      Real.div_rpow hx.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul,
      div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  rw [h1]
  calc ∫ t in Ioi x, Real.exp (-t) * x ^ x
      ≤ ∫ t in Ioi x, Real.exp (-t) * t ^ x := by
        refine setIntegral_mono_on hint_x (hint.mono_set (Ioi_subset_Ioi hx.le))
          measurableSet_Ioi fun t ht ↦ ?_
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le (le_of_lt ht) hx.le)
          (Real.exp_pos _).le
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ x := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall (Ioi_subset_Ioi hx.le))
        exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt ht) _)

end EuclideanSpace

namespace ConvexBody

open _root_.ConvexBody

section Projections

/-- The image of a convex body `A` under a continuous linear map `L : E →L[ℝ] F`. -/
@[expose] def mapCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (A : ConvexBody E) : ConvexBody F where
  carrier := L '' (A : Set E)
  convex' := A.convex.linear_image L.toLinearMap
  isCompact' := A.isCompact.image L.continuous
  nonempty' := A.nonempty.image L

@[simp]
theorem coe_mapCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (A : ConvexBody E) :
    (mapCLM L A : Set F) = L '' (A : Set E) := rfl

@[simp]
theorem mapCLM_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ConvexBody E) :
    mapCLM (ContinuousLinearMap.id ℝ E) A = A := by
  ext x
  simp

@[simp]
theorem mapCLM_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₂ : F →L[ℝ] G) (L₁ : E →L[ℝ] F) (A : ConvexBody E) :
    mapCLM (L₂.comp L₁) A = mapCLM L₂ (mapCLM L₁ A) := by
  ext x
  simp [Set.image_image]

@[simp]
theorem mapCLM_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : ℝ) (A : ConvexBody E) :
    mapCLM L (c • A) = c • mapCLM L A := by
  ext y
  simp only [coe_mapCLM, coe_smul, Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨L x, ⟨x, hx, rfl⟩, (map_smul L c x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, map_smul L c x⟩

/-- Change-of-variables formula for the real Lebesgue volume of the image of a convex body under a
continuous linear equivalence of `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_real_mapCLM {n : ℕ}
    (T : _root_.EuclideanSpace ℝ (Fin n) ≃L[ℝ] _root_.EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (_root_.EuclideanSpace ℝ (Fin n))) :
    volume.real ((mapCLM T.toContinuousLinearMap A :
        ConvexBody (_root_.EuclideanSpace ℝ (Fin n))) :
        Set (_root_.EuclideanSpace ℝ (Fin n))) =
      |LinearMap.det (T.toLinearMap)| *
        volume.real (A : Set (_root_.EuclideanSpace ℝ (Fin n))) := by
  rw [coe_mapCLM, Measure.real, Measure.real,
    Measure.addHaar_image_continuousLinearMap volume T.toContinuousLinearMap
      (A : Set (_root_.EuclideanSpace ℝ (Fin n))),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Every convex body in `EuclideanSpace ℝ (Fin n)` of strictly positive Lebesgue volume contains a
closed Euclidean ball of strictly positive radius. -/
theorem exists_closedBall_subset_of_volume_pos {n : ℕ}
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r ∧
      Metric.closedBall x₀ r ⊆ (A : Set (EuclideanSpace ℝ (Fin n))) := by
  have hμ_ne : volume (A : Set (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h0
    rw [Measure.real, h0, ENNReal.toReal_zero] at hA
    exact lt_irrefl 0 hA
  have hspan : affineSpan ℝ (A : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
    by_contra hne
    have hzero : volume (A : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
      measure_mono_null (subset_affineSpan ℝ _)
        (Measure.addHaar_affineSubspace volume _ hne)
    exact hμ_ne hzero
  obtain ⟨x₀, hx₀⟩ :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top A.convex).mpr hspan
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  refine ⟨x₀, ε / 2, half_pos hε, ?_⟩
  exact (Metric.closedBall_subset_ball (half_lt_self hε)).trans (hball.trans interior_subset)

/-- The `k`-dimensional Euclidean Hausdorff volume `λ_k(P(A))` of the projection of a convex body
`A` in `ℝ^n` under a continuous linear map `P : ℝ^n →L[ℝ] ℝ^n`. -/
@[expose] def projVolumeReal {n : ℕ} (k : ℕ)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (Measure.euclideanHausdorffMeasure k (P '' (A : Set (EuclideanSpace ℝ (Fin n))))).toReal

/-- Definitional unfolding of `PaperLib.ConvexBody.projVolumeReal`. -/
theorem projVolumeReal_def {n : ℕ} (k : ℕ)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k P A =
      (Measure.euclideanHausdorffMeasure k (P '' (A : Set (EuclideanSpace ℝ (Fin n))))).toReal :=
  rfl

theorem projVolumeReal_nonneg {n : ℕ} (k : ℕ)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ projVolumeReal k P A :=
  ENNReal.toReal_nonneg

private lemma euclideanHausdorffMeasure_singleton_of_pos {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {k : ℕ} (hk : 1 ≤ k) (x : X) :
    Measure.euclideanHausdorffMeasure k ({x} : Set X) = 0 := by
  rw [Measure.euclideanHausdorffMeasure_def, FunLike.coe_smul, Pi.smul_apply]
  have := Measure.nullSingletonClass_hausdorff X (d := (k : ℝ)) (Nat.cast_pos.mpr hk)
  simp

/-- For an orthogonal projection `P` of rank `k`, the image `P '' A` has finite `k`-dimensional
Euclidean Hausdorff measure, uniformly bounded by `ω_k * R^k` whenever
`A ⊆ Metric.closedBall 0 R`. -/
theorem euclideanHausdorffMeasure_image_le_of_subset_closedBall {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) {R : ℝ} (hR : 0 ≤ R)
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R) :
    Measure.euclideanHausdorffMeasure k (P.1 '' (A : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ENNReal.ofReal (EuclideanSpace.unitBallVolume k * R ^ k) := by
  have hP_sub : P.1 '' (A : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.closedBall 0 R := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    have hstar : (LinearMap.range P.1.toLinearMap).starProjection = P.1 :=
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
    rw [mem_closedBall_zero_iff, ← hstar]
    calc ‖(LinearMap.range P.1.toLinearMap).starProjection x‖ ≤ ‖x‖ :=
          Submodule.norm_starProjection_apply_le _ x
      _ ≤ R := mem_closedBall_zero_iff.mp (hA hx)
  have hfinrank : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = k :=
    finrank_range_of_mem_projectionGrassmannian P.2
  calc Measure.euclideanHausdorffMeasure k (P.1 '' (A : Set (EuclideanSpace ℝ (Fin n))))
      ≤ Measure.euclideanHausdorffMeasure k
          ((LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n))) ∩
            Metric.closedBall 0 R) :=
        measure_mono hP_sub
    _ = ENNReal.ofReal (EuclideanSpace.unitBallVolume k * R ^ k) :=
        EuclideanSpace.euclideanHausdorffMeasure_subspace_inter_closedBall
          (LinearMap.range P.1.toLinearMap) hfinrank hR

/-- For an orthogonal projection `P` of rank `k`, the image `P '' A` has finite `k`-dimensional
Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_image_lt_top {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure.euclideanHausdorffMeasure k (P.1 '' (A : Set (EuclideanSpace ℝ (Fin n)))) < ∞ := by
  obtain ⟨R, hR⟩ := A.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hsub : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 (max R 0) :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  exact (euclideanHausdorffMeasure_image_le_of_subset_closedBall P A (le_max_right R 0)
    hsub).trans_lt ENNReal.ofReal_lt_top

/-- Uniform upper bound on `projVolumeReal k P.1 A` for all `P ∈ projectionGrassmannian`. -/
theorem projVolumeReal_le_of_subset_closedBall {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) {R : ℝ} (hR : 0 ≤ R)
    (hA : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R) :
    projVolumeReal k P.1 A ≤ EuclideanSpace.unitBallVolume k * R ^ k := by
  rw [projVolumeReal_def]
  have hle := euclideanHausdorffMeasure_image_le_of_subset_closedBall P A hR hA
  have hnonneg : 0 ≤ EuclideanSpace.unitBallVolume k * R ^ k :=
    mul_nonneg (EuclideanSpace.unitBallVolume_pos k).le (pow_nonneg hR k)
  calc (Measure.euclideanHausdorffMeasure k (P.1 '' (A : Set _))).toReal
      ≤ (ENNReal.ofReal (EuclideanSpace.unitBallVolume k * R ^ k)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = EuclideanSpace.unitBallVolume k * R ^ k := ENNReal.toReal_ofReal hnonneg

/-- The projection volume `projVolumeReal k P.1 A` is monotone in `A`. -/
theorem projVolumeReal_mono {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hAB : A ≤ B) :
    projVolumeReal k P.1 A ≤ projVolumeReal k P.1 B :=
  ENNReal.toReal_mono (euclideanHausdorffMeasure_image_lt_top P B).ne
    (measure_mono (Set.image_mono hAB))

/-- The projection volume `projVolumeReal k P.1 A` is `k`-homogeneous under nonnegative scaling
for `k ≥ 1`. -/
theorem projVolumeReal_smul_of_nonneg {n k : ℕ} (hk : 1 ≤ k)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k P.1 (c • A) = c ^ k * projVolumeReal k P.1 A := by
  rw [projVolumeReal_def, projVolumeReal_def]
  have himg : P.1 '' ((c • A : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
      c • (P.1 '' (A : Set _)) := by
    ext y
    simp only [coe_smul, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨P.1 x, ⟨x, hx, rfl⟩, (map_smul P.1 c x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, map_smul P.1 c x⟩
  rw [himg]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hne : (P.1 '' (A : Set _)).Nonempty := A.nonempty.image P.1
    rw [zero_smul_set hne, zero_pow (by omega : k ≠ 0), zero_mul]
    change (Measure.euclideanHausdorffMeasure k
      ({(0 : EuclideanSpace ℝ (Fin n))} : Set _)).toReal = 0
    rw [euclideanHausdorffMeasure_singleton_of_pos hk, ENNReal.toReal_zero]
  · rw [Measure.euclideanHausdorffMeasure_smul₀ k hc_pos.ne', ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_mul]
    congr 1
    rw [ENNReal.coe_toReal, NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hc]

/-- The projection volume `projVolumeReal k P.1 A` is translation invariant. -/
theorem projVolumeReal_translate {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (z : EuclideanSpace ℝ (Fin n)) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k P.1 (singleton z + A) = projVolumeReal k P.1 A := by
  rw [projVolumeReal_def, projVolumeReal_def]
  have himg : P.1 '' ((singleton z + A : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) =
      (fun y ↦ P.1 z + y) '' (P.1 '' (A : Set _)) := by
    ext y
    simp only [coe_add, coe_singleton, Set.mem_image, Set.mem_add, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨w, rfl, x, hx, rfl⟩, rfl⟩
      exact ⟨P.1 x, ⟨x, hx, rfl⟩, (map_add P.1 w x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨z + x, ⟨z, rfl, x, hx, rfl⟩, map_add P.1 z x⟩
  rw [himg, (isometry_add_left (P.1 z)).euclideanHausdorffMeasure_image]

/-- Orthogonal transformation equivariance of `projVolumeReal`. -/
theorem projVolumeReal_orthConjProj {n k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k (orthConjProj Q P).1
      (mapCLM (orthToLinearIsometryEquiv Q).toContinuousLinearMap A) =
      projVolumeReal k P.1 A := by
  rw [projVolumeReal_def, projVolumeReal_def, coe_mapCLM]
  set U := orthToLinearIsometryEquiv Q
  have himg : (orthConjProj Q P).1 '' (U.toContinuousLinearMap '' (A : Set _)) =
      U '' (P.1 '' (A : Set _)) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨P.1 x, ⟨x, hx, rfl⟩, ?_⟩
      rw [orthConjProj_apply]
      change U (P.1 x) = U (P.1 (U.symm (U x)))
      rw [U.symm_apply_apply]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨U x, ⟨x, hx, rfl⟩, ?_⟩
      rw [orthConjProj_apply]
      change U (P.1 (U.symm (U x))) = U (P.1 x)
      rw [U.symm_apply_apply]
  rw [himg, U.isometry.euclideanHausdorffMeasure_image]

/-- Exact evaluation of `projVolumeReal` on a centered closed Euclidean ball. -/
theorem projVolumeReal_closedBall {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {r : ℝ} (hr : 0 ≤ r) :
    projVolumeReal k P.1 (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr) =
      EuclideanSpace.unitBallVolume k * r ^ k := by
  rw [projVolumeReal_def, coe_closedBall]
  have hstar : (LinearMap.range P.1.toLinearMap).starProjection = P.1 :=
    starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
  have himg : P.1 '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      (LinearMap.range P.1.toLinearMap : Set (EuclideanSpace ℝ (Fin n))) ∩
        Metric.closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      rw [mem_closedBall_zero_iff, ← hstar]
      calc ‖(LinearMap.range P.1.toLinearMap).starProjection x‖ ≤ ‖x‖ :=
            Submodule.norm_starProjection_apply_le _ x
        _ ≤ r := mem_closedBall_zero_iff.mp hx
    · rintro ⟨⟨x, rfl⟩, hy⟩
      refine ⟨P.1 x, hy, ?_⟩
      have hidem := (isIdempotentElem_of_mem_projectionGrassmannian P.2).eq
      exact congr($hidem x)
  rw [himg, EuclideanSpace.euclideanHausdorffMeasure_subspace_inter_closedBall_toReal
    (LinearMap.range P.1.toLinearMap) (finrank_range_of_mem_projectionGrassmannian P.2) hr]

/-- Exact evaluation of `projVolumeReal` on a singleton convex body for `k ≥ 1`. -/
theorem projVolumeReal_singleton {n k : ℕ} (hk : 1 ≤ k)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    projVolumeReal k P.1 (singleton x) = 0 := by
  rw [projVolumeReal_def, coe_singleton, Set.image_singleton,
    euclideanHausdorffMeasure_singleton_of_pos hk, ENNReal.toReal_zero]

/-- If a convex body `A` in `ℝ^n` has strictly positive Lebesgue volume, then
`projVolumeReal k P.1 A` is uniformly bounded away from zero across all rank-`k` orthogonal
projections `P`. -/
theorem exists_pos_le_projVolumeReal_of_volume_pos {n k : ℕ}
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ c : ℝ, 0 < c ∧
      ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
        c ≤ projVolumeReal k P.1 A := by
  obtain ⟨x₀, r, hr_pos, hball⟩ := exists_closedBall_subset_of_volume_pos hA
  refine ⟨EuclideanSpace.unitBallVolume k * r ^ k,
    mul_pos (EuclideanSpace.unitBallVolume_pos k) (pow_pos hr_pos k), fun P ↦ ?_⟩
  have hle : singleton x₀ + closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr_pos.le ≤ A := by
    intro y hy
    change y ∈ ((singleton x₀ + closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr_pos.le :
      ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) at hy
    rw [coe_add, coe_singleton, coe_closedBall, Set.mem_add] at hy
    obtain ⟨w, hw, z, hz, rfl⟩ := hy
    rw [Set.mem_singleton_iff] at hw
    subst hw
    refine hball ?_
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  calc EuclideanSpace.unitBallVolume k * r ^ k
      = projVolumeReal k P.1 (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr_pos.le) :=
        (projVolumeReal_closedBall P hr_pos.le).symm
    _ = projVolumeReal k P.1
          (singleton x₀ + closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr_pos.le) :=
        (projVolumeReal_translate P x₀ _).symm
    _ ≤ projVolumeReal k P.1 A := projVolumeReal_mono P hle

/-- If a convex body `A` in `ℝ^n` has strictly positive Lebesgue volume, then every rank-`k`
projection of `A` has strictly positive `k`-dimensional Euclidean Hausdorff volume. -/
theorem projVolumeReal_pos_of_volume_pos {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < projVolumeReal k P.1 A := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_projVolumeReal_of_volume_pos (k := k) hA
  exact hc_pos.trans_le (hc_le P)

/-- For `k = n`, the only element of `projectionGrassmannian (ℝ^n) n` is the identity, so
`projVolumeReal n P.1 A = volume.real (A : Set _)`. -/
theorem projVolumeReal_top {n : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal n P.1 A = volume.real (A : Set (EuclideanSpace ℝ (Fin n))) := by
  have hfinrank : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = n :=
    finrank_range_of_mem_projectionGrassmannian P.2
  have hrange_top : LinearMap.range P.1.toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using hfinrank)
  have hP_id : P.1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hstar : (LinearMap.range P.1.toLinearMap).starProjection = P.1 :=
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
    ext x
    have hx : x ∈ LinearMap.range P.1.toLinearMap := by
      rw [hrange_top]
      exact Submodule.mem_top
    rw [← hstar, Submodule.starProjection_eq_self_iff.mpr hx]
    rfl
  rw [projVolumeReal_def, hP_id]
  simp only [ContinuousLinearMap.coe_id', Set.image_id,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def]

/-- For a rank-`1` orthogonal projection `P` with unit generator `u` (`‖u‖ = 1` and
`P x = ⟪u, x⟫ u`), the `1`-dimensional projection volume equals the width
`A.innerSupportFun u + A.innerSupportFun (-u)`. -/
theorem projVolumeReal_rank_one_eq_width {n : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) 1)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hPu : ∀ x, P.1 x = ⟪u, x⟫_ℝ • u)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal 1 P.1 A = A.innerSupportFun u + A.innerSupportFun (-u) := by
  rw [projVolumeReal_def]
  let φ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ t • u
  have hne : (A : Set (EuclideanSpace ℝ (Fin n))).Nonempty := A.nonempty
  set a : ℝ := -A.innerSupportFun (-u)
  set b : ℝ := A.innerSupportFun u
  have hmem_Icc : ∀ x ∈ (A : Set (EuclideanSpace ℝ (Fin n))), ⟪u, x⟫_ℝ ∈ Set.Icc a b := by
    intro x hx
    constructor
    · have h1 : ⟪x, -u⟫_ℝ ≤ A.innerSupportFun (-u) := by
        rw [innerSupportFun_def]
        exact le_csSup (A.isCompact.image (continuous_id.inner continuous_const)).bddAbove
          ⟨x, hx, rfl⟩
      rw [inner_neg_right, real_inner_comm] at h1
      linarith
    · have h2 : ⟪x, u⟫_ℝ ≤ A.innerSupportFun u := by
        rw [innerSupportFun_def]
        exact le_csSup (A.isCompact.image (continuous_id.inner continuous_const)).bddAbove
          ⟨x, hx, rfl⟩
      rwa [real_inner_comm]
  have himg_eq : P.1 '' (A : Set (EuclideanSpace ℝ (Fin n))) = φ '' Set.Icc a b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟪u, x⟫_ℝ, hmem_Icc x hx, (hPu x).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪u, x⟫_ℝ :=
        continuous_const.inner continuous_id
      obtain ⟨xMax, hxMax, hmax_eq⟩ := A.isCompact.exists_isMaxOn hne hcont.continuousOn
      obtain ⟨xMin, hxMin, hmin_eq⟩ := A.isCompact.exists_isMinOn hne hcont.continuousOn
      have hb_eq : ⟪u, xMax⟫_ℝ = b := by
        apply le_antisymm (hmem_Icc xMax hxMax).2
        change A.innerSupportFun u ≤ ⟪u, xMax⟫_ℝ
        rw [innerSupportFun_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        change ⟪x, u⟫_ℝ ≤ ⟪u, xMax⟫_ℝ
        rw [real_inner_comm]
        exact hmax_eq hx
      have ha_eq : ⟪u, xMin⟫_ℝ = a := by
        apply le_antisymm _ (hmem_Icc xMin hxMin).1
        have hneg : A.innerSupportFun (-u) ≤ -⟪u, xMin⟫_ℝ := by
          rw [innerSupportFun_def]
          refine csSup_le (hne.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          change ⟪x, -u⟫_ℝ ≤ -⟪u, xMin⟫_ℝ
          rw [inner_neg_right, real_inner_comm]
          exact neg_le_neg (hmin_eq hx)
        linarith
      have hba : a ≤ b := ht.1.trans ht.2
      rcases eq_or_lt_of_le hba with hab | hab
      · refine ⟨xMin, hxMin, ?_⟩
        have ht_eq : t = ⟪u, xMin⟫_ℝ := by linarith [ht.1, ht.2, ha_eq]
        rw [hPu xMin, ht_eq]
      · set s : ℝ := (t - a) / (b - a)
        have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ht.1) (sub_pos.mpr hab).le
        have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)
        have hx_mem : (1 - s) • xMin + s • xMax ∈ (A : Set (EuclideanSpace ℝ (Fin n))) :=
          A.convex hxMin hxMax (sub_nonneg.mpr hs1) hs0 (by ring)
        refine ⟨(1 - s) • xMin + s • xMax, hx_mem, ?_⟩
        rw [hPu, inner_add_right, inner_smul_right, inner_smul_right, ha_eq, hb_eq]
        congr 1
        have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
        simp only [s]
        field_simp [hba_ne]
        ring
  have hab : a ≤ b := by
    obtain ⟨x, hx⟩ := hne
    exact (hmem_Icc x hx).1.trans (hmem_Icc x hx).2
  let φ₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (y 0 + (a + b) / 2) • u
  have hφ₁_iso : Isometry φ₁ := by
    refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm,
      show φ₁ y₁ - φ₁ y₂ = (y₁ 0 - y₂ 0) • u by simp only [φ₁]; rw [← sub_smul]; ring_nf,
      norm_smul, hu, mul_one, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have himg_ball : φ '' Set.Icc a b =
      φ₁ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ((b - a) / 2) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨WithLp.toLp 2 (fun _ ↦ t - (a + b) / 2), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · simp only [φ₁, φ, sub_add_cancel]
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le] at hy
      exact ⟨y 0 + (a + b) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  rw [himg_eq, himg_ball, hφ₁_iso.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    EuclideanSpace.volume_closedBall_toReal_eq 1 (by linarith),
    EuclideanSpace.unitBallVolume_one, pow_one]
  simp only [a, b]
  ring

private lemma euclideanHausdorffMeasure_proj_le_of_opNorm_le {n k : ℕ}
    {P₀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k}
    {s : Set (EuclideanSpace ℝ (Fin n))} {η : ℝ} (hη_lt_one : η < 1)
    (hnorm_le : ‖P.1 - P₀.1‖ ≤ η) :
    Measure.euclideanHausdorffMeasure k (P.1 '' s) ≤
      ENNReal.ofReal ((1 - η)⁻¹ ^ k) *
        Measure.euclideanHausdorffMeasure k (P₀.1 '' (P.1 '' s)) := by
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt_one
  have hlip : ∀ y₁ ∈ P.1 '' s, ∀ y₂ ∈ P.1 '' s,
      (1 - η) * dist y₁ y₂ ≤ dist (P₀.1 y₁) (P₀.1 y₂) := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩
    have hidem := (isIdempotentElem_of_mem_projectionGrassmannian P.2).eq
    have hP1 : P.1 (P.1 x₁) = P.1 x₁ := congr($hidem x₁)
    have hP2 : P.1 (P.1 x₂) = P.1 x₂ := congr($hidem x₂)
    set v := P.1 x₁ - P.1 x₂
    have hPsub : P.1 v = v := by simp only [v, map_sub, hP1, hP2]
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : ‖v - P₀.1 v‖ ≤ η * ‖v‖ :=
      calc ‖v - P₀.1 v‖ = ‖(P.1 - P₀.1) v‖ := by simp only [FunLike.coe_sub, Pi.sub_apply, hPsub]
        _ ≤ ‖P.1 - P₀.1‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
    have htri : ‖v‖ - ‖P₀.1 v‖ ≤ ‖v - P₀.1 v‖ := norm_sub_norm_le v (P₀.1 v)
    rw [show P₀.1 (P.1 x₁) - P₀.1 (P.1 x₂) = P₀.1 v from (map_sub P₀.1 _ _).symm]
    change (1 - η) * ‖v‖ ≤ ‖P₀.1 v‖
    linarith
  set K_P : Set (EuclideanSpace ℝ (Fin n)) := P.1 '' s
  let f : K_P → EuclideanSpace ℝ (Fin n) := fun y ↦ P₀.1 y.1
  let cNN : NNReal := ⟨(1 - η)⁻¹, inv_nonneg.mpr h1mη_pos.le⟩
  have hcNN_eq : ENNReal.ofReal (1 - η)⁻¹ = (cNN : ℝ≥0∞) := by
    change ENNReal.ofReal (cNN : ℝ) = (cNN : ℝ≥0∞); exact ENNReal.ofReal_coe_nnreal
  have hanti : AntilipschitzWith cNN f := fun y₁ y₂ ↦ by
    rw [edist_dist, edist_dist]
    have hle' : dist y₁ y₂ ≤ (1 - η)⁻¹ * dist (f y₁) (f y₂) := by
      rw [Subtype.dist_eq]
      exact (le_inv_mul_iff₀ h1mη_pos).mpr (hlip y₁.1 y₁.2 y₂.1 y₂.2)
    calc ENNReal.ofReal (dist y₁ y₂)
        ≤ ENNReal.ofReal ((1 - η)⁻¹ * dist (f y₁) (f y₂)) := ENNReal.ofReal_le_ofReal hle'
      _ = (cNN : ℝ≥0∞) * ENNReal.ofReal (dist (f y₁) (f y₂)) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr h1mη_pos.le), hcNN_eq]
  have hK_eq : K_P = Subtype.val '' (univ : Set K_P) := by simp
  have himg_f : P₀.1 '' K_P = f '' (univ : Set K_P) := by ext z; simp [f]
  have hμ_sub : Measure.euclideanHausdorffMeasure k K_P =
      Measure.euclideanHausdorffMeasure k (univ : Set K_P) := by
    simpa only [← hK_eq] using
      (isometry_subtype_coe.euclideanHausdorffMeasure_image (d := k) (univ : Set K_P))
  rw [hμ_sub, himg_f, Measure.euclideanHausdorffMeasure_def, Measure.euclideanHausdorffMeasure_def,
    FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply]
  have h1 : Measure.hausdorffMeasure (k : ℝ) (univ : Set K_P) ≤
      (cNN : ℝ≥0∞) ^ (k : ℝ) * Measure.hausdorffMeasure (k : ℝ) (f '' univ) :=
    (measure_mono (subset_preimage_image f univ)).trans
      (hanti.hausdorffMeasure_preimage_le (d := (k : ℝ)) (Nat.cast_nonneg k) (f '' univ))
  have hpow_eq : (cNN : ℝ≥0∞) ^ (k : ℝ) = ENNReal.ofReal ((1 - η)⁻¹ ^ k) := by
    rw [ENNReal.rpow_natCast, ENNReal.ofReal_pow (inv_nonneg.mpr h1mη_pos.le), hcNN_eq]
  rw [hpow_eq] at h1
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_right h1 _

/-- For any convex body `A` in `ℝ^n`, the projection volume `P ↦ projVolumeReal k P.1 A` is upper
semicontinuous on `projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k`. -/
theorem upperSemicontinuous_projVolumeReal {n k : ℕ}
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    UpperSemicontinuous fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
      projVolumeReal k P.1 A := by
  intro P₀ r hr
  have hr' : projVolumeReal k P₀.1 A < r := hr
  obtain ⟨R, hR⟩ := A.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  set R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hA_sub : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  set W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range P₀.1.toLinearMap
  have hW₀_dim : Module.finrank ℝ W₀ = k := finrank_range_of_mem_projectionGrassmannian P₀.2
  have hP₀_star : W₀.starProjection = P₀.1 :=
    starProjection_range_eq_self_of_mem_projectionGrassmannian P₀.2
  set K₀ : Set (EuclideanSpace ℝ (Fin n)) := P₀.1 '' (A : Set (EuclideanSpace ℝ (Fin n)))
  have hK₀_comp : IsCompact K₀ := A.isCompact.image P₀.1.continuous
  have hK₀_sub_W₀ : K₀ ⊆ (W₀ : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  have hK₀_fin : Measure.euclideanHausdorffMeasure k K₀ ≠ ∞ :=
    (euclideanHausdorffMeasure_image_lt_top P₀ A).ne
  set μk := Measure.euclideanHausdorffMeasure k (X := EuclideanSpace ℝ (Fin n))
  set rMid : ℝ := (projVolumeReal k P₀.1 A + r) / 2
  have h_lt_mid : projVolumeReal k P₀.1 A < rMid := by
    change projVolumeReal k P₀.1 A < (projVolumeReal k P₀.1 A + r) / 2; linarith
  have h_mid_lt : rMid < r := by
    change (projVolumeReal k P₀.1 A + r) / 2 < r; linarith
  have h_mid_pos : 0 < rMid := lt_of_le_of_lt ENNReal.toReal_nonneg h_lt_mid
  have hμK₀_lt_mid : μk K₀ < ENNReal.ofReal rMid := by
    rw [projVolumeReal_def] at h_lt_mid
    rw [← ENNReal.ofReal_toReal hK₀_fin]
    exact (ENNReal.ofReal_lt_ofReal_iff h_mid_pos).mpr h_lt_mid
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ (W₀ : Set (EuclideanSpace ℝ (Fin n))) ∩ cthickening (1 / ((j : ℝ) + 1)) K₀
  have hS_anti : Antitone S := fun i j hij ↦
    inter_subset_inter_right _ (cthickening_mono (by gcongr) K₀)
  have hS_meas : ∀ j, NullMeasurableSet (S j) μk := fun j ↦
    ((W₀.isClosed_of_finiteDimensional).inter isClosed_cthickening).measurableSet.nullMeasurableSet
  have hS0_fin : μk (S 0) ≠ ∞ := by
    have hsub0 : S 0 ⊆ (W₀ : Set _) ∩ Metric.closedBall 0 (R' + 1) := by
      rintro y ⟨hyW, hyT⟩
      refine ⟨hyW, mem_closedBall_zero_iff.mpr ?_⟩
      rw [hK₀_comp.cthickening_eq_biUnion_closedBall (by norm_num : (0 : ℝ) ≤ 1 / ((0 : ℕ) + 1)),
        mem_iUnion₂] at hyT
      obtain ⟨z, ⟨x, hx, rfl⟩, hdist⟩ := hyT
      have hxnorm : ‖P₀.1 x‖ ≤ R' := by
        rw [← hP₀_star]
        exact (Submodule.norm_starProjection_apply_le _ x).trans
          (mem_closedBall_zero_iff.mp (hA_sub hx))
      have h1 : ‖y - P₀.1 x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
      calc ‖y‖ = ‖(y - P₀.1 x) + P₀.1 x‖ := by abel_nf
        _ ≤ ‖y - P₀.1 x‖ + ‖P₀.1 x‖ := norm_add_le _ _
        _ ≤ 1 + R' := add_le_add h1 hxnorm
        _ = R' + 1 := add_comm _ _
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub0)
    rw [EuclideanSpace.euclideanHausdorffMeasure_subspace_inter_closedBall W₀ hW₀_dim
      (by positivity)]
    exact ENNReal.ofReal_ne_top
  have hInter : ⋂ j, S j = K₀ := by
    ext y; simp only [mem_iInter, S, mem_inter_iff]
    refine ⟨fun hy ↦ ?_, fun hy j ↦ ⟨hK₀_sub_W₀ hy, self_subset_cthickening K₀ hy⟩⟩
    have h0 : infEDist y K₀ = 0 := le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      calc infEDist y K₀ ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) := mem_cthickening_iff.mp (hy j).2
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hj.le
        _ = 0 + (ε : ℝ≥0∞) := by rw [zero_add, ENNReal.ofReal_coe_nnreal]) bot_le
    exact hK₀_comp.isClosed.closure_eq ▸ mem_closure_iff_infEDist_zero.mpr h0
  obtain ⟨j, hj⟩ := ((hInter ▸ tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, hS0_fin⟩).eventually
    (gt_mem_nhds hμK₀_lt_mid)).exists
  have hfactor : Tendsto (fun η : ℝ ↦ (1 - η)⁻¹ ^ k * rMid) (𝓝 0) (𝓝 rMid) := by
    simpa using (show ContinuousAt (fun η : ℝ ↦ (1 - η)⁻¹ ^ k * rMid) 0 by
      fun_prop (disch := norm_num)).tendsto
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.tendsto_nhds_nhds.mp hfactor (r - rMid) (sub_pos.mpr h_mid_lt)
  set η : ℝ := min (min (η₁ / 2) (1 / 2)) ((1 / ((j : ℝ) + 1)) / R')
  have hη_pos : 0 < η :=
    lt_min (lt_min (half_pos hη₁_pos) (by norm_num)) (div_pos (by positivity) hR'_pos)
  have hη_lt_one : η < 1 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hη_lt_η₁ : η < η₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hη₁_pos)
  have hη_mul_R' : η * R' ≤ 1 / ((j : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hR'_pos.le).trans
      (by rw [div_mul_cancel₀ _ hR'_pos.ne'])
  have hη_factor : (1 - η)⁻¹ ^ k * rMid < r := by
    have hlt := hη₁ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hη_pos])
    rw [Real.dist_eq] at hlt; linarith [(abs_lt.mp hlt).2]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds P₀ hη_pos) fun P hP ↦ ?_
  have hnorm_lt : ‖P.1 - P₀.1‖ < η := by
    simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hP
  have hP₀P_sub : P₀.1 '' (P.1 '' (A : Set _)) ⊆ S j := by
    rintro y ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨P.1 x, rfl⟩, mem_cthickening_of_dist_le (P₀.1 (P.1 x)) (P₀.1 x) _ K₀ ⟨x, hx, rfl⟩ ?_⟩
    have hidem := (isIdempotentElem_of_mem_projectionGrassmannian P₀.2).eq
    have hP₀P₀ : P₀.1 (P₀.1 x) = P₀.1 x := congr($hidem x)
    calc dist (P₀.1 (P.1 x)) (P₀.1 x)
        = ‖P₀.1 (P.1 x - P₀.1 x)‖ := by rw [dist_eq_norm, map_sub, hP₀P₀]
      _ ≤ ‖(P.1 - P₀.1) x‖ := by rw [← hP₀_star]; exact Submodule.norm_starProjection_apply_le _ _
      _ ≤ ‖P.1 - P₀.1‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * R' := mul_le_mul hnorm_lt.le (mem_closedBall_zero_iff.mp (hA_sub hx))
          (norm_nonneg _) hη_pos.le
      _ ≤ 1 / ((j : ℝ) + 1) := hη_mul_R'
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr hη_lt_one
  have hmeas_le := euclideanHausdorffMeasure_proj_le_of_opNorm_le hη_lt_one hnorm_lt.le
    (s := (A : Set _))
  change projVolumeReal k P.1 A < r
  rw [projVolumeReal_def]
  have hfin_rhs : ENNReal.ofReal ((1 - η)⁻¹ ^ k) * μk (S j) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hS0_fin (measure_mono (hS_anti (Nat.zero_le j))))
  have hle_final : μk (P.1 '' (A : Set _)) ≤ ENNReal.ofReal ((1 - η)⁻¹ ^ k) * μk (S j) :=
    hmeas_le.trans (mul_le_mul_right (measure_mono hP₀P_sub) _)
  calc (μk (P.1 '' (A : Set _))).toReal
      ≤ (ENNReal.ofReal ((1 - η)⁻¹ ^ k) * μk (S j)).toReal :=
        ENNReal.toReal_mono hfin_rhs hle_final
    _ = (1 - η)⁻¹ ^ k * (μk (S j)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr h1mη_pos.le) k)]
    _ ≤ (1 - η)⁻¹ ^ k * rMid :=
        mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal h_mid_pos.le hj.le)
          (pow_nonneg (inv_nonneg.mpr h1mη_pos.le) k)
    _ < r := hη_factor

/-- Borel measurability of `P ↦ projVolumeReal k P.1 A` on `projectionGrassmannian`. -/
theorem measurable_projVolumeReal {n k : ℕ}
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
      projVolumeReal k P.1 A :=
  (upperSemicontinuous_projVolumeReal A).measurable

/-- Integrability of `P ↦ projVolumeReal k P.1 A` against `grassmannianMeasure n k hk`. -/
theorem integrable_projVolumeReal {n k : ℕ} (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Integrable
      (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦ projVolumeReal k P.1 A)
      (grassmannianMeasure n k hk) := by
  obtain ⟨R, hR⟩ := A.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hsub : (A : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 (max R 0) :=
    hR.trans (closedBall_subset_closedBall (le_max_left R 0))
  refine Integrable.of_bound (measurable_projVolumeReal A).aestronglyMeasurable
    (EuclideanSpace.unitBallVolume k * max R 0 ^ k) (Eventually.of_forall fun P ↦ ?_)
  rw [Real.norm_of_nonneg (projVolumeReal_nonneg k P.1 A)]
  exact projVolumeReal_le_of_subset_closedBall P A (le_max_right R 0) hsub

end Projections

section Quermassintegral

/-- The $(n - k)$-th quermassintegral $W_{n-k}(A)$ of a convex body `A` in `ℝ^n`, defined via
Kubota's integral formula
$$W_{n-k}(A) = \frac{\omega_n}{\omega_k} \int_{Gr_{n,k}} \lambda_k(P_H(A)) \, \nu_{n,k}(dH).$$ -/
@[expose] def quermassintegral {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k) *
    ∫ P, projVolumeReal k P.1 A ∂(grassmannianMeasure n k hk)

/-- Definitional unfolding of `PaperLib.ConvexBody.quermassintegral`. -/
theorem quermassintegral_def {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral k hk A =
      (EuclideanSpace.unitBallVolume n / EuclideanSpace.unitBallVolume k) *
        ∫ P, projVolumeReal k P.1 A ∂(grassmannianMeasure n k hk) := rfl

theorem quermassintegral_nonneg {n k : ℕ} (hk : k ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ quermassintegral k hk A := by
  rw [quermassintegral_def]
  exact mul_nonneg (div_nonneg (EuclideanSpace.unitBallVolume_pos n).le
    (EuclideanSpace.unitBallVolume_pos k).le)
    (integral_nonneg fun P ↦ projVolumeReal_nonneg k P.1 A)

theorem quermassintegral_mono {n k : ℕ} (hk : k ≤ n)
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hAB : A ≤ B) :
    quermassintegral k hk A ≤ quermassintegral k hk B := by
  rw [quermassintegral_def, quermassintegral_def]
  refine mul_le_mul_of_nonneg_left
    (integral_mono (integrable_projVolumeReal hk A) (integrable_projVolumeReal hk B)
      fun P ↦ projVolumeReal_mono P hAB)
    (div_nonneg (EuclideanSpace.unitBallVolume_pos n).le (EuclideanSpace.unitBallVolume_pos k).le)

theorem quermassintegral_smul_of_nonneg {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral k hk (c • A) = c ^ k * quermassintegral k hk A := by
  rw [quermassintegral_def, quermassintegral_def]
  simp_rw [projVolumeReal_smul_of_nonneg hk1 _ hc A, integral_const_mul]
  ring

theorem quermassintegral_translate {n k : ℕ} (hk : k ≤ n)
    (z : EuclideanSpace ℝ (Fin n)) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral k hk (singleton z + A) = quermassintegral k hk A := by
  rw [quermassintegral_def, quermassintegral_def]
  simp_rw [projVolumeReal_translate _ z A]

theorem quermassintegral_map_orth {n k : ℕ} (hk : k ≤ n)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral k hk (mapCLM (orthToLinearIsometryEquiv Q).toContinuousLinearMap A) =
      quermassintegral k hk A := by
  rw [quermassintegral_def, quermassintegral_def]
  congr 1
  have hmp := measurePreserving_orthConjProj n k hk Q
  have hcomp :
      ∫ P, projVolumeReal k (orthConjProj Q P).1
          (mapCLM (orthToLinearIsometryEquiv Q).toContinuousLinearMap A)
        ∂(grassmannianMeasure n k hk) =
      ∫ P, projVolumeReal k P.1
          (mapCLM (orthToLinearIsometryEquiv Q).toContinuousLinearMap A)
        ∂(grassmannianMeasure n k hk) := by
    rw [← integral_map (continuous_orthConjProj_right Q).measurable.aemeasurable
        (measurable_projVolumeReal _).aestronglyMeasurable, hmp.map_eq]
  rw [← hcomp]
  congr 1
  funext P
  exact projVolumeReal_orthConjProj Q P A

theorem quermassintegral_map_linearIsometryEquiv {n k : ℕ} (hk : k ≤ n)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral k hk (mapCLM U.toContinuousLinearMap A) = quermassintegral k hk A := by
  obtain ⟨Q, rfl⟩ := orthToLinearIsometryEquiv_surjective n U
  exact quermassintegral_map_orth hk Q A

theorem quermassintegral_closedBall {n k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    quermassintegral k hk (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ hr) =
      EuclideanSpace.unitBallVolume n * r ^ k := by
  rw [quermassintegral_def]
  simp_rw [projVolumeReal_closedBall _ hr]
  rw [integral_const, probReal_univ, one_smul]
  have hωk : EuclideanSpace.unitBallVolume k ≠ 0 := (EuclideanSpace.unitBallVolume_pos k).ne'
  field_simp [hωk]

/-- Every positive-order quermassintegral (`1 ≤ k ≤ n`) vanishes on a singleton convex body. -/
theorem quermassintegral_singleton {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    quermassintegral k hk (singleton x) = 0 := by
  rw [quermassintegral_def]
  simp_rw [projVolumeReal_singleton hk1 _ x]
  simp

/-- Every quermassintegral of a convex body with strictly positive Lebesgue volume is strictly
positive. -/
theorem quermassintegral_pos_of_volume_pos {n k : ℕ} (hk : k ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < quermassintegral k hk A := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_projVolumeReal_of_volume_pos (k := k) hA
  rw [quermassintegral_def]
  refine mul_pos
    (div_pos (EuclideanSpace.unitBallVolume_pos n) (EuclideanSpace.unitBallVolume_pos k)) ?_
  have hint_le : c ≤ ∫ P, projVolumeReal k P.1 A ∂(grassmannianMeasure n k hk) := by
    have hc_eq : c = ∫ _ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k, c
        ∂(grassmannianMeasure n k hk) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hc_eq]
    exact integral_mono (integrable_const c) (integrable_projVolumeReal hk A) hc_le
  exact hc_pos.trans_le hint_le

theorem quermassintegral_top {n : ℕ} (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral n le_rfl A = volume.real (A : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [quermassintegral_def, div_self (EuclideanSpace.unitBallVolume_pos n).ne', one_mul]
  simp_rw [projVolumeReal_top _ A]
  rw [integral_const, probReal_univ, one_smul]

/-- Identification of $W_{n-1}(A)$ with $\omega_n \cdot \mathrm{meanRadius}(A)$ for $n \ge 1$. -/
theorem quermassintegral_one_eq_mul_meanRadius {n : ℕ} (hn : 1 ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral 1 hn A = EuclideanSpace.unitBallVolume n * A.meanRadius := by
  have : NeZero n := ⟨by omega⟩
  let rankOneProj : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      projectionGrassmannian (EuclideanSpace ℝ (Fin n)) 1 := fun θ ↦
    ⟨(Submodule.span ℝ {θ.1}).starProjection, by
      refine starProjection_mem_projectionGrassmannian_iff.mpr ?_
      have hne : θ.1 ≠ 0 := by
        intro h0
        have := mem_sphere_zero_iff_norm.mp θ.2
        simp [h0] at this
      exact finrank_span_singleton hne⟩
  have hrankOne_apply : ∀ (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
      (x : EuclideanSpace ℝ (Fin n)), (rankOneProj θ).1 x = ⟪θ.1, x⟫_ℝ • θ.1 := by
    intro θ x
    have hθ_norm : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hinner_self : ⟪θ.1, θ.1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hθ_norm, one_pow]
    have hmem : ⟪θ.1, x⟫_ℝ • θ.1 ∈ Submodule.span ℝ ({θ.1} : Set (EuclideanSpace ℝ (Fin n))) :=
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton θ.1))
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
    intro y hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change ⟪x - ⟪θ.1, x⟫_ℝ • θ.1, c • θ.1⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      hinner_self, real_inner_comm]
    ring
  have hcont_rankOne : Continuous rankOneProj := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (rankOneProj θ).1) =
        fun θ ↦ ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1 := by
      funext θ; ext x
      simp [hrankOne_apply]
    rw [heq]
    have hbil : Continuous (fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ×
        EuclideanSpace ℝ (Fin n) ↦ ContinuousLinearMap.smulRight p.1 p.2) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n))).continuous
    exact hbil.comp (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk
      continuous_subtype_val)
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
  have hmap_eq : σ.map rankOneProj = grassmannianMeasure n 1 hn := by
    have : IsProbabilityMeasure (σ.map rankOneProj) :=
      (Measure.isProbabilityMeasure_map_iff hcont_rankOne.measurable.aemeasurable).mpr inferInstance
    refine eq_grassmannianMeasure_of_orthInvariant n 1 hn (σ.map rankOneProj) fun Q ↦ ?_
    set U := orthToLinearIsometryEquiv Q
    let fU : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map U fun x hx ↦ by simpa using hx
    have hfU_meas : Measurable fU := U.continuous.measurable.subtype_map _
    have hcomm : orthConjProj Q ∘ rankOneProj = rankOneProj ∘ fU := by
      funext θ
      apply Subtype.ext
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, orthConjProj_apply]
      change U ((rankOneProj θ).1 (U.symm x)) = (rankOneProj (fU θ)).1 x
      rw [hrankOne_apply, hrankOne_apply, map_smul]
      change ⟪θ.1, U.symm x⟫_ℝ • U θ.1 = ⟪U θ.1, x⟫_ℝ • U θ.1
      rw [U.inner_map_eq_flip]
    rw [Measure.map_map (continuous_orthConjProj_right Q).measurable hcont_rankOne.measurable,
      hcomm, ← Measure.map_map hcont_rankOne.measurable hfU_meas]
    congr 1
    exact U.map_uniformSphereMeasure
  rw [quermassintegral_def, EuclideanSpace.unitBallVolume_one, ← hmap_eq,
    integral_map hcont_rankOne.measurable.aemeasurable
      (measurable_projVolumeReal A).aestronglyMeasurable]
  have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      projVolumeReal 1 (rankOneProj θ).1 A =
        A.innerSupportFun θ.1 + A.innerSupportFun (-θ.1) := fun θ ↦
    projVolumeReal_rank_one_eq_width (rankOneProj θ) (mem_sphere_zero_iff_norm.mp θ.2)
      (hrankOne_apply θ) A
  simp_rw [hpt]
  let fNeg : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.neg ℝ
  let gNeg : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map fNeg fun x hx ↦ by simpa using hx
  have hgNeg_cont : Continuous gNeg :=
    Continuous.subtype_mk (fNeg.continuous.comp continuous_subtype_val) _
  have hgNeg_coe : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (gNeg θ).1 = -θ.1 := fun _ ↦ rfl
  have hint_neg : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      A.innerSupportFun (-θ.1)) σ := by
    have hcomp : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ A.innerSupportFun (-θ.1)) =
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ A.innerSupportFun θ.1) ∘ gNeg := rfl
    rw [hcomp]
    exact (A.continuous_innerSupportFun_on_sphere.comp hgNeg_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_neg_eq : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, A.innerSupportFun (-θ.1) ∂σ =
      A.meanRadius := by
    have h1 := integral_map (μ := σ) hgNeg_cont.measurable.aemeasurable
      (f := fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ A.innerSupportFun θ.1)
      A.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
    rw [fNeg.map_uniformSphereMeasure] at h1
    rw [A.meanRadius_def]
    simpa only [hgNeg_coe] using h1.symm
  rw [integral_add A.integrable_innerSupportFun_uniformSphereMeasure hint_neg,
    ← A.meanRadius_def, hint_neg_eq]
  ring

end Quermassintegral

section BaseCaseInequalities

/-! ### Unconditional Base-Case Quermassintegral Inequalities -/

/-- Minkowski additivity of the $(n-1)$-th quermassintegral $W_{n-1}$ (the $k = 1$ case of the
Brunn--Minkowski inequality for quermassintegrals, where equality holds):
$W_{n-1}(A + B) = W_{n-1}(A) + W_{n-1}(B)$. -/
theorem quermassintegral_one_add {n : ℕ} (hn : 1 ≤ n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral 1 hn (A + B) = quermassintegral 1 hn A + quermassintegral 1 hn B := by
  simp only [quermassintegral_one_eq_mul_meanRadius hn]
  have : NeZero n := ⟨by omega⟩
  rw [meanRadius_add, mul_add]

/-- The $k = n$ case of the Brunn--Minkowski inequality for quermassintegrals (ordinary
Brunn--Minkowski inequality for Lebesgue volume):
$W_0(A)^{1/n} + W_0(B)^{1/n} \le W_0(A + B)^{1/n}$. -/
theorem quermassintegral_top_brunnMinkowski {n : ℕ} (hn : 1 ≤ n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegral n le_rfl A ^ (1 / (n : ℝ)) +
      quermassintegral n le_rfl B ^ (1 / (n : ℝ)) ≤
        quermassintegral n le_rfl (A + B) ^ (1 / (n : ℝ)) := by
  simp only [quermassintegral_top, one_div]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hne : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0 := by omega
  have h := TauCeti.volume_real_rpow_add_volume_real_rpow_le hne A.nonempty B.nonempty
    B.isCompact.measurableSet.nullMeasurableSet ((A + B).isCompact.measure_lt_top.ne)
  simpa only [hfin, coe_add] using h

/-- The $(k = n, m = 1)$ case of Alexandrov's inequality (Urysohn's inequality):
$(W_0(K) / \omega_n)^{1/n} \le W_{n-1}(K) / \omega_n = \mathrm{meanRadius}(K)$. -/
theorem quermassintegral_top_urysohn {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (quermassintegral n le_rfl K / EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ)) ≤
      quermassintegral 1 hn K / EuclideanSpace.unitBallVolume n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  rw [quermassintegral_top, quermassintegral_one_eq_mul_meanRadius hn,
    mul_div_cancel_left₀ _ (EuclideanSpace.unitBallVolume_pos n).ne']
  have hury := K.volumeRadius_le_meanRadius
  have hvr : K.volumeRadius =
      (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) /
        EuclideanSpace.unitBallVolume n) ^ (1 / (n : ℝ)) := by
    rw [volumeRadius_def]
    have hball : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
        EuclideanSpace.unitBallVolume n := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_toReal_eq n (R := 1) zero_le_one,
        one_pow, mul_one]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    rw [hball, hfin, one_div]
  rwa [← hvr]

/-- The $k = n$ case of the Milman--Yehudayoff affine quermassintegral identity: for every
convex body $K$ in $\mathbb{R}^n$ ($n \ge 1$) of positive Lebesgue volume,
$\bigl(\int_{\mathrm{Gr}_{n,n}} \lambda_n(P(K))^{-n}\, d\nu_{n,n}(P)\bigr)^{-1/n} = \lambda_n(K)$.
-/
theorem integral_projVolumeReal_top_rpow_neg {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK_pos : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (∫ P, (projVolumeReal n P.1 K) ^ (-(n : ℝ)) ∂(grassmannianMeasure n n le_rfl)) ^
        (-(1 / (n : ℝ))) =
      volume.real (K : Set (EuclideanSpace ℝ (Fin n))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [projVolumeReal_top _ K]
  rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hK_pos.le]
  have hexp : -(n : ℝ) * -(1 / (n : ℝ)) = 1 := by field_simp [hn_ne]
  rw [hexp, Real.rpow_one]

end BaseCaseInequalities

end ConvexBody

end PaperLib
