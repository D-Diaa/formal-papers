module

public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Exact Expected Disk--Square Intersection Area over Squares

This module establishes the exact expected disk--square intersection area identities over
`unitCoordSquare` ($[0, 1]^2$) and `centeredSquare L` ($[-L/2, L/2]^2$):

* **Unit-square overflow integrals**: `EuclideanGeometry.diskRightOverflow` (integral $2/3$ over
  $[0, 1]^2$), `EuclideanGeometry.diskCornerOverflow` (integral $1/8$ over $[0, 1]^2$), and the
  exact unit-disk mean area $\int_{[0, 1]^2} \mathrm{vol}(B(z, 1) \cap [0, 1]^2)\,dz = \pi - 13/6$.
* **Exact rescaled expected disk--square area**: for $0 < r \le L$,
  \[
    L^{-2} \int_{[-L/2, L/2]^2} \mathrm{diskSquareArea}(L, r, z)\,dz
      = \pi r^2 \left(1 - \frac{8}{3\pi}\frac{r}{L} + \frac{1}{2\pi}\frac{r^2}{L^2}\right).
  \]

## Main declarations

* `EuclideanGeometry.diskRightOverflow`, `EuclideanGeometry.diskCornerOverflow`.
* `EuclideanGeometry.setIntegral_diskRightOverflow_unitCoordSquare`,
  `EuclideanGeometry.setIntegral_diskCornerOverflow_unitCoordSquare`,
  `EuclideanGeometry.setIntegral_volume_real_closedBall_inter_unitCoordSquare`.
* `EuclideanGeometry.setIntegral_diskSquareArea_centeredSquare`,
  `EuclideanGeometry.mean_diskSquareArea_centeredSquare`.

## Source correspondence

* Subsection `\label{subsec:eucl-square-disk-area}`:
  - Theorem `\label{thm:eucl-expected-disk-square-area}`:
    `EuclideanGeometry.diskRightOverflow`, `EuclideanGeometry.diskCornerOverflow`,
    `EuclideanGeometry.setIntegral_diskRightOverflow_unitCoordSquare`,
    `EuclideanGeometry.setIntegral_diskCornerOverflow_unitCoordSquare`,
    `EuclideanGeometry.setIntegral_volume_real_closedBall_inter_unitCoordSquare`,
    `EuclideanGeometry.setIntegral_diskSquareArea_centeredSquare`,
    `EuclideanGeometry.mean_diskSquareArea_centeredSquare`.
-/

public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set
open scoped Pointwise

/-! ### Unit-square right and corner disk overflow areas -/

/-- Real-valued area of the unit disk $B(z, 1)$ lying in the right half-plane $\{p_0 \ge 1\}$. -/
noncomputable def diskRightOverflow (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  volume.real (closedBall z 1 ∩ {p | 1 ≤ p 0})

/-- Definitional unfolding of `EuclideanGeometry.diskRightOverflow`. -/
lemma diskRightOverflow_def (z : EuclideanSpace ℝ (Fin 2)) :
    diskRightOverflow z = volume.real (closedBall z 1 ∩ {p | 1 ≤ p 0}) := by
  rfl

/-- `EuclideanGeometry.diskRightOverflow` is nonnegative. -/
lemma diskRightOverflow_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diskRightOverflow z :=
  measureReal_nonneg

/-- Real-valued area of the unit disk $B(z, 1)$ lying in the northeast corner quadrant
$\{p_0 \ge 1, p_1 \ge 1\}$. -/
noncomputable def diskCornerOverflow (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  volume.real (closedBall z 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1})

/-- Definitional unfolding of `EuclideanGeometry.diskCornerOverflow`. -/
lemma diskCornerOverflow_def (z : EuclideanSpace ℝ (Fin 2)) :
    diskCornerOverflow z = volume.real (closedBall z 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) := by
  rfl

/-- `EuclideanGeometry.diskCornerOverflow` is nonnegative. -/
lemma diskCornerOverflow_nonneg (z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ diskCornerOverflow z :=
  measureReal_nonneg

/-- For $z \in [0, 1]^2$, `diskCornerOverflow z` coincides with the area of
$B(z, 1) \cap [1, 2]^2$. -/
lemma diskCornerOverflow_eq_Icc_one_two {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitCoordSquare) :
    diskCornerOverflow z =
      volume.real (closedBall z 1 ∩ {p | p 0 ∈ Icc 1 2 ∧ p 1 ∈ Icc 1 2}) := by
  rw [diskCornerOverflow_def]
  congr 1
  ext p
  simp only [mem_inter_iff, mem_closedBall, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hp, hp0, hp1⟩
    have hsq := dist_sq_eq p z
    have hle : dist p z ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have h0u : p 0 ≤ z 0 + 1 := by nlinarith only [hsq, hle, sq_nonneg (p 1 - z 1)]
    have h1u : p 1 ≤ z 1 + 1 := by nlinarith only [hsq, hle, sq_nonneg (p 0 - z 0)]
    rw [mem_unitCoordSquare_iff] at hz
    exact ⟨hp, ⟨hp0, by linarith [hz.1.2]⟩, ⟨hp1, by linarith [hz.2.2]⟩⟩
  · rintro ⟨hp, ⟨hp0, _⟩, ⟨hp1, _⟩⟩
    exact ⟨hp, hp0, hp1⟩

private lemma volume_closedBall_ne_top' (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    volume (closedBall x r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma measurable_volume_closedBall_inter_enn {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ volume (closedBall x r ∩ A) := by
  let S : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {q | dist q.2 q.1 ≤ r ∧ q.2 ∈ A}
  have hS : MeasurableSet S :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet.inter
      (hA.preimage measurable_snd)
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ volume (closedBall x r ∩ A)) =
      fun x ↦ ∫⁻ y, S.indicator
        (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ENNReal) (x, y) ∂volume := by
    ext x
    have hind : (fun y ↦ S.indicator
          (1 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ENNReal) (x, y)) =
        (closedBall x r ∩ A).indicator (1 : EuclideanSpace ℝ (Fin 2) → ENNReal) := by
      ext y
      by_cases hy : dist y x ≤ r ∧ y ∈ A
      · have h1 : (x, y) ∈ S := hy
        have h2 : y ∈ closedBall x r ∩ A := ⟨mem_closedBall.mpr hy.1, hy.2⟩
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        rfl
      · have h1 : (x, y) ∉ S := hy
        have h2 : y ∉ closedBall x r ∩ A := fun h ↦ hy ⟨mem_closedBall.mp h.1, h.2⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    rw [hind, lintegral_indicator_one (isClosed_closedBall.measurableSet.inter hA)]
  rw [heq]
  exact Measurable.lintegral_prod_right' (measurable_const.indicator hS)

private lemma measurable_volume_closedBall_inter {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ volume.real (closedBall x r ∩ A) :=
  (measurable_volume_closedBall_inter_enn hA r).ennreal_toReal

/-- Measurability of `EuclideanGeometry.diskRightOverflow`. -/
lemma measurable_diskRightOverflow : Measurable diskRightOverflow :=
  measurable_volume_closedBall_inter
    (isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet 1

/-- Measurability of `EuclideanGeometry.diskCornerOverflow`. -/
lemma measurable_diskCornerOverflow : Measurable diskCornerOverflow :=
  measurable_volume_closedBall_inter
    ((isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet 1

private lemma unitCoordSquare_eq_preimage :
    unitCoordSquare = planarMeasurableEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  ext p
  simp [mem_unitCoordSquare_iff]
  tauto

private lemma centeredSquare_eq_preimage (L : ℝ) :
    centeredSquare L =
      planarMeasurableEquiv ⁻¹' (Icc (-L / 2) (L / 2) ×ˢ Icc (-L / 2) (L / 2)) := by
  ext p
  simp [mem_centeredSquare_iff]
  tauto

private lemma setLIntegral_unitCoordSquare_eq_prod (f : EuclideanSpace ℝ (Fin 2) → ENNReal) :
    ∫⁻ z in unitCoordSquare, f z =
      ∫⁻ q, f (planarPoint q.1 q.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  rw [unitCoordSquare_eq_preimage]
  have h := volume_preserving_planarMeasurableEquiv.setLIntegral_comp_preimage_emb
    planarMeasurableEquiv.measurableEmbedding
    (fun q : ℝ × ℝ ↦ f (planarPoint q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  rw [← Measure.prod_restrict] at h
  simpa only [Function.comp_def, planarMeasurableEquiv_apply, planarPoint_eta] using h

private lemma setIntegral_unitCoordSquare_eq_prod (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z in unitCoordSquare, f z =
      ∫ q, f (planarPoint q.1 q.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  rw [unitCoordSquare_eq_preimage]
  have h := volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
    planarMeasurableEquiv.measurableEmbedding
    (fun q : ℝ × ℝ ↦ f (planarPoint q.1 q.2)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  rw [← Measure.prod_restrict] at h
  simpa only [planarMeasurableEquiv_apply, planarPoint_eta] using h

private lemma integral_Icc_sub_div {a r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x in Icc (a - r) a, f ((x - (a - r)) / r) = r * ∫ u in Icc (0 : ℝ) 1, f u := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a - r ≤ a)]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun t : ℝ ↦ f (t / r)) (a - r) (a := a - r) (b := a)
  have h1 : a - r - (a - r) = 0 := by ring
  have h2 : a - (a - r) = r := by ring
  rw [h1, h2] at hcomp
  rw [hcomp]
  have hdiv := intervalIntegral.integral_comp_div f hr.ne' (a := (0 : ℝ)) (b := r)
  rw [zero_div, div_self hr.ne', smul_eq_mul] at hdiv
  rw [hdiv, intervalIntegral.integral_of_le zero_le_one,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma integrableOn_volume_real_closedBall_inter
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) (hB : volume B ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ volume.real (closedBall x r ∩ A))
      B volume := by
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [lt_top_iff_ne_top] using hB⟩
  refine (integrable_const (Real.pi * r ^ 2)).mono'
    (measurable_volume_closedBall_inter hA r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg, ← volume_real_closedBall_fin_two x hr]
  exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' x r)

private lemma setIntegral_toReal_eq_toReal_setLIntegral
    {f : EuclideanSpace ℝ (Fin 2) → ENNReal} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : MeasurableSet S) (hf_fin : ∀ x ∈ S, f x ≠ ⊤)
    (hint : IntegrableOn (fun x ↦ (f x).toReal) S volume) :
    ∫ x in S, (f x).toReal = (∫⁻ x in S, f x).toReal := by
  have h1 : ENNReal.ofReal (∫ x in S, (f x).toReal) = ∫⁻ x in S, f x := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    exact setLIntegral_congr_fun hS fun x hx ↦ ENNReal.ofReal_toReal (hf_fin x hx)
  rw [← h1, ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg))]

private lemma volume_diskRightOverflow_eq_lintegral {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) =
      ∫⁻ u in Icc (1 - x) 1, ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2)) := by
  let T : Set (ℝ × ℝ) := {q | q.1 ∈ Icc (1 - x) 1 ∧ q.1 ^ 2 + q.2 ^ 2 ≤ 1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_le ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
        measurable_const)
  have htr : volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) =
      volume (planarMeasurableEquiv ⁻¹' T) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + planarPoint x y) ⁻¹'
        (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) =
        planarMeasurableEquiv ⁻¹' T := by
      ext p
      simp only [T, mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, mem_Icc,
        planarMeasurableEquiv_apply, PiLp.add_apply, planarPoint_apply_zero]
      have hsq : dist (p + planarPoint x y) (planarPoint x y) ≤ 1 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
        have hd : dist (p + planarPoint x y) (planarPoint x y) = dist p 0 := by
          rw [dist_eq_norm, add_sub_cancel_right, dist_zero_right]
        rw [hd, ← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
        simp
      rw [hsq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by nlinarith [sq_nonneg (p 1)]⟩, h1⟩
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h2, by linarith⟩
    have hm : MeasurableSet (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) :=
      isClosed_closedBall.measurableSet.inter
        (isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet
    rw [← hpre, (measurePreserving_add_right volume (planarPoint x y)).measure_preimage
      hm.nullMeasurableSet]
  rw [htr, volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  have hsec : ∀ u : ℝ, volume (Prod.mk u ⁻¹' T) =
      (Icc (1 - x) 1).indicator (fun u ↦ ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2))) u := by
    intro u
    by_cases hu : u ∈ Icc (1 - x) 1
    · rw [Set.indicator_of_mem hu]
      have hnn : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hx.1, hx.2]
      have heq : Prod.mk u ⁻¹' T =
          Icc (-Real.sqrt (1 - u ^ 2)) (Real.sqrt (1 - u ^ 2)) := by
        ext v
        simp only [mem_preimage, T, mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨_, hle⟩
          have habs : |v| ≤ Real.sqrt (1 - u ^ 2) := by
            rw [Real.le_sqrt (abs_nonneg v) hnn, sq_abs]
            linarith
          exact abs_le.mp habs
        · intro hv
          have habs : |v| ≤ Real.sqrt (1 - u ^ 2) := abs_le.mpr hv
          rw [Real.le_sqrt (abs_nonneg v) hnn, sq_abs] at habs
          exact ⟨hu, by linarith⟩
      rw [heq, Real.volume_Icc]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hu]
      have heq : Prod.mk u ⁻¹' T = ∅ := by
        ext v
        simp only [mem_preimage, T, mem_ofPred_eq, hu, false_and, mem_empty_iff_false]
      rw [heq, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc]

/-- Exact integral of `diskRightOverflow` over the unit square $[0, 1]^2$:
$\int_{[0, 1]^2} f(z)\,dz = \frac{2}{3}$. -/
theorem setIntegral_diskRightOverflow_unitCoordSquare :
    ∫ z in unitCoordSquare, diskRightOverflow z = 2 / 3 := by
  have hH_meas : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0}) :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet
  have hint : IntegrableOn diskRightOverflow unitCoordSquare volume :=
    integrableOn_volume_real_closedBall_inter hH_meas
      (by rw [volume_unitCoordSquare]; exact ENNReal.one_ne_top) zero_le_one
  have hmeas_enn := measurable_volume_closedBall_inter_enn hH_meas 1
  have htoReal : ∫ z in unitCoordSquare, diskRightOverflow z =
      (∫⁻ z in unitCoordSquare, volume (closedBall z 1 ∩ {p | 1 ≤ p 0})).toReal :=
    setIntegral_toReal_eq_toReal_setLIntegral measurableSet_unitCoordSquare
      (fun z _ ↦ ne_top_of_le_ne_top (volume_closedBall_ne_top' z 1)
        (measure_mono inter_subset_left)) hint
  rw [htoReal]
  have hlint : ∫⁻ z in unitCoordSquare, volume (closedBall z 1 ∩ {p | 1 ≤ p 0}) =
      ENNReal.ofReal (2 / 3) := by
    rw [setLIntegral_unitCoordSquare_eq_prod,
      lintegral_prod (fun q : ℝ × ℝ ↦ volume (closedBall (planarPoint q.1 q.2) 1 ∩ {p | 1 ≤ p 0}))
        (hmeas_enn.comp measurable_planarPoint).aemeasurable]
    have hinner : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫⁻ y in Icc (0 : ℝ) 1,
            volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0})) =
          ∫⁻ u in Icc (1 - x) 1, ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2)) := by
      intro x hx
      rw [setLIntegral_congr_fun measurableSet_Icc
        fun y _ ↦ volume_diskRightOverflow_eq_lintegral hx,
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      simp
    rw [setLIntegral_congr_fun measurableSet_Icc hinner]
    let g : ℝ → ℝ → ENNReal := fun x u ↦
      if 1 - x ≤ u then ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2)) else 0
    have hg_meas : Measurable (Function.uncurry g) := by
      have hset : MeasurableSet {q : ℝ × ℝ | 1 - q.1 ≤ q.2} :=
        measurableSet_le (measurable_const.sub measurable_fst) measurable_snd
      exact Measurable.ite hset
        (ENNReal.measurable_ofReal.comp
          (measurable_const.mul
            (Real.continuous_sqrt.measurable.comp
              (measurable_const.sub (measurable_snd.pow_const 2)))))
        measurable_const
    have hrew : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫⁻ u in Icc (1 - x) 1, ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2))) =
          ∫⁻ u in Icc (0 : ℝ) 1, g x u := by
      intro x hx
      have hsub : Icc (1 - x) 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (by linarith [hx.2])
      rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        by_cases hxu : 1 - x ≤ u
        · have hmem : u ∈ Icc (1 - x) 1 := ⟨hxu, hu.2⟩
          rw [Set.indicator_of_mem hmem]
          simp only [g, hxu, ↓reduceIte]
        · have hnot : u ∉ Icc (1 - x) 1 := fun h ↦ hxu h.1
          rw [Set.indicator_of_notMem hnot]
          simp only [g, hxu, ↓reduceIte]
      · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h ↦ hu (hsub h))]
    rw [setLIntegral_congr_fun measurableSet_Icc hrew,
      lintegral_lintegral_swap hg_meas.aemeasurable]
    have hswap : ∀ u ∈ Icc (0 : ℝ) 1,
        (∫⁻ x in Icc (0 : ℝ) 1, g x u) =
          ENNReal.ofReal (2 * u * Real.sqrt (1 - u ^ 2)) := by
      intro u hu
      have hind : ∀ x ∈ Icc (0 : ℝ) 1, g x u =
          (Icc (1 - u) 1).indicator (fun _ ↦ ENNReal.ofReal (2 * Real.sqrt (1 - u ^ 2))) x := by
        intro x hx
        by_cases hxu : 1 - x ≤ u
        · have hmem : x ∈ Icc (1 - u) 1 := ⟨by linarith, hx.2⟩
          rw [Set.indicator_of_mem hmem]
          simp only [g, hxu, ↓reduceIte]
        · have hnot : x ∉ Icc (1 - u) 1 := fun h ↦ hxu (by linarith [h.1])
          rw [Set.indicator_of_notMem hnot]
          simp only [g, hxu, ↓reduceIte]
      rw [setLIntegral_congr_fun measurableSet_Icc hind,
        setLIntegral_indicator measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_left (by linarith [hu.2])),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [setLIntegral_congr_fun measurableSet_Icc hswap]
    have hf_cont : Continuous (fun u : ℝ ↦ 2 * u * Real.sqrt (1 - u ^ 2)) :=
      (continuous_const.mul continuous_id).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    have hf_nn : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ 2 * u * Real.sqrt (1 - u ^ 2) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun u hu ↦
        mul_nonneg (by linarith [hu.1]) (Real.sqrt_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc hf_nn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    let F : ℝ → ℝ := fun u ↦ -(2 / 3) * (1 - u ^ 2) * Real.sqrt (1 - u ^ 2)
    have hF_cont : ContinuousOn F (Icc 0 1) :=
      ((continuous_const.mul (continuous_const.sub (continuous_pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))).continuousOn
    have hF_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (2 * u * Real.sqrt (1 - u ^ 2)) u := by
      intro u hu
      have hpos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have h1 : HasDerivAt (fun t ↦ 1 - t ^ 2) (-2 * u) u := by
        have := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_pow 2 u)
        convert this using 1
        ring
      have h2 : HasDerivAt (fun t ↦ Real.sqrt (1 - t ^ 2))
          (-u / Real.sqrt (1 - u ^ 2)) u := by
        have h := h1.sqrt hpos.ne'
        convert h using 1
        field_simp
      have h3 := (h1.const_mul (-(2 / 3))).mul h2
      convert h3 using 1
      have hsq : Real.sqrt (1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hpos.le
      have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
      field_simp
      rw [hsq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv
      (hf_cont.intervalIntegrable 0 1)]
    norm_num [F]
  rw [hlint, ENNReal.toReal_ofReal (by norm_num)]

private lemma volume_unitTriangle (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∫⁻ v₁ in Icc (0 : ℝ) 1,
        volume ({v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ v₁ + v₂ ≤ c})) =
      ENNReal.ofReal (c ^ 2 / 2) := by
  have hsec : ∀ v₁ ∈ Icc (0 : ℝ) 1,
      volume ({v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ v₁ + v₂ ≤ c}) =
        (Icc 0 c).indicator (fun v₁ ↦ ENNReal.ofReal (c - v₁)) v₁ := by
    intro v₁ hv₁
    by_cases hvc : v₁ ∈ Icc 0 c
    · rw [Set.indicator_of_mem hvc]
      have heq : {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ v₁ + v₂ ≤ c} = Icc 0 (c - v₁) := by
        ext v₂
        simp only [mem_ofPred_eq, mem_Icc]
        constructor
        · rintro ⟨⟨h0, _⟩, hsum⟩
          exact ⟨h0, by linarith⟩
        · rintro ⟨h0, hle⟩
          exact ⟨⟨h0, by linarith [hv₁.1, hc1]⟩, by linarith⟩
      rw [heq, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hvc]
      have hgt : c < v₁ := not_le.mp fun hle ↦ hvc ⟨hv₁.1, hle⟩
      have heq : {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ v₁ + v₂ ≤ c} = ∅ := by
        ext v₂
        simp only [mem_ofPred_eq, mem_Icc, mem_empty_iff_false, iff_false]
        rintro ⟨⟨h0, _⟩, hsum⟩
        linarith
      rw [heq, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Icc hsec, setLIntegral_indicator measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc_right hc1)]
  have hf_cont : Continuous (fun v₁ : ℝ ↦ c - v₁) := continuous_const.sub continuous_id
  have hf_nn : ∀ᵐ v₁ ∂volume.restrict (Icc 0 c), 0 ≤ c - v₁ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun v₁ hv₁ ↦ by linarith [hv₁.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc hf_nn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc0]
  congr 1
  have hderiv : ∀ t ∈ uIcc 0 c, HasDerivAt (fun x ↦ c * x - x ^ 2 / 2) (c - t) t := by
    intro t _
    have h1 : HasDerivAt (fun x ↦ c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
    have h2 : HasDerivAt (fun x ↦ x ^ 2 / 2) t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 c)]
  ring

/-- Exact integral of `diskCornerOverflow` over the unit square $[0, 1]^2$:
$\int_{[0, 1]^2} g(z)\,dz = \frac{1}{8}$. -/
theorem setIntegral_diskCornerOverflow_unitCoordSquare :
    ∫ z in unitCoordSquare, diskCornerOverflow z = 1 / 8 := by
  have hQ_meas : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | 1 ≤ p 0 ∧ 1 ≤ p 1}) :=
    (isClosed_le continuous_const
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet.inter
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).measurableSet
  have hint : IntegrableOn diskCornerOverflow unitCoordSquare volume :=
    integrableOn_volume_real_closedBall_inter hQ_meas
      (by rw [volume_unitCoordSquare]; exact ENNReal.one_ne_top) zero_le_one
  have hmeas_enn := measurable_volume_closedBall_inter_enn hQ_meas 1
  have htoReal : ∫ z in unitCoordSquare, diskCornerOverflow z =
      (∫⁻ z in unitCoordSquare, volume (closedBall z 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1})).toReal :=
    setIntegral_toReal_eq_toReal_setLIntegral measurableSet_unitCoordSquare
      (fun z _ ↦ ne_top_of_le_ne_top (volume_closedBall_ne_top' z 1)
        (measure_mono inter_subset_left)) hint
  rw [htoReal]
  have hlint : ∫⁻ z in unitCoordSquare, volume (closedBall z 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) =
      ENNReal.ofReal (1 / 8) := by
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) =
          ∫⁻ u₂ in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1} := by
      intro x hx y hy
      let T : Set (ℝ × ℝ) :=
        {q | q.1 ∈ Icc 0 1 ∧ q.2 ∈ Icc 0 1 ∧ ((1 - x) + q.1) ^ 2 + ((1 - y) + q.2) ^ 2 ≤ 1}
      have hT_meas : MeasurableSet T :=
        (measurableSet_Icc.preimage measurable_fst).inter
          ((measurableSet_Icc.preimage measurable_snd).inter
            (measurableSet_le
              ((((measurable_const.add measurable_fst).pow_const 2).add
                ((measurable_const.add measurable_snd).pow_const 2)))
              measurable_const))
      have htr : volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) =
          volume (planarMeasurableEquiv ⁻¹' T) := by
        have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + planarPoint 1 1) ⁻¹'
            (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) =
            planarMeasurableEquiv ⁻¹' T := by
          ext p
          simp only [T, mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, mem_Icc,
            planarMeasurableEquiv_apply, PiLp.add_apply, planarPoint_apply_zero,
            planarPoint_apply_one]
          have hsq : dist (p + planarPoint 1 1) (planarPoint x y) ≤ 1 ↔
              ((1 - x) + p 0) ^ 2 + ((1 - y) + p 1) ^ 2 ≤ 1 := by
            rw [← sq_le_sq₀ dist_nonneg zero_le_one, dist_sq_eq]
            simp only [PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one, one_pow]
            ring_nf
          rw [hsq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hp0 : 0 ≤ p 0 := by linarith
            have hp1 : 0 ≤ p 1 := by linarith
            have hu1 : 0 ≤ 1 - x := by linarith [hx.2]
            have hv1 : 0 ≤ 1 - y := by linarith [hy.2]
            exact ⟨⟨hp0, by nlinarith⟩, ⟨hp1, by nlinarith⟩, h1⟩
          · rintro ⟨⟨h0, _⟩, ⟨h1, _⟩, hsq'⟩
            exact ⟨hsq', by linarith, by linarith⟩
        rw [← hpre, (measurePreserving_add_right volume (planarPoint 1 1)).measure_preimage
          (isClosed_closedBall.measurableSet.inter hQ_meas).nullMeasurableSet]
      rw [htr, volume_preserving_planarMeasurableEquiv.measure_preimage hT_meas.nullMeasurableSet,
        Measure.prod_apply hT_meas]
      have hsec : ∀ u₂ : ℝ, volume (Prod.mk u₂ ⁻¹' T) =
          (Icc 0 1).indicator
            (fun u₂ ↦ volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧
              ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1}) u₂ := by
        intro u₂
        by_cases hu : u₂ ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hu]
          congr 1
          ext v₂
          simp only [mem_preimage, T, mem_ofPred_eq, hu, true_and]
        · rw [Set.indicator_of_notMem hu]
          have heq : Prod.mk u₂ ⁻¹' T = ∅ := by
            ext v₂
            simp only [mem_preimage, T, mem_ofPred_eq, hu, false_and, mem_empty_iff_false]
          rw [heq, measure_empty]
      simp_rw [hsec]
      rw [lintegral_indicator measurableSet_Icc]
    rw [setLIntegral_unitCoordSquare_eq_prod,
      lintegral_prod
        (fun q : ℝ × ℝ ↦ volume (closedBall (planarPoint q.1 q.2) 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}))
        (hmeas_enn.comp measurable_planarPoint).aemeasurable]
    have hrew_xy : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫⁻ y in Icc (0 : ℝ) 1,
            volume (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1})) =
          ∫⁻ u₂ in Icc (0 : ℝ) 1, ∫⁻ y in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1} := by
      intro x hx
      rw [setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ hpt x hx y hy]
      let K : ℝ × ℝ → ENNReal := fun q ↦
        volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + q.2) ^ 2 + ((1 - q.1) + v₂) ^ 2 ≤ 1}
      have hK_meas : Measurable K := by
        let E : Set ((ℝ × ℝ) × ℝ) :=
          {r | r.2 ∈ Icc 0 1 ∧ ((1 - x) + r.1.2) ^ 2 + ((1 - r.1.1) + r.2) ^ 2 ≤ 1}
        have hE : MeasurableSet E :=
          (measurableSet_Icc.preimage measurable_snd).inter
            (measurableSet_le
              ((((measurable_const.add (measurable_snd.comp measurable_fst)).pow_const 2).add
                (((measurable_const.sub (measurable_fst.comp measurable_fst)).add
                  measurable_snd).pow_const 2)))
              measurable_const)
        have hKe : K = fun q ↦ ∫⁻ v₂, E.indicator (1 : (ℝ × ℝ) × ℝ → ENNReal) (q, v₂) ∂volume := by
          ext q
          have hind : (fun v₂ ↦ E.indicator (1 : (ℝ × ℝ) × ℝ → ENNReal) (q, v₂)) =
              {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + q.2) ^ 2 + ((1 - q.1) + v₂) ^ 2 ≤ 1}.indicator
                (1 : ℝ → ENNReal) := by
            ext v₂
            by_cases hv : v₂ ∈ Icc 0 1 ∧ ((1 - x) + q.2) ^ 2 + ((1 - q.1) + v₂) ^ 2 ≤ 1
            · rw [Set.indicator_of_mem (show (q, v₂) ∈ E from hv),
                Set.indicator_of_mem (show v₂ ∈ _ from hv)]
              rfl
            · rw [Set.indicator_of_notMem (show (q, v₂) ∉ E from hv),
                Set.indicator_of_notMem (show v₂ ∉ _ from hv)]
          have hsec_m : MeasurableSet
              {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + q.2) ^ 2 + ((1 - q.1) + v₂) ^ 2 ≤ 1} :=
            measurableSet_Icc.inter
              (measurableSet_le
                (measurable_const.add ((measurable_const.add measurable_id).pow_const 2))
                measurable_const)
          rw [hind, lintegral_indicator_one hsec_m]
        rw [hKe]
        exact Measurable.lintegral_prod_right' (measurable_const.indicator hE)
      exact lintegral_lintegral_swap hK_meas.aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Icc hrew_xy]
    have hinner_y : ∀ x ∈ Icc (0 : ℝ) 1, ∀ u₂ ∈ Icc (0 : ℝ) 1,
        (∫⁻ y in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1}) =
          if (1 - x) + u₂ ≤ 1 then ENNReal.ofReal ((1 - ((1 - x) + u₂) ^ 2) / 2) else 0 := by
      intro x hx u₂ hu₂
      have hmp_sub : MeasurePreserving (fun y : ℝ ↦ 1 - y) volume volume := by
        have : (fun y : ℝ ↦ 1 - y) = (fun t ↦ t + 1) ∘ (fun y ↦ -y) := by ext y; dsimp; ring
        rw [this]
        exact (measurePreserving_add_right volume (1 : ℝ)).comp
          (Measure.measurePreserving_neg volume)
      have hpre_Icc : (fun y : ℝ ↦ 1 - y) ⁻¹' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
        ext y; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;>
          exact ⟨by linarith, by linarith⟩
      have hchg : (∫⁻ y in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1}) =
          ∫⁻ v₁ in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + (v₁ + v₂) ^ 2 ≤ 1} := by
        simpa only [hpre_Icc] using hmp_sub.setLIntegral_comp_preimage_emb
          ((MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding)
          (fun v₁ ↦ volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + (v₁ + v₂) ^ 2 ≤ 1})
          (Icc (0 : ℝ) 1)
      rw [hchg]
      set w := (1 - x) + u₂ with hw_def
      have hw_nn : 0 ≤ w := by linarith [hx.2, hu₂.1]
      split_ifs with hw1
      · set c := Real.sqrt (1 - w ^ 2)
        have hc0 : 0 ≤ c := Real.sqrt_nonneg _
        have hc1 : c ≤ 1 := by
          rw [Real.sqrt_le_one]
          nlinarith
        have hcongr : ∀ v₁ ∈ Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ w ^ 2 + (v₁ + v₂) ^ 2 ≤ 1} =
              volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ v₁ + v₂ ≤ c} := by
          intro v₁ hv₁
          congr 1
          ext v₂
          simp only [mem_ofPred_eq, mem_Icc]
          refine and_congr_right fun hv₂ ↦ ?_
          rw [Real.le_sqrt (by linarith [hv₁.1, hv₂.1]) (by nlinarith)]
          constructor <;> intro h <;> linarith
        rw [setLIntegral_congr_fun measurableSet_Icc hcongr, volume_unitTriangle c hc0 hc1,
          Real.sq_sqrt (by nlinarith)]
      · push Not at hw1
        have hzero : ∀ v₁ ∈ Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ w ^ 2 + (v₁ + v₂) ^ 2 ≤ 1} = 0 := by
          intro v₁ _
          have heq : {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ w ^ 2 + (v₁ + v₂) ^ 2 ≤ 1} = ∅ := by
            ext v₂
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨_, hle⟩
            nlinarith [sq_nonneg (v₁ + v₂)]
          rw [heq, measure_empty]
        rw [setLIntegral_congr_fun measurableSet_Icc hzero, lintegral_zero]
    have houter : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫⁻ u₂ in Icc (0 : ℝ) 1, ∫⁻ y in Icc (0 : ℝ) 1,
            volume {v₂ : ℝ | v₂ ∈ Icc 0 1 ∧ ((1 - x) + u₂) ^ 2 + ((1 - y) + v₂) ^ 2 ≤ 1}) =
          ENNReal.ofReal (1 / 3 - (1 - x) / 2 + (1 - x) ^ 3 / 6) := by
      intro x hx
      rw [setLIntegral_congr_fun measurableSet_Icc (hinner_y x hx)]
      have hind : ∀ u₂ ∈ Icc (0 : ℝ) 1,
          (if (1 - x) + u₂ ≤ 1 then ENNReal.ofReal ((1 - ((1 - x) + u₂) ^ 2) / 2) else 0) =
            (Icc 0 x).indicator (fun u₂ ↦ ENNReal.ofReal ((1 - ((1 - x) + u₂) ^ 2) / 2)) u₂ := by
        intro u₂ hu₂
        by_cases hle : (1 - x) + u₂ ≤ 1
        · rw [Set.indicator_of_mem (show u₂ ∈ Icc 0 x from ⟨hu₂.1, by linarith⟩)]
          simp only [hle, ↓reduceIte]
        · rw [Set.indicator_of_notMem fun h ↦ hle (by linarith [h.2])]
          simp only [hle, ↓reduceIte]
      rw [setLIntegral_congr_fun measurableSet_Icc hind, setLIntegral_indicator measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right hx.2)]
      have hf_cont : Continuous (fun u₂ : ℝ ↦ (1 - ((1 - x) + u₂) ^ 2) / 2) :=
        (continuous_const.sub ((continuous_const.add continuous_id).pow 2)).div_const 2
      have hf_nn : ∀ᵐ u₂ ∂volume.restrict (Icc 0 x),
          0 ≤ (1 - ((1 - x) + u₂) ^ 2) / 2 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall fun u₂ hu₂ ↦ by
          have : 0 ≤ (1 - x) + u₂ := by linarith [hx.2, hu₂.1]
          have : (1 - x) + u₂ ≤ 1 := by linarith [hu₂.2]
          nlinarith
      rw [← ofReal_integral_eq_lintegral_ofReal hf_cont.integrableOn_Icc hf_nn,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx.1]
      congr 1
      have hderiv : ∀ t ∈ uIcc 0 x,
          HasDerivAt (fun u ↦ (((1 - x) + u) - ((1 - x) + u) ^ 3 / 3) / 2)
            ((1 - ((1 - x) + t) ^ 2) / 2) t := by
        intro t _
        have hlin : HasDerivAt (fun u ↦ (1 - x) + u) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 - x)
        have hcube : HasDerivAt (fun u ↦ ((1 - x) + u) ^ 3 / 3) (((1 - x) + t) ^ 2) t := by
          have h := (hlin.pow 3).div_const 3
          convert h using 1
          ring
        exact (hlin.sub hcube).div_const 2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hf_cont.intervalIntegrable 0 x)]
      ring
    rw [setLIntegral_congr_fun measurableSet_Icc houter]
    have hg_cont : Continuous (fun x : ℝ ↦ 1 / 3 - (1 - x) / 2 + (1 - x) ^ 3 / 6) :=
      (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)).add
        (((continuous_const.sub continuous_id).pow 3).div_const 6)
    have hg_nn : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
        0 ≤ 1 / 3 - (1 - x) / 2 + (1 - x) ^ 3 / 6 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun x hx ↦ by
        have hfact : 1 / 3 - (1 - x) / 2 + (1 - x) ^ 3 / 6 = x ^ 2 * (3 - x) / 6 := by ring
        rw [hfact]
        nlinarith [sq_nonneg x, hx.2]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc hg_nn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x ↦ x / 3 + (1 - x) ^ 2 / 4 - (1 - x) ^ 4 / 24)
          (1 / 3 - (1 - t) / 2 + (1 - t) ^ 3 / 6) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h1 : HasDerivAt (fun x ↦ x / 3) (1 / 3) t := by
        simpa using (hasDerivAt_id t).div_const 3
      have h2 : HasDerivAt (fun x ↦ (1 - x) ^ 2 / 4) (-(1 - t) / 2) t := by
        have h := (hlin.pow 2).div_const 4
        convert h using 1
        ring
      have h3 : HasDerivAt (fun x ↦ (1 - x) ^ 4 / 24) (-((1 - t) ^ 3 / 6)) t := by
        have h := (hlin.pow 4).div_const 24
        convert h using 1
        ring
      have h := (h1.add h2).sub h3
      convert h using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 1)]
    norm_num
  rw [hlint, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Exact expected disk--square area on `centeredSquare L` and `unitCoordSquare` -/

private lemma volume_real_disk_inter_centeredSquare_inclExcl {L r : ℝ} (hL : 0 < L) (hr : 0 ≤ r)
    (z : EuclideanSpace ℝ (Fin 2)) :
    diskSquareArea L r z =
      Real.pi * r ^ 2 -
        (volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) +
         volume.real (closedBall z r ∩ {p | L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | p 1 < -L / 2})) +
        (volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ p 1 < -L / 2})) := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) := closedBall z r ∩ {p | L / 2 < p 0}
  let Le : Set (EuclideanSpace ℝ (Fin 2)) := closedBall z r ∩ {p | p 0 < -L / 2}
  let T : Set (EuclideanSpace ℝ (Fin 2)) := closedBall z r ∩ {p | L / 2 < p 1}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := closedBall z r ∩ {p | p 1 < -L / 2}
  have hfin : volume (closedBall z r) ≠ ⊤ := volume_closedBall_ne_top' z r
  have hRm : MeasurableSet R := isClosed_closedBall.measurableSet.inter
    (measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable)
  have hLm : MeasurableSet Le := isClosed_closedBall.measurableSet.inter
    (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const)
  have hTm : MeasurableSet T := isClosed_closedBall.measurableSet.inter
    (measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)
  have hBm : MeasurableSet B := isClosed_closedBall.measurableSet.inter
    (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurable_const)
  have hRL_disj : Disjoint R Le := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    have : L / 2 < p 0 := h1.2
    have : p 0 < -L / 2 := h2.2
    linarith
  have hTB_disj : Disjoint T B := Set.disjoint_left.mpr fun p h1 h2 ↦ by
    have : L / 2 < p 1 := h1.2
    have : p 1 < -L / 2 := h2.2
    linarith
  have hpart : (closedBall z r ∩ centeredSquare L) ∪ ((R ∪ Le) ∪ (T ∪ B)) = closedBall z r := by
    ext p
    simp only [R, Le, T, B, mem_union, mem_inter_iff, mem_centeredSquare_iff, mem_Icc,
      mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩))) <;> exact h
    · intro hp
      by_cases h0 : -L / 2 ≤ p 0 ∧ p 0 ≤ L / 2
      · by_cases h1 : -L / 2 ≤ p 1 ∧ p 1 ≤ L / 2
        · exact Or.inl ⟨hp, h0, h1⟩
        · refine Or.inr (Or.inr ?_)
          by_cases h1l : p 1 < -L / 2
          · exact Or.inr ⟨hp, h1l⟩
          · exact Or.inl ⟨hp, not_le.mp fun hle ↦ h1 ⟨not_lt.mp h1l, hle⟩⟩
      · refine Or.inr (Or.inl ?_)
        by_cases h0l : p 0 < -L / 2
        · exact Or.inr ⟨hp, h0l⟩
        · exact Or.inl ⟨hp, not_le.mp fun hle ↦ h0 ⟨not_lt.mp h0l, hle⟩⟩
  have hdisj_in : Disjoint (closedBall z r ∩ centeredSquare L) ((R ∪ Le) ∪ (T ∪ B)) :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ by
      have hsq := mem_centeredSquare_iff.mp h1.2
      rcases h2 with (h | h) | (h | h)
      · linarith [hsq.1.2, mem_ofPred_eq.mp h.2]
      · linarith [hsq.1.1, mem_ofPred_eq.mp h.2]
      · linarith [hsq.2.2, mem_ofPred_eq.mp h.2]
      · linarith [hsq.2.1, mem_ofPred_eq.mp h.2]
  have h_fin_sub : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), U ⊆ closedBall z r → volume U ≠ ⊤ :=
    fun U hU ↦ ne_top_of_le_ne_top hfin (measure_mono hU)
  have htotal : diskSquareArea L r z + volume.real ((R ∪ Le) ∪ (T ∪ B)) = Real.pi * r ^ 2 := by
    rw [diskSquareArea_def, ← measureReal_union hdisj_in ((hRm.union hLm).union (hTm.union hBm))
        (h_fin_sub _ inter_subset_left)
        (h_fin_sub _ (union_subset (union_subset inter_subset_left inter_subset_left)
          (union_subset inter_subset_left inter_subset_left))),
      hpart, volume_real_closedBall_fin_two z hr]
  have hRL : volume.real (R ∪ Le) = volume.real R + volume.real Le :=
    measureReal_union hRL_disj hLm (h_fin_sub _ inter_subset_left) (h_fin_sub _ inter_subset_left)
  have hTB : volume.real (T ∪ B) = volume.real T + volume.real B :=
    measureReal_union hTB_disj hBm (h_fin_sub _ inter_subset_left) (h_fin_sub _ inter_subset_left)
  have hIE : volume.real ((R ∪ Le) ∪ (T ∪ B)) + volume.real ((R ∪ Le) ∩ (T ∪ B)) =
      volume.real (R ∪ Le) + volume.real (T ∪ B) :=
    measureReal_union_add_inter (hTm.union hBm)
      (h_fin_sub _ (union_subset inter_subset_left inter_subset_left))
      (h_fin_sub _ (union_subset inter_subset_left inter_subset_left))
  have hinter_eq : (R ∪ Le) ∩ (T ∪ B) = ((R ∩ T) ∪ (R ∩ B)) ∪ ((Le ∩ T) ∪ (Le ∩ B)) := by
    ext p
    simp only [mem_inter_iff, mem_union]
    tauto
  have hRT_RB : Disjoint (R ∩ T) (R ∩ B) := hTB_disj.mono inter_subset_right inter_subset_right
  have hLT_LB : Disjoint (Le ∩ T) (Le ∩ B) := hTB_disj.mono inter_subset_right inter_subset_right
  have hR_L_inter : Disjoint ((R ∩ T) ∪ (R ∩ B)) ((Le ∩ T) ∪ (Le ∩ B)) :=
    hRL_disj.mono (union_subset inter_subset_left inter_subset_left)
      (union_subset inter_subset_left inter_subset_left)
  have hinter_vol : volume.real ((R ∪ Le) ∩ (T ∪ B)) =
      volume.real (R ∩ T) + volume.real (R ∩ B) + volume.real (Le ∩ T) + volume.real (Le ∩ B) := by
    rw [hinter_eq,
      measureReal_union hR_L_inter ((hLm.inter hTm).union (hLm.inter hBm))
        (h_fin_sub _ (union_subset (inter_subset_left.trans inter_subset_left)
          (inter_subset_left.trans inter_subset_left)))
        (h_fin_sub _ (union_subset (inter_subset_left.trans inter_subset_left)
          (inter_subset_left.trans inter_subset_left))),
      measureReal_union hRT_RB (hRm.inter hBm)
        (h_fin_sub _ (inter_subset_left.trans inter_subset_left))
        (h_fin_sub _ (inter_subset_left.trans inter_subset_left)),
      measureReal_union hLT_LB (hLm.inter hBm)
        (h_fin_sub _ (inter_subset_left.trans inter_subset_left))
        (h_fin_sub _ (inter_subset_left.trans inter_subset_left))]
    ring
  have hRT : R ∩ T = closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1} := by
    ext p; simp [R, T]; tauto
  have hRB : R ∩ B = closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2} := by
    ext p; simp [R, B]; tauto
  have hLT : Le ∩ T = closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1} := by
    ext p; simp [Le, T]; tauto
  have hLB : Le ∩ B = closedBall z r ∩ {p | p 0 < -L / 2 ∧ p 1 < -L / 2} := by
    ext p; simp [Le, B]; tauto
  rw [hRT, hRB, hLT, hLB] at hinter_vol
  linarith [htotal, hRL, hTB, hIE, hinter_vol]

private lemma volume_real_smul_planar {r : ℝ} (hr : 0 ≤ r)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    volume.real (r • s) = r ^ 2 * volume.real s := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

private lemma volume_real_closedBall_inter_halfPlane_scaled {L r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin 2)) :
    volume.real (closedBall z r ∩ {p | L / 2 < p 0}) =
      r ^ 2 * diskRightOverflow (planarPoint ((z 0 - (L / 2 - r)) / r) 0) := by
  have hopen_eq : volume (closedBall z r ∩ {p | L / 2 < p 0}) =
      volume (closedBall z r ∩ {p | L / 2 ≤ p 0}) := by
    refine le_antisymm (measure_mono fun p hp ↦ ⟨hp.1, (mem_ofPred_eq.mp hp.2).le⟩) ?_
    calc volume (closedBall z r ∩ {p | L / 2 ≤ p 0})
        ≤ volume ((closedBall z r ∩ {p | L / 2 < p 0}) ∪ {p | p 0 = L / 2}) :=
          measure_mono fun p ⟨h1, h2⟩ ↦ (lt_or_eq_of_le h2).elim (fun h ↦ Or.inl ⟨h1, h⟩)
            (fun h ↦ Or.inr h.symm)
      _ ≤ volume (closedBall z r ∩ {p | L / 2 < p 0}) +
            volume {p : EuclideanSpace ℝ (Fin 2) | p 0 = L / 2} :=
          measure_union_le _ _
      _ = volume (closedBall z r ∩ {p | L / 2 < p 0}) := by rw [volume_vertical_line, add_zero]
  rw [measureReal_def, hopen_eq, ← measureReal_def, diskRightOverflow_def]
  let c : EuclideanSpace ℝ (Fin 2) := planarPoint (L / 2 - r) (z 1)
  let c0 : EuclideanSpace ℝ (Fin 2) := planarPoint ((z 0 - (L / 2 - r)) / r) 0
  have hrc0 : r • c0 = planarPoint (z 0 - (L / 2 - r)) 0 := by
    ext i; fin_cases i <;> simp [c0, mul_div_cancel₀ _ hr.ne']
  have htr : volume (closedBall z r ∩ {p | L / 2 ≤ p 0}) =
      volume (closedBall (r • c0) r ∩ {p | r ≤ p 0}) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        (closedBall z r ∩ {p | L / 2 ≤ p 0}) =
        closedBall (r • c0) r ∩ {p | r ≤ p 0} := by
      ext p
      rw [hrc0]
      simp only [c, mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, PiLp.add_apply,
        planarPoint_apply_zero]
      have hd : dist (p + planarPoint (L / 2 - r) (z 1)) z =
          dist p (planarPoint (z 0 - (L / 2 - r)) 0) := by
        rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]
        simp only [PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one]
        ring
      rw [hd]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hm : MeasurableSet (closedBall z r ∩ {p | L / 2 ≤ p 0}) :=
      isClosed_closedBall.measurableSet.inter
        (isClosed_le continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet
    rw [← hpre, (measurePreserving_add_right volume c).measure_preimage hm.nullMeasurableSet]
  rw [measureReal_def, htr, ← measureReal_def]
  have hsmul : r • (closedBall c0 1 ∩ {p | 1 ≤ p 0}) =
      closedBall (r • c0) r ∩ {p | r ≤ p 0} := by
    ext p
    simp only [mem_smul_set, mem_inter_iff, mem_closedBall, mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [dist_smul₀, Real.norm_of_nonneg hr.le]
        nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]
        nlinarith
    · rintro ⟨hp1, hp2⟩
      refine ⟨r⁻¹ • p, ⟨?_, ?_⟩, smul_inv_smul₀ hr.ne' p⟩
      · have hdist : dist (r • (r⁻¹ • p)) (r • c0) = r * dist (r⁻¹ • p) c0 := by
          rw [dist_smul₀, Real.norm_of_nonneg hr.le]
        rw [smul_inv_smul₀ hr.ne'] at hdist
        nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, one_le_div hr]
        exact hp2
  rw [← hsmul, volume_real_smul_planar hr.le]

private lemma volume_real_closedBall_inter_corner_scaled {L r : ℝ} (hr : 0 < r)
    (z : EuclideanSpace ℝ (Fin 2)) :
    volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) =
      r ^ 2 * diskCornerOverflow
        (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r)) := by
  have hopen_eq : volume (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) =
      volume (closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1}) := by
    refine le_antisymm (measure_mono fun p hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2.le⟩) ?_
    have hsub : closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1} ⊆
        (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) ∪
          ({p | p 0 = L / 2} ∪ {p | p 1 = L / 2}) := by
      intro p ⟨hp, h0, h1⟩
      rcases lt_or_eq_of_le h0 with h0' | h0'
      · rcases lt_or_eq_of_le h1 with h1' | h1'
        · exact Or.inl ⟨hp, h0', h1'⟩
        · exact Or.inr (Or.inr h1'.symm)
      · exact Or.inr (Or.inl h0'.symm)
    have hnull : volume ({p : EuclideanSpace ℝ (Fin 2) | p 0 = L / 2} ∪
        {p : EuclideanSpace ℝ (Fin 2) | p 1 = L / 2}) = 0 :=
      le_antisymm ((measure_union_le _ _).trans
        (by rw [volume_vertical_line, volume_horizontal_line, add_zero])) bot_le
    calc volume (closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1})
        ≤ volume ((closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) ∪
            ({p | p 0 = L / 2} ∪ {p | p 1 = L / 2})) := measure_mono hsub
      _ ≤ volume (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
            volume ({p : EuclideanSpace ℝ (Fin 2) | p 0 = L / 2} ∪
              {p : EuclideanSpace ℝ (Fin 2) | p 1 = L / 2}) := measure_union_le _ _
      _ = volume (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) := by rw [hnull, add_zero]
  rw [measureReal_def, hopen_eq, ← measureReal_def, diskCornerOverflow_def]
  let c : EuclideanSpace ℝ (Fin 2) := planarPoint (L / 2 - r) (L / 2 - r)
  let c0 : EuclideanSpace ℝ (Fin 2) :=
    planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r)
  have hrc0 : r • c0 = planarPoint (z 0 - (L / 2 - r)) (z 1 - (L / 2 - r)) := by
    ext i; fin_cases i <;> simp [c0, mul_div_cancel₀ _ hr.ne']
  have htr : volume (closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1}) =
      volume (closedBall (r • c0) r ∩ {p | r ≤ p 0 ∧ r ≤ p 1}) := by
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        (closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1}) =
        closedBall (r • c0) r ∩ {p | r ≤ p 0 ∧ r ≤ p 1} := by
      ext p
      rw [hrc0]
      simp only [c, mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, PiLp.add_apply,
        planarPoint_apply_zero, planarPoint_apply_one]
      have hd : dist (p + planarPoint (L / 2 - r) (L / 2 - r)) z =
          dist p (planarPoint (z 0 - (L / 2 - r)) (z 1 - (L / 2 - r))) := by
        rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]
        simp only [PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one]
        ring
      rw [hd]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hm : MeasurableSet (closedBall z r ∩ {p | L / 2 ≤ p 0 ∧ L / 2 ≤ p 1}) :=
      isClosed_closedBall.measurableSet.inter
        ((isClosed_le continuous_const
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
          (isClosed_le continuous_const
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet
    rw [← hpre, (measurePreserving_add_right volume c).measure_preimage hm.nullMeasurableSet]
  rw [measureReal_def, htr, ← measureReal_def]
  have hsmul : r • (closedBall c0 1 ∩ {p | 1 ≤ p 0 ∧ 1 ≤ p 1}) =
      closedBall (r • c0) r ∩ {p | r ≤ p 0 ∧ r ≤ p 1} := by
    ext p
    simp only [mem_smul_set, mem_inter_iff, mem_closedBall, mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [dist_smul₀, Real.norm_of_nonneg hr.le]
        nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
    · rintro ⟨hp1, hp2, hp3⟩
      refine ⟨r⁻¹ • p, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ hr.ne' p⟩
      · have hdist : dist (r • (r⁻¹ • p)) (r • c0) = r * dist (r⁻¹ • p) c0 := by
          rw [dist_smul₀, Real.norm_of_nonneg hr.le]
        rw [smul_inv_smul₀ hr.ne'] at hdist
        nlinarith
      · simp only [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, one_le_div hr]; exact hp2
      · simp only [PiLp.smul_apply, smul_eq_mul, ← div_eq_inv_mul, one_le_div hr]; exact hp3
  rw [← hsmul, volume_real_smul_planar hr.le]

private lemma setIntegral_side_overflow_centeredSquare {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | L / 2 < p 0}) =
      2 / 3 * L * r ^ 3 := by
  have hL : 0 < L := lt_of_lt_of_le hr hrL
  have hrew : ∀ z : EuclideanSpace ℝ (Fin 2),
      volume.real (closedBall z r ∩ {p | L / 2 < p 0}) =
        r ^ 2 * diskRightOverflow (planarPoint ((z 0 - (L / 2 - r)) / r) 0) :=
    volume_real_closedBall_inter_halfPlane_scaled hr
  simp_rw [hrew, integral_const_mul]
  have hchg : ∫ z in centeredSquare L,
        diskRightOverflow (planarPoint ((z 0 - (L / 2 - r)) / r) 0) =
      ∫ q in Icc (-L / 2) (L / 2) ×ˢ Icc (-L / 2) (L / 2),
        diskRightOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) 0) ∂(volume.prod volume) := by
    rw [centeredSquare_eq_preimage]
    have h := volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
      planarMeasurableEquiv.measurableEmbedding
      (fun q : ℝ × ℝ ↦ diskRightOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) 0))
      (Icc (-L / 2) (L / 2) ×ˢ Icc (-L / 2) (L / 2))
    simpa only [planarMeasurableEquiv_apply] using h
  rw [hchg, ← Measure.prod_restrict]
  have hf_int : Integrable (fun q : ℝ × ℝ ↦
        diskRightOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) 0))
      ((volume.restrict (Icc (-L / 2) (L / 2))).prod (volume.restrict (Icc (-L / 2) (L / 2)))) := by
    have hmeas : Measurable (fun q : ℝ × ℝ ↦
        diskRightOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) 0)) :=
      measurable_diskRightOverflow.comp (measurable_planarPoint.comp
        (((measurable_fst.sub measurable_const).div_const r).prodMk measurable_const))
    have : IsFiniteMeasure (volume.restrict (Icc (-L / 2) (L / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.pi * 1 ^ 2)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (diskRightOverflow_nonneg _), diskRightOverflow_def,
      ← volume_real_closedBall_fin_two _ zero_le_one]
    exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
  rw [integral_prod _ hf_int]
  simp_rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ L / 2 - -L / 2)]
  have hlen : L / 2 - -L / 2 = L := by ring
  simp_rw [hlen, smul_eq_mul, integral_const_mul]
  have hzero : ∀ x ∈ Ico (-L / 2) (L / 2 - r),
      diskRightOverflow (planarPoint ((x - (L / 2 - r)) / r) 0) = 0 := by
    intro x hx
    rw [diskRightOverflow_def]
    have hempty : closedBall (planarPoint ((x - (L / 2 - r)) / r) 0) 1 ∩ {p | 1 ≤ p 0} = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_closedBall, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp, hp0⟩
      have hsq := dist_sq_eq p (planarPoint ((x - (L / 2 - r)) / r) 0)
      have hle : dist p (planarPoint ((x - (L / 2 - r)) / r) 0) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ dist_nonneg hp 2
      have hneg : (x - (L / 2 - r)) / r < 0 := div_neg_of_neg_of_pos (by linarith [hx.2]) hr
      simp only [planarPoint_apply_zero, planarPoint_apply_one] at hsq
      nlinarith [sq_nonneg (p 1)]
    rw [hempty, measureReal_empty]
  have hsplit : ∫ x in Icc (-L / 2) (L / 2),
        diskRightOverflow (planarPoint ((x - (L / 2 - r)) / r) 0) =
      ∫ x in Icc (L / 2 - r) (L / 2),
        diskRightOverflow (planarPoint ((x - (L / 2 - r)) / r) 0) := by
    have hunion : Icc (-L / 2) (L / 2) = Ico (-L / 2) (L / 2 - r) ∪ Icc (L / 2 - r) (L / 2) :=
      (Ico_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hdisj : Disjoint (Ico (-L / 2) (L / 2 - r)) (Icc (L / 2 - r) (L / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    have hf1_int : IntegrableOn
        (fun x : ℝ ↦ diskRightOverflow (planarPoint ((x - (L / 2 - r)) / r) 0))
        (Icc (-L / 2) (L / 2)) volume := by
      have hmeas : Measurable (fun x : ℝ ↦
          diskRightOverflow (planarPoint ((x - (L / 2 - r)) / r) 0)) :=
        measurable_diskRightOverflow.comp (measurable_planarPoint.comp
          (((measurable_id.sub measurable_const).div_const r).prodMk measurable_const))
      have : IsFiniteMeasure (volume.restrict (Icc (-L / 2) (L / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (Real.pi * 1 ^ 2)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (diskRightOverflow_nonneg _), diskRightOverflow_def,
        ← volume_real_closedBall_fin_two _ zero_le_one]
      exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
    rw [hunion, setIntegral_union hdisj measurableSet_Icc
      (hf1_int.mono_set (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))))
      (hf1_int.mono_set (Icc_subset_Icc_left (by linarith))),
      setIntegral_eq_zero_of_forall_eq_zero hzero, zero_add]
  rw [hsplit, integral_Icc_sub_div hr (fun u ↦ diskRightOverflow (planarPoint u 0))]
  have hunit : ∫ u in Icc (0 : ℝ) 1, diskRightOverflow (planarPoint u 0) = 2 / 3 := by
    have h := setIntegral_diskRightOverflow_unitCoordSquare
    rw [setIntegral_unitCoordSquare_eq_prod] at h
    have hconst_y : ∀ x y : ℝ,
        diskRightOverflow (planarPoint x y) = diskRightOverflow (planarPoint x 0) := by
      intro x y
      rw [diskRightOverflow_def, diskRightOverflow_def, measureReal_def, measureReal_def]
      have hpre_y : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + planarPoint 0 y) ⁻¹'
          (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) =
          closedBall (planarPoint x 0) 1 ∩ {p | 1 ≤ p 0} := by
        ext p
        simp only [mem_preimage, mem_inter_iff, mem_closedBall, mem_ofPred_eq, PiLp.add_apply,
          planarPoint_apply_zero, add_zero]
        have hd : dist (p + planarPoint 0 y) (planarPoint x y) = dist p (planarPoint x 0) := by
          rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq]
          simp only [PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one]
          ring
        rw [hd]
      have hm : MeasurableSet (closedBall (planarPoint x y) 1 ∩ {p | 1 ≤ p 0}) :=
        isClosed_closedBall.measurableSet.inter
          (isClosed_le continuous_const
            (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).measurableSet
      rw [← hpre_y, (measurePreserving_add_right volume (planarPoint 0 y)).measure_preimage
        hm.nullMeasurableSet]
    have hf_unit : Integrable (fun q : ℝ × ℝ ↦ diskRightOverflow (planarPoint q.1 q.2))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (Real.pi * 1 ^ 2)).mono'
        (measurable_diskRightOverflow.comp measurable_planarPoint).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (diskRightOverflow_nonneg _), diskRightOverflow_def,
        ← volume_real_closedBall_fin_two _ zero_le_one]
      exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
    rw [integral_prod _ hf_unit] at h
    simp_rw [hconst_y, integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] at h
    exact h
  rw [hunit]
  ring

private lemma setIntegral_corner_overflow_centeredSquare {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) =
      1 / 8 * r ^ 4 := by
  have hL : 0 < L := lt_of_lt_of_le hr hrL
  have hrew : ∀ z : EuclideanSpace ℝ (Fin 2),
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) =
        r ^ 2 * diskCornerOverflow
          (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r)) :=
    volume_real_closedBall_inter_corner_scaled hr
  simp_rw [hrew, integral_const_mul]
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    diskCornerOverflow (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r))
  let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Icc (L / 2 - r) (L / 2) ∧ z 1 ∈ Icc (L / 2 - r) (L / 2)}
  have hQ_sub : Q ⊆ centeredSquare L := fun z ⟨h0, h1⟩ ↦
    mem_centeredSquare_iff.mpr ⟨⟨by linarith [h0.1], h0.2⟩, ⟨by linarith [h1.1], h1.2⟩⟩
  have hzero : ∀ z ∈ centeredSquare L \ Q, g z = 0 := by
    intro z ⟨hz_sq, hz_notQ⟩
    change diskCornerOverflow _ = 0
    rw [diskCornerOverflow_def]
    have hlt : z 0 < L / 2 - r ∨ z 1 < L / 2 - r := by
      by_contra h
      push Not at h
      exact hz_notQ ⟨⟨h.1, (mem_centeredSquare_iff.mp hz_sq).1.2⟩,
        ⟨h.2, (mem_centeredSquare_iff.mp hz_sq).2.2⟩⟩
    have hempty : closedBall
        (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r)) 1 ∩
        {p | 1 ≤ p 0 ∧ 1 ≤ p 1} = ∅ := by
      ext p
      simp only [mem_inter_iff, mem_closedBall, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨hp, hp0, hp1⟩
      have hsq := dist_sq_eq p
        (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r))
      have hle : dist p
          (planarPoint ((z 0 - (L / 2 - r)) / r) ((z 1 - (L / 2 - r)) / r)) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ dist_nonneg hp 2
      simp only [planarPoint_apply_zero, planarPoint_apply_one] at hsq
      rcases hlt with h0 | h1
      · have hneg : (z 0 - (L / 2 - r)) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
        nlinarith [sq_nonneg (p 1 - (z 1 - (L / 2 - r)) / r)]
      · have hneg : (z 1 - (L / 2 - r)) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
        nlinarith [sq_nonneg (p 0 - (z 0 - (L / 2 - r)) / r)]
    rw [hempty, measureReal_empty]
  have hQ_meas : MeasurableSet Q :=
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet
  have hg_meas : Measurable g :=
    measurable_diskCornerOverflow.comp (measurable_planarPoint.comp
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.sub
          measurable_const).div_const r).prodMk
        (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.sub
          measurable_const).div_const r)))
  have hg_int : IntegrableOn g (centeredSquare L) volume := by
    have : IsFiniteMeasure (volume.restrict (centeredSquare L)) :=
      ⟨by
        rw [Measure.restrict_apply_univ, volume_centeredSquare hL.le]
        exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.pi * 1 ^ 2)).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (diskCornerOverflow_nonneg _), diskCornerOverflow_def,
      ← volume_real_closedBall_fin_two _ zero_le_one]
    exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
  have hrestrict : ∫ z in centeredSquare L, g z = ∫ z in Q, g z := by
    conv_lhs => rw [← Set.union_sdiff_cancel hQ_sub]
    rw [setIntegral_union disjoint_sdiff_self_right
      ((measurableSet_centeredSquare L).diff hQ_meas)
      (hg_int.mono_set hQ_sub) (hg_int.mono_set Set.sdiff_subset),
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero]
  change r ^ 2 * ∫ z in centeredSquare L, g z = 1 / 8 * r ^ 4
  rw [hrestrict]
  have hQ_pre : Q =
      planarMeasurableEquiv ⁻¹' (Icc (L / 2 - r) (L / 2) ×ˢ Icc (L / 2 - r) (L / 2)) := by
    ext p
    simp [Q]
    tauto
  have hQ_chg : ∫ z in Q, g z =
      ∫ q in Icc (L / 2 - r) (L / 2) ×ˢ Icc (L / 2 - r) (L / 2),
        diskCornerOverflow
          (planarPoint ((q.1 - (L / 2 - r)) / r) ((q.2 - (L / 2 - r)) / r))
        ∂(volume.prod volume) := by
    rw [hQ_pre]
    have h := volume_preserving_planarMeasurableEquiv.setIntegral_preimage_emb
      planarMeasurableEquiv.measurableEmbedding
      (fun q : ℝ × ℝ ↦ diskCornerOverflow
        (planarPoint ((q.1 - (L / 2 - r)) / r) ((q.2 - (L / 2 - r)) / r)))
      (Icc (L / 2 - r) (L / 2) ×ˢ Icc (L / 2 - r) (L / 2))
    simpa only [planarMeasurableEquiv_apply] using h
  rw [hQ_chg, ← Measure.prod_restrict]
  have hf_int : Integrable (fun q : ℝ × ℝ ↦
        diskCornerOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) ((q.2 - (L / 2 - r)) / r)))
      ((volume.restrict (Icc (L / 2 - r) (L / 2))).prod
        (volume.restrict (Icc (L / 2 - r) (L / 2)))) := by
    have hmeas : Measurable (fun q : ℝ × ℝ ↦
        diskCornerOverflow (planarPoint ((q.1 - (L / 2 - r)) / r) ((q.2 - (L / 2 - r)) / r))) :=
      measurable_diskCornerOverflow.comp (measurable_planarPoint.comp
        ((((measurable_fst.sub measurable_const).div_const r)).prodMk
          ((measurable_snd.sub measurable_const).div_const r)))
    have : IsFiniteMeasure (volume.restrict (Icc (L / 2 - r) (L / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (Real.pi * 1 ^ 2)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (diskCornerOverflow_nonneg _), diskCornerOverflow_def,
      ← volume_real_closedBall_fin_two _ zero_le_one]
    exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
  rw [integral_prod _ hf_int]
  have hinner : ∀ x : ℝ,
      ∫ y in Icc (L / 2 - r) (L / 2),
          diskCornerOverflow (planarPoint ((x - (L / 2 - r)) / r) ((y - (L / 2 - r)) / r)) =
        r * ∫ v in Icc (0 : ℝ) 1,
          diskCornerOverflow (planarPoint ((x - (L / 2 - r)) / r) v) :=
    fun x ↦ integral_Icc_sub_div hr
      (fun v ↦ diskCornerOverflow (planarPoint ((x - (L / 2 - r)) / r) v))
  simp_rw [hinner, integral_const_mul]
  rw [integral_Icc_sub_div hr
    (fun u ↦ ∫ v in Icc (0 : ℝ) 1, diskCornerOverflow (planarPoint u v))]
  have hunit : ∫ u in Icc (0 : ℝ) 1, ∫ v in Icc (0 : ℝ) 1,
      diskCornerOverflow (planarPoint u v) = 1 / 8 := by
    have h := setIntegral_diskCornerOverflow_unitCoordSquare
    rw [setIntegral_unitCoordSquare_eq_prod] at h
    have hf_unit : Integrable (fun q : ℝ × ℝ ↦ diskCornerOverflow (planarPoint q.1 q.2))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
      refine (integrable_const (Real.pi * 1 ^ 2)).mono'
        (measurable_diskCornerOverflow.comp measurable_planarPoint).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (diskCornerOverflow_nonneg _), diskCornerOverflow_def,
        ← volume_real_closedBall_fin_two _ zero_le_one]
      exact measureReal_mono inter_subset_left (volume_closedBall_ne_top' _ 1)
    rw [integral_prod _ hf_unit] at h
    exact h
  rw [hunit]
  ring

private lemma setIntegral_closedBall_inter_squareSymmetry {L r : ℝ} (k : Fin 8)
    (A : Set (EuclideanSpace ℝ (Fin 2))) :
    ∫ z in centeredSquare L, volume.real (closedBall z r ∩ (squareSymmetry k ⁻¹' A)) =
      ∫ z in centeredSquare L, volume.real (closedBall z r ∩ A) := by
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      volume.real (closedBall z r ∩ (squareSymmetry k ⁻¹' A)) =
        volume.real (closedBall (squareSymmetry k z) r ∩ A) := by
    intro z
    have hpre : (squareSymmetry k) ⁻¹' (closedBall (squareSymmetry k z) r ∩ A) =
        closedBall z r ∩ (squareSymmetry k ⁻¹' A) := by
      ext p
      simp [mem_preimage, mem_inter_iff, mem_closedBall]
    rw [measureReal_def, measureReal_def, ← hpre]
    have hmp : MeasurePreserving (squareSymmetry k).toHomeomorph.toMeasurableEquiv volume volume :=
      volume_preserving_squareSymmetry k
    change (volume ((squareSymmetry k).toHomeomorph.toMeasurableEquiv ⁻¹'
      (closedBall (squareSymmetry k z) r ∩ A))).toReal = _
    rw [hmp.measure_preimage_equiv]
  simp_rw [hpt]
  have hpre_sq : (squareSymmetry k) ⁻¹' centeredSquare L = centeredSquare L := by
    ext z
    exact squareSymmetry_mem_centeredSquare_iff k L z
  conv_lhs => rw [← hpre_sq]
  exact (volume_preserving_squareSymmetry k).setIntegral_preimage_emb
    (squareSymmetry k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z ↦ volume.real (closedBall z r ∩ A)) (centeredSquare L)

/-- Exact integral of `EuclideanGeometry.diskSquareArea` over `centeredSquare L`:
for $0 < r \le L$,
\[
  \int_{[-L/2, L/2]^2} \mathrm{diskSquareArea}(L, r, z)\,dz
    = L^2 \pi r^2 - \frac{8}{3} L r^3 + \frac{1}{2} r^4.
\] -/
theorem setIntegral_diskSquareArea_centeredSquare {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    ∫ z in centeredSquare L, diskSquareArea L r z =
      L ^ 2 * Real.pi * r ^ 2 - 8 / 3 * L * r ^ 3 + 1 / 2 * r ^ 4 := by
  have hL : 0 < L := lt_of_lt_of_le hr hrL
  have hfin_sq : volume (centeredSquare L) ≠ ⊤ := by
    rw [volume_centeredSquare hL.le]
    exact ENNReal.ofReal_ne_top
  have hm0 : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 0}) :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  have hm1 : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2}) :=
    measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const
  have hm2 : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 1}) :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hm3 : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | p 1 < -L / 2}) :=
    measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurable_const
  have hmRT : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 0 ∧ L / 2 < p 1}) :=
    hm0.inter hm2
  have hmRB : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 0 ∧ p 1 < -L / 2}) :=
    hm0.inter hm3
  have hmLT : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2 ∧ L / 2 < p 1}) :=
    hm1.inter hm2
  have hmLB : MeasurableSet ({p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2 ∧ p 1 < -L / 2}) :=
    hm1.inter hm3
  have hiR := integrableOn_volume_real_closedBall_inter hm0 hfin_sq hr.le
  have hiL := integrableOn_volume_real_closedBall_inter hm1 hfin_sq hr.le
  have hiT := integrableOn_volume_real_closedBall_inter hm2 hfin_sq hr.le
  have hiB := integrableOn_volume_real_closedBall_inter hm3 hfin_sq hr.le
  have hiRT := integrableOn_volume_real_closedBall_inter hmRT hfin_sq hr.le
  have hiRB := integrableOn_volume_real_closedBall_inter hmRB hfin_sq hr.le
  have hiLT := integrableOn_volume_real_closedBall_inter hmLT hfin_sq hr.le
  have hiLB := integrableOn_volume_real_closedBall_inter hmLB hfin_sq hr.le
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * r ^ 2)
      (centeredSquare L) volume := by
    have : IsFiniteMeasure (volume.restrict (centeredSquare L)) :=
      ⟨by simpa [lt_top_iff_ne_top] using hfin_sq⟩
    exact integrable_const (Real.pi * r ^ 2)
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2), diskSquareArea L r z =
      Real.pi * r ^ 2 -
        (volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) +
         volume.real (closedBall z r ∩ {p | L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | p 1 < -L / 2})) +
        (volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1}) +
         volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ p 1 < -L / 2})) :=
    volume_real_disk_inter_centeredSquare_inclExcl hL hr.le
  simp_rw [hpt]
  have hRL_int : IntegrableOn (fun z ↦ volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2})) (centeredSquare L) volume := hiR.add hiL
  have hRLT_int : IntegrableOn (fun z ↦ volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) +
      volume.real (closedBall z r ∩ {p | L / 2 < p 1})) (centeredSquare L) volume := hRL_int.add hiT
  have hSides_int : IntegrableOn (fun z ↦ volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) +
      volume.real (closedBall z r ∩ {p | L / 2 < p 1}) +
      volume.real (closedBall z r ∩ {p | p 1 < -L / 2})) (centeredSquare L) volume :=
    hRLT_int.add hiB
  have hRTRB_int : IntegrableOn (fun z ↦
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2})) (centeredSquare L) volume :=
    hiRT.add hiRB
  have hRTRBLT_int : IntegrableOn (fun z ↦
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1})) (centeredSquare L) volume :=
    hRTRB_int.add hiLT
  have hCorners_int : IntegrableOn (fun z ↦
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) +
      volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1}) +
      volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ p 1 < -L / 2})) (centeredSquare L) volume :=
    hRTRBLT_int.add hiLB
  have hMain_int : IntegrableOn (fun z ↦ Real.pi * r ^ 2 -
      (volume.real (closedBall z r ∩ {p | L / 2 < p 0}) +
       volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) +
       volume.real (closedBall z r ∩ {p | L / 2 < p 1}) +
       volume.real (closedBall z r ∩ {p | p 1 < -L / 2}))) (centeredSquare L) volume :=
    hconst_int.sub hSides_int
  rw [integral_add hMain_int hCorners_int, integral_sub hconst_int hSides_int,
    integral_add hRLT_int hiB, integral_add hRL_int hiT, integral_add hiR hiL,
    integral_add hRTRBLT_int hiLB, integral_add hRTRB_int hiLT, integral_add hiRT hiRB]
  have hI0 : ∫ _ in centeredSquare L, Real.pi * r ^ 2 = L ^ 2 * (Real.pi * r ^ 2) := by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, volume_centeredSquare hL.le,
      ENNReal.toReal_ofReal (sq_nonneg L), smul_eq_mul]
  have hIR : ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | L / 2 < p 0}) =
      2 / 3 * L * r ^ 3 :=
    setIntegral_side_overflow_centeredSquare hr hrL
  have hIL : ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | p 0 < -L / 2}) =
      2 / 3 * L * r ^ 3 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2} =
        squareSymmetry 2 ⁻¹' {p | L / 2 < p 0} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_two_apply,
        planarPoint_apply_zero]; constructor <;> intro h <;> linarith
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 2, hIR]
  have hIT : ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | L / 2 < p 1}) =
      2 / 3 * L * r ^ 3 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 1} =
        squareSymmetry 1 ⁻¹' {p | L / 2 < p 0} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_one_apply,
        planarPoint_apply_zero]
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 1, hIR]
  have hIB : ∫ z in centeredSquare L, volume.real (closedBall z r ∩ {p | p 1 < -L / 2}) =
      2 / 3 * L * r ^ 3 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | p 1 < -L / 2} =
        squareSymmetry 3 ⁻¹' {p | L / 2 < p 0} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_three_apply,
        planarPoint_apply_zero]; constructor <;> intro h <;> linarith
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 3, hIR]
  have hIRT : ∫ z in centeredSquare L,
        volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ L / 2 < p 1}) =
      1 / 8 * r ^ 4 :=
    setIntegral_corner_overflow_centeredSquare hr hrL
  have hIRB : ∫ z in centeredSquare L,
        volume.real (closedBall z r ∩ {p | L / 2 < p 0 ∧ p 1 < -L / 2}) =
      1 / 8 * r ^ 4 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | L / 2 < p 0 ∧ p 1 < -L / 2} =
        squareSymmetry 3 ⁻¹' {p | L / 2 < p 0 ∧ L / 2 < p 1} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_three_apply,
        planarPoint_apply_zero, planarPoint_apply_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 3, hIRT]
  have hILT : ∫ z in centeredSquare L,
        volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ L / 2 < p 1}) =
      1 / 8 * r ^ 4 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2 ∧ L / 2 < p 1} =
        squareSymmetry 1 ⁻¹' {p | L / 2 < p 0 ∧ L / 2 < p 1} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_one_apply,
        planarPoint_apply_zero, planarPoint_apply_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 1, hIRT]
  have hILB : ∫ z in centeredSquare L,
        volume.real (closedBall z r ∩ {p | p 0 < -L / 2 ∧ p 1 < -L / 2}) =
      1 / 8 * r ^ 4 := by
    have heq : {p : EuclideanSpace ℝ (Fin 2) | p 0 < -L / 2 ∧ p 1 < -L / 2} =
        squareSymmetry 2 ⁻¹' {p | L / 2 < p 0 ∧ L / 2 < p 1} := by
      ext p; simp only [mem_preimage, mem_ofPred_eq, squareSymmetry_two_apply,
        planarPoint_apply_zero, planarPoint_apply_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq, setIntegral_closedBall_inter_squareSymmetry 2, hIRT]
  rw [hI0, hIR, hIL, hIT, hIB, hIRT, hIRB, hILT, hILB]
  ring

/-- Exact expected disk--square intersection area for a uniform random center in
`centeredSquare L`: for $0 < r \le L$,
\[
  L^{-2} \int_{[-L/2, L/2]^2} \mathrm{diskSquareArea}(L, r, z)\,dz
    = \pi r^2 \left(1 - \frac{8}{3\pi}\frac{r}{L} + \frac{1}{2\pi}\frac{r^2}{L^2}\right).
\] -/
theorem mean_diskSquareArea_centeredSquare {L r : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    L⁻¹ ^ 2 * ∫ z in centeredSquare L, diskSquareArea L r z =
      Real.pi * r ^ 2 *
        (1 - 8 / (3 * Real.pi) * (r / L) + 1 / (2 * Real.pi) * (r ^ 2 / L ^ 2)) := by
  have hL : 0 < L := lt_of_lt_of_le hr hrL
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [setIntegral_diskSquareArea_centeredSquare hr hrL]
  field_simp [hL.ne', hpi]

/-- Exact expected intersection area of a unit disk with the unit square $[0, 1]^2$:
$\int_{[0, 1]^2} \mathrm{vol}(B(z, 1) \cap [0, 1]^2)\,dz = \pi - \frac{13}{6}$. -/
theorem setIntegral_volume_real_closedBall_inter_unitCoordSquare :
    ∫ z in unitCoordSquare, volume.real (closedBall z 1 ∩ unitCoordSquare) = Real.pi - 13 / 6 := by
  let c : EuclideanSpace ℝ (Fin 2) := planarPoint (1 / 2) (1 / 2)
  have hpre_sq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z + c) ⁻¹' unitCoordSquare =
      centeredSquare 1 := by
    ext z
    simp only [c, mem_preimage, mem_unitCoordSquare_iff, mem_centeredSquare_iff, mem_Icc,
      PiLp.add_apply, planarPoint_apply_zero, planarPoint_apply_one]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpt : ∀ z : EuclideanSpace ℝ (Fin 2),
      volume.real (closedBall (z + c) 1 ∩ unitCoordSquare) = diskSquareArea 1 1 z := by
    intro z
    rw [diskSquareArea_def, measureReal_def, measureReal_def]
    have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + c) ⁻¹'
        (closedBall (z + c) 1 ∩ unitCoordSquare) = closedBall z 1 ∩ centeredSquare 1 := by
      ext p
      simp only [mem_preimage, mem_inter_iff, mem_closedBall, dist_add_right]
      exact and_congr_right fun _ ↦ by
        rw [← mem_preimage (f := fun q ↦ q + c), hpre_sq]
    have hm : MeasurableSet (closedBall (z + c) 1 ∩ unitCoordSquare) :=
      isClosed_closedBall.measurableSet.inter measurableSet_unitCoordSquare
    rw [← hpre, (measurePreserving_add_right volume c).measure_preimage hm.nullMeasurableSet]
  have hchg : ∫ z in centeredSquare 1, volume.real (closedBall (z + c) 1 ∩ unitCoordSquare) =
      ∫ z in unitCoordSquare, volume.real (closedBall z 1 ∩ unitCoordSquare) := by
    rw [← hpre_sq]
    exact (measurePreserving_add_right volume c).setIntegral_preimage_emb
      (MeasurableEquiv.addRight c).measurableEmbedding
      (fun z ↦ volume.real (closedBall z 1 ∩ unitCoordSquare)) unitCoordSquare
  rw [← hchg]
  simp_rw [hpt]
  rw [setIntegral_diskSquareArea_centeredSquare zero_lt_one le_rfl]
  ring

end EuclideanGeometry
