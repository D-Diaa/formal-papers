module

public import PaperLib.Geometry.Hyperbolic.Simplex.Basic
public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Hyperbolic Simplex Volume via the Beltrami–Klein Model

This module connects the intrinsic Beltrami–Klein hyperbolic volume of a compact hyperbolic
`n`-simplex (`n : ℕ`) on `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))` to the projective
simplex volume integral `projSimplexVolume (edgeMatrix v)` via the exact change-of-variables
Jacobian (`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`).

## Main declarations

- **Beltrami–Klein coordinates, volume density, and measure**: `kleinCoord`,
  `kleinCoord_eq_hyperboloidToKlein`, `norm_kleinCoord_lt_one`, `kleinCoord_mem_ball`,
  `one_sub_norm_kleinCoord_sq`, `kleinVolumeDensity`, `kleinVolumeDensity_nonneg`,
  `kleinVolumeDensity_pos`, `continuousOn_kleinVolumeDensity`, `measurable_kleinVolumeDensity`,
  `kleinVolumeMeasure`, `kleinSimplexHull`, `kleinCoord_mem_kleinSimplexHull`,
  `kleinSimplexHull_subset_ball`, `kleinSimplexHull_comp_perm`, `isCompact_kleinSimplexHull`,
  `measurableSet_kleinSimplexHull`, `integrableOn_kleinVolumeDensity_kleinSimplexHull`,
  `simplexVolume`, `simplexVolume_eq_setIntegral`.
- **Projective parametrization and pullback identities**: `projectiveLift`,
  `one_le_projectiveLift_fst`, `projectiveLift_fst_pos`, `minkowskiNormSq_projectiveLift`,
  `projectiveMap`, `continuousOn_projectiveMap`, `image_projectiveMap_stdSimplexSet`,
  `injOn_projectiveMap_of_isNondegenerateSimplex`, `one_sub_norm_projectiveMap_sq`,
  `norm_projectiveMap_lt_one`, `kleinVolumeDensity_projectiveMap`.
- **Volume identity and corollaries**: `simplexVolume_eq_projSimplexVolume`,
  `volume_kleinSimplexHull_eq_zero_of_not_isNondegenerateSimplex`,
  `simplexVolume_eq_zero_of_not_isNondegenerateSimplex`,
  `simplexVolume_eq_projSimplexVolume_uncond`, `simplexVolume_nonneg`,
  `simplexVolume_pos_iff`, `simplexVolume_eq_zero_iff`, `simplexVolume_hyperboloidMap`,
  `simplexVolume_comp_perm`, `simplexVolume_eq_of_edgeMatrix_eq`,
  `simplexVolume_le_sqrt_abs_det_div_factorial`, `simplexVolume_zero_eq_one`,
  `simplexVolume_three_eq`, `simplexVolume_three_le`.
- **Non-vacuity witnesses**: `simplexVolume_orthogonalSimplex_pos`,
  `simplexVolume_orthogonalSimplex_three_le`, `simplexVolume_const_eq_zero`,
  `simplexVolume_const_origin_eq_zero`.
-/

public section
open PaperLib.Geometry.Hyperbolic

open MeasureTheory Set Matrix
open scoped BigOperators InnerProductSpace Pointwise

namespace TauCeti.Hyperboloid

/-! ### 1. Beltrami–Klein coordinates, volume density, measure, and simplex hull -/

section KleinModel

private lemma one_le_time {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    1 ≤ (p : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
  have ht := time_pos p
  have hsq := time_sq p
  exact (sq_le_sq₀ zero_le_one ht.le).mp
    (by nlinarith [sq_nonneg ‖(p : ℝ × EuclideanSpace ℝ (Fin n)).2‖])

/-- Gnomonic Beltrami–Klein coordinate `t⁻¹ • x ∈ EuclideanSpace ℝ (Fin n)` of a point
`p = (t, x)` on the upper unit hyperboloid. -/
noncomputable def kleinCoord {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    EuclideanSpace ℝ (Fin n) :=
  ((p : ℝ × EuclideanSpace ℝ (Fin n)).1)⁻¹ • (p : ℝ × EuclideanSpace ℝ (Fin n)).2

lemma kleinCoord_def {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    kleinCoord p =
      ((p : ℝ × EuclideanSpace ℝ (Fin n)).1)⁻¹ • (p : ℝ × EuclideanSpace ℝ (Fin n)).2 := by rfl

/-- `kleinCoord p` coincides with the gnomonic isometry `TauCeti.hyperboloidToKlein`. -/
theorem kleinCoord_eq_hyperboloidToKlein {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    kleinCoord p = (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).toBall.1 := by
  rw [val_hyperboloidToKlein, HyperboloidSpace.val_toHyperboloid_ofHyperboloid, kleinCoord_def]

/-- Every hyperboloid point maps strictly inside the open Euclidean unit ball under `kleinCoord`. -/
theorem norm_kleinCoord_lt_one {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    ‖kleinCoord p‖ < 1 := by
  rw [kleinCoord_eq_hyperboloidToKlein]
  exact (hyperboloidToKlein (HyperboloidSpace.ofHyperboloid p)).norm_lt_one

/-- `kleinCoord p` lies in `Metric.ball 0 1`. -/
theorem kleinCoord_mem_ball {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    kleinCoord p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  mem_ball_zero_iff.mpr (norm_kleinCoord_lt_one p)

/-- Projective defect identity `1 - ‖kleinCoord p‖ ^ 2 = (p.1 ^ 2)⁻¹`. -/
theorem one_sub_norm_kleinCoord_sq {n : ℕ} (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    1 - ‖kleinCoord p‖ ^ 2 = ((p : ℝ × EuclideanSpace ℝ (Fin n)).1 ^ 2)⁻¹ := by
  have ht := time_pos p
  rw [kleinCoord_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
  field_simp [ht.ne']; linarith [time_sq p]

/-- Beltrami–Klein hyperbolic volume density `(1 - ‖x‖ ^ 2) ^ (-(n + 1) / 2)` on the open unit
ball `Metric.ball 0 1` in `EuclideanSpace ℝ (Fin n)`, extended by `0` outside. -/
noncomputable def kleinVolumeDensity (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ (-(n + 1 : ℝ) / 2) else 0

lemma kleinVolumeDensity_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    kleinVolumeDensity n x =
      if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ (-(n + 1 : ℝ) / 2) else 0 := by rfl

@[simp] lemma kleinVolumeDensity_of_lt_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    kleinVolumeDensity n x = (1 - ‖x‖ ^ 2) ^ (-(n + 1 : ℝ) / 2) := by
  simp [kleinVolumeDensity_def, hx]

@[simp] lemma kleinVolumeDensity_of_one_le {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    kleinVolumeDensity n x = 0 := by simp [kleinVolumeDensity_def, not_lt.mpr hx]

/-- The Beltrami–Klein volume density is everywhere nonnegative. -/
theorem kleinVolumeDensity_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ kleinVolumeDensity n x := by
  by_cases hx : ‖x‖ < 1
  · rw [kleinVolumeDensity_of_lt_one hx]; exact Real.rpow_nonneg (by nlinarith [norm_nonneg x]) _
  · rw [kleinVolumeDensity_of_one_le (not_lt.mp hx)]

/-- The Beltrami–Klein volume density is strictly positive on the open unit ball. -/
theorem kleinVolumeDensity_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 < kleinVolumeDensity n x := by
  rw [kleinVolumeDensity_of_lt_one hx]; exact Real.rpow_pos_of_pos (by nlinarith [norm_nonneg x]) _

/-- The Beltrami–Klein volume density is continuous on the open unit ball `Metric.ball 0 1`. -/
theorem continuousOn_kleinVolumeDensity (n : ℕ) :
    ContinuousOn (kleinVolumeDensity n) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hbase : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 - ‖x‖ ^ 2) ^ (-(n + 1 : ℝ) / 2)) (Metric.ball 0 1) :=
    ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl <| by
      have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx; nlinarith [norm_nonneg x]
  exact hbase.congr fun x hx ↦ kleinVolumeDensity_of_lt_one (mem_ball_zero_iff.mp hx)

/-- The Beltrami–Klein volume density is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_kleinVolumeDensity (n : ℕ) : Measurable (kleinVolumeDensity n) := by
  rw [show kleinVolumeDensity n = fun x : EuclideanSpace ℝ (Fin n) ↦
      if ‖x‖ < 1 then (1 - ‖x‖ ^ 2) ^ (-(n + 1 : ℝ) / 2) else 0 from
    funext (kleinVolumeDensity_def n)]
  exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
    ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const _) measurable_const

/-- The Beltrami–Klein hyperbolic volume measure on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def kleinVolumeMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (kleinVolumeDensity n x)

lemma kleinVolumeMeasure_def (n : ℕ) :
    kleinVolumeMeasure n = volume.withDensity fun x ↦ ENNReal.ofReal (kleinVolumeDensity n x) := by
  rfl

lemma kleinVolumeMeasure_apply {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) :
    kleinVolumeMeasure n s = ∫⁻ x in s, ENNReal.ofReal (kleinVolumeDensity n x) := by
  rw [kleinVolumeMeasure_def, withDensity_apply _ hs]

variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))

/-- The Euclidean convex hull of the Beltrami–Klein vertices of a hyperbolic `n`-simplex `v`. -/
noncomputable def kleinSimplexHull : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (Set.range fun i ↦ kleinCoord (v i))

lemma kleinSimplexHull_def :
    kleinSimplexHull v = convexHull ℝ (Set.range fun i ↦ kleinCoord (v i)) := by rfl

/-- Each vertex `kleinCoord (v i)` belongs to `kleinSimplexHull v`. -/
theorem kleinCoord_mem_kleinSimplexHull (i : Fin (n + 1)) :
    kleinCoord (v i) ∈ kleinSimplexHull v :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Every hyperbolic simplex hull in the Beltrami–Klein model is contained in the open unit ball. -/
theorem kleinSimplexHull_subset_ball :
    kleinSimplexHull v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact kleinCoord_mem_ball (v i)) (convex_ball 0 1)

/-- Reindexing the vertices of `v` by a permutation preserves `kleinSimplexHull v`. -/
theorem kleinSimplexHull_comp_perm (σ : Equiv.Perm (Fin (n + 1))) :
    kleinSimplexHull (v ∘ σ) = kleinSimplexHull v := by
  rw [kleinSimplexHull_def, kleinSimplexHull_def]
  exact congrArg (convexHull ℝ) (σ.surjective.range_comp fun i ↦ kleinCoord (v i))

/-- The intrinsic hyperbolic volume of a compact `n`-simplex `v` in the Beltrami–Klein model. -/
noncomputable def simplexVolume : ℝ := (kleinVolumeMeasure n).real (kleinSimplexHull v)

lemma simplexVolume_def :
    simplexVolume v = (kleinVolumeMeasure n).real (kleinSimplexHull v) := by rfl

end KleinModel

/-! ### 2. Projective simplex parametrization and pullback identities -/

section ProjectiveParam

variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))

/-- Ambient Lorentz-space barycentric lift `u ↦ ∑ i, baryCoord u i • (v i : ℝ × E)` of a point
`u : Fin n → ℝ`. -/
def projectiveLift (u : Fin n → ℝ) : ℝ × EuclideanSpace ℝ (Fin n) :=
  ∑ i, baryCoord u i • (v i : ℝ × EuclideanSpace ℝ (Fin n))

lemma projectiveLift_def (u : Fin n → ℝ) :
    projectiveLift v u = ∑ i, baryCoord u i • (v i : ℝ × EuclideanSpace ℝ (Fin n)) := by rfl

@[simp, grind =] lemma projectiveLift_fst (u : Fin n → ℝ) :
    (projectiveLift v u).1 =
      ∑ i, baryCoord u i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
  rw [projectiveLift_def, Prod.fst_sum]; simp [Prod.smul_fst]

@[simp, grind =] lemma projectiveLift_snd (u : Fin n → ℝ) :
    (projectiveLift v u).2 =
      ∑ i, baryCoord u i • (v i : ℝ × EuclideanSpace ℝ (Fin n)).2 := by
  rw [projectiveLift_def, Prod.snd_sum]; simp [Prod.smul_snd]

private lemma projectiveLift_fst_eq_affine (u : Fin n → ℝ) :
    (projectiveLift v u).1 = (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1 +
      ∑ k : Fin n, u k *
        ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).1 -
          (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1) := by
  rw [projectiveLift_fst, Fin.sum_univ_succ, baryCoord_zero]
  simp only [baryCoord_succ, sub_mul, one_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma projectiveLift_snd_apply_eq_affine (u : Fin n → ℝ) (j : Fin n) :
    (projectiveLift v u).2 j = (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j +
      ∑ k : Fin n, u k *
        ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).2 j -
          (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j) := by
  rw [projectiveLift_snd]
  have hsum : (∑ i : Fin (n + 1), baryCoord u i • (v i : ℝ × EuclideanSpace ℝ (Fin n)).2) j =
      ∑ i : Fin (n + 1), baryCoord u i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).2 j := by simp
  rw [hsum, Fin.sum_univ_succ, baryCoord_zero]
  simp only [baryCoord_succ, sub_mul, one_mul, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The time coordinate of `projectiveLift v u` is at least `1` on `stdSimplexSet n`. -/
theorem one_le_projectiveLift_fst {u : Fin n → ℝ} (hu : u ∈ stdSimplexSet n) :
    1 ≤ (projectiveLift v u).1 := by
  rw [projectiveLift_fst]
  calc (1 : ℝ) = ∑ i : Fin (n + 1), baryCoord u i * 1 := by simp
    _ ≤ ∑ i : Fin (n + 1), baryCoord u i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).1 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (one_le_time (v i)) (baryCoord_nonneg_of_mem hu i)

/-- The time coordinate of `projectiveLift v u` is strictly positive on `stdSimplexSet n`. -/
theorem projectiveLift_fst_pos {u : Fin n → ℝ} (hu : u ∈ stdSimplexSet n) :
    0 < (projectiveLift v u).1 :=
  lt_of_lt_of_le zero_lt_one (one_le_projectiveLift_fst v hu)

/-- The Minkowski square norm of `projectiveLift v u` equals `simplexQuadForm (edgeMatrix v) u`. -/
theorem minkowskiNormSq_projectiveLift (u : Fin n → ℝ) :
    minkowskiNormSq (projectiveLift v u) = simplexQuadForm (edgeMatrix v) u := by
  have hneg : -lorentzForm (projectiveLift v u) (projectiveLift v u) =
      minkowskiNormSq (projectiveLift v u) := by linarith [lorentzForm_self (projectiveLift v u)]
  rw [← hneg, projectiveLift_def, simplexQuadForm_def]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lorentzForm_comm, edgeMatrix_eq_neg_lorentzForm]; ring

/-- Projective simplex map `u ↦ (p(u).1)⁻¹ • p(u).2` parametrizing `kleinSimplexHull v` from
`stdSimplexSet n`. -/
noncomputable def projectiveMap (u : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((projectiveLift v u).1)⁻¹ • (projectiveLift v u).2

lemma projectiveMap_def (u : Fin n → ℝ) :
    projectiveMap v u = ((projectiveLift v u).1)⁻¹ • (projectiveLift v u).2 := by rfl

/-- `projectiveMap v` is continuous on `stdSimplexSet n`. -/
theorem continuousOn_projectiveMap : ContinuousOn (projectiveMap v) (stdSimplexSet n) := by
  have hb := continuous_baryCoord n
  have h1 : Continuous (fun u : Fin n → ℝ ↦ (projectiveLift v u).1) := by
    rw [show (fun u ↦ (projectiveLift v u).1) = fun u ↦
        ∑ i, baryCoord u i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).1 from
      funext (projectiveLift_fst v)]; fun_prop
  have h2 : Continuous (fun u : Fin n → ℝ ↦ (projectiveLift v u).2) := by
    rw [show (fun u ↦ (projectiveLift v u).2) = fun u ↦
        ∑ i, baryCoord u i • (v i : ℝ × EuclideanSpace ℝ (Fin n)).2 from
      funext (projectiveLift_snd v)]; fun_prop
  rw [show projectiveMap v = fun u ↦ ((projectiveLift v u).1)⁻¹ • (projectiveLift v u).2 from
    funext (projectiveMap_def v)]
  exact (h1.continuousOn.inv₀ fun u hu ↦ (projectiveLift_fst_pos v hu).ne').smul h2.continuousOn

/-- The image of `stdSimplexSet n` under `projectiveMap v` is exactly `kleinSimplexHull v`. -/
theorem image_projectiveMap_stdSimplexSet :
    projectiveMap v '' stdSimplexSet n = kleinSimplexHull v := by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    have ht : 0 < (projectiveLift v u).1 := projectiveLift_fst_pos v hu
    let w : Fin (n + 1) → ℝ := fun i ↦
      baryCoord u i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).1 / (projectiveLift v u).1
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ w i := fun i _ ↦
      div_nonneg (mul_nonneg (baryCoord_nonneg_of_mem hu i) (time_pos (v i)).le) ht.le
    have hw_sum : ∑ i : Fin (n + 1), w i = 1 := by
      simp only [w, ← Finset.sum_div, ← projectiveLift_fst]; exact div_self ht.ne'
    have hcombo : ∑ i : Fin (n + 1), w i • kleinCoord (v i) = projectiveMap v u := by
      rw [projectiveMap_def, projectiveLift_snd, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kleinCoord_def, smul_smul, smul_smul]; congr 1
      dsimp only [w]; field_simp [ht.ne', (time_pos (v i)).ne']
    rw [← hcombo]
    exact (convex_convexHull ℝ _).sum_mem hw_nn hw_sum fun i _ ↦
      kleinCoord_mem_kleinSimplexHull v i
  · intro hx
    rw [kleinSimplexHull_def, convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw_nn, hw_sum, hcomb⟩
    classical
    let w' : Fin (n + 1) → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i ↦ by
      dsimp only [w']; split_ifs with hi
      · exact hw_nn i hi
      · exact le_rfl
    have hw'_sum : ∑ i, w' i = 1 := by rw [← hw_sum, Finset.sum_ite_mem, Finset.univ_inter]
    have hx_eq : ∑ i, w' i • kleinCoord (v i) = x := by
      rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
      simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    let a : Fin (n + 1) → ℝ := fun i ↦ w' i / (v i : ℝ × EuclideanSpace ℝ (Fin n)).1
    have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg (hw'_nn i) (time_pos (v i)).le
    set S : ℝ := ∑ i, a i
    have hS_pos : 0 < S := by
      by_contra hle; push Not at hle
      have hS0 : S = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ ↦ ha_nn i)
      have hw0 : ∑ i, w' i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ ha_nn j).mp hS0 i (Finset.mem_univ i)
        dsimp only [a] at h; exact (div_eq_zero_iff.mp h).resolve_right (time_pos (v i)).ne'
      linarith [hw'_sum]
    let b : Fin (n + 1) → ℝ := fun i ↦ a i / S
    have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ div_nonneg (ha_nn i) hS_pos.le
    have hb_sum : ∑ i, b i = 1 := by simp only [b, ← Finset.sum_div]; exact div_self hS_pos.ne'
    let u : Fin n → ℝ := fun k ↦ b k.succ
    have hsum_split : b 0 + ∑ k : Fin n, b k.succ = 1 := by simpa [Fin.sum_univ_succ] using hb_sum
    have hu : u ∈ stdSimplexSet n :=
      mem_stdSimplexSet.mpr ⟨fun k ↦ hb_nn k.succ, by linarith [hb_nn 0]⟩
    have hb_eq : baryCoord u = b := by
      ext i; refine Fin.cases ?_ (fun k ↦ by simp [u]) i; rw [baryCoord_zero]; linarith
    have hfst : (projectiveLift v u).1 = S⁻¹ := by
      rw [projectiveLift_fst, hb_eq]
      calc ∑ i, b i * (v i : ℝ × EuclideanSpace ℝ (Fin n)).1
          = ∑ i, w' i / S := Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [b, a]; field_simp [(time_pos (v i)).ne', hS_pos.ne']
        _ = (∑ i, w' i) / S := (Finset.sum_div _ _ _).symm
        _ = S⁻¹ := by rw [hw'_sum, one_div]
    have hsnd : (projectiveLift v u).2 = S⁻¹ • x := by
      rw [projectiveLift_snd, hb_eq, ← hx_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kleinCoord_def, smul_smul, smul_smul]; congr 1
      dsimp only [b, a]; field_simp [(time_pos (v i)).ne', hS_pos.ne']
    refine ⟨u, hu, ?_⟩
    rw [projectiveMap_def, hfst, hsnd, inv_inv, smul_smul, mul_inv_cancel₀ hS_pos.ne', one_smul]

/-- `kleinSimplexHull v` is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_kleinSimplexHull : IsCompact (kleinSimplexHull v) := by
  rw [← image_projectiveMap_stdSimplexSet v]
  exact (isCompact_stdSimplexSet n).image_of_continuousOn (continuousOn_projectiveMap v)

/-- `kleinSimplexHull v` is Borel measurable in `EuclideanSpace ℝ (Fin n)`. -/
theorem measurableSet_kleinSimplexHull : MeasurableSet (kleinSimplexHull v) :=
  (isCompact_kleinSimplexHull v).isClosed.measurableSet

/-- `kleinVolumeDensity n` is integrable on `kleinSimplexHull v`. -/
theorem integrableOn_kleinVolumeDensity_kleinSimplexHull :
    IntegrableOn (kleinVolumeDensity n) (kleinSimplexHull v) volume :=
  ((continuousOn_kleinVolumeDensity n).mono (kleinSimplexHull_subset_ball v)).integrableOn_compact
    (isCompact_kleinSimplexHull v)

/-- The Beltrami–Klein simplex volume equals the set Bochner integral of `kleinVolumeDensity n`
over `kleinSimplexHull v`. -/
theorem simplexVolume_eq_setIntegral :
    simplexVolume v = ∫ x in kleinSimplexHull v, kleinVolumeDensity n x := by
  have hint := integrableOn_kleinVolumeDensity_kleinSimplexHull v
  have hnn : 0 ≤ᵐ[volume.restrict (kleinSimplexHull v)] kleinVolumeDensity n :=
    Filter.Eventually.of_forall fun x ↦ kleinVolumeDensity_nonneg n x
  rw [simplexVolume_def, Measure.real, kleinVolumeMeasure_apply (measurableSet_kleinSimplexHull v),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_kleinSimplexHull v)
      fun x _ ↦ kleinVolumeDensity_nonneg n x)]

/-- Pullback identity for the projective defect `1 - ‖projectiveMap v u‖ ^ 2`. -/
theorem one_sub_norm_projectiveMap_sq {u : Fin n → ℝ} (ht : (projectiveLift v u).1 ≠ 0) :
    1 - ‖projectiveMap v u‖ ^ 2 =
      simplexQuadForm (edgeMatrix v) u / (projectiveLift v u).1 ^ 2 := by
  rw [projectiveMap_def, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs,
    ← minkowskiNormSq_projectiveLift, minkowskiNormSq_def]
  field_simp [ht]

/-- Every point in `projectiveMap v '' stdSimplexSet n` lies strictly inside the open unit ball. -/
theorem norm_projectiveMap_lt_one {u : Fin n → ℝ} (hu : u ∈ stdSimplexSet n) :
    ‖projectiveMap v u‖ < 1 :=
  mem_ball_zero_iff.mp <|
    kleinSimplexHull_subset_ball v (image_projectiveMap_stdSimplexSet v ▸ ⟨u, hu, rfl⟩)

/-- Density pullback identity on `stdSimplexSet n`: the factor `(projectiveLift v u).1 ^ (n + 1)`
cancels the denominator of the Jacobian determinant under change of variables. -/
theorem kleinVolumeDensity_projectiveMap {u : Fin n → ℝ} (hu : u ∈ stdSimplexSet n) :
    kleinVolumeDensity n (projectiveMap v u) =
      (projectiveLift v u).1 ^ (n + 1) *
        (simplexQuadForm (edgeMatrix v) u) ^ (-(n + 1 : ℝ) / 2) := by
  have ht : 0 < (projectiveLift v u).1 := projectiveLift_fst_pos v hu
  have hQpos : 0 < simplexQuadForm (edgeMatrix v) u :=
    lt_of_lt_of_le zero_lt_one (one_le_simplexQuadForm (one_le_edgeMatrix v) hu)
  rw [kleinVolumeDensity_of_lt_one (norm_projectiveMap_lt_one v hu),
    one_sub_norm_projectiveMap_sq v ht.ne',
    Real.div_rpow hQpos.le (sq_nonneg (projectiveLift v u).1)]
  have hden : ((projectiveLift v u).1 ^ 2) ^ (-(n + 1 : ℝ) / 2) =
      ((projectiveLift v u).1 ^ (n + 1))⁻¹ := by
    rw [show (projectiveLift v u).1 ^ 2 = (projectiveLift v u).1 ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul ht.le, show (2 : ℝ) * (-(n + 1 : ℝ) / 2) = -((n + 1 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [hden, div_inv_eq_mul, mul_comm]

variable {v}

/-- For a nondegenerate simplex, `projectiveMap v` is injective on `stdSimplexSet n`. -/
theorem injOn_projectiveMap_of_isNondegenerateSimplex (hv : IsNondegenerateSimplex v) :
    Set.InjOn (projectiveMap v) (stdSimplexSet n) := by
  intro u₁ hu₁ u₂ hu₂ heq
  have ht1 : 0 < (projectiveLift v u₁).1 := projectiveLift_fst_pos v hu₁
  have ht2 : 0 < (projectiveLift v u₂).1 := projectiveLift_fst_pos v hu₂
  set c : ℝ := (projectiveLift v u₁).1 / (projectiveLift v u₂).1
  have hlift : projectiveLift v u₁ = c • projectiveLift v u₂ := by
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, c]; field_simp [ht2.ne']
    · have h2 := congrArg ((projectiveLift v u₁).1 • ·) heq
      rw [projectiveMap_def, projectiveMap_def, smul_smul, mul_inv_cancel₀ ht1.ne', one_smul,
        smul_smul] at h2
      simpa [c, div_eq_mul_inv] using h2
  have hlin : ∑ i : Fin (n + 1), (baryCoord u₁ i - c * baryCoord u₂ i) •
      (v i : ℝ × EuclideanSpace ℝ (Fin n)) = 0 := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← projectiveLift_def, ← projectiveLift_def,
      hlift, sub_self]
  have hcoeff : ∀ i : Fin (n + 1), baryCoord u₁ i - c * baryCoord u₂ i = 0 :=
    Fintype.linearIndependent_iff.mp (isNondegenerateSimplex_iff.mp hv) _ hlin
  have hc : c = 1 := by
    have hsum : ∑ i : Fin (n + 1), (baryCoord u₁ i - c * baryCoord u₂ i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hcoeff i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_baryCoord, sum_baryCoord] at hsum; linarith
  ext k; have hk := hcoeff k.succ; rw [baryCoord_succ, baryCoord_succ, hc, one_mul] at hk; linarith

end ProjectiveParam

/-! ### 3. Fréchet derivative and exact Jacobian determinant -/

section Jacobian

private def lowerCol0 {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ Fin.cases (if i = j then 1 else 0)
    (fun k ↦ Fin.cases (c k) (fun _ ↦ if i = j then 1 else 0) j) i

private lemma det_lowerCol0 {n : ℕ} (c : Fin n → ℝ) : (lowerCol0 c).det = 1 := by
  have htri : (lowerCol0 c).BlockTriangular OrderDual.toDual := fun i j hij ↦ by
    have hlt : i < j := hij
    induction i using Fin.cases with
    | zero => simp [lowerCol0, hlt.ne]
    | succ _ => induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hlt).elim
      | succ _ => simp [lowerCol0, hlt.ne]
  rw [Matrix.det_of_isLowerTriangular (lowerCol0 c) htri]
  exact Finset.prod_eq_one fun i _ ↦ by induction i using Fin.cases <;> simp [lowerCol0]

private lemma mul_lowerCol0 {n : ℕ} (c : Fin n → ℝ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    (lowerCol0 c * M) i j = Fin.cases (M 0 j) (fun k ↦ c k * M 0 j + M k.succ j) i := by
  induction i using Fin.cases with
  | zero =>
    rw [Matrix.mul_apply, Fin.sum_univ_succ]; simp [lowerCol0, Ne.symm (Fin.succ_ne_zero _)]
  | succ k =>
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [lowerCol0, Fin.cases_succ, Fin.cases_zero, Fin.succ_inj, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable {n : ℕ} (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))

private noncomputable def projectiveCoordMap (u : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (projectiveMap v u) j

private noncomputable def jacRowMatrix (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j ↦ ((projectiveLift v u).1)⁻¹ *
    (((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).2 j -
        (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j) -
      ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).1 -
          (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1) *
        (((projectiveLift v u).1)⁻¹ * (projectiveLift v u).2 j))

private lemma hasFDerivAt_affine_sum (c : ℝ) (a : Fin n → ℝ) (u : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ ↦ c + ∑ k : Fin n, x k * a k)
      (∑ k : Fin n, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) u := by
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ k : Fin n, a k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hfun : (fun x : Fin n → ℝ ↦ c + ∑ k : Fin n, x k * a k) = fun x ↦ c + L x := by
    ext x; congr 1
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hfun]; exact (L.hasFDerivAt (x := u)).const_add c

private lemma hasFDerivAt_projectiveCoordMap (u : Fin n → ℝ)
    (ht : (projectiveLift v u).1 ≠ 0) :
    HasFDerivAt (projectiveCoordMap v)
      (Matrix.toLin' (jacRowMatrix v u)ᵀ).toContinuousLinearMap u := by
  let dt : (Fin n → ℝ) →L[ℝ] ℝ := ∑ k : Fin n,
    ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).1 - (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hdt : HasFDerivAt (fun x : Fin n → ℝ ↦ (projectiveLift v x).1) dt u := by
    simpa only [← funext (projectiveLift_fst_eq_affine v)] using hasFDerivAt_affine_sum
      (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1
      (fun k ↦ (v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).1 -
        (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1) u
  have hinv : HasFDerivAt (fun x : Fin n → ℝ ↦ ((projectiveLift v x).1)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ ℝ ((projectiveLift v u).1)⁻¹
        ((projectiveLift v u).1)⁻¹).comp dt) u :=
    (hasFDerivAt_inv' (𝕜 := ℝ) ht).comp u hdt
  let ds (j : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ∑ k : Fin n,
    ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).2 j - (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hcoord : ∀ j : Fin n, HasFDerivAt (fun x : Fin n → ℝ ↦ projectiveCoordMap v x j)
      (((projectiveLift v u).1)⁻¹ • ds j + (projectiveLift v u).2 j •
        ((-ContinuousLinearMap.mulLeftRight ℝ ℝ ((projectiveLift v u).1)⁻¹
          ((projectiveLift v u).1)⁻¹).comp dt)) u := fun j ↦ by
    have hds : HasFDerivAt (fun x : Fin n → ℝ ↦ (projectiveLift v x).2 j) (ds j) u := by
      rw [show (fun x : Fin n → ℝ ↦ (projectiveLift v x).2 j) = fun x ↦
          (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j + ∑ k : Fin n, x k *
            ((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).2 j -
              (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).2 j) from
        funext fun x ↦ projectiveLift_snd_apply_eq_affine v x j]
      exact hasFDerivAt_affine_sum _ _ u
    rw [show (fun x : Fin n → ℝ ↦ projectiveCoordMap v x j) =
        fun x ↦ ((projectiveLift v x).1)⁻¹ * (projectiveLift v x).2 j from
      funext fun x ↦ by simp [projectiveCoordMap, projectiveMap_def]]
    exact hinv.mul hds
  refine (hasFDerivAt_pi.mpr hcoord).congr_fderiv ?_
  ext h j
  simp only [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, jacRowMatrix,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dt, ds]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [ht]; ring

private lemma det_jacRowMatrix (u : Fin n → ℝ) (ht : (projectiveLift v u).1 ≠ 0) :
    (projectiveLift v u).1 ^ (n + 1) * (jacRowMatrix v u).det = (vertexCoordMatrix v).det := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := vertexCoordMatrix v
  let E₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j ↦
    Fin.cases (Fin.cases (1 : ℝ) (fun k ↦ u k) j) (fun _ ↦ if i = j then 1 else 0) i
  let E₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := lowerCol0 (fun _ : Fin n ↦ (-1 : ℝ))
  let cC : Fin n → ℝ := fun k ↦
    -(((v k.succ : ℝ × EuclideanSpace ℝ (Fin n)).1 -
      (v 0 : ℝ × EuclideanSpace ℝ (Fin n)).1) / (projectiveLift v u).1)
  have hE₁_tri : E₁.BlockTriangular id := fun i j hij ↦ by
    have hlt : j < i := hij
    induction i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hlt).elim
    | succ _ => simp [E₁, hlt.ne']
  have hE₁_det : E₁.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE₁_tri]
    exact Finset.prod_eq_one fun i _ ↦ by induction i using Fin.cases <;> simp [E₁]
  have hE₂V : ∀ (i j : Fin (n + 1)), (E₂ * V) i j =
      Fin.cases (V 0 j) (fun k ↦ V k.succ j - V 0 j) i := fun i j ↦ by
    rw [show E₂ = lowerCol0 (fun _ : Fin n ↦ (-1 : ℝ)) from rfl, mul_lowerCol0]
    induction i using Fin.cases <;> simp [sub_eq_add_neg, add_comm]
  have hAV : ∀ (i j : Fin (n + 1)), (E₁ * (E₂ * V)) i j =
      Fin.cases (ambientCoord (projectiveLift v u) j) (fun k ↦ V k.succ j - V 0 j) i :=
    fun i j ↦ by
      induction i using Fin.cases with
      | zero =>
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [E₁, Fin.cases_zero, Fin.cases_succ, one_mul, hE₂V]
        induction j using Fin.cases with
        | zero =>
          simp only [ambientCoord_zero, V, vertexCoordMatrix_apply]
          exact (projectiveLift_fst_eq_affine v u).symm
        | succ m =>
          simp only [ambientCoord_succ, V, vertexCoordMatrix_apply]
          exact (projectiveLift_snd_apply_eq_affine v u m).symm
      | succ k =>
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [E₁, Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add,
          Fin.succ_inj, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, hE₂V]
  set W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := lowerCol0 cC * (E₁ * (E₂ * V))
  have hW_det : W.det = V.det := by
    simp [W, Matrix.det_mul, det_lowerCol0, hE₁_det, E₂]
  have hW_col0 : ∀ i : Fin (n + 1), W i 0 =
      Fin.cases (projectiveLift v u).1 (fun _ ↦ 0) i := fun i ↦ by
    dsimp only [W]; rw [mul_lowerCol0]
    induction i using Fin.cases with
    | zero => simp [hAV]
    | succ k => simp only [Fin.cases_succ, hAV, Fin.cases_zero, ambientCoord_zero, V,
        vertexCoordMatrix_apply, cC]; field_simp [ht]; ring
  have hW_sub : W.submatrix Fin.succ Fin.succ = (projectiveLift v u).1 • jacRowMatrix v u := by
    ext k j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, W, mul_lowerCol0,
      Fin.cases_succ, hAV, Fin.cases_zero, ambientCoord_succ, V, vertexCoordMatrix_apply, cC,
      jacRowMatrix]
    field_simp [ht]; ring
  rw [← hW_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [hW_col0, Fin.cases_zero, Fin.cases_succ, pow_zero, one_mul, Fin.val_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  rw [hW_sub, Matrix.det_smul, Fintype.card_fin]; ring

private lemma det_toContinuousLinearMap_jacRowMatrix (u : Fin n → ℝ)
    (ht : (projectiveLift v u).1 ≠ 0) :
    |(Matrix.toLin' (jacRowMatrix v u)ᵀ).toContinuousLinearMap.det| =
      |(vertexCoordMatrix v).det| / |(projectiveLift v u).1| ^ (n + 1) := by
  have hdet : (Matrix.toLin' (jacRowMatrix v u)ᵀ).toContinuousLinearMap.det =
      (jacRowMatrix v u).det := by
    change LinearMap.det (Matrix.toLin' (jacRowMatrix v u)ᵀ) = (jacRowMatrix v u).det
    rw [LinearMap.det_toLin', Matrix.det_transpose]
  rw [hdet]
  have h := congrArg abs (det_jacRowMatrix v u ht)
  rw [abs_mul, abs_pow] at h
  field_simp [pow_ne_zero (n + 1) (abs_ne_zero.mpr ht)]; linarith [h]

private lemma sqrt_abs_det_edgeMatrix :
    Real.sqrt |(edgeMatrix v).det| = |(vertexCoordMatrix v).det| := by
  rw [det_edgeMatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Jacobian

/-! ### 4. Main volume identities, degenerate case, invariances, bounds, and witnesses -/

section MainTheorems

variable {n : ℕ}

/-- **Change-of-variables volume formula (nondegenerate case)**: for every nondegenerate hyperbolic
`n`-simplex `v`, the Beltrami–Klein volume `simplexVolume v` equals the projective simplex integral
`projSimplexVolume (edgeMatrix v)`. -/
theorem simplexVolume_eq_projSimplexVolume
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} (hv : IsNondegenerateSimplex v) :
    simplexVolume v = projSimplexVolume (edgeMatrix v) := by
  let e : (Fin n → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm
  have hpre : e ⁻¹' kleinSimplexHull v = projectiveCoordMap v '' stdSimplexSet n := by
    rw [← image_projectiveMap_stdSimplexSet v]; ext y
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, funext fun j ↦ congrFun (congrArg WithLp.ofLp h) j⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, hu, by subst h; ext j; rfl⟩⟩
  have hf' : ∀ u ∈ stdSimplexSet n,
      HasFDerivWithinAt (projectiveCoordMap v)
        (Matrix.toLin' (jacRowMatrix v u)ᵀ).toContinuousLinearMap (stdSimplexSet n) u :=
    fun u hu ↦
      (hasFDerivAt_projectiveCoordMap v u (projectiveLift_fst_pos v hu).ne').hasFDerivWithinAt
  have hinj : Set.InjOn (projectiveCoordMap v) (stdSimplexSet n) :=
    fun _ hu₁ _ hu₂ heq ↦
      injOn_projectiveMap_of_isNondegenerateSimplex hv hu₁ hu₂ (by ext j; exact congrFun heq j)
  rw [simplexVolume_eq_setIntegral v,
    ← hmp.setIntegral_preimage_emb e.measurableEmbedding (kleinVolumeDensity n)
      (kleinSimplexHull v),
    hpre,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_stdSimplexSet n) hf' hinj
      (fun y ↦ kleinVolumeDensity n (e y)),
    projSimplexVolume_def, sqrt_abs_det_edgeMatrix v, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_stdSimplexSet n) fun u hu ↦ ?_
  have ht : 0 < (projectiveLift v u).1 := projectiveLift_fst_pos v hu
  have heq_map : e (projectiveCoordMap v u) = projectiveMap v u := by ext j; rfl
  simp only [smul_eq_mul, heq_map, det_toContinuousLinearMap_jacRowMatrix v u ht.ne',
    abs_of_pos ht, kleinVolumeDensity_projectiveMap v hu]
  field_simp [pow_ne_zero (n + 1) ht.ne']

/-- If `v` is degenerate, its Beltrami–Klein simplex hull lies inside a proper affine hyperplane and
therefore has Lebesgue measure zero. -/
theorem volume_kleinSimplexHull_eq_zero_of_not_isNondegenerateSimplex
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))}
    (hv : ¬ IsNondegenerateSimplex v) : volume (kleinSimplexHull v) = 0 := by
  have hdet : (vertexCoordMatrix v).det = 0 := by
    by_contra hne; exact hv (isNondegenerateSimplex_iff_det_ne_zero.mpr hne)
  obtain ⟨w, hw_ne, hVw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦ w k.succ
  let c : ℝ := w 0
  have hpair : ∀ i : Fin (n + 1),
      (v i : ℝ × EuclideanSpace ℝ (Fin n)).1 * c +
        ⟪a, (v i : ℝ × EuclideanSpace ℝ (Fin n)).2⟫_ℝ = 0 := fun i ↦ by
    have hi := congrFun hVw i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
    simp only [vertexCoordMatrix_apply, ambientCoord_zero, ambientCoord_succ, Pi.zero_apply] at hi
    rw [PiLp.inner_apply]
    have hinner : ∑ k : Fin n, ⟪a k, (v i : ℝ × EuclideanSpace ℝ (Fin n)).2 k⟫_ℝ =
        ∑ k : Fin n, (v i : ℝ × EuclideanSpace ℝ (Fin n)).2 k * w k.succ :=
      Finset.sum_congr rfl fun k _ ↦ by simp [a, mul_comm]
    linarith
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have h0 := hpair 0; rw [ha0, inner_zero_left, add_zero] at h0
    have hc0 : c = 0 := (mul_eq_zero.mp h0).resolve_left (time_pos (v 0)).ne'
    apply hw_ne; ext i
    refine Fin.cases hc0 (fun k ↦ ?_) i
    simpa [a] using congrFun (congrArg WithLp.ofLp ha0) k
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerSL ℝ a).toLinearMap
  have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have ha_mem : a ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at ha_mem
    exact ha_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by simpa [L, real_inner_self_eq_norm_sq] using ha_mem)))
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
    AffineSubspace.mk' (kleinCoord (v 0)) (LinearMap.ker L)
  have hH_ne : H ≠ ⊤ := fun htop ↦
    hker_ne (by simpa [H] using (by rw [htop]; exact AffineSubspace.direction_top ℝ _ _ :
      H.direction = ⊤))
  have hsub : kleinSimplexHull v ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) := by
    refine convexHull_min ?_ H.convex
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
    have hval : ∀ j : Fin (n + 1), ⟪a, kleinCoord (v j)⟫_ℝ = -c := fun j ↦ by
      rw [kleinCoord_def, inner_smul_right]
      have hj := hpair j; field_simp [(time_pos (v j)).ne']; linarith
    change ⟪a, kleinCoord (v i) - kleinCoord (v 0)⟫_ℝ = 0
    rw [inner_sub_right, hval i, hval 0, sub_self]
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hH_ne)

/-- Every degenerate hyperbolic `n`-simplex has zero volume. -/
theorem simplexVolume_eq_zero_of_not_isNondegenerateSimplex
    {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))}
    (hv : ¬ IsNondegenerateSimplex v) : simplexVolume v = 0 := by
  rw [simplexVolume_eq_setIntegral v,
    setIntegral_measure_zero _ (volume_kleinSimplexHull_eq_zero_of_not_isNondegenerateSimplex hv)]

/-- **Unconditional volume identity**: for every hyperbolic `n`-simplex `v` (degenerate or
nondegenerate), `simplexVolume v = projSimplexVolume (edgeMatrix v)`. -/
theorem simplexVolume_eq_projSimplexVolume_uncond
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    simplexVolume v = projSimplexVolume (edgeMatrix v) := by
  by_cases hv : IsNondegenerateSimplex v
  · exact simplexVolume_eq_projSimplexVolume hv
  · have hdet : (edgeMatrix v).det = 0 := by
      by_contra hne; exact hv (isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero.mpr hne)
    rw [simplexVolume_eq_zero_of_not_isNondegenerateSimplex hv,
      projSimplexVolume_eq_zero_of_det_eq_zero hdet]

/-- `simplexVolume v` is always nonnegative. -/
theorem simplexVolume_nonneg (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    0 ≤ simplexVolume v := by rw [simplexVolume_def]; exact ENNReal.toReal_nonneg

/-- A hyperbolic `n`-simplex has strictly positive volume iff it is nondegenerate. -/
theorem simplexVolume_pos_iff {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} :
    0 < simplexVolume v ↔ IsNondegenerateSimplex v :=
  ⟨fun hpos ↦ by
      by_contra hv; rw [simplexVolume_eq_zero_of_not_isNondegenerateSimplex hv] at hpos
      exact lt_irrefl 0 hpos,
    fun hv ↦ by
      rw [simplexVolume_eq_projSimplexVolume hv]
      exact projSimplexVolume_pos (isNondegenerateSimplex_iff_det_edgeMatrix_ne_zero.mp hv)
        (one_le_edgeMatrix v)⟩

/-- A hyperbolic `n`-simplex has zero volume iff it is degenerate. -/
theorem simplexVolume_eq_zero_iff {v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))} :
    simplexVolume v = 0 ↔ ¬ IsNondegenerateSimplex v :=
  ⟨fun h0 hv ↦ (simplexVolume_pos_iff.mpr hv).ne' h0,
    simplexVolume_eq_zero_of_not_isNondegenerateSimplex⟩

/-- Hyperbolic volume is invariant under orthochronous Lorentz isometries `O⁺(1, n)`. -/
@[simp] theorem simplexVolume_hyperboloidMap
    {L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
    (hq : ∀ x, minkowskiNormSq (L x) = minkowskiNormSq x)
    (hL : MapsTo L (futureCone (EuclideanSpace ℝ (Fin n)))
      (futureCone (EuclideanSpace ℝ (Fin n))))
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    simplexVolume (fun i ↦ hyperboloidMap hq hL (v i)) = simplexVolume v := by
  rw [simplexVolume_eq_projSimplexVolume_uncond, simplexVolume_eq_projSimplexVolume_uncond,
    edgeMatrix_hyperboloidMap]

/-- Hyperbolic volume is invariant under vertex permutations `S_{n+1}`. -/
theorem simplexVolume_comp_perm (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n)))
    (σ : Equiv.Perm (Fin (n + 1))) : simplexVolume (v ∘ σ) = simplexVolume v := by
  rw [simplexVolume_def, simplexVolume_def, kleinSimplexHull_comp_perm]

/-- Two hyperbolic `n`-simplices with equal edge matrices have equal volume. -/
theorem simplexVolume_eq_of_edgeMatrix_eq
    {v w : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))}
    (hE : edgeMatrix v = edgeMatrix w) : simplexVolume v = simplexVolume w := by
  rw [simplexVolume_eq_projSimplexVolume_uncond, simplexVolume_eq_projSimplexVolume_uncond, hE]

/-- Universal upper bound `simplexVolume v ≤ √|det (edgeMatrix v)| / n!`. -/
theorem simplexVolume_le_sqrt_abs_det_div_factorial
    (v : Fin (n + 1) → hyperboloid (EuclideanSpace ℝ (Fin n))) :
    simplexVolume v ≤ Real.sqrt |(edgeMatrix v).det| / (n.factorial : ℝ) := by
  rw [simplexVolume_eq_projSimplexVolume_uncond]
  exact projSimplexVolume_le_sqrt_abs_det_div_factorial (one_le_edgeMatrix v)

/-- In dimension `0`, every hyperbolic `0`-simplex has volume `1`. -/
theorem simplexVolume_zero_eq_one (v : Fin 1 → hyperboloid (EuclideanSpace ℝ (Fin 0))) :
    simplexVolume v = 1 := by
  rw [simplexVolume_eq_projSimplexVolume_uncond, projSimplexVolume_def]
  have hE : edgeMatrix v = 1 := by ext i j; fin_cases i; fin_cases j; simp
  rw [hE, Matrix.det_one, abs_one, Real.sqrt_one, one_mul]
  have hQ : ∀ u : Fin 0 → ℝ, simplexQuadForm (1 : Matrix (Fin 1) (Fin 1) ℝ) u = 1 := fun u ↦ by
    rw [simplexQuadForm_def]; simp [baryCoord_zero]
  simp_rw [hQ, Real.one_rpow]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_stdSimplexSet 0]
  norm_num [Nat.factorial]

/-- Explicit 3D hyperbolic tetrahedron volume formula in terms of `-(edgeMatrix v).det`. -/
theorem simplexVolume_three_eq (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) :
    simplexVolume v = Real.sqrt (-(edgeMatrix v).det) *
      ∫ u in stdSimplexSet 3, ((simplexQuadForm (edgeMatrix v) u) ^ 2)⁻¹ := by
  rw [simplexVolume_eq_projSimplexVolume_uncond, projSimplexVolume_three_eq,
    abs_of_nonpos (det_edgeMatrix_nonpos_three v)]

/-- Explicit 3D upper bound `simplexVolume v ≤ √(-(edgeMatrix v).det) / 6`. -/
theorem simplexVolume_three_le (v : Fin 4 → hyperboloid (EuclideanSpace ℝ (Fin 3))) :
    simplexVolume v ≤ Real.sqrt (-(edgeMatrix v).det) / 6 := by
  have h := simplexVolume_le_sqrt_abs_det_div_factorial v
  rw [abs_of_nonpos (det_edgeMatrix_nonpos_three v)] at h
  simpa [Nat.factorial] using h

end MainTheorems

/-! ### 5. Non-vacuity positive and negative witnesses -/

section Witnesses

/-- Positive witness: `orthogonalSimplex n` has strictly positive hyperbolic volume for all `n`. -/
theorem simplexVolume_orthogonalSimplex_pos (n : ℕ) :
    0 < simplexVolume (orthogonalSimplex n) :=
  simplexVolume_pos_iff.mpr (isNondegenerateSimplex_orthogonalSimplex n)

/-- Concrete rational upper bound `simplexVolume (orthogonalSimplex 3) ≤ 9 / 128`. -/
theorem simplexVolume_orthogonalSimplex_three_le :
    simplexVolume (orthogonalSimplex 3) ≤ 9 / 128 := by
  have h := simplexVolume_three_le (orthogonalSimplex 3)
  rw [det_edgeMatrix_orthogonalSimplex_three] at h
  have hsqrt : Real.sqrt (-(-(729 / 4096 : ℝ))) = 27 / 64 := by
    rw [neg_neg, show (729 / 4096 : ℝ) = (27 / 64) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h; linarith

/-- Negative witness: for `n ≥ 1`, any constant vertex tuple has zero hyperbolic volume. -/
theorem simplexVolume_const_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (p : hyperboloid (EuclideanSpace ℝ (Fin n))) :
    simplexVolume (fun _ : Fin (n + 1) ↦ p) = 0 :=
  simplexVolume_eq_zero_of_not_isNondegenerateSimplex (not_isNondegenerateSimplex_const hn p)

/-- Negative witness at `HyperboloidSpace.origin` (`n ≥ 1`): constant tuple has volume `0`. -/
theorem simplexVolume_const_origin_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    simplexVolume (fun _ : Fin (n + 1) ↦ (HyperboloidSpace.origin :
      HyperboloidSpace (EuclideanSpace ℝ (Fin n))).toHyperboloid) = 0 :=
  simplexVolume_eq_zero_of_not_isNondegenerateSimplex (not_isNondegenerateSimplex_const_origin hn)

end Witnesses

end TauCeti.Hyperboloid
