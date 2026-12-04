/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symmetrization.MeanWidthBounds

import PaperLib.Geometry.Convex.ConvexJoin
import PaperLib.Geometry.Convex.OrthogonalGroup
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Directional Width, Mean Width, and Hadwiger's Rotation Mean Theorem

This module develops directional width, mean width, finite Minkowski averages, rotation means, and
Hadwiger's rotation mean approximation theorem for convex bodies `ConvexBody E` in real inner
product spaces, proved unconditionally under standard Lean axioms:

- **Directional width and mean width**: `PaperLib.ConvexBody.dirWidth` ($w_K(y) = H_K(y) + H_K(-y)$)
  and `PaperLib.ConvexBody.meanWidth` ($W(K) = \int_{S(E)} w_K(y) \, d\sigma(y)$) against
  `TauCeti.Probability.uniformSphereMeasure E`, together with evenness, Minkowski additivity,
  positive homogeneity, translation and orthogonal-isometry invariance, closed-ball evaluations
  (`w_{B(c, r)}(y) = 2 r ‖y‖` and `W(B(c, r)) = 2 r`), `meanWidth K = 2 * K.meanRadius`, the
  unnormalized surface-measure formula `meanWidth_eq_div_toSphere_integral`, and strict positivity
  for convex bodies with nonempty interior.
- **Set-level Minkowski averages and rotation means**: `PaperLib.Set.minkowskiAvg`
  ($m^{-1} \sum_j s_j$) with monotonicity and preservation of openness (`0 < m`), boundedness,
  nonemptiness, and convexity (including under orthogonal images `g j '' Ω`), together with
  `PaperLib.ConvexBody.rotationMean` ($m^{-1} \sum_{j=0}^{m-1} g_j K$ for `0 < m`), its carrier
  formula `coe_rotationMean`, support-function and directional-width averaging, mean-radius and
  mean-width invariance, circumradius contraction, and containment
  `PaperLib.Set.minkowskiAvg (fun j ↦ g j '' Ω) ⊆ rotationMean hm g K`.
- **Hadwiger's rotation mean approximation theorem**: for any nontrivial finite-dimensional real
  inner product space `E` (and in particular `EuclideanSpace ℝ (Fin n)` with `[NeZero n]`), every
  convex body `K` admits finite rotation means arbitrarily close in the Hausdorff metric to the
  centered ball of radius `K.meanRadius`
  (`PaperLib.ConvexBody.exists_rotationMean_dist_closedBall_lt_of_nontrivial`,
  `PaperLib.ConvexBody.exists_rotationMean_dist_closedBall_lt`), proved probabilistically via the
  product Haar measure on $O(E)^m$, Chebyshev's inequality, a finite $\delta$-net on $S(E)$, and
  circumradius-Lipschitzness of centered support functions. As a corollary, every nonempty open
  bounded convex set $\Omega \subseteq E$ has a finite Minkowski rotation average contained in the
  open ball $B(0, L(\overline{\Omega}) + \varepsilon)$
  (`PaperLib.ConvexBody.exists_rotationMean_open_subset_ball`).
- **General segment and axis-aligned rectangle evaluations**: directional width
  (`w_{[a, b]}(y) = |⟪b - a, y⟫_ℝ|` in arbitrary real inner product spaces) and exact planar
  mean-width formulas in `EuclideanSpace ℝ (Fin 2)` for an arbitrary closed segment `[a, b]`
  (`2 * ‖b - a‖ / π`) and an arbitrary axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]`
  (`2 * ((b₀ - a₀) + (b₁ - a₁)) / π`).

## Main definitions

- `PaperLib.ConvexBody.dirWidth`: directional width $w_K(y) = H_K(y) + H_K(-y)$.
- `PaperLib.ConvexBody.meanWidth`: mean width $W(K) = \int_{S(E)} w_K(y)\,d\sigma_E(y)$.
- `PaperLib.Set.minkowskiAvg`: finite Minkowski average $m^{-1} \sum_{j=0}^{m-1} s_j$ of sets.
- `PaperLib.ConvexBody.rotationMean`: finite rotation mean $m^{-1} \sum_{j=0}^{m-1} g_j K$.
- `PaperLib.ConvexBody.closureOfBoundedConvex`: closure of a nonempty bounded convex set as a
  `ConvexBody`.
- `PaperLib.ConvexBody.segmentBody`: closed line segment `[a, b]` bundled as a `ConvexBody`.
- `PaperLib.ConvexBody.axisRect`: axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]` in
  `EuclideanSpace ℝ (Fin 2)` bundled as a `ConvexBody`.

## Main results

- `PaperLib.ConvexBody.meanWidth_eq_two_mul_meanRadius`,
  `PaperLib.ConvexBody.meanWidth_eq_div_toSphere_integral`,
  `PaperLib.ConvexBody.meanWidth_closedBall`,
  `PaperLib.ConvexBody.meanWidth_pos_of_interior_nonempty`
- `PaperLib.Set.isOpen_minkowskiAvg`, `PaperLib.Set.isBounded_minkowskiAvg`,
  `PaperLib.Set.nonempty_minkowskiAvg`, `PaperLib.Set.convex_minkowskiAvg`
- `PaperLib.ConvexBody.coe_rotationMean`, `PaperLib.ConvexBody.innerSupportFun_rotationMean`,
  `PaperLib.ConvexBody.dirWidth_rotationMean`, `PaperLib.ConvexBody.meanRadius_rotationMean`,
  `PaperLib.ConvexBody.meanWidth_rotationMean`, `PaperLib.ConvexBody.circumradius_rotationMean_le`,
  `PaperLib.ConvexBody.minkowskiAvg_image_subset_rotationMean`
- `PaperLib.ConvexBody.exists_rotationMean_dist_closedBall_lt_of_nontrivial`,
  `PaperLib.ConvexBody.exists_rotationMean_dist_closedBall_lt`,
  `PaperLib.ConvexBody.exists_rotationMean_open_subset_ball`
- `PaperLib.ConvexBody.dirWidth_segmentBody`,
  `PaperLib.ConvexBody.meanWidth_segmentBody_euclideanFinTwo`,
  `PaperLib.ConvexBody.dirWidth_axisRect`, `PaperLib.ConvexBody.meanWidth_axisRect`

## References

- Hugo Hadwiger, *Vorlesungen über Inhalt, Oberfläche und Isoperimetrie*, Springer, 1957,
  doi:10.1007/978-3-642-94702-5.
- Rolf Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, Cambridge University Press, 1993,
  doi:10.1017/cbo9780511526282.
- Franck Barthe, *An extremal property of the mean width of the simplex*, Mathematische Annalen,
  1998, doi:10.1007/s002080050166.
-/

public section

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Pointwise

/-! ### Directional width and mean width -/

namespace PaperLib.ConvexBody

open _root_.ConvexBody

section DirectionalWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directional width $w_K(y) = H_K(y) + H_K(-y)$ of a convex body $K$ along a vector $y \in E$
in a real inner product space $E$. -/
@[expose] noncomputable def dirWidth (K : ConvexBody E) (y : E) : ℝ :=
  K.innerSupportFun y + K.innerSupportFun (-y)

/-- Definitional unfolding of `PaperLib.ConvexBody.dirWidth`. -/
theorem dirWidth_def (K : ConvexBody E) (y : E) :
    dirWidth K y = K.innerSupportFun y + K.innerSupportFun (-y) := rfl

@[simp, grind =]
theorem dirWidth_zero (K : ConvexBody E) : dirWidth K 0 = 0 := by
  simp [dirWidth_def]

@[simp, grind =]
theorem dirWidth_neg (K : ConvexBody E) (y : E) : dirWidth K (-y) = dirWidth K y := by
  simp [dirWidth_def, add_comm]

/-- Directional width of a convex body is nonnegative in every direction. -/
theorem dirWidth_nonneg (K : ConvexBody E) (y : E) : 0 ≤ dirWidth K y := by
  obtain ⟨x, hx⟩ := K.nonempty
  have h1 := K.inner_le_innerSupportFun y hx
  have h2 := K.inner_le_innerSupportFun (-y) hx
  rw [inner_neg_right] at h2
  rw [dirWidth_def]
  linarith

/-- Monotonicity of `PaperLib.ConvexBody.dirWidth` under convex-body inclusion. -/
theorem dirWidth_mono {K L : ConvexBody E} (hKL : K ≤ L) (y : E) :
    dirWidth K y ≤ dirWidth L y :=
  add_le_add (K.innerSupportFun_mono hKL y) (K.innerSupportFun_mono hKL (-y))

/-- Continuity of `dirWidth K : E → ℝ`. -/
theorem continuous_dirWidth (K : ConvexBody E) : Continuous (dirWidth K) :=
  K.continuous_innerSupportFun.add (K.continuous_innerSupportFun.comp continuous_neg)

/-- Continuity of `dirWidth K` restricted to the unit sphere `Metric.sphere 0 1`. -/
theorem continuous_dirWidth_on_sphere (K : ConvexBody E) :
    Continuous fun y : sphere (0 : E) 1 ↦ dirWidth K y.1 :=
  (continuous_dirWidth K).comp continuous_subtype_val

@[simp, grind =]
theorem dirWidth_add (K L : ConvexBody E) (y : E) :
    dirWidth (K + L) y = dirWidth K y + dirWidth L y := by
  simp only [dirWidth_def, innerSupportFun_add]
  ring

/-- Nonnegative homogeneity of `PaperLib.ConvexBody.dirWidth` under scalar dilation of the body. -/
theorem dirWidth_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (y : E) :
    dirWidth (c • K) y = c * dirWidth K y := by
  rw [dirWidth_def, dirWidth_def, innerSupportFun_smul_left_of_nonneg hc,
    innerSupportFun_smul_left_of_nonneg hc, mul_add]

private theorem innerSupportFun_singleton (x₀ u : E) :
    (singleton x₀).innerSupportFun u = ⟪x₀, u⟫_ℝ := by
  rw [innerSupportFun_def, coe_singleton, image_singleton, csSup_singleton]

@[simp, grind =]
theorem dirWidth_singleton (z y : E) : dirWidth (singleton z) y = 0 := by
  rw [dirWidth_def, innerSupportFun_singleton, innerSupportFun_singleton, inner_neg_right,
    add_neg_cancel]

/-- Translation invariance of `PaperLib.ConvexBody.dirWidth`. -/
@[grind =]
theorem dirWidth_translate (z : E) (K : ConvexBody E) (y : E) :
    dirWidth (singleton z + K) y = dirWidth K y := by
  rw [dirWidth_add, dirWidth_singleton, zero_add]

@[simp, grind =]
theorem dirWidth_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) (y : E) :
    dirWidth (K.map f.toLinearIsometry.toContinuousLinearMap) y = dirWidth K (f.symm y) := by
  rw [dirWidth_def, dirWidth_def, innerSupportFun_map_isometryEquiv,
    innerSupportFun_map_isometryEquiv, map_neg]

@[simp, grind =]
theorem dirWidth_closedBall [FiniteDimensional ℝ E] (c : E) {r : ℝ} (hr : 0 ≤ r) (y : E) :
    dirWidth (closedBall c _ hr) y = 2 * r * ‖y‖ := by
  rw [dirWidth_def, innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual,
    supportFun_closedBall, supportFun_closedBall, map_neg, neg_apply, norm_neg,
    LinearIsometryEquiv.norm_map]
  ring

end DirectionalWidth

section MeanWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean width $W(K) = \int_{S(E)} w_K(y) \, d\sigma(y)$ of a convex body $K$, integrated
against the normalized uniform sphere measure `TauCeti.Probability.uniformSphereMeasure E`. -/
@[expose] noncomputable def meanWidth (K : ConvexBody E) : ℝ :=
  ∫ y : sphere (0 : E) 1, dirWidth K y.1 ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `PaperLib.ConvexBody.meanWidth`. -/
theorem meanWidth_def (K : ConvexBody E) :
    meanWidth K =
      ∫ y : sphere (0 : E) 1, dirWidth K y.1 ∂TauCeti.Probability.uniformSphereMeasure E := rfl

/-- Integrability of `dirWidth K` on the unit sphere against `uniformSphereMeasure E`. -/
theorem integrable_dirWidth_uniformSphereMeasure (K : ConvexBody E) :
    Integrable (fun y : sphere (0 : E) 1 ↦ dirWidth K y.1)
      (TauCeti.Probability.uniformSphereMeasure E) :=
  (continuous_dirWidth_on_sphere K).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Mean width equals twice the mean radius: `meanWidth K = 2 * K.meanRadius`. -/
theorem meanWidth_eq_two_mul_meanRadius (K : ConvexBody E) :
    meanWidth K = 2 * K.meanRadius := by
  have hint_neg : Integrable (fun y : sphere (0 : E) 1 ↦ K.innerSupportFun (-y.1))
      (TauCeti.Probability.uniformSphereMeasure E) :=
    (K.continuous_innerSupportFun.comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hneg : ∫ y : sphere (0 : E) 1, K.innerSupportFun (-y.1)
      ∂TauCeti.Probability.uniformSphereMeasure E = K.meanRadius := by
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 :=
      Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
    have hg : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
    have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E) hg.aemeasurable
      K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
    rw [(LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure] at hmap
    rw [meanRadius_def, hmap]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [meanWidth_def]
  simp_rw [dirWidth_def]
  rw [integral_add K.integrable_innerSupportFun_uniformSphereMeasure hint_neg,
    ← meanRadius_def, hneg, two_mul]

/-- Mean width expressed via Mathlib's unnormalized spherical surface measure `volume.toSphere`. -/
theorem meanWidth_eq_div_toSphere_integral (K : ConvexBody E) :
    meanWidth K =
      ((volume : Measure E).toSphere.real univ)⁻¹ *
        ∫ y : sphere (0 : E) 1, dirWidth K y.1 ∂(volume : Measure E).toSphere := by
  rw [meanWidth_def, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]

/-- The mean width of every convex body is nonnegative. -/
theorem meanWidth_nonneg (K : ConvexBody E) : 0 ≤ meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius]
  linarith [K.meanRadius_nonneg]

/-- Monotonicity of `PaperLib.ConvexBody.meanWidth` under convex-body inclusion. -/
theorem meanWidth_mono {K L : ConvexBody E} (hKL : K ≤ L) :
    meanWidth K ≤ meanWidth L := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius]
  linarith [meanRadius_le_of_le hKL]

@[simp, grind =]
theorem meanWidth_add (K L : ConvexBody E) :
    meanWidth (K + L) = meanWidth K + meanWidth L := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_add, meanWidth_eq_two_mul_meanRadius,
    meanWidth_eq_two_mul_meanRadius]
  ring

/-- Nonnegative homogeneity of `PaperLib.ConvexBody.meanWidth`. -/
theorem meanWidth_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    meanWidth (c • K) = c * meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_smul_of_nonneg hc,
    meanWidth_eq_two_mul_meanRadius]
  ring

@[simp, grind =]
theorem meanWidth_singleton (z : E) : meanWidth (singleton z) = 0 := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_singleton, mul_zero]

/-- Translation invariance of `PaperLib.ConvexBody.meanWidth`. -/
@[grind =]
theorem meanWidth_translate (z : E) (K : ConvexBody E) :
    meanWidth (singleton z + K) = meanWidth K := by
  rw [meanWidth_add, meanWidth_singleton, zero_add]

@[simp, grind =]
theorem meanWidth_map_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    meanWidth (K.map f.toLinearIsometry.toContinuousLinearMap) = meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_map_linearIsometryEquiv,
    meanWidth_eq_two_mul_meanRadius]

@[simp, grind =]
theorem meanWidth_closedBall [Nontrivial E] (c : E) {r : ℝ} (hr : 0 ≤ r) :
    meanWidth (closedBall c _ hr) = 2 * r := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_closedBall_center c hr]

/-- Every convex body with nonempty interior in a nontrivial finite-dimensional real inner product
space has strictly positive mean width. -/
theorem meanWidth_pos_of_interior_nonempty [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) : 0 < meanWidth K := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hr2 : 0 < r / 2 := half_pos hr
  have hle : closedBall x₀ _ hr2.le ≤ K := fun x hx ↦ by
    rw [ConvexBody.mem_closedBall] at hx
    exact interior_subset (hball (Metric.mem_ball.mpr (by linarith)))
  calc (0 : ℝ) < 2 * (r / 2) := by linarith
    _ = meanWidth (closedBall x₀ _ hr2.le) := (meanWidth_closedBall x₀ hr2.le).symm
    _ ≤ meanWidth K := meanWidth_mono hle

/-- Every convex body with nonempty interior in a nontrivial finite-dimensional real inner product
space has strictly positive mean radius. -/
theorem meanRadius_pos_of_interior_nonempty [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) : 0 < K.meanRadius := by
  have hW := meanWidth_pos_of_interior_nonempty hK
  rw [meanWidth_eq_two_mul_meanRadius] at hW
  linarith

end MeanWidth

end PaperLib.ConvexBody

/-! ### Set-level Minkowski averages -/

namespace PaperLib.Set

open _root_.Set

section MinkowskiAvg

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The Minkowski average $m^{-1} \sum_{j=0}^{m-1} s_j$ of a finite family of subsets
`s : Fin m → Set E`. -/
@[expose] noncomputable def minkowskiAvg {m : ℕ} (s : Fin m → Set E) : Set E :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, s j

/-- Definitional unfolding of `PaperLib.Set.minkowskiAvg`. -/
theorem minkowskiAvg_def {m : ℕ} (s : Fin m → Set E) :
    minkowskiAvg s = (m : ℝ)⁻¹ • ∑ j : Fin m, s j := rfl

@[grind =]
theorem mem_minkowskiAvg_iff {m : ℕ} {s : Fin m → Set E} {x : E} :
    x ∈ minkowskiAvg s ↔ ∃ v : Fin m → E, (∀ j, v j ∈ s j) ∧ (m : ℝ)⁻¹ • ∑ j, v j = x := by
  rw [minkowskiAvg_def, mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v, hv, rfl⟩ := (mem_fintype_sum s y).mp hy
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨∑ j, v j, (mem_fintype_sum s _).mpr ⟨v, hv, rfl⟩, rfl⟩

/-- Monotonicity of `PaperLib.Set.minkowskiAvg` under pointwise inclusion of summands. -/
theorem minkowskiAvg_mono {m : ℕ} {s t : Fin m → Set E} (hst : ∀ j, s j ⊆ t j) :
    minkowskiAvg s ⊆ minkowskiAvg t :=
  smul_set_mono (finsetSum_subset_finsetSum Finset.univ s t fun j _ ↦ hst j)

/-- A Minkowski average of nonempty sets is nonempty. -/
theorem nonempty_minkowskiAvg {m : ℕ} {s : Fin m → Set E} (hs : ∀ j, (s j).Nonempty) :
    (minkowskiAvg s).Nonempty := by
  choose v hv using hs
  exact ⟨(m : ℝ)⁻¹ • ∑ j, v j, mem_minkowskiAvg_iff.mpr ⟨v, hv, rfl⟩⟩

/-- A Minkowski average of convex sets is convex. -/
theorem convex_minkowskiAvg {m : ℕ} {s : Fin m → Set E} (hs : ∀ j, Convex ℝ (s j)) :
    Convex ℝ (minkowskiAvg s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨v, hv, rfl⟩ := mem_minkowskiAvg_iff.mp hx
  obtain ⟨w, hw, rfl⟩ := mem_minkowskiAvg_iff.mp hy
  refine mem_minkowskiAvg_iff.mpr ⟨fun j ↦ a • v j + b • w j,
    fun j ↦ hs j (hv j) (hw j) ha hb hab, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add,
    smul_comm (m : ℝ)⁻¹ a, smul_comm (m : ℝ)⁻¹ b]

end MinkowskiAvg

section MinkowskiAvgNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Minkowski average of `m > 0` open sets is open. -/
theorem isOpen_minkowskiAvg {m : ℕ} (hm : 0 < m) {s : Fin m → Set E} (hs : ∀ j, IsOpen (s j)) :
    IsOpen (minkowskiAvg s) := by
  rw [minkowskiAvg_def]
  have hm_ne : ((m : ℝ)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  have hsum : IsOpen (∑ j : Fin m, s j) := by
    let j₀ : Fin m := ⟨0, hm⟩
    rw [← Finset.add_sum_erase Finset.univ s (Finset.mem_univ j₀)]
    exact (hs j₀).add_right
  exact hsum.smul₀ hm_ne

/-- A Minkowski average of bounded sets is bounded. -/
theorem isBounded_minkowskiAvg {m : ℕ} {s : Fin m → Set E}
    (hs : ∀ j, Bornology.IsBounded (s j)) :
    Bornology.IsBounded (minkowskiAvg s) := by
  have hrad : ∀ j : Fin m, ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ s j, ‖y‖ ≤ R := fun j ↦ by
    obtain ⟨R, hR⟩ := (hs j).subset_closedBall (0 : E)
    refine ⟨max R 0, le_max_right _ _, fun y hy ↦ ?_⟩
    exact (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left _ _)
  choose R _ hR using hrad
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨(m : ℝ)⁻¹ * ∑ j, R j, fun x hx ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_minkowskiAvg_iff.mp hx
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ v).trans ?_) (by positivity)
  exact Finset.sum_le_sum fun j _ ↦ hR j (v j) (hv j)

/-- A Minkowski average of `m > 0` orthogonal images of an open set is open. -/
theorem isOpen_minkowskiAvg_image_linearIsometryEquiv {m : ℕ} (hm : 0 < m)
    (g : Fin m → (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} (hΩ : IsOpen Ω) :
    IsOpen (minkowskiAvg fun j ↦ g j '' Ω) :=
  isOpen_minkowskiAvg hm fun j ↦ (g j).toHomeomorph.isOpenMap Ω hΩ

/-- A Minkowski average of orthogonal images of a bounded set is bounded. -/
theorem isBounded_minkowskiAvg_image_linearIsometryEquiv {m : ℕ}
    (g : Fin m → (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    Bornology.IsBounded (minkowskiAvg fun j ↦ g j '' Ω) :=
  isBounded_minkowskiAvg fun j ↦ (g j).lipschitzWith.isBounded_image hΩ

/-- A Minkowski average of orthogonal images of a nonempty set is nonempty. -/
theorem nonempty_minkowskiAvg_image_linearIsometryEquiv {m : ℕ}
    (g : Fin m → (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} (hΩ : Ω.Nonempty) :
    (minkowskiAvg fun j ↦ g j '' Ω).Nonempty :=
  nonempty_minkowskiAvg fun j ↦ hΩ.image (g j)

/-- A Minkowski average of orthogonal images of a convex set is convex. -/
theorem convex_minkowskiAvg_image_linearIsometryEquiv {m : ℕ}
    (g : Fin m → (E ≃ₗᵢ[ℝ] E)) {Ω : Set E} (hΩ : Convex ℝ Ω) :
    Convex ℝ (minkowskiAvg fun j ↦ g j '' Ω) :=
  convex_minkowskiAvg fun j ↦ hΩ.linear_image (g j).toLinearMap

end MinkowskiAvgNormed

end PaperLib.Set

/-! ### Rotation means of convex bodies -/

namespace PaperLib.ConvexBody

open _root_.ConvexBody

section RotationMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coercion of a finite Minkowski sum of convex bodies to `Set E`. -/
theorem coe_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ConvexBody E) :
    ((∑ j ∈ s, F j : ConvexBody E) : Set E) = ∑ j ∈ s, (F j : Set E) := by
  let coeHom : ConvexBody E →+ Set E :=
    { toFun := fun K ↦ (K : Set E)
      map_zero' := coe_zero
      map_add' := coe_add }
  exact map_sum coeHom F s

/-- Additivity of `ConvexBody.innerSupportFun` over finite Minkowski sums. -/
theorem innerSupportFun_sum {ι : Type*} (s : Finset ι) (F : ι → ConvexBody E) (u : E) :
    (∑ j ∈ s, F j).innerSupportFun u = ∑ j ∈ s, (F j).innerSupportFun u := by
  let hHom : ConvexBody E →+ ℝ :=
    { toFun := fun K ↦ K.innerSupportFun u
      map_zero' := by
        rw [innerSupportFun_def, coe_zero, image_zero, inner_zero_left, csSup_singleton]
      map_add' := fun K L ↦ innerSupportFun_add K L u }
  exact map_sum hHom F s

/-- The rotation mean $m^{-1} \sum_{j=0}^{m-1} g_j K$ of a convex body $K$ with respect to a
nonempty finite tuple `g : Fin m → (E ≃ₗᵢ[ℝ] E)` (`0 < m`) of orthogonal transformations. -/
@[expose] noncomputable def rotationMean {m : ℕ} (_hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) : ConvexBody E :=
  (m : ℝ)⁻¹ • ∑ j : Fin m, K.map (g j).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.ConvexBody.rotationMean`. -/
theorem rotationMean_def {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E)) (K : ConvexBody E) :
    rotationMean hm g K =
      (m : ℝ)⁻¹ • ∑ j : Fin m, K.map (g j).toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =]
theorem coe_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E)) (K : ConvexBody E) :
    (rotationMean hm g K : Set E) = PaperLib.Set.minkowskiAvg fun j ↦ g j '' (K : Set E) := by
  rw [rotationMean_def, coe_smul, coe_finset_sum, PaperLib.Set.minkowskiAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coe_map]
  rfl

@[simp, grind =]
theorem innerSupportFun_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) (u : E) :
    (rotationMean hm g K).innerSupportFun u =
      (m : ℝ)⁻¹ * ∑ j : Fin m, K.innerSupportFun ((g j).symm u) := by
  rw [rotationMean_def, innerSupportFun_smul_left_of_nonneg (by positivity),
    innerSupportFun_sum]
  simp only [innerSupportFun_map_isometryEquiv]

@[simp, grind =]
theorem dirWidth_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) (u : E) :
    dirWidth (rotationMean hm g K) u =
      (m : ℝ)⁻¹ * ∑ j : Fin m, dirWidth K ((g j).symm u) := by
  rw [dirWidth_def, innerSupportFun_rotationMean, innerSupportFun_rotationMean, ← mul_add,
    ← Finset.sum_add_distrib]
  simp only [map_neg, dirWidth_def]

/-- Rotation averaging never increases the circumradius of a convex body. -/
theorem circumradius_rotationMean_le {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) : (rotationMean hm g K).circumradius ≤ K.circumradius := by
  refine circumradius_le_iff.mpr fun x hx ↦ ?_
  rw [← SetLike.mem_coe, coe_rotationMean] at hx
  obtain ⟨v, hv, rfl⟩ := PaperLib.Set.mem_minkowskiAvg_iff.mp hx
  have hv_le : ∀ j : Fin m, ‖v j‖ ≤ K.circumradius := fun j ↦ by
    obtain ⟨w, hw, hgw⟩ := hv j
    rw [← hgw, LinearIsometryEquiv.norm_map]
    exact K.norm_le_circumradius hw
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (m : ℝ)⁻¹ * ‖∑ j : Fin m, v j‖
      ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖v j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ v) (by positivity)
    _ ≤ (m : ℝ)⁻¹ * ∑ _j : Fin m, K.circumradius :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hv_le j) (by positivity)
    _ = K.circumradius := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hm_pos.ne']

/-- If `Ω ⊆ K`, then the set-level Minkowski average of `g j '' Ω` is contained in the rotation
mean `rotationMean hm g K`. -/
theorem minkowskiAvg_image_subset_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    {Ω : Set E} {K : ConvexBody E} (hΩ : Ω ⊆ (K : Set E)) :
    PaperLib.Set.minkowskiAvg (fun j ↦ g j '' Ω) ⊆ (rotationMean hm g K : Set E) := by
  rw [coe_rotationMean]
  exact PaperLib.Set.minkowskiAvg_mono fun j ↦ _root_.Set.image_mono hΩ

end RotationMean

section RotationMeanFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bundle the closure of a nonempty bounded convex subset of a finite-dimensional real inner
product space as a `ConvexBody E`. -/
@[expose] def closureOfBoundedConvex {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) : ConvexBody E where
  carrier := closure Ω
  convex' := hΩ_conv.closure
  isCompact' := Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
  nonempty' := hΩ_ne.closure

@[simp, grind =]
theorem coe_closureOfBoundedConvex {Ω : Set E} (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (closureOfBoundedConvex hΩ_conv hΩ_bdd hΩ_ne : Set E) = closure Ω := rfl

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- Additivity of `ConvexBody.meanRadius` over finite Minkowski sums. -/
theorem meanRadius_sum {ι : Type*} (s : Finset ι) (F : ι → ConvexBody E) :
    (∑ j ∈ s, F j).meanRadius = ∑ j ∈ s, (F j).meanRadius := by
  let mHom : ConvexBody E →+ ℝ :=
    { toFun := meanRadius
      map_zero' := by
        rw [show (0 : ConvexBody E) = singleton (0 : E) by ext x; simp]
        exact meanRadius_singleton 0
      map_add' := meanRadius_add }
  exact map_sum mHom F s

/-- Additivity of `PaperLib.ConvexBody.meanWidth` over finite Minkowski sums. -/
theorem meanWidth_sum {ι : Type*} (s : Finset ι) (F : ι → ConvexBody E) :
    meanWidth (∑ j ∈ s, F j) = ∑ j ∈ s, meanWidth (F j) := by
  simp only [meanWidth_eq_two_mul_meanRadius, meanRadius_sum, Finset.mul_sum]

@[simp, grind =]
theorem meanRadius_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) : (rotationMean hm g K).meanRadius = K.meanRadius := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [rotationMean_def, meanRadius_smul_of_nonneg (by positivity), meanRadius_sum]
  simp only [meanRadius_map_linearIsometryEquiv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']

@[simp, grind =]
theorem meanWidth_rotationMean {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E))
    (K : ConvexBody E) : meanWidth (rotationMean hm g K) = meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius, meanRadius_rotationMean, meanWidth_eq_two_mul_meanRadius]

end Measure

end RotationMeanFiniteDimensional

/-! ### Hadwiger's rotation mean approximation theorem -/

section HadwigerTheorem

open scoped Convex

private lemma nontrivial_euclideanSpace_fin (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using NeZero.pos n)

/-- Under the normalized Haar probability measure on `O(E)`, the orbit map `g ↦ g.symm u` of any
unit vector `u` pushes forward to `TauCeti.Probability.uniformSphereMeasure E`. -/
private lemma map_toHomeomorphSphere_symm_orthogonalHaarMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (u : sphere (0 : E) 1) :
    (Convex.orthogonalHaarMeasure E).map
        (fun g : E ≃ₗᵢ[ℝ] E ↦ Convex.toHomeomorphSphere g.symm u) =
      TauCeti.Probability.uniformSphereMeasure E := by
  let φ : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 := fun g ↦ Convex.toHomeomorphSphere g⁻¹ u
  have hφ_eq : (fun g : E ≃ₗᵢ[ℝ] E ↦ Convex.toHomeomorphSphere g.symm u) = φ := rfl
  rw [hφ_eq]
  have hφ_cont : Continuous φ :=
    Convex.continuous_toHomeomorphSphere_prod.comp (continuous_inv.prodMk continuous_const)
  have hφ_meas : Measurable φ := hφ_cont.measurable
  set ν : Measure (sphere (0 : E) 1) := (Convex.orthogonalHaarMeasure E).map φ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  have hν_inv : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E)) ν := by
    intro k _
    rw [Measure.map_map (Convex.measurable_toHomeomorphSphere k) hφ_meas]
    have hcomp : Convex.toHomeomorphSphere k ∘ φ = φ ∘ (fun g : E ≃ₗᵢ[ℝ] E ↦ g * k⁻¹) := by
      ext g : 2
      simp only [Function.comp_apply, φ, mul_inv_rev, inv_inv, Convex.toHomeomorphSphere_mul,
        Homeomorph.trans_apply]
    rw [hcomp, ← Measure.map_map hφ_meas (measurable_mul_const k⁻¹),
      map_mul_right_eq_self]
  have hσ_inv : Convex.IsGroupInvariantMeasure (⊤ : Subgroup (E ≃ₗᵢ[ℝ] E))
      (TauCeti.Probability.uniformSphereMeasure E) := by
    intro k _
    have hcoe : (Convex.toHomeomorphSphere k : sphere (0 : E) 1 → sphere (0 : E) 1) =
        Subtype.map k (fun x hx ↦ by simpa using hx) := rfl
    rw [hcoe]
    exact k.map_uniformSphereMeasure
  refine (Convex.isClosedOrthogonalSubgroup_top.measure_eq_iff_forall_isGroupInvariantSphereFun
    hν_inv hσ_inv).mpr fun ψ hψ ↦ ?_
  have hconst : ∀ v : sphere (0 : E) 1, ψ v = ψ u := fun v ↦ by
    let r : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (u.1 - v.1))ᗮ.reflection
    have hru : Convex.toHomeomorphSphere r u = v := Subtype.ext <| by
      change (ℝ ∙ (u.1 - v.1))ᗮ.reflection u.1 = v.1
      exact Submodule.reflection_sub
        (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v])
    rw [← hru, hψ.apply_eq (Subgroup.mem_top r) u]
  simp_rw [hconst]
  rw [integral_const, integral_const, probReal_univ, probReal_univ]

private lemma dist_closedBall_meanRadius_rotationMean
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E)) (K : ConvexBody E) :
    dist (rotationMean hm g K) (closedBall (0 : E) _ K.meanRadius_nonneg) =
      ‖(rotationMean hm g K).centeredSupportFunSphere‖ := by
  have hball_eq : closedBall (0 : E) _ K.meanRadius_nonneg =
      closedBall (0 : E) _ (rotationMean hm g K).meanRadius_nonneg := by
    ext x
    simp only [meanRadius_rotationMean]
  rw [hball_eq, dist_closedBall_meanRadius_eq_norm_centeredSupportFunSphere]

/-- **Hadwiger's rotation mean approximation theorem** in any nontrivial finite-dimensional real
inner product space `E`: for every convex body `K : ConvexBody E` and every `ε > 0`, there exist
`m > 0` and orthogonal transformations `g : Fin m → (E ≃ₗᵢ[ℝ] E)` such that
`dist (rotationMean hm g K) (closedBall 0 K.meanRadius_nonneg) < ε`. -/
theorem exists_rotationMean_dist_closedBall_lt_of_nontrivial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (hm : 0 < m) (g : Fin m → (E ≃ₗᵢ[ℝ] E)),
      dist (rotationMean hm g K) (closedBall (0 : E) _ K.meanRadius_nonneg) < ε := by
  -- Step 1: Choose a finite δ-net F on S(E) and sample size m large enough for the union bound.
  set R' : ℝ := K.circumradius + 1
  have hR'_pos : 0 < R' := by linarith [K.circumradius_nonneg]
  set δ : ℝ := ε / (3 * R')
  have hδ : 0 < δ := div_pos hε (by positivity)
  have : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := sphere (0 : E) 1)).totallyBounded δ hδ
  let F : Finset (sphere (0 : E) 1) := ht_fin.toFinset
  have hF_net : ∀ θ : sphere (0 : E) 1, ∃ u ∈ F, ‖θ.1 - u.1‖ < δ := fun θ ↦ by
    obtain ⟨u, hu, hball⟩ := mem_iUnion₂.mp (ht_cov (mem_univ θ))
    exact ⟨u, ht_fin.mem_toFinset.mpr hu,
      by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hball⟩
  set B : ℝ := ‖K.centeredSupportFunSphere‖
  have hB_nonneg : 0 ≤ B := norm_nonneg _
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((F.card : ℝ) * (9 * B ^ 2) / ε ^ 2 + 1)
  have hm : 0 < m := by
    have hnonneg : 0 ≤ (F.card : ℝ) * (9 * B ^ 2) / ε ^ 2 := by positivity
    have hm1 : (1 : ℝ) < (m : ℝ) := by linarith
    exact Nat.cast_pos.mp (zero_lt_one.trans hm1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  -- Step 2: Set up centered support-function random variables on the product Haar space O(E)^m.
  set μ : Measure (E ≃ₗᵢ[ℝ] E) := Convex.orthogonalHaarMeasure E
  set P : Measure (Fin m → (E ≃ₗᵢ[ℝ] E)) := Measure.pi fun _ : Fin m ↦ μ
  let f : sphere (0 : E) 1 → (E ≃ₗᵢ[ℝ] E) → ℝ :=
    fun u h ↦ K.centeredSupportFun (h.symm u.1)
  let S : sphere (0 : E) 1 → (Fin m → (E ≃ₗᵢ[ℝ] E)) → ℝ :=
    fun u g ↦ ∑ j : Fin m, f u (g j)
  have hf_cont : ∀ u : sphere (0 : E) 1, Continuous (f u) := fun u ↦ by
    change Continuous fun h : E ≃ₗᵢ[ℝ] E ↦
      K.centeredSupportFun (Convex.toHomeomorphSphere h⁻¹ u).1
    exact K.continuous_centeredSupportFun_on_sphere.comp
      (Convex.continuous_toHomeomorphSphere_prod.comp (continuous_inv.prodMk continuous_const))
  have hf_bound : ∀ u h, |f u h| ≤ B := fun u h ↦ by
    have hle := ContinuousMap.norm_coe_le_norm K.centeredSupportFunSphere
      (Convex.toHomeomorphSphere h.symm u)
    simpa only [centeredSupportFunSphere_apply, Real.norm_eq_abs,
      Convex.toHomeomorphSphere_apply] using hle
  have hf_memLp : ∀ u : sphere (0 : E) 1, MemLp (f u) 2 μ := fun u ↦
    MemLp.of_bound (hf_cont u).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun h ↦ by simpa [Real.norm_eq_abs] using hf_bound u h)
  have hf_mean : ∀ u : sphere (0 : E) 1, ∫ h, f u h ∂μ = 0 := fun u ↦ by
    let φ : (E ≃ₗᵢ[ℝ] E) → sphere (0 : E) 1 := fun h ↦ Convex.toHomeomorphSphere h.symm u
    have hφ_meas : Measurable φ :=
      (Convex.continuous_toHomeomorphSphere_prod.comp
        (continuous_inv.prodMk continuous_const)).measurable
    have hmap := integral_map (μ := μ) hφ_meas.aemeasurable
      K.continuous_centeredSupportFun_on_sphere.aestronglyMeasurable
    rw [map_toHomeomorphSphere_symm_orthogonalHaarMeasure u,
      K.integral_centeredSupportFun_uniformSphereMeasure] at hmap
    exact hmap.symm
  have hf_var : ∀ u : sphere (0 : E) 1, variance (f u) μ ≤ B ^ 2 := fun u ↦ by
    have hle := variance_le_sq_of_bounded (μ := μ) (a := -B) (b := B)
      (Filter.Eventually.of_forall fun h ↦ abs_le.mp (hf_bound u h))
      (hf_cont u).measurable.aemeasurable
    calc variance (f u) μ ≤ ((B - -B) / 2) ^ 2 := hle
      _ = B ^ 2 := by ring
  -- Step 3: Bound the tail of S u via independence and Chebyshev's inequality, then union-bound.
  have hS_memLp : ∀ u : sphere (0 : E) 1, MemLp (S u) 2 P := fun u ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (hf_memLp u).comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ μ) j)
  have hS_mean : ∀ u : sphere (0 : E) 1, P[S u] = 0 := fun u ↦ by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        Integrable (fun g : Fin m → (E ≃ₗᵢ[ℝ] E) ↦ f u (g j)) P := fun j _ ↦
      ((hf_memLp u).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin m ↦ μ) j)).integrable one_le_two
    change ∫ g, ∑ j : Fin m, f u (g j) ∂P = 0
    rw [integral_finsetSum Finset.univ hint]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ μ) j
    have hmap := integral_map (μ := P) hmp.measurable.aemeasurable
      (hf_cont u).aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans (hf_mean u)
  have hS_var : ∀ u : sphere (0 : E) 1, variance (S u) P ≤ (m : ℝ) * B ^ 2 := fun u ↦ by
    have hsum_eq : S u = ∑ j : Fin m, fun g : Fin m → (E ≃ₗᵢ[ℝ] E) ↦ f u (g j) := by
      ext g; simp [S]
    rw [hsum_eq, variance_sum_pi (fun _ : Fin m ↦ hf_memLp u)]
    calc ∑ _j : Fin m, variance (f u) μ
        ≤ ∑ _j : Fin m, B ^ 2 := Finset.sum_le_sum fun _ _ ↦ hf_var u
      _ = (m : ℝ) * B ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcheb : ∀ u : sphere (0 : E) 1,
      P {g : Fin m → (E ≃ₗᵢ[ℝ] E) | (m : ℝ) * (ε / 3) ≤ |S u g|} ≤
        ENNReal.ofReal ((9 * B ^ 2) / ((m : ℝ) * ε ^ 2)) := fun u ↦ by
    have hc_pos : 0 < (m : ℝ) * (ε / 3) := by positivity
    have hbase := meas_ge_le_variance_div_sq (hS_memLp u) hc_pos
    rw [hS_mean u] at hbase
    simp only [sub_zero] at hbase
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    have hdiv : variance (S u) P / ((m : ℝ) * (ε / 3)) ^ 2 ≤
        ((m : ℝ) * B ^ 2) / ((m : ℝ) * (ε / 3)) ^ 2 :=
      div_le_div_of_nonneg_right (hS_var u) (sq_nonneg _)
    refine hdiv.trans_eq ?_
    field_simp [hm_pos.ne', hε.ne']
    ring
  set Bad : Set (Fin m → (E ≃ₗᵢ[ℝ] E)) :=
    ⋃ u ∈ F, {g : Fin m → (E ≃ₗᵢ[ℝ] E) | (m : ℝ) * (ε / 3) ≤ |S u g|}
  have hBad_lt : P Bad < P univ := by
    have hle : P Bad ≤ ENNReal.ofReal ((F.card : ℝ) * (9 * B ^ 2) / ((m : ℝ) * ε ^ 2)) := by
      calc P Bad
          ≤ ∑ u ∈ F, P {g : Fin m → (E ≃ₗᵢ[ℝ] E) | (m : ℝ) * (ε / 3) ≤ |S u g|} :=
            measure_biUnion_finset_le F _
        _ ≤ ∑ _u ∈ F, ENNReal.ofReal ((9 * B ^ 2) / ((m : ℝ) * ε ^ 2)) :=
            Finset.sum_le_sum fun u _ ↦ hcheb u
        _ = (F.card : ℝ≥0∞) * ENNReal.ofReal ((9 * B ^ 2) / ((m : ℝ) * ε ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((F.card : ℝ) * (9 * B ^ 2) / ((m : ℝ) * ε ^ 2)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; ring
    have hlt_one : (F.card : ℝ) * (9 * B ^ 2) / ((m : ℝ) * ε ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have h1 : (F.card : ℝ) * (9 * B ^ 2) / ε ^ 2 < (m : ℝ) := by linarith
      rw [div_lt_iff₀ (sq_pos_of_pos hε)] at h1
      linarith
    rw [measure_univ]
    exact hle.trans_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hlt_one)
  -- Step 4: Pick a good tuple g ∉ Bad and extend the ε/3 net bound to S(E) via R'-Lipschitzness.
  have hBad_ne_univ : Bad ≠ univ := fun h ↦ (h ▸ hBad_lt).false
  obtain ⟨g, hg⟩ : ∃ g : Fin m → (E ≃ₗᵢ[ℝ] E), g ∉ Bad := by
    by_contra h
    push Not at h
    exact hBad_ne_univ (eq_univ_iff_forall.mpr h)
  refine ⟨m, hm, g, ?_⟩
  have hcent_eq : ∀ u : sphere (0 : E) 1,
      (rotationMean hm g K).centeredSupportFun u.1 = (m : ℝ)⁻¹ * S u g := fun u ↦ by
    rw [centeredSupportFun_apply, innerSupportFun_rotationMean, meanRadius_rotationMean]
    dsimp only [S, f]
    simp_rw [centeredSupportFun_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hm_pos.ne']
  have hnet_lt : ∀ u ∈ F, |(rotationMean hm g K).centeredSupportFun u.1| < ε / 3 := fun u hu ↦ by
    have hg_not : ¬ ((m : ℝ) * (ε / 3) ≤ |S u g|) := fun hle ↦
      hg (mem_iUnion₂.mpr ⟨u, hu, hle⟩)
    have hS_lt : |S u g| < (m : ℝ) * (ε / 3) := lt_of_not_ge hg_not
    rw [hcent_eq u, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    calc (m : ℝ)⁻¹ * |S u g| < (m : ℝ)⁻¹ * ((m : ℝ) * (ε / 3)) :=
          mul_lt_mul_of_pos_left hS_lt (inv_pos.mpr hm_pos)
      _ = ε / 3 := inv_mul_cancel_left₀ hm_pos.ne' _
  have hnorm_le : ‖(rotationMean hm g K).centeredSupportFunSphere‖ ≤ 2 * ε / 3 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro θ
    obtain ⟨u, hu, hθu⟩ := hF_net θ
    rw [centeredSupportFunSphere_apply, Real.norm_eq_abs]
    have hlip : |(rotationMean hm g K).centeredSupportFun θ.1 -
        (rotationMean hm g K).centeredSupportFun u.1| ≤ R' * ‖θ.1 - u.1‖ := by
      refine ((rotationMean hm g K).abs_centeredSupportFun_sub_le θ.1 u.1).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (circumradius_rotationMean_le hm g K).trans (by dsimp [R']; linarith)
    have htri : |(rotationMean hm g K).centeredSupportFun θ.1| ≤
        |(rotationMean hm g K).centeredSupportFun θ.1 -
          (rotationMean hm g K).centeredSupportFun u.1| +
        |(rotationMean hm g K).centeredSupportFun u.1| := by
      simpa [sub_add_cancel] using abs_add_le
        ((rotationMean hm g K).centeredSupportFun θ.1 -
          (rotationMean hm g K).centeredSupportFun u.1)
        ((rotationMean hm g K).centeredSupportFun u.1)
    have hRδ : R' * ‖θ.1 - u.1‖ ≤ ε / 3 := by
      calc R' * ‖θ.1 - u.1‖ ≤ R' * δ := mul_le_mul_of_nonneg_left hθu.le hR'_pos.le
        _ = ε / 3 := by dsimp [δ]; field_simp [hR'_pos.ne']
    linarith [hnet_lt u hu]
  rw [dist_closedBall_meanRadius_rotationMean]
  linarith

/-- **Hadwiger's rotation mean approximation theorem** on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`):
for every convex body `K` and `ε > 0`, there exist `m > 0` and orthogonal transformations
`g : Fin m → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))` such that
`dist (rotationMean hm g K) (closedBall 0 K.meanRadius_nonneg) < ε`. -/
theorem exists_rotationMean_dist_closedBall_lt {n : ℕ} [NeZero n]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (hm : 0 < m)
      (g : Fin m → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))),
      dist (rotationMean hm g K)
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) _ K.meanRadius_nonneg) < ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_fin n
  exact exists_rotationMean_dist_closedBall_lt_of_nontrivial K hε

/-- Open-convex corollary of Hadwiger's rotation mean theorem: in any nontrivial
finite-dimensional real inner product space `E`, for every nonempty open bounded convex set
`Ω ⊆ E`, letting `K` be the convex body `closure Ω`, one has `0 < K.meanRadius` and for every
`ε > 0` there exist `m > 0` and orthogonal transformations `g : Fin m → (E ≃ₗᵢ[ℝ] E)` such that
`PaperLib.Set.minkowskiAvg (fun j ↦ g j '' Ω) ⊆ Metric.ball 0 (K.meanRadius + ε)`. -/
theorem exists_rotationMean_open_subset_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    let K : ConvexBody E := closureOfBoundedConvex hΩ_conv hΩ_bdd hΩ_ne
    0 < K.meanRadius ∧
      ∃ m : ℕ, 0 < m ∧
        ∃ g : Fin m → (E ≃ₗᵢ[ℝ] E),
          PaperLib.Set.minkowskiAvg (fun j ↦ g j '' Ω) ⊆
            Metric.ball (0 : E) (K.meanRadius + ε) := by
  let K : ConvexBody E := closureOfBoundedConvex hΩ_conv hΩ_bdd hΩ_ne
  have hK_int : (interior (K : Set E)).Nonempty :=
    hΩ_ne.mono (hΩ_open.subset_interior_iff.mpr subset_closure)
  refine ⟨meanRadius_pos_of_interior_nonempty hK_int, ?_⟩
  obtain ⟨m, hm, g, hdist⟩ := exists_rotationMean_dist_closedBall_lt_of_nontrivial K hε
  refine ⟨m, hm, g, fun x hx ↦ ?_⟩
  have hxM : x ∈ rotationMean hm g K :=
    minkowskiAvg_image_subset_rotationMean hm g subset_closure hx
  have hle_ball := (rotationMean hm g K).le_closedBall_meanRadius_add_norm_centeredSupportFunSphere
  have hx_norm : ‖x‖ ≤ (rotationMean hm g K).meanRadius +
      ‖(rotationMean hm g K).centeredSupportFunSphere‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hle_ball hxM
  rw [dist_closedBall_meanRadius_rotationMean] at hdist
  rw [meanRadius_rotationMean] at hx_norm
  rw [Metric.mem_ball, dist_zero_right]
  linarith

end HadwigerTheorem

/-! ### General segment and axis-aligned rectangle mean-width formulas -/

section SegmentAndRectangleMeanWidth

private lemma integral_abs_coordOne_uniformSphereMeasure_finTwo :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |θ.1 1|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmap := integral_map
    (μ := (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))))
    TauCeti.circleSphereHomeomorph.measurable.aemeasurable
    (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp
      continuous_subtype_val)).aestronglyMeasurable
  rw [TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle] at hmap
  change ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (abs ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ∘ Subtype.val) θ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi
  rw [hmap, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  have hfun : (fun x : ℝ ↦
      (abs ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ∘ Subtype.val)
        (TauCeti.circleSphereHomeomorph (x : AddCircle (2 * Real.pi)))) =
      fun x : ℝ ↦ |Real.sin x| := by
    ext x
    simp [TauCeti.circleSphereHomeomorph_coe]
  rw [zero_add, hfun, smul_eq_mul]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x|) volume 0 Real.pi :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x|) volume Real.pi (2 * Real.pi) :=
    (continuous_abs.comp Real.continuous_sin).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have h1 : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
    have hcongr : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = ∫ x in (0 : ℝ)..Real.pi, Real.sin x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le Real.pi_pos.le] at hx
        exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)
    rw [hcongr, integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  have h2 : ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| = 2 := by
    have hcongr : ∫ x in Real.pi..(2 * Real.pi), |Real.sin x| =
        ∫ x in Real.pi..(2 * Real.pi), -Real.sin x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
        have hnn : 0 ≤ Real.sin (x - Real.pi) :=
          Real.sin_nonneg_of_mem_Icc ⟨by linarith [hx.1], by linarith [hx.2]⟩
        rw [Real.sin_sub_pi] at hnn
        exact abs_of_nonpos (by linarith)
    rw [hcongr, intervalIntegral.integral_neg, integral_sin, Real.cos_pi, Real.cos_two_pi]
    norm_num
  rw [h1, h2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

private lemma integral_abs_coordZero_uniformSphereMeasure_finTwo :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |θ.1 0|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi := by
  let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
      invFun := fun x ↦ WithLp.toLp 2 ![x 1, x 0]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl
      norm_map' := fun x ↦ by
        change ‖(WithLp.toLp 2 ![x 1, x 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖x‖
        simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, add_comm] }
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map swap fun x hx ↦ by simpa using hx
  have hg : Measurable g := swap.continuous.measurable.subtype_map _
  have hmap := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    hg.aemeasurable
    (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
      continuous_subtype_val)).aestronglyMeasurable
  rw [swap.map_uniformSphereMeasure] at hmap
  change ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (abs ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ∘ Subtype.val) θ
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi
  rw [hmap]
  have heq : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (abs ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ∘ Subtype.val) (g θ)) =
      fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |θ.1 1| := by
    ext θ; rfl
  rw [heq, integral_abs_coordOne_uniformSphereMeasure_finTwo]

/-- Spherical $L^1$ integral of `θ ↦ |⟪v, θ⟫_ℝ|` in `EuclideanSpace ℝ (Fin 2)`. -/
private lemma integral_abs_inner_uniformSphereMeasure_finTwo (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |⟪v, θ.1⟫_ℝ|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
        2 * ‖v‖ / Real.pi := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let w : EuclideanSpace ℝ (Fin 2) := ‖v‖ • e₀
  have hw_norm : ‖w‖ = ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg v), he₀_norm, mul_one]
  let f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ℝ ∙ (w - v))ᗮ.reflection
  have hfw : f w = v := Submodule.reflection_sub hw_norm
  have hfun : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |⟪v, θ.1⟫_ℝ|) =
      fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ ‖v‖ * |(f.symm θ.1) 0| := by
    ext θ
    have hinner : ⟪v, θ.1⟫_ℝ = ‖v‖ * (f.symm θ.1) 0 := by
      calc ⟪v, θ.1⟫_ℝ
          = ⟪f w, θ.1⟫_ℝ := by rw [hfw]
        _ = ⟪w, f.symm θ.1⟫_ℝ := LinearIsometryEquiv.inner_map_eq_flip f w θ.1
        _ = ‖v‖ * ⟪e₀, f.symm θ.1⟫_ℝ := by simp [w, real_inner_smul_left]
        _ = ‖v‖ * (f.symm θ.1) 0 := by
            simp [e₀, EuclideanSpace.inner_single_left]
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg v)]
  rw [hfun, integral_const_mul]
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map f.symm fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.symm.continuous.measurable.subtype_map _
  have hmap := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
    hg.aemeasurable
    (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
      continuous_subtype_val)).aestronglyMeasurable
  rw [f.symm.map_uniformSphereMeasure] at hmap
  have hint : ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, |(f.symm θ.1) 0|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi := by
    change ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (abs ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ∘ Subtype.val) (g θ)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2 / Real.pi
    rw [← hmap]
    exact integral_abs_coordZero_uniformSphereMeasure_finTwo
  rw [hint]
  ring

/-- The closed line segment $[a, b] = \{(1 - t) a + t b \mid t \in [0, 1]\}$ in a real normed
space `E`, bundled as a `ConvexBody E`. -/
@[expose] def segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : ConvexBody E where
  carrier := _root_.segment ℝ a b
  convex' := convex_segment a b
  isCompact' := by
    rw [segment_eq_image ℝ a b]
    exact (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  nonempty' := ⟨a, left_mem_segment ℝ a b⟩

/-- The underlying set of `PaperLib.ConvexBody.segmentBody a b` is `_root_.segment ℝ a b`. -/
@[simp, grind =]
theorem coe_segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
    (segmentBody a b : Set E) = _root_.segment ℝ a b := rfl

/-- Membership characterization for `PaperLib.ConvexBody.segmentBody`. -/
@[simp, grind =]
theorem mem_segmentBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b x : E} :
    x ∈ segmentBody a b ↔ x ∈ _root_.segment ℝ a b := Iff.rfl

/-- Inner support function of a closed line segment `[a, b]`:
`H_{[a, b]}(u) = max ⟪a, u⟫_ℝ ⟪b, u⟫_ℝ`. -/
@[simp, grind =]
theorem innerSupportFun_segmentBody {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b u : E) : (segmentBody a b).innerSupportFun u = max ⟪a, u⟫_ℝ ⟪b, u⟫_ℝ := by
  refine le_antisymm ((segmentBody a b).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [mem_segmentBody, segment_eq_image ℝ a b] at hx
    rcases hx with ⟨t, ht, rfl⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc (1 - t) * ⟪a, u⟫_ℝ + t * ⟪b, u⟫_ℝ
        ≤ (1 - t) * max ⟪a, u⟫_ℝ ⟪b, u⟫_ℝ + t * max ⟪a, u⟫_ℝ ⟪b, u⟫_ℝ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
      _ = max ⟪a, u⟫_ℝ ⟪b, u⟫_ℝ := by ring
  · exact max_le
      ((segmentBody a b).inner_le_innerSupportFun u (left_mem_segment ℝ a b))
      ((segmentBody a b).inner_le_innerSupportFun u (right_mem_segment ℝ a b))

/-- Directional width of a closed line segment `[a, b]` in any real inner product space `E`:
`dirWidth (segmentBody a b) y = |⟪b - a, y⟫_ℝ|`. -/
@[simp, grind =]
theorem dirWidth_segmentBody {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b y : E) : dirWidth (segmentBody a b) y = |⟪b - a, y⟫_ℝ| := by
  rw [dirWidth_def, innerSupportFun_segmentBody, innerSupportFun_segmentBody,
    inner_neg_right, inner_neg_right, inner_sub_left]
  rcases le_total ⟪a, y⟫_ℝ ⟪b, y⟫_ℝ with h | h
  · rw [max_eq_right h, max_eq_left (neg_le_neg h), abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_le_neg h), abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- Mean width of an arbitrary closed line segment `[a, b]` in `EuclideanSpace ℝ (Fin 2)`:
`meanWidth (segmentBody a b) = 2 * ‖b - a‖ / π`. -/
theorem meanWidth_segmentBody_euclideanFinTwo (a b : EuclideanSpace ℝ (Fin 2)) :
    meanWidth (segmentBody a b) = 2 * ‖b - a‖ / Real.pi := by
  rw [meanWidth_def]
  simp_rw [dirWidth_segmentBody]
  exact integral_abs_inner_uniformSphereMeasure_finTwo (b - a)

/-- The axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]` in `EuclideanSpace ℝ (Fin 2)` for
`a₀ ≤ b₀` and `a₁ ≤ b₁`, bundled as a `ConvexBody`. -/
@[expose] def axisRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}
  convex' := by
    have hset : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} =
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 ⁻¹' Icc a₀ b₀) ∩
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 ⁻¹' Icc a₁ b₁) := rfl
    rw [hset]
    exact ((convex_Icc a₀ b₀).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap).inter
        ((convex_Icc a₁ b₁).linear_preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap)
  isCompact' := by
    let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
    have himg : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} =
        φ '' (Icc a₀ b₀ ×ˢ Icc a₁ b₁) := by
      ext x
      simp only [mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
      constructor
      · rintro ⟨hx0, hx1⟩
        refine ⟨x 0, x 1, ⟨hx0, hx1⟩, ?_⟩
        ext i
        fin_cases i <;> rfl
      · rintro ⟨p₀, p₁, ⟨hp₀, hp₁⟩, rfl⟩
        exact ⟨hp₀, hp₁⟩
    have hcont : Continuous φ :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd)
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  nonempty' := ⟨WithLp.toLp 2 ![a₀, a₁], ⟨⟨le_rfl, h₀⟩, ⟨le_rfl, h₁⟩⟩⟩

/-- The underlying set of `PaperLib.ConvexBody.axisRect h₀ h₁` is
`{x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}`. -/
@[simp, grind =]
theorem coe_axisRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    (axisRect h₀ h₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} := rfl

/-- Membership characterization for `PaperLib.ConvexBody.axisRect`. -/
@[simp, grind =]
theorem mem_axisRect_iff {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ axisRect h₀ h₁ ↔ x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ := Iff.rfl

/-- Inner support function of an axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem innerSupportFun_axisRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (axisRect h₀ h₁).innerSupportFun u =
      max (a₀ * u 0) (b₀ * u 0) + max (a₁ * u 1) (b₁ * u 1) := by
  refine le_antisymm ((axisRect h₀ h₁).innerSupportFun_le_iff.mpr fun x hx ↦ ?_) ?_
  · rw [mem_axisRect_iff] at hx
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hcoord : ∀ {a b t c : ℝ}, t ∈ Icc a b → c * t ≤ max (a * c) (b * c) :=
      fun {a b t c} ht ↦ by
        rcases le_total c 0 with hc | hc
        · exact ((mul_le_mul_of_nonpos_left ht.1 hc).trans_eq (mul_comm c a)).trans
            (le_max_left _ _)
        · exact ((mul_le_mul_of_nonneg_left ht.2 hc).trans_eq (mul_comm c b)).trans
            (le_max_right _ _)
    exact add_le_add (hcoord hx.1) (hcoord hx.2)
  · let x₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![if 0 ≤ u 0 then b₀ else a₀, if 0 ≤ u 1 then b₁ else a₁]
    have hx₀ : x₀ ∈ axisRect h₀ h₁ := by
      rw [mem_axisRect_iff]
      refine ⟨?_, ?_⟩
      · change (if 0 ≤ u 0 then b₀ else a₀) ∈ Icc a₀ b₀
        split_ifs <;> exact ⟨by linarith, by linarith⟩
      · change (if 0 ≤ u 1 then b₁ else a₁) ∈ Icc a₁ b₁
        split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hle := (axisRect h₀ h₁).inner_le_innerSupportFun u hx₀
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hle
    simp only [RCLike.inner_apply, RCLike.conj_to_real, x₀, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hle
    have hterm : ∀ {a b c : ℝ}, a ≤ b →
        c * (if 0 ≤ c then b else a) = max (a * c) (b * c) := fun {a b c} hab ↦ by
      split_ifs with hc
      · rw [mul_comm c b, max_eq_right (mul_le_mul_of_nonneg_right hab hc)]
      · have hc' : c ≤ 0 := le_of_not_ge hc
        rw [mul_comm c a, max_eq_left (mul_le_mul_of_nonpos_right hab hc')]
    rw [hterm h₀, hterm h₁] at hle
    exact hle

/-- Directional width of an axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]` in
`EuclideanSpace ℝ (Fin 2)`:
`dirWidth (axisRect h₀ h₁) y = (b₀ - a₀) * |y 0| + (b₁ - a₁) * |y 1|`. -/
@[simp, grind =]
theorem dirWidth_axisRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (y : EuclideanSpace ℝ (Fin 2)) :
    dirWidth (axisRect h₀ h₁) y = (b₀ - a₀) * |y 0| + (b₁ - a₁) * |y 1| := by
  rw [dirWidth_def, innerSupportFun_axisRect, innerSupportFun_axisRect]
  have hterm : ∀ {a b t : ℝ}, a ≤ b →
      max (a * t) (b * t) + max (a * -t) (b * -t) = (b - a) * |t| := fun {a b t} hab ↦ by
    rcases le_total t 0 with ht | ht
    · have h1 : b * t ≤ a * t := mul_le_mul_of_nonpos_right hab ht
      have h2 : a * -t ≤ b * -t := mul_le_mul_of_nonneg_right hab (neg_nonneg.mpr ht)
      rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos ht]
      ring
    · have h1 : a * t ≤ b * t := mul_le_mul_of_nonneg_right hab ht
      have h2 : b * -t ≤ a * -t := mul_le_mul_of_nonpos_right hab (neg_nonpos.mpr ht)
      rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg ht]
      ring
  change max (a₀ * y 0) (b₀ * y 0) + max (a₁ * y 1) (b₁ * y 1) +
      (max (a₀ * -y 0) (b₀ * -y 0) + max (a₁ * -y 1) (b₁ * -y 1)) =
    (b₀ - a₀) * |y 0| + (b₁ - a₁) * |y 1|
  linarith [hterm h₀ (t := y 0), hterm h₁ (t := y 1)]

/-- Mean width of an arbitrary axis-aligned rectangle `[a₀, b₀] × [a₁, b₁]` in
`EuclideanSpace ℝ (Fin 2)`:
`meanWidth (axisRect h₀ h₁) = 2 * ((b₀ - a₀) + (b₁ - a₁)) / π`. -/
theorem meanWidth_axisRect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    meanWidth (axisRect h₀ h₁) = 2 * ((b₀ - a₀) + (b₁ - a₁)) / Real.pi := by
  rw [meanWidth_def]
  simp_rw [dirWidth_axisRect]
  have hint0 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |θ.1 0|)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
    (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ |θ.1 1|)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) :=
    (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous.comp
      continuous_subtype_val)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (hint0.const_mul (b₀ - a₀)) (hint1.const_mul (b₁ - a₁)),
    integral_const_mul, integral_const_mul,
    integral_abs_coordZero_uniformSphereMeasure_finTwo,
    integral_abs_coordOne_uniformSphereMeasure_finTwo]
  ring

end SegmentAndRectangleMeanWidth

end PaperLib.ConvexBody
