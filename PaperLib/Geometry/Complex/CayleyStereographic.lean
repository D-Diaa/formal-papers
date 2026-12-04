/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic

import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# One-Dimensional Stereographic Projection and the Boundary Cayley Transform

This module develops one-dimensional stereographic projection `Real.stereoProj1D` from
$S^1 \subset \mathbb{R}^2$ to the real projective line `OnePoint ℝ` together with its inverse
`Real.stereoProj1DInv` and coordinate swap `Real.coordSwap2D`, and relates them explicitly to
the complex Cayley transform `Complex.cayleyTransform` and `Complex.cayleyTransformInv` on the
unit circle.

## Main declarations

* `Real.stereoProj1D`, `Real.stereoProj1DInv`, `Real.northPole2D_mem_sphere`,
  `Real.stereoProj1DEquiv`: one-dimensional stereographic projection from $(0, 1) \in S^1$ to
  `OnePoint ℝ`, its algebraic inverse, and the resulting homeomorphism
  $S^1 \simeq_t \widehat{\mathbb{R}}$.
* `Real.coordSwap2D`: coordinate involution $(x_0, x_1) \mapsto (x_1, x_0)$ on $\mathbb{R}^2$.
* `Complex.cayleyTransform_mem_circle_ofReal`, `Complex.cayleyTransform_ofReal_ne_one`,
  `Complex.cayleyTransform_cayleyTransformInv`, `Complex.cayleyTransformInv_cayleyTransform`:
  circle boundary mapping and mutual inversion formulas away from the poles $1$ and $-i$.
* `Complex.cayleyTransformInv_circle_eq`,
  `Complex.cayleyTransformInv_circle_eq_neg_stereoProj1D`,
  `Complex.cayleyTransformInv_coe_circle_eq`,
  `Complex.cayleyTransformInv_coe_circle_eq_neg_stereoProj1D`,
  `Complex.cayleyTransform_ofReal_coords`, `Complex.cayleyCircleEquiv`: explicit identification
  of the boundary inverse Cayley transform with negated coordinate-swapped one-dimensional
  stereographic projection.
-/

public section

open Filter Metric Set Topology
open scoped OnePoint

private lemma isEmbedding_of_local_inv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {g : Y → X}
    (hinv : ∀ x, g (f x) = x) (hg : ∀ x, ContinuousAt g (f x)) :
    Topology.IsEmbedding f := by
  refine Topology.IsEmbedding.mk (Topology.isInducing_iff_nhds.mpr fun t ↦ ?_)
    fun a b h ↦ by rw [← hinv a, h, hinv b]
  refine le_antisymm hf.continuousAt.tendsto.le_comap fun s hs ↦ Filter.mem_comap.mpr
    ⟨g ⁻¹' s, (hg t).preimage_mem_nhds (by simpa only [mem_preimage, hinv t] using hs),
      fun u hu ↦ by simpa only [mem_preimage, hinv u] using hu⟩

namespace Real

/-! ### One-dimensional stereographic projection and coordinate swap -/

/-- One-dimensional stereographic projection from the north pole $(0, 1) \in S^1 \subset
\mathbb{R}^2$ to `OnePoint ℝ`, sending $(x_0, x_1)$ to $x_0 / (1 - x_1)$ for $x_1 \ne 1$ and
$(x_0, 1)$ to $\infty$. -/
noncomputable def stereoProj1D (x : Fin 2 → ℝ) : OnePoint ℝ :=
  if x 1 = 1 then ∞ else ((x 0 / (1 - x 1) : ℝ) : OnePoint ℝ)

/-- Function-level unfolding of `Real.stereoProj1D`. -/
theorem stereoProj1D_def :
    stereoProj1D = fun x : Fin 2 → ℝ ↦
      if x 1 = 1 then ∞ else ((x 0 / (1 - x 1) : ℝ) : OnePoint ℝ) := (rfl)

/-- `Real.stereoProj1D` sends any vector with second coordinate $1$ to $\infty$. -/
@[simp]
theorem stereoProj1D_north {x : Fin 2 → ℝ} (hx : x 1 = 1) : stereoProj1D x = ∞ := by
  rw [stereoProj1D_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `Real.stereoProj1D` sends any vector with $x_1 \ne 1$ to $x_0 / (1 - x_1)$. -/
@[simp]
theorem stereoProj1D_of_ne_one {x : Fin 2 → ℝ} (hx : x 1 ≠ 1) :
    stereoProj1D x = ((x 0 / (1 - x 1) : ℝ) : OnePoint ℝ) := by
  rw [stereoProj1D_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Inverse one-dimensional stereographic projection $\mathbb{R} \to S^1 \setminus \{(0, 1)\}
\subset \mathbb{R}^2$. -/
noncomputable def stereoProj1DInv (t : ℝ) : Fin 2 → ℝ :=
  ![2 * t / (1 + t ^ 2), (t ^ 2 - 1) / (1 + t ^ 2)]

/-- Function-level unfolding of `Real.stereoProj1DInv`. -/
theorem stereoProj1DInv_def :
    stereoProj1DInv = fun t : ℝ ↦ ![2 * t / (1 + t ^ 2), (t ^ 2 - 1) / (1 + t ^ 2)] := (rfl)

/-- First coordinate of `Real.stereoProj1DInv`. -/
@[simp, grind =]
theorem stereoProj1DInv_zero (t : ℝ) : stereoProj1DInv t 0 = 2 * t / (1 + t ^ 2) := (rfl)

/-- Second coordinate of `Real.stereoProj1DInv`. -/
@[simp, grind =]
theorem stereoProj1DInv_one (t : ℝ) : stereoProj1DInv t 1 = (t ^ 2 - 1) / (1 + t ^ 2) := (rfl)

/-- `Real.stereoProj1DInv` takes values on the unit circle $S^1 \subset \mathbb{R}^2$. -/
theorem stereoProj1DInv_norm_sq (t : ℝ) :
    stereoProj1DInv t 0 ^ 2 + stereoProj1DInv t 1 ^ 2 = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [stereoProj1DInv_zero, stereoProj1DInv_one]
  field_simp [hden]
  ring

/-- `Real.stereoProj1DInv` never hits the north pole $(0, 1)$. -/
theorem stereoProj1DInv_one_ne_one (t : ℝ) : stereoProj1DInv t 1 ≠ 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [stereoProj1DInv_one]
  intro h
  linarith [(div_eq_iff hden).mp h]

/-- `Real.stereoProj1D` is a left inverse to `Real.stereoProj1DInv` on $\mathbb{R}$. -/
@[simp]
theorem stereoProj1D_stereoProj1DInv (t : ℝ) :
    stereoProj1D (stereoProj1DInv t) = (t : OnePoint ℝ) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  rw [stereoProj1D_of_ne_one (stereoProj1DInv_one_ne_one t), stereoProj1DInv_zero,
    stereoProj1DInv_one]
  congr 1
  field_simp [hden]
  ring

/-- `Real.stereoProj1DInv` is injective on $\mathbb{R}$. -/
theorem stereoProj1DInv_injective : Function.Injective stereoProj1DInv := fun s t h ↦
  OnePoint.coe_injective ((stereoProj1D_stereoProj1DInv s).symm.trans
    ((congrArg stereoProj1D h).trans (stereoProj1D_stereoProj1DInv t)))

/-- `Real.stereoProj1DInv` recovers any unit vector $(x_0, x_1) \in S^1 \setminus \{(0, 1)\}$
from its stereographic coordinate $x_0 / (1 - x_1)$. -/
theorem stereoProj1DInv_stereoProj1D {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1)
    (hx₁ : x 1 ≠ 1) :
    stereoProj1DInv (x 0 / (1 - x 1)) = x := by
  have h1 : 1 - x 1 ≠ 0 := sub_ne_zero.mpr hx₁.symm
  have hden : 1 + (x 0 / (1 - x 1)) ^ 2 = 2 / (1 - x 1) := by
    field_simp [h1]
    linear_combination hx
  ext i
  fin_cases i <;> dsimp
  · rw [stereoProj1DInv_zero, hden]; field_simp [h1]
  · rw [stereoProj1DInv_one, hden]; field_simp [h1]; linear_combination hx

/-- On the unit circle $x_0^2 + x_1^2 = 1$, `Real.stereoProj1D` returns $\infty$ if and only if
$x = (0, 1)$. -/
theorem stereoProj1D_eq_infty_iff {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1) :
    stereoProj1D x = ∞ ↔ x = ![0, 1] := by
  constructor
  · intro h
    by_cases h1 : x 1 = 1
    · have h0 : x 0 = 0 := by nlinarith
      ext i; fin_cases i <;> simp [h0, h1]
    · rw [stereoProj1D_of_ne_one h1] at h
      exact absurd h (OnePoint.coe_ne_infty _)
  · rintro rfl; exact stereoProj1D_north rfl

/-- Coordinate swap $(x_0, x_1) \mapsto (x_1, x_0)$ on $\mathbb{R}^2$. -/
def coordSwap2D (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 1, x 0]

/-- Function-level unfolding of `Real.coordSwap2D`. -/
theorem coordSwap2D_def : coordSwap2D = fun x : Fin 2 → ℝ ↦ ![x 1, x 0] := (rfl)

/-- Zeroth coordinate of `Real.coordSwap2D`. -/
@[simp, grind =]
theorem coordSwap2D_apply_zero (x : Fin 2 → ℝ) : coordSwap2D x 0 = x 1 := (rfl)

/-- First coordinate of `Real.coordSwap2D`. -/
@[simp, grind =]
theorem coordSwap2D_apply_one (x : Fin 2 → ℝ) : coordSwap2D x 1 = x 0 := (rfl)

/-- `Real.coordSwap2D` is an involution on $\mathbb{R}^2$. -/
@[simp]
theorem coordSwap2D_coordSwap2D (x : Fin 2 → ℝ) : coordSwap2D (coordSwap2D x) = x := by
  ext i; fin_cases i <;> simp

/-- `Real.coordSwap2D` preserves the Euclidean norm squared on $\mathbb{R}^2$. -/
theorem coordSwap2D_norm_sq (x : Fin 2 → ℝ) :
    coordSwap2D x 0 ^ 2 + coordSwap2D x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [add_comm]

/-- The north pole $(0, 1)$ lies on the unit circle in $\mathbb{R}^2$. -/
theorem northPole2D_mem_sphere :
    WithLp.toLp 2 ![0, (1 : ℝ)] ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  EuclideanSpace.toLp_mem_sphere_zero_one_iff.mpr (by simp [dotProduct, Fin.sum_univ_two])

/-- The image of `Real.stereoProj1DInv` lies on the unit circle in $\mathbb{R}^2$. -/
theorem stereoProj1DInv_mem_sphere (t : ℝ) :
    WithLp.toLp 2 (stereoProj1DInv t) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [EuclideanSpace.toLp_mem_sphere_zero_one_iff, dotProduct, Fin.sum_univ_two]
  simpa only [← sq] using stereoProj1DInv_norm_sq t

private noncomputable def stereoProj1DInvSphere (t : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 (stereoProj1DInv t), stereoProj1DInv_mem_sphere t⟩

private lemma continuous_stereoProj1DInvSphere : Continuous stereoProj1DInvSphere := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
  have hden : ∀ t : ℝ, 1 + t ^ 2 ≠ 0 := fun t ↦ (by positivity : 0 < 1 + t ^ 2).ne'
  fin_cases i
  · change Continuous fun t : ℝ ↦ stereoProj1DInv t 0
    simp only [stereoProj1DInv_zero]
    exact (continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) hden
  · change Continuous fun t : ℝ ↦ stereoProj1DInv t 1
    simp only [stereoProj1DInv_one]
    exact ((continuous_id.pow 2).sub continuous_const).div
      (continuous_const.add (continuous_id.pow 2)) hden

private lemma isEmbedding_stereoProj1DInvSphere :
    Topology.IsEmbedding stereoProj1DInvSphere := by
  refine isEmbedding_of_local_inv continuous_stereoProj1DInvSphere
    (g := fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 2)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 2)) 1))
    (fun t ↦ ?_) (fun t ↦ ?_)
  · have hden : 1 + t ^ 2 ≠ 0 := by positivity
    change stereoProj1DInv t 0 / (1 - stereoProj1DInv t 1) = t
    rw [stereoProj1DInv_zero, stereoProj1DInv_one]; field_simp [hden]; ring
  · have hden : 1 - (stereoProj1DInvSphere t : EuclideanSpace ℝ (Fin 2)) 1 ≠ 0 :=
      sub_ne_zero.mpr (stereoProj1DInv_one_ne_one t).symm
    change ContinuousAt (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (x : EuclideanSpace ℝ (Fin 2)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 2)) 1))
      (stereoProj1DInvSphere t)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden

private lemma sphere2D_coords_sq (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (x : EuclideanSpace ℝ (Fin 2)).ofLp 0 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 2)).ofLp 1 ^ 2 = 1 := by
  have hs : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
    simp [mem_sphere_zero_iff_norm.mp x.2]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hs
  simpa only [Real.norm_eq_abs, sq_abs] using hs

private lemma sphere2D_ne_northPole_coord_one
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : x ≠ ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩) :
    (x : EuclideanSpace ℝ (Fin 2)).ofLp 1 ≠ 1 := by
  intro h1
  have h0 : (x : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := by
    have := sphere2D_coords_sq x
    nlinarith
  apply hx
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma range_stereoProj1DInvSphere :
    range stereoProj1DInvSphere =
      ({⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  ext x
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩ h
    have h1 : stereoProj1DInv t 1 = 1 := congrArg
      (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        (p : EuclideanSpace ℝ (Fin 2)) 1) h
    exact stereoProj1DInv_one_ne_one t h1
  · intro hx
    refine ⟨(x : EuclideanSpace ℝ (Fin 2)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 2)) 1),
      Subtype.ext (by ext i; exact congrFun (stereoProj1DInv_stereoProj1D
        (sphere2D_coords_sq x) (sphere2D_ne_northPole_coord_one hx)) i)⟩

/-- Stereographic homeomorphism $S^1 \simeq_t \widehat{\mathbb{R}}$ from the unit circle in
$\mathbb{R}^2$ to `OnePoint ℝ`, sending $(0, 1)$ to $\infty$. -/
noncomputable def stereoProj1DEquiv :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ OnePoint ℝ :=
  (OnePoint.equivOfIsEmbeddingOfRangeEq
    ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ stereoProj1DInvSphere
    isEmbedding_stereoProj1DInvSphere range_stereoProj1DInvSphere).symm

/-- Function-level unfolding of `Real.stereoProj1DEquiv`. -/
theorem stereoProj1DEquiv_def :
    ⇑stereoProj1DEquiv = fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      stereoProj1D (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 2))) := by
  funext x
  by_cases hx : x = ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩
  · subst hx
    have hinf : stereoProj1DEquiv ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ = ∞ :=
      (Homeomorph.symm_apply_eq _).mpr (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty
        ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ stereoProj1DInvSphere
        isEmbedding_stereoProj1DInvSphere range_stereoProj1DInvSphere).symm
    rw [hinf, stereoProj1D_north (by simp)]
  · have hx' : x ∈ ({⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩}ᶜ :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := hx
    rw [← range_stereoProj1DInvSphere] at hx'
    obtain ⟨t, rfl⟩ := hx'
    have hcoe : stereoProj1DEquiv (stereoProj1DInvSphere t) = (t : OnePoint ℝ) :=
      (Homeomorph.symm_apply_eq _).mpr (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe
        ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ stereoProj1DInvSphere
        isEmbedding_stereoProj1DInvSphere range_stereoProj1DInvSphere t).symm
    rw [hcoe]
    simp [stereoProj1DInvSphere]

/-- `Real.stereoProj1DEquiv` sends the north pole $(0, 1)$ to $\infty$. -/
@[simp]
theorem stereoProj1DEquiv_northPole :
    stereoProj1DEquiv ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ = ∞ := by
  rw [stereoProj1DEquiv_def]
  exact stereoProj1D_north (by simp)

/-- Away from the north pole $(0, 1)$, `Real.stereoProj1DEquiv` computes $x_0 / (1 - x_1)$. -/
theorem stereoProj1DEquiv_of_ne {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hx : x ≠ ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩) :
    stereoProj1DEquiv x =
      (((x : EuclideanSpace ℝ (Fin 2)) 0 / (1 - (x : EuclideanSpace ℝ (Fin 2)) 1) : ℝ) :
        OnePoint ℝ) := by
  rw [stereoProj1DEquiv_def]
  exact stereoProj1D_of_ne_one (sphere2D_ne_northPole_coord_one hx)

/-- `Real.stereoProj1DEquiv.symm` maps $\infty$ to the north pole $(0, 1)$. -/
@[simp]
theorem stereoProj1DEquiv_symm_infty :
    stereoProj1DEquiv.symm ∞ = ⟨WithLp.toLp 2 ![0, 1], northPole2D_mem_sphere⟩ := (rfl)

/-- `Real.stereoProj1DEquiv.symm` maps $t \in \mathbb{R}$ to `Real.stereoProj1DInv t`. -/
@[simp]
theorem stereoProj1DEquiv_symm_coe (t : ℝ) :
    stereoProj1DEquiv.symm (t : OnePoint ℝ) =
      ⟨WithLp.toLp 2 (stereoProj1DInv t), stereoProj1DInv_mem_sphere t⟩ := (rfl)

end Real

namespace Complex

/-! ### Boundary Cayley transform and circle stereographic identities -/

/-- The Cayley transform maps every real number onto the unit circle $\{w : \|w\| = 1\}$. -/
theorem cayleyTransform_mem_circle_ofReal (t : ℝ) : ‖cayleyTransform (t : ℂ)‖ = 1 := by
  rw [cayleyTransform_apply, norm_div]
  exact TauCeti.norm_sub_I_div_norm_add_I_ofReal t

/-- The Cayley transform of a real number never equals $1$. -/
theorem cayleyTransform_ofReal_ne_one (t : ℝ) : cayleyTransform (t : ℂ) ≠ 1 := by
  rw [cayleyTransform_apply]
  intro h
  have him := congrArg Complex.im ((div_eq_one_iff_eq
    (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))).mp h)
  simp only [sub_im, ofReal_im, I_im, zero_sub, add_im, zero_add] at him
  norm_num at him

/-- Away from $-i$, a point $z$ has unit-modulus Cayley image if and only if
$z \in \mathbb{R}$. -/
theorem norm_cayleyTransform_eq_one_iff {z : ℂ} (hz : z + I ≠ 0) :
    ‖cayleyTransform z‖ = 1 ↔ z.im = 0 := by
  rw [cayleyTransform_apply]
  constructor
  · intro h
    have hle := (TauCeti.norm_sub_I_div_add_I_le_one_iff hz).mp h.le
    have hlt := not_lt.mp fun hpos ↦ by
      have := (TauCeti.norm_sub_I_div_add_I_lt_one_iff hz).mpr hpos
      rw [h] at this
      exact lt_irrefl 1 this
    linarith
  · intro him
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him])]
    simpa only [cayleyTransform_apply] using cayleyTransform_mem_circle_ofReal z.re

/-- `Complex.cayleyTransform` is a left inverse to `Complex.cayleyTransformInv` away from
$1$. -/
theorem cayleyTransform_cayleyTransformInv {w : ℂ} (hw : w ≠ 1) :
    cayleyTransform (cayleyTransformInv w) = w := by
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hden : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by field_simp [h1]; ring
  have hden_ne : I * (1 + w) / (1 - w) + I ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) h1
  rw [cayleyTransform_apply, cayleyTransformInv_apply]
  field_simp [h1, hden_ne]
  ring

/-- `Complex.cayleyTransformInv` is a left inverse to `Complex.cayleyTransform` away from
$-i$. -/
theorem cayleyTransformInv_cayleyTransform {z : ℂ} (hz : z ≠ -I) :
    cayleyTransformInv (cayleyTransform z) = z := by
  have hne : z + I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  rw [cayleyTransformInv_apply, cayleyTransform_apply]
  exact TauCeti.I_mul_one_add_sub_I_div_add_I_div_one_sub hne

private lemma circle_re_sq_add_im_sq {w : ℂ} (hw : ‖w‖ = 1) :
    w.re ^ 2 + w.im ^ 2 = 1 := by
  have := congrArg (· ^ 2) hw
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  linarith

private lemma one_sub_re_ne_zero_of_circle {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    1 - w.re ≠ 0 := fun h ↦ by
  have hre : w.re = 1 := by linarith
  have him : w.im = 0 := by have := circle_re_sq_add_im_sq hw; nlinarith
  exact hw1 (Complex.ext hre him)

private lemma normSq_one_sub_of_circle {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.normSq (1 - w) = 2 * (1 - w.re) := by
  have hnorm := circle_re_sq_add_im_sq hw
  rw [Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub]
  linear_combination hnorm

/-- Real part of `Complex.cayleyTransformInv w` on the punctured unit circle $S^1 \setminus
\{1\}$. -/
theorem cayleyTransformInv_circle_re {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    (cayleyTransformInv w).re = -(w.im / (1 - w.re)) := by
  rw [cayleyTransformInv_apply, div_eq_mul_inv, Complex.mul_re, Complex.inv_re,
    Complex.inv_im, normSq_one_sub_of_circle hw]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, add_re, one_re,
    add_im, one_im, sub_re, sub_im, zero_mul, one_mul, zero_add, zero_sub]
  field_simp [one_sub_re_ne_zero_of_circle hw hw1]; ring

/-- Imaginary part of `Complex.cayleyTransformInv w` vanishes on $S^1 \setminus \{1\}$. -/
theorem cayleyTransformInv_circle_im {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    (cayleyTransformInv w).im = 0 := by
  have hnorm := circle_re_sq_add_im_sq hw
  rw [cayleyTransformInv_apply, div_eq_mul_inv, Complex.mul_im, Complex.inv_re,
    Complex.inv_im, normSq_one_sub_of_circle hw]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, add_re, one_re,
    add_im, one_im, sub_re, sub_im, zero_mul, one_mul, zero_add, zero_sub]
  field_simp [one_sub_re_ne_zero_of_circle hw hw1]; linear_combination -hnorm

/-- On the punctured unit circle $S^1 \setminus \{1\}$, the inverse Cayley transform equals
$-w.\mathrm{im} / (1 - w.\mathrm{re}) \in \mathbb{R} \subset \mathbb{C}$. -/
theorem cayleyTransformInv_circle_eq {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    cayleyTransformInv w = ((-(w.im / (1 - w.re)) : ℝ) : ℂ) :=
  Complex.ext (cayleyTransformInv_circle_re hw hw1) (cayleyTransformInv_circle_im hw hw1)

/-- Main circle stereographic identity: on $S^1 \setminus \{1\}$, `Complex.cayleyTransformInv w`
matches negated coordinate-swapped one-dimensional stereographic projection. -/
theorem cayleyTransformInv_circle_eq_neg_stereoProj1D {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    OnePoint.map Neg.neg (Real.stereoProj1D (Real.coordSwap2D ![w.re, w.im])) =
      ((cayleyTransformInv w).re : OnePoint ℝ) := by
  have hsw1 : Real.coordSwap2D ![w.re, w.im] 1 ≠ 1 := by
    simpa [Real.coordSwap2D_apply_one] using
      (sub_ne_zero.mp (one_sub_re_ne_zero_of_circle hw hw1)).symm
  rw [Real.stereoProj1D_of_ne_one hsw1, Real.coordSwap2D_apply_zero, Real.coordSwap2D_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    OnePoint.map_some, cayleyTransformInv_circle_re hw hw1]

/-- Circle-type specialization of `Complex.cayleyTransformInv_circle_eq`. -/
theorem cayleyTransformInv_coe_circle_eq {w : Circle} (hw : w ≠ 1) :
    cayleyTransformInv (w : ℂ) = (-((w : ℂ).im / (1 - (w : ℂ).re)) : ℝ) :=
  cayleyTransformInv_circle_eq (Circle.norm_coe w) fun h ↦ hw (Circle.ext h)

/-- Circle-type specialization of `Complex.cayleyTransformInv_circle_eq_neg_stereoProj1D`. -/
theorem cayleyTransformInv_coe_circle_eq_neg_stereoProj1D {w : Circle} (hw : w ≠ 1) :
    OnePoint.map Neg.neg (Real.stereoProj1D (Real.coordSwap2D ![(w : ℂ).re, (w : ℂ).im])) =
      ((cayleyTransformInv (w : ℂ)).re : OnePoint ℝ) :=
  cayleyTransformInv_circle_eq_neg_stereoProj1D (Circle.norm_coe w) fun h ↦ hw (Circle.ext h)

/-- Coordinate correspondence for the forward Cayley transform on $\mathbb{R}$:
`cayleyTransform (t : ℂ)` agrees with `Real.coordSwap2D (Real.stereoProj1DInv (-t))`. -/
theorem cayleyTransform_ofReal_coords (t : ℝ) :
    ![(cayleyTransform (t : ℂ)).re, (cayleyTransform (t : ℂ)).im] =
      Real.coordSwap2D (Real.stereoProj1DInv (-t)) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hden_sq : Complex.normSq ((t : ℂ) + I) = 1 + t ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [add_re, ofReal_re, I_re, add_zero, add_im, ofReal_im, I_im, zero_add]; ring
  rw [cayleyTransform_apply, div_eq_mul_inv]
  ext i
  fin_cases i <;> dsimp
  · rw [Real.coordSwap2D_apply_zero, Real.stereoProj1DInv_one, Complex.mul_re, Complex.inv_re,
      Complex.inv_im, hden_sq]
    simp only [sub_re, ofReal_re, I_re, sub_zero, sub_im, ofReal_im, I_im, zero_sub, add_re,
      add_im, add_zero, zero_add]; field_simp [hden]
  · rw [Real.coordSwap2D_apply_one, Real.stereoProj1DInv_zero, Complex.mul_im, Complex.inv_re,
      Complex.inv_im, hden_sq]
    simp only [sub_re, ofReal_re, I_re, sub_zero, sub_im, ofReal_im, I_im, zero_sub, add_re,
      add_im, add_zero, zero_add]; field_simp [hden]; ring

private noncomputable def circleCayleyPt (t : ℝ) : Circle :=
  ⟨cayleyTransform (t : ℂ), mem_sphere_zero_iff_norm.mpr (cayleyTransform_mem_circle_ofReal t)⟩

private lemma continuous_circleCayleyPt : Continuous circleCayleyPt := by
  refine Continuous.subtype_mk ?_ _
  change Continuous fun t : ℝ ↦ cayleyTransform (t : ℂ)
  simp only [cayleyTransform_apply]
  exact (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const)
    fun t ↦ TauCeti.add_I_ne_zero_of_im_nonneg (by simp)

private lemma isEmbedding_circleCayleyPt : Topology.IsEmbedding circleCayleyPt := by
  refine isEmbedding_of_local_inv continuous_circleCayleyPt
    (g := fun w : Circle ↦ (cayleyTransformInv (w : ℂ)).re) (fun t ↦ ?_) (fun t ↦ ?_)
  · change (cayleyTransformInv (cayleyTransform (t : ℂ))).re = t
    rw [cayleyTransformInv_cayleyTransform (fun h ↦ by simpa using congrArg Complex.im h),
      Complex.ofReal_re]
  · have hden : 1 - (circleCayleyPt t : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (cayleyTransform_ofReal_ne_one t).symm
    change ContinuousAt (fun w : Circle ↦ (I * (1 + (w : ℂ)) / (1 - (w : ℂ))).re)
      (circleCayleyPt t)
    exact ContinuousAt.comp Complex.continuous_re.continuousAt
      (((continuous_const.mul (continuous_const.add continuous_subtype_val)).continuousAt).div
        (continuousAt_const.sub continuous_subtype_val.continuousAt) hden)

private lemma circleCayleyPt_cayleyTransformInv {w : Circle} (hw : w ≠ 1) :
    circleCayleyPt (cayleyTransformInv (w : ℂ)).re = w := by
  have hwC : (w : ℂ) ≠ 1 := fun h ↦ hw (Circle.ext h)
  apply Circle.ext
  change cayleyTransform (((cayleyTransformInv (w : ℂ)).re : ℝ) : ℂ) = (w : ℂ)
  rw [show (((cayleyTransformInv (w : ℂ)).re : ℝ) : ℂ) = cayleyTransformInv (w : ℂ) by
      rw [cayleyTransformInv_circle_eq (Circle.norm_coe w) hwC, Complex.ofReal_re],
    cayleyTransform_cayleyTransformInv hwC]

private lemma range_circleCayleyPt : range circleCayleyPt = ({1}ᶜ : Set Circle) := by
  ext w
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  exact ⟨fun ⟨t, ht⟩ h ↦ cayleyTransform_ofReal_ne_one t (congrArg Subtype.val (ht.trans h)),
    fun hw ↦ ⟨(cayleyTransformInv (w : ℂ)).re, circleCayleyPt_cayleyTransformInv hw⟩⟩

/-- Stereographic-Cayley homeomorphism `Circle ≃ₜ OnePoint ℝ` mapping `1` to `∞` and `w ≠ 1`
to `(cayleyTransformInv (w : ℂ)).re`. -/
noncomputable def cayleyCircleEquiv : Circle ≃ₜ OnePoint ℝ :=
  (OnePoint.equivOfIsEmbeddingOfRangeEq (1 : Circle) circleCayleyPt
    isEmbedding_circleCayleyPt range_circleCayleyPt).symm

/-- Function-level unfolding of `Complex.cayleyCircleEquiv`. -/
theorem cayleyCircleEquiv_def :
    ⇑cayleyCircleEquiv = fun w : Circle ↦
      OnePoint.map Neg.neg
        (Real.stereoProj1D (Real.coordSwap2D ![(w : ℂ).re, (w : ℂ).im])) := by
  funext w
  by_cases hw : w = 1
  · subst hw
    have hinf : cayleyCircleEquiv (1 : Circle) = ∞ :=
      (Homeomorph.symm_apply_eq _).mpr (OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty
        (1 : Circle) circleCayleyPt isEmbedding_circleCayleyPt range_circleCayleyPt).symm
    rw [hinf, Real.stereoProj1D_north (by simp [Real.coordSwap2D_apply_one, Circle.coe_one]),
      OnePoint.map_infty]
  · have h1 := OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe (1 : Circle) circleCayleyPt
      isEmbedding_circleCayleyPt range_circleCayleyPt (cayleyTransformInv (w : ℂ)).re
    rw [circleCayleyPt_cayleyTransformInv hw] at h1
    exact ((Homeomorph.symm_apply_eq _).mpr h1.symm).trans
      (cayleyTransformInv_coe_circle_eq_neg_stereoProj1D hw).symm

/-- Pointwise evaluation of `Complex.cayleyCircleEquiv`. -/
theorem cayleyCircleEquiv_apply (w : Circle) :
    cayleyCircleEquiv w =
      OnePoint.map Neg.neg (Real.stereoProj1D (Real.coordSwap2D ![(w : ℂ).re, (w : ℂ).im])) :=
  congrFun cayleyCircleEquiv_def w

/-- `Complex.cayleyCircleEquiv` sends `1 : Circle` to `∞`. -/
@[simp]
theorem cayleyCircleEquiv_one : cayleyCircleEquiv (1 : Circle) = ∞ := by
  rw [cayleyCircleEquiv_apply,
    Real.stereoProj1D_north (by simp [Real.coordSwap2D_apply_one, Circle.coe_one]),
    OnePoint.map_infty]

/-- On `Circle \ {1}`, `Complex.cayleyCircleEquiv` equals `(cayleyTransformInv (w : ℂ)).re`. -/
theorem cayleyCircleEquiv_of_ne_one {w : Circle} (hw : w ≠ 1) :
    cayleyCircleEquiv w = ((cayleyTransformInv (w : ℂ)).re : OnePoint ℝ) :=
  (cayleyCircleEquiv_apply w).trans (cayleyTransformInv_coe_circle_eq_neg_stereoProj1D hw)

/-- `Complex.cayleyCircleEquiv.symm` sends `∞` to `1 : Circle`. -/
@[simp]
theorem cayleyCircleEquiv_symm_infty : cayleyCircleEquiv.symm ∞ = (1 : Circle) := (rfl)

/-- `Complex.cayleyCircleEquiv.symm` sends `t : ℝ` to `cayleyTransform (t : ℂ)`. -/
@[simp]
theorem cayleyCircleEquiv_symm_coe (t : ℝ) :
    (cayleyCircleEquiv.symm (t : OnePoint ℝ) : ℂ) = cayleyTransform (t : ℂ) := (rfl)

/-- Global identification of `Complex.cayleyCircleEquiv` with `Real.stereoProj1D`. -/
theorem cayleyCircleEquiv_eq_neg_stereoProj1D (w : Circle) :
    cayleyCircleEquiv w =
      OnePoint.map Neg.neg (Real.stereoProj1D (Real.coordSwap2D ![(w : ℂ).re, (w : ℂ).im])) :=
  cayleyCircleEquiv_apply w

/-! ### Explicit non-vacuity witnesses -/

/-- Witness at $w = i$: $\mathcal{C}^{-1}(i) = -1$ and stereographic coordinate $1$. -/
theorem cayleyTransformInv_I_eq :
    cayleyTransformInv Complex.I = (-1 : ℝ) ∧
      Real.stereoProj1D (Real.coordSwap2D ![Complex.I.re, Complex.I.im]) =
        ((1 : ℝ) : OnePoint ℝ) :=
  ⟨by rw [cayleyTransformInv_circle_eq norm_I (fun h ↦ by simpa using congrArg Complex.im h)]
      norm_num,
   by rw [Real.stereoProj1D_of_ne_one (by simp [Real.coordSwap2D_apply_one]),
        Real.coordSwap2D_apply_zero, Real.coordSwap2D_apply_one]
      norm_num⟩

/-- Witness at $t = 1$: $\mathcal{C}(1) = -i$. -/
theorem cayleyTransform_one_eq : cayleyTransform (1 : ℂ) = -Complex.I := by
  rw [cayleyTransform_apply, div_eq_iff (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))]
  apply Complex.ext <;> simp

end Complex
