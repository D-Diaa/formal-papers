module

public import PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum
public import PaperLib.Geometry.Euclidean.CirclePackingFdn.PackingRigidity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Koebe-Andreev-Thurston Circle Packing Theorem

This module establishes the Euclidean geometric realization, Möbius invariance, and
rigidity of circle packings on finite planar triangulations and simple graphs, building
on the angle-sum monotonicity and Thurston polytope characterization from
`RadiusAngleSum` and `PackingRigidity`.

## Main results

- `thirdVertex` and its distance, cyclic, similarity, and uniqueness properties in `ℂ`.
- `CirclePacking`, induced-subgraph restriction, Euclidean similarity invariance, and
  Möbius invariance (`CirclePacking.mobius`, `koebe_andreev_thurston_mobius_invariance`)
  via the exact inversive-distance identity (`inversive_distance_identity`).
- `existsUnique_zeroCurvature_radius` and `existsUnique_equilateral_boundary_radius`:
  existence and uniqueness of zero-curvature radius vectors under Thurston's
  combinatorial condition.
- `star_holonomy_eq_one` and `exists_realization_of_shellable`: Euclidean developing
  map realizing any zero-curvature radius vector on a shellable oriented triangulation.
- `packing_rigid_up_to_similarity` and `koebe_andreev_thurston_triangulation`:
  existence and uniqueness (up to orientation-preserving Euclidean similarity) of
  oriented circle packing realizations.
-/

namespace PaperLib.Geometry.Euclidean.CirclePackingFdn.CirclePackingCapstone

open PaperLib.Geometry.Euclidean.CirclePackingFdn.RadiusAngleSum
open PaperLib.Geometry.Euclidean.CirclePackingFdn.PackingRigidity
open scoped BigOperators

section TriangleLayout

/-- The unique positively oriented third vertex `w ∈ ℂ` of a Euclidean triangle with
base vertices `p, q` at distance `r₁ + r₂` and side lengths `r₁ + r₃` (from `p`) and
`r₂ + r₃` (from `q`). -/
noncomputable def thirdVertex (p q : ℂ) (r₁ r₂ r₃ : ℝ) : ℂ :=
  p + (((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) *
    Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) * (q - p)

/-- The distance from `thirdVertex p q r₁ r₂ r₃` to `p` equals `r₁ + r₃`. -/
lemma norm_thirdVertex_sub_left (p q : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hpq : ‖q - p‖ = r₁ + r₂) :
    ‖thirdVertex p q r₁ r₂ r₃ - p‖ = r₁ + r₃ := by
  simp only [thirdVertex, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one, hpq]
  rw [abs_of_pos (by positivity), div_mul_cancel₀ _ (by linarith)]

/-- The distance from `thirdVertex p q r₁ r₂ r₃` to `q` equals `r₂ + r₃`. -/
lemma norm_thirdVertex_sub_right (p q : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hpq : ‖q - p‖ = r₁ + r₂) :
    ‖thirdVertex p q r₁ r₂ r₃ - q‖ = r₂ + r₃ := by
  have h12 : 0 < r₁ + r₂ := by linarith
  have h13 : 0 < r₁ + r₃ := by linarith
  have h23 : 0 < r₂ + r₃ := by linarith
  set θ := triangleAngle r₁ r₂ r₃
  have hsub : thirdVertex p q r₁ r₂ r₃ - q =
      ((((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1) * (q - p) := by
    unfold thirdVertex
    ring
  have hnorm_sq : ‖thirdVertex p q r₁ r₂ r₃ - q‖ ^ 2 = (r₂ + r₃) ^ 2 := by
    rw [hsub, norm_mul, hpq, mul_pow]
    have hfactor :
        ‖(((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1‖ * (r₁ + r₂) =
        ‖((r₁ + r₃ : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - ((r₁ + r₂ : ℝ) : ℂ)‖ := by
      have h12norm : ‖((r₁ + r₂ : ℝ) : ℂ)‖ = r₁ + r₂ := by
        rw [Complex.norm_real, Real.norm_of_nonneg h12.le]
      have h12c : ((r₁ + r₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h12.ne'
      calc
        ‖(((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1‖ * (r₁ + r₂)
          = ‖(((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1‖ *
              ‖((r₁ + r₂ : ℝ) : ℂ)‖ := by rw [h12norm]
        _ = ‖((((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1) *
              ((r₁ + r₂ : ℝ) : ℂ)‖ := by rw [← norm_mul]
        _ = ‖((r₁ + r₃ : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - ((r₁ + r₂ : ℝ) : ℂ)‖ := by
              congr 1
              rw [Complex.ofReal_div, sub_mul, mul_right_comm, div_mul_cancel₀ _ h12c, one_mul]
    have hsq :
        ‖(((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - 1‖ ^ 2 *
          (r₁ + r₂) ^ 2 =
        ‖((r₁ + r₃ : ℝ) : ℂ) * Complex.exp (↑θ * Complex.I) - ((r₁ + r₂ : ℝ) : ℂ)‖ ^ 2 := by
      rw [← mul_pow, hfactor]
    rw [hsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    have hcos : Real.cos θ =
        ((r₁ + r₂) ^ 2 + (r₁ + r₃) ^ 2 - (r₂ + r₃) ^ 2) / (2 * (r₁ + r₂) * (r₁ + r₃)) := by
      dsimp only [θ]
      rw [cos_triangleAngle, triangleCos_eq_law_of_cosines] <;>
        assumption
    have hsc := Real.sin_sq_add_cos_sq θ
    have h2 : 2 * (r₁ + r₂) * (r₁ + r₃) ≠ 0 := by positivity
    calc
      ((r₁ + r₃) * Real.cos θ - (r₁ + r₂)) * ((r₁ + r₃) * Real.cos θ - (r₁ + r₂)) +
          (r₁ + r₃) * Real.sin θ * ((r₁ + r₃) * Real.sin θ)
        = (r₁ + r₃) ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + (r₁ + r₂) ^ 2 -
          2 * (r₁ + r₂) * (r₁ + r₃) * Real.cos θ := by ring
      _ = (r₁ + r₃) ^ 2 + (r₁ + r₂) ^ 2 - 2 * (r₁ + r₂) * (r₁ + r₃) * Real.cos θ := by
          rw [hsc, mul_one]
      _ = (r₂ + r₃) ^ 2 := by
          rw [hcos, mul_div_cancel₀ _ h2]
          ring
  nlinarith [norm_nonneg (thirdVertex p q r₁ r₂ r₃ - q)]

/-- Cyclic symmetry of `thirdVertex`: advancing one vertex around the positively
oriented triangle recovers `p`. -/
lemma thirdVertex_cycle_left (p q : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (_hpq : ‖q - p‖ = r₁ + r₂) :
    thirdVertex q (thirdVertex p q r₁ r₂ r₃) r₂ r₃ r₁ = p := by
  unfold thirdVertex
  have h12 : (r₁ + r₂ : ℝ) ≠ 0 := by positivity
  have h21 : (r₂ + r₁ : ℝ) ≠ 0 := by positivity
  have h23 : (r₂ + r₃ : ℝ) ≠ 0 := by positivity
  have h13 : (r₁ + r₃ : ℝ) ≠ 0 := by positivity
  have hkey : ((r₁ + r₃ : ℝ) : ℂ) * Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) +
      ((r₂ + r₃ : ℝ) : ℂ) * Complex.exp (-(↑(triangleAngle r₂ r₃ r₁) * Complex.I)) =
      ((r₁ + r₂ : ℝ) : ℂ) := by
    have hneg : -(↑(triangleAngle r₂ r₃ r₁) * Complex.I) =
        ↑(-triangleAngle r₂ r₃ r₁) * Complex.I := by
      push_cast
      ring
    rw [hneg]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
        zero_mul, sub_zero]
      rw [cos_triangleAngle r₁ r₂ r₃ hr₁ hr₂ hr₃, cos_triangleAngle r₂ r₃ r₁ hr₂ hr₃ hr₁]
      simp only [triangleCos]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        zero_mul, add_zero]
      rw [sin_triangleAngle r₁ r₂ r₃ hr₁ hr₂ hr₃, sin_triangleAngle r₂ r₃ r₁ hr₂ hr₃ hr₁]
      have hsq : Real.sqrt (r₂ * r₃ * r₁ * (r₂ + r₃ + r₁)) =
          Real.sqrt (r₁ * r₂ * r₃ * (r₁ + r₂ + r₃)) := by
        congr 1
        ring
      rw [hsq]
      field_simp
      ring
  have hkey2 : Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) *
      (((r₁ + r₃ : ℝ) : ℂ) * Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) -
        ((r₁ + r₂ : ℝ) : ℂ)) = -((r₂ + r₃ : ℝ) : ℂ) := by
    have hmul := congr_arg (Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) * ·) hkey
    have hexp : Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) *
        Complex.exp (-(↑(triangleAngle r₂ r₃ r₁) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hmul - ((r₂ + r₃ : ℝ) : ℂ) * hexp
  have hcoeff : (((r₂ + r₁) / (r₂ + r₃) : ℝ) : ℂ) *
      Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) *
      ((((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) *
        Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) - 1) = -1 := by
    set E₁ := Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I)
    set E₂ := Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I)
    have h12c : ((r₁ + r₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h12
    have h23c : ((r₂ + r₃ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h23
    push_cast at h12c h23c hkey2 ⊢
    field_simp
    linear_combination ((r₁ : ℂ) + r₂) * hkey2
  calc q + (((r₂ + r₁) / (r₂ + r₃) : ℝ) : ℂ) *
        Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) *
        (p + (((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) *
          Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) * (q - p) - q)
      = q + (((r₂ + r₁) / (r₂ + r₃) : ℝ) : ℂ) *
        Complex.exp (↑(triangleAngle r₂ r₃ r₁) * Complex.I) *
        ((((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) *
          Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) - 1) * (q - p) := by ring
    _ = q + (-1) * (q - p) := by rw [hcoeff]
    _ = p := by ring

/-- Cyclic symmetry of `thirdVertex`: advancing two vertices around the positively
oriented triangle recovers `q`. -/
lemma thirdVertex_cycle_right (p q : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hpq : ‖q - p‖ = r₁ + r₂) :
    thirdVertex (thirdVertex p q r₁ r₂ r₃) p r₃ r₁ r₂ = q := by
  have h1 := thirdVertex_cycle_left p q hr₁ hr₂ hr₃ hpq
  have h2 := thirdVertex_cycle_left q (thirdVertex p q r₁ r₂ r₃) hr₂ hr₃ hr₁
    (norm_thirdVertex_sub_right p q hr₁ hr₂ hr₃ hpq)
  rwa [h1] at h2

/-- `thirdVertex` is equivariant under orientation-preserving Euclidean similarities
`z ↦ α * z + β` (`α ≠ 0`). -/
lemma thirdVertex_similarity (α β p q : ℂ) (hα : α ≠ 0) {r₁ r₂ r₃ : ℝ}
    (_hr₁ : 0 < r₁) (_hr₂ : 0 < r₂) (_hr₃ : 0 < r₃) :
    thirdVertex (α * p + β) (α * q + β) (‖α‖ * r₁) (‖α‖ * r₂) (‖α‖ * r₃) =
      α * thirdVertex p q r₁ r₂ r₃ + β := by
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hratio : (‖α‖ * r₁ + ‖α‖ * r₃) / (‖α‖ * r₁ + ‖α‖ * r₂) = (r₁ + r₃) / (r₁ + r₂) := by
    rw [← mul_add, ← mul_add, mul_div_mul_left _ _ hα_pos.ne']
  simp only [thirdVertex, triangleAngle_scale ‖α‖ r₁ r₂ r₃ hα_pos, hratio]
  ring

/-- Any positively oriented vertex `w` at distances `r₁ + r₃` from `p` and `r₂ + r₃`
from `q` must equal `thirdVertex p q r₁ r₂ r₃`. -/
lemma eq_thirdVertex_of_dist_of_posOrient (p q w : ℂ) {r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃)
    (hpq : ‖q - p‖ = r₁ + r₂) (hpw : ‖w - p‖ = r₁ + r₃) (hqw : ‖w - q‖ = r₂ + r₃)
    (hpos : 0 < (star (q - p) * (w - p)).im) :
    w = thirdVertex p q r₁ r₂ r₃ := by
  have h12 : 0 < r₁ + r₂ := by linarith
  have h13 : 0 < r₁ + r₃ := by linarith
  let ζ : ℂ := (star (q - p) * (w - p)) / (((r₁ + r₂) * (r₁ + r₃) : ℝ) : ℂ)
  have hstar_mul : star (q - p) * (q - p) = (((r₁ + r₂) ^ 2 : ℝ) : ℂ) := by
    have hns : (q - p).re ^ 2 + (q - p).im ^ 2 = (r₁ + r₂) ^ 2 := by
      have := Complex.normSq_eq_norm_sq (q - p)
      rw [Complex.normSq_apply, hpq] at this
      nlinarith
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      ring
  have hw_eq : w = p + (((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) * ζ * (q - p) := by
    have h12c : ((r₁ + r₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h12.ne'
    have h13c : ((r₁ + r₃ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h13.ne'
    dsimp only [ζ]
    have hcalc : (((r₁ + r₃) / (r₁ + r₂) : ℝ) : ℂ) *
        (star (q - p) * (w - p) / (((r₁ + r₂) * (r₁ + r₃) : ℝ) : ℂ)) * (q - p) =
        (star (q - p) * (q - p)) * (w - p) / (((r₁ + r₂) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp
    rw [hcalc, hstar_mul,
      mul_div_cancel_left₀ _ (by rw [Complex.ofReal_pow]; exact pow_ne_zero 2 h12c)]
    ring
  have hre_dot : 2 * (star (q - p) * (w - p)).re =
      (r₁ + r₂) ^ 2 + (r₁ + r₃) ^ 2 - (r₂ + r₃) ^ 2 := by
    have h1 : (q - p).re ^ 2 + (q - p).im ^ 2 = (r₁ + r₂) ^ 2 := by
      have := Complex.normSq_eq_norm_sq (q - p)
      rw [Complex.normSq_apply, hpq] at this
      nlinarith
    have h2 : (w - p).re ^ 2 + (w - p).im ^ 2 = (r₁ + r₃) ^ 2 := by
      have := Complex.normSq_eq_norm_sq (w - p)
      rw [Complex.normSq_apply, hpw] at this
      nlinarith
    have h3 : (w - q).re ^ 2 + (w - q).im ^ 2 = (r₂ + r₃) ^ 2 := by
      have := Complex.normSq_eq_norm_sq (w - q)
      rw [Complex.normSq_apply, hqw] at this
      nlinarith
    have hsub_re : (w - q).re = (w - p).re - (q - p).re := by simp only [Complex.sub_re]; ring
    have hsub_im : (w - q).im = (w - p).im - (q - p).im := by simp only [Complex.sub_im]; ring
    rw [hsub_re, hsub_im] at h3
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    nlinarith
  have hζ_re : ζ.re = Real.cos (triangleAngle r₁ r₂ r₃) := by
    rw [cos_triangleAngle r₁ r₂ r₃ hr₁ hr₂ hr₃,
      triangleCos_eq_law_of_cosines r₁ r₂ r₃ hr₁ hr₂ hr₃]
    dsimp only [ζ]
    rw [Complex.div_ofReal_re, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((r₁ + r₂) * (r₁ + r₃)) * hre_dot
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp only [ζ]
    rw [norm_div, norm_mul, norm_star, hpq, hpw, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    field_simp
  have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq ζ
    rw [Complex.normSq_apply, hζ_norm] at this
    nlinarith
  have hζ_im_pos : 0 < ζ.im := by
    dsimp only [ζ]
    rw [Complex.div_ofReal_im]
    exact div_pos hpos (by positivity)
  have hζ_im : ζ.im = Real.sin (triangleAngle r₁ r₂ r₃) := by
    have hmem := triangleAngle_mem_Ioo r₁ r₂ r₃ hr₁ hr₂ hr₃
    have hsin_pos : 0 < Real.sin (triangleAngle r₁ r₂ r₃) :=
      Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    have hpyth := Real.sin_sq_add_cos_sq (triangleAngle r₁ r₂ r₃)
    rw [← hζ_re] at hpyth
    nlinarith
  have hζ : ζ = Complex.exp (↑(triangleAngle r₁ r₂ r₃) * Complex.I) := by
    apply Complex.ext
    · rw [hζ_re, Complex.exp_ofReal_mul_I_re]
    · rw [hζ_im, Complex.exp_ofReal_mul_I_im]
  rw [hw_eq, hζ]
  rfl

end TriangleLayout

section CirclePackingMobius

/-- A Euclidean circle packing of a simple graph `G` in `ℂ`: positive-radius disks
with pairwise disjoint interiors that are externally tangent along every edge of `G`. -/
structure CirclePacking {V : Type*} (G : SimpleGraph V) where
  /-- The Euclidean center of each vertex's circle in `ℂ`. -/
  center : V → ℂ
  /-- The radius of each vertex's circle. -/
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  tangent_of_adj : ∀ {u v}, G.Adj u v → ‖center u - center v‖ = radius u + radius v
  disjoint_interior : ∀ {u v}, u ≠ v → radius u + radius v ≤ ‖center u - center v‖

/-- A circle packing is *strict* (a tangency packing) if two distinct circles are
externally tangent if and only if their vertices are adjacent in `G`. -/
def CirclePacking.IsStrict {V : Type*} {G : SimpleGraph V} (P : CirclePacking G) : Prop :=
  ∀ {u v}, u ≠ v → (G.Adj u v ↔ ‖P.center u - P.center v‖ = P.radius u + P.radius v)

/-- Restricting a circle packing of `H` along an induced subgraph embedding `f : W ↪ V`
produces a circle packing of `G`. -/
def CirclePacking.inducedSubgraph {V W : Type*} {G : SimpleGraph W} {H : SimpleGraph V}
    (f : W ↪ V) (h_ind : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v))
    (P : CirclePacking H) : CirclePacking G where
  center w := P.center (f w)
  radius w := P.radius (f w)
  radius_pos w := P.radius_pos (f w)
  tangent_of_adj h := P.tangent_of_adj ((h_ind _ _).mp h)
  disjoint_interior hne := P.disjoint_interior (f.injective.ne hne)

/-- Induced-subgraph restriction preserves strict tangency packings. -/
lemma CirclePacking.isStrict_inducedSubgraph {V W : Type*} {G : SimpleGraph W}
    {H : SimpleGraph V} (f : W ↪ V) (h_ind : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v))
    (P : CirclePacking H) (hP : P.IsStrict) :
    (P.inducedSubgraph f h_ind).IsStrict := by
  intro u v hne
  exact (h_ind u v).trans (hP (f.injective.ne hne))

/-- An orientation-preserving Euclidean similarity `z ↦ α * z + β` (`α ≠ 0`) acts on
circle packings. -/
noncomputable def CirclePacking.similarity {V : Type*} {G : SimpleGraph V}
    (α β : ℂ) (hα : α ≠ 0) (P : CirclePacking G) : CirclePacking G where
  center v := α * P.center v + β
  radius v := ‖α‖ * P.radius v
  radius_pos v := mul_pos (norm_pos_iff.mpr hα) (P.radius_pos v)
  tangent_of_adj {u v} h := by
    have hsub : (α * P.center u + β) - (α * P.center v + β) = α * (P.center u - P.center v) := by
      ring
    rw [hsub, norm_mul, P.tangent_of_adj h, mul_add]
  disjoint_interior {u v} hne := by
    have hsub : (α * P.center u + β) - (α * P.center v + β) = α * (P.center u - P.center v) := by
      ring
    rw [hsub, norm_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left (P.disjoint_interior hne) (norm_nonneg α)

/-- Euclidean similarities preserve strict tangency packings. -/
lemma CirclePacking.isStrict_similarity {V : Type*} {G : SimpleGraph V}
    (α β : ℂ) (hα : α ≠ 0) (P : CirclePacking G) (hP : P.IsStrict) :
    (P.similarity α β hα).IsStrict := by
  intro u v hne
  rw [hP hne]
  have hsub : (α * P.center u + β) - (α * P.center v + β) = α * (P.center u - P.center v) := by
    ring
  simp only [CirclePacking.similarity, hsub, norm_mul, ← mul_add]
  exact (mul_right_inj' (norm_ne_zero_iff.mpr hα)).symm

/-- Center of the image of the circle `(z, r)` under complex inversion `w ↦ 1 / w`. -/
noncomputable def invertCenter (z : ℂ) (r : ℝ) : ℂ :=
  star z / ((‖z‖ ^ 2 - r ^ 2 : ℝ) : ℂ)

/-- Radius of the image of the circle `(z, r)` under complex inversion `w ↦ 1 / w`
when `r < ‖z‖`. -/
noncomputable def invertRadius (z : ℂ) (r : ℝ) : ℝ :=
  r / (‖z‖ ^ 2 - r ^ 2)

/-- Exact inversive-distance identity for complex inversion `w ↦ 1 / w`. -/
lemma inversive_distance_identity (z₁ z₂ : ℂ) (r₁ r₂ : ℝ)
    (h₁ : ‖z₁‖ ^ 2 - r₁ ^ 2 ≠ 0) (h₂ : ‖z₂‖ ^ 2 - r₂ ^ 2 ≠ 0) :
    ‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ ^ 2 -
        (invertRadius z₁ r₁ + invertRadius z₂ r₂) ^ 2 =
      (‖z₁ - z₂‖ ^ 2 - (r₁ + r₂) ^ 2) / ((‖z₁‖ ^ 2 - r₁ ^ 2) * (‖z₂‖ ^ 2 - r₂ ^ 2)) := by
  unfold invertCenter invertRadius
  set d₁ : ℝ := ‖z₁‖ ^ 2 - r₁ ^ 2
  set d₂ : ℝ := ‖z₂‖ ^ 2 - r₂ ^ 2
  have hd₁ : (d₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₁
  have hd₂ : (d₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h₂
  have hsub : star z₁ / (d₁ : ℂ) - star z₂ / (d₂ : ℂ) =
      ((d₂ : ℂ) * star z₁ - (d₁ : ℂ) * star z₂) / ((d₁ : ℂ) * (d₂ : ℂ)) := by
    field_simp [hd₁, hd₂]
  rw [hsub, norm_div, div_pow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [h₁, h₂]
  simp only [d₁, d₂, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Inversion preserves both tangency and exterior separation when `0` lies strictly
outside both closed disks. -/
lemma invert_dist_comparison {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ < ‖z₁‖) (h₂ : r₂ < ‖z₂‖) :
    (‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ =
        invertRadius z₁ r₁ + invertRadius z₂ r₂ ↔ ‖z₁ - z₂‖ = r₁ + r₂) ∧
    (invertRadius z₁ r₁ + invertRadius z₂ r₂ ≤
        ‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ ↔ r₁ + r₂ ≤ ‖z₁ - z₂‖) := by
  have hd₁ : 0 < ‖z₁‖ ^ 2 - r₁ ^ 2 := by nlinarith
  have hd₂ : 0 < ‖z₂‖ ^ 2 - r₂ ^ 2 := by nlinarith
  have hd : 0 < (‖z₁‖ ^ 2 - r₁ ^ 2) * (‖z₂‖ ^ 2 - r₂ ^ 2) := mul_pos hd₁ hd₂
  have hid := inversive_distance_identity z₁ z₂ r₁ r₂ hd₁.ne' hd₂.ne'
  have hR : 0 ≤ invertRadius z₁ r₁ + invertRadius z₂ r₂ := by
    unfold invertRadius
    positivity
  have hN₁ : 0 ≤ ‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ := norm_nonneg _
  have hN₂ : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
  have hr : 0 ≤ r₁ + r₂ := by linarith
  constructor
  · constructor <;> intro h
    · have h0 : (‖z₁ - z₂‖ ^ 2 - (r₁ + r₂) ^ 2) /
          ((‖z₁‖ ^ 2 - r₁ ^ 2) * (‖z₂‖ ^ 2 - r₂ ^ 2)) = 0 := by
        rw [← hid, h, sub_self]
      rw [div_eq_zero_iff] at h0
      have hsq : ‖z₁ - z₂‖ ^ 2 = (r₁ + r₂) ^ 2 := by
        rcases h0 with h0 | h0
        · linarith
        · exact absurd h0 hd.ne'
      exact (sq_eq_sq₀ hN₂ hr).mp hsq
    · have h0 : ‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ ^ 2 -
          (invertRadius z₁ r₁ + invertRadius z₂ r₂) ^ 2 = 0 := by
        rw [hid, h, sub_self, zero_div]
      exact (sq_eq_sq₀ hN₁ hR).mp (by linarith)
  · constructor <;> intro h
    · have h0 : 0 ≤ (‖z₁ - z₂‖ ^ 2 - (r₁ + r₂) ^ 2) /
          ((‖z₁‖ ^ 2 - r₁ ^ 2) * (‖z₂‖ ^ 2 - r₂ ^ 2)) := by
        rw [← hid]
        nlinarith
      have h1 : 0 ≤ ‖z₁ - z₂‖ ^ 2 - (r₁ + r₂) ^ 2 := by
        rwa [le_div_iff₀ hd, zero_mul] at h0
      nlinarith
    · have h0 : 0 ≤ ‖invertCenter z₁ r₁ - invertCenter z₂ r₂‖ ^ 2 -
          (invertRadius z₁ r₁ + invertRadius z₂ r₂) ^ 2 := by
        rw [hid]
        exact div_nonneg (by nlinarith) hd.le
      nlinarith

/-- Complex inversion `w ↦ 1 / w` maps a circle packing whose closed disks avoid `0`
to a circle packing of the same graph. -/
noncomputable def CirclePacking.invert {V : Type*} {G : SimpleGraph V}
    (P : CirclePacking G) (h0 : ∀ v, P.radius v < ‖P.center v‖) : CirclePacking G where
  center v := invertCenter (P.center v) (P.radius v)
  radius v := invertRadius (P.center v) (P.radius v)
  radius_pos v := by
    have hpos : 0 < ‖P.center v‖ ^ 2 - P.radius v ^ 2 := by
      nlinarith [P.radius_pos v, h0 v]
    exact div_pos (P.radius_pos v) hpos
  tangent_of_adj h :=
    ((invert_dist_comparison (P.radius_pos _) (P.radius_pos _) (h0 _) (h0 _)).1).mpr
      (P.tangent_of_adj h)
  disjoint_interior hne :=
    ((invert_dist_comparison (P.radius_pos _) (P.radius_pos _) (h0 _) (h0 _)).2).mpr
      (P.disjoint_interior hne)

/-- Complex inversion preserves strict tangency packings. -/
lemma CirclePacking.isStrict_invert {V : Type*} {G : SimpleGraph V}
    (P : CirclePacking G) (h0 : ∀ v, P.radius v < ‖P.center v‖) (hP : P.IsStrict) :
    (P.invert h0).IsStrict := by
  intro u v hne
  rw [hP hne]
  exact ((invert_dist_comparison (P.radius_pos u) (P.radius_pos v) (h0 u) (h0 v)).1).symm

/-- A Möbius transformation `z ↦ (a * z + b) / (c * z + d)` with `a * d - b * c ≠ 0`
whose pole lies strictly outside all closed disks maps a circle packing of `G` to a
circle packing of `G`. -/
noncomputable def CirclePacking.mobius {V : Type*} {G : SimpleGraph V}
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (P : CirclePacking G)
    (hpole : c ≠ 0 → ∀ v, P.radius v < ‖P.center v + d / c‖) : CirclePacking G :=
  if hc : c = 0 then
    have hd : d ≠ 0 := by
      intro hd0
      apply hdet
      simp [hc, hd0]
    have ha : a / d ≠ 0 := by
      apply div_ne_zero _ hd
      intro ha0
      apply hdet
      simp [hc, ha0]
    P.similarity (a / d) (b / d) ha
  else
    have hα : -(a * d - b * c) / c ^ 2 ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hc)
    have htr : ∀ v, (P.similarity 1 (d / c) one_ne_zero).radius v <
        ‖(P.similarity 1 (d / c) one_ne_zero).center v‖ := by
      intro v
      simpa [CirclePacking.similarity] using hpole hc v
    ((P.similarity 1 (d / c) one_ne_zero).invert htr).similarity
      (-(a * d - b * c) / c ^ 2) (a / c) hα

/-- Möbius transformations preserve strict tangency packings. -/
lemma CirclePacking.isStrict_mobius {V : Type*} {G : SimpleGraph V}
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (P : CirclePacking G)
    (hpole : c ≠ 0 → ∀ v, P.radius v < ‖P.center v + d / c‖) (hP : P.IsStrict) :
    (P.mobius a b c d hdet hpole).IsStrict := by
  unfold CirclePacking.mobius
  split_ifs with hc
  · exact P.isStrict_similarity _ _ _ hP
  · exact CirclePacking.isStrict_similarity _ _ _ _
      (CirclePacking.isStrict_invert _ _ (P.isStrict_similarity _ _ _ hP))

/-- Möbius invariance and induced-subgraph restriction for strict circle packings. -/
theorem koebe_andreev_thurston_mobius_invariance {V W : Type*}
    {G : SimpleGraph W} {H : SimpleGraph V}
    (f : W ↪ V) (h_ind : ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v))
    (P : CirclePacking H) (hP : P.IsStrict)
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0)
    (hpole : c ≠ 0 → ∀ v, P.radius v < ‖P.center v + d / c‖) :
    ((P.mobius a b c d hdet hpole).inducedSubgraph f h_ind).IsStrict :=
  CirclePacking.isStrict_inducedSubgraph f h_ind _
    (P.isStrict_mobius a b c d hdet hpole hP)

end CirclePackingMobius

section ThurstonExistence

/-- Thurston's combinatorial condition for a triangulation `T` with interior vertex
set `I` and prescribed boundary angle sums `θB`. -/
def SatisfiesThurstonCondition {V : Type*} [DecidableEq V] [Fintype V]
    (T : Triangulation V) (I : Finset V) (θB : V → ℝ) : Prop :=
  (∀ b, b ∉ I → 0 < θB b) ∧
  (2 * Real.pi * I.card + ∑ b ∈ Iᶜ, θB b = Real.pi * T.faces.card) ∧
  (∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
    2 * Real.pi * (A ∩ I).card + ∑ b ∈ A \ I, θB b < Real.pi * (facesMeeting T A).card)

/-- Target angle-sum vector assigning `2π` to interior vertices `I` and `θB` to
boundary vertices. -/
noncomputable def targetAngleSum {V : Type*} [DecidableEq V]
    (I : Finset V) (θB : V → ℝ) (v : V) : ℝ :=
  if v ∈ I then 2 * Real.pi else θB v

/-- Under Thurston's combinatorial condition, `targetAngleSum I θB` lies in
`ThurstonPolytope T`. -/
lemma targetAngleSum_mem_thurstonPolytope {V : Type*} [DecidableEq V] [Fintype V]
    (T : Triangulation V) (I : Finset V) (θB : V → ℝ)
    (hT : SatisfiesThurstonCondition T I θB) :
    targetAngleSum I θB ∈ ThurstonPolytope T := by
  have hsum : ∀ A : Finset V,
      ∑ v ∈ A, targetAngleSum I θB v =
        2 * Real.pi * (A ∩ I).card + ∑ b ∈ A \ I, θB b := by
    intro A
    have hsplit : (A ∩ I) ∪ (A \ I) = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj : Disjoint (A ∩ I) (A \ I) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    conv_lhs => rw [← hsplit, Finset.sum_union hdisj]
    congr 1
    · have h1 : ∑ v ∈ A ∩ I, targetAngleSum I θB v = ∑ _v ∈ A ∩ I, (2 * Real.pi) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        simp [targetAngleSum, (Finset.mem_inter.mp hv).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · refine Finset.sum_congr rfl fun v hv => ?_
      simp [targetAngleSum, (Finset.mem_sdiff.mp hv).2]
  refine ⟨?_, ?_⟩
  · have hcompl : Finset.univ \ I = Iᶜ := by
      ext x
      simp
    rw [hsum Finset.univ, Finset.univ_inter, hcompl]
    exact hT.2.1
  · intro A hAne hAuniv
    rw [hsum A]
    exact hT.2.2 A hAne hAuniv

/-- Existence and uniqueness of a normalized zero-curvature radius vector with
prescribed boundary angles on a connected triangulation satisfying Thurston's
combinatorial condition. -/
theorem existsUnique_zeroCurvature_radius {V : Type*} [DecidableEq V] [Fintype V]
    (T : Triangulation V) (hconn : T.graph.Connected) (I : Finset V) (θB : V → ℝ)
    (hT : SatisfiesThurstonCondition T I θB) :
    ∃! r : V → ℝ, r ∈ NormalizedPosRadius V ∧ IsZeroCurvature T I r ∧
      ∀ b, b ∉ I → T.angleSum r b = θB b := by
  have hmem : targetAngleSum I θB ∈ ThurstonPolytope T :=
    targetAngleSum_mem_thurstonPolytope T I θB hT
  rw [← angleSum_image_eq_thurstonPolytope T hconn] at hmem
  rcases hmem with ⟨r, hr, hθ⟩
  refine ⟨r, ⟨hr, ?_, ?_⟩, ?_⟩
  · intro v hv
    simpa [targetAngleSum, hv] using congr_fun hθ v
  · intro b hb
    simpa [targetAngleSum, hb] using congr_fun hθ b
  · rintro r' ⟨hr', hzc', hB'⟩
    apply angleSum_injOn_normalizedPosRadius T hconn hr' hr
    rw [hθ]
    ext v
    by_cases hv : v ∈ I
    · simpa [targetAngleSum, hv] using hzc' v hv
    · simpa [targetAngleSum, hv] using hB' v hv

/-- Existence and uniqueness of a normalized zero-curvature radius vector for a
triangulated disk with triangular boundary `B` (`|B| = 3`, `F = 2|V| - 5`) and
equilateral boundary angles `π / 3`. -/
theorem existsUnique_equilateral_boundary_radius {V : Type*} [DecidableEq V] [Fintype V]
    (T : Triangulation V) (hconn : T.graph.Connected) (B : Finset V)
    (hB : B.card = 3) (hF : T.faces.card = 2 * Fintype.card V - 5)
    (hcomb : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ →
      6 * (A ∩ Bᶜ).card + (A ∩ B).card < 3 * (facesMeeting T A).card) :
    ∃! r : V → ℝ, r ∈ NormalizedPosRadius V ∧ IsZeroCurvature T Bᶜ r ∧
      ∀ b ∈ B, T.angleSum r b = Real.pi / 3 := by
  have hT : SatisfiesThurstonCondition T Bᶜ (fun _ => Real.pi / 3) := by
    refine ⟨?_, ?_, ?_⟩
    · intro _ _
      positivity
    · have hcard_le : 3 ≤ Fintype.card V := by
        rw [← hB]
        exact Finset.card_le_univ B
      have hBc : ((Bᶜ).card : ℝ) = (Fintype.card V : ℝ) - 3 := by
        rw [Finset.card_compl, hB, Nat.cast_sub hcard_le]
        norm_num
      have hF' : (T.faces.card : ℝ) = 2 * (Fintype.card V : ℝ) - 5 := by
        rw [hF, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [compl_compl, Finset.sum_const, nsmul_eq_mul, hB, hBc, hF']
      push_cast
      ring
    · intro A hAne hAuniv
      have hsdiff : A \ Bᶜ = A ∩ B := by
        ext x
        simp
      have hcomb' : (6 * ((A ∩ Bᶜ).card : ℝ) + ((A ∩ B).card : ℝ)) <
          3 * ((facesMeeting T A).card : ℝ) := by
        exact_mod_cast hcomb A hAne hAuniv
      rw [hsdiff, Finset.sum_const, nsmul_eq_mul]
      nlinarith [Real.pi_pos]
  simpa only [Finset.mem_compl, not_not] using
    existsUnique_zeroCurvature_radius T hconn Bᶜ (fun _ => Real.pi / 3) hT

end ThurstonExistence

section DevelopingAndRigidity

/-- A triangulation equipped with an explicit cyclic orientation on each triangular face. -/
structure OrientedTriangulation (V : Type*) [DecidableEq V] extends Triangulation V where
  /-- The finite set of cyclically oriented triangular faces. -/
  ofaces : Finset (V × V × V)
  ofaces_nodup : ∀ f ∈ ofaces, f.1 ≠ f.2.1 ∧ f.1 ≠ f.2.2 ∧ f.2.1 ≠ f.2.2
  ofaces_to_faces : ∀ f ∈ ofaces, ({f.1, f.2.1, f.2.2} : Finset V) ∈ faces
  faces_of_ofaces : ∀ t ∈ faces, ∃ f ∈ ofaces, ({f.1, f.2.1, f.2.2} : Finset V) = t

/-- A positively oriented Euclidean realization of `OT` with centers `c` and radii `r`. -/
def OrientedTriangulation.IsRealized {V : Type*} [DecidableEq V]
    (OT : OrientedTriangulation V) (c : V → ℂ) (r : V → ℝ) : Prop :=
  (∀ v, 0 < r v) ∧
  ∀ f ∈ OT.ofaces,
    ‖c f.2.1 - c f.1‖ = r f.1 + r f.2.1 ∧
    c f.2.2 = thirdVertex (c f.1) (c f.2.1) (r f.1) (r f.2.1) (r f.2.2)

/-- Every positively oriented realization satisfies external tangency along all edges of
the triangulation graph. -/
lemma tangent_of_isRealized {V : Type*} [DecidableEq V]
    (OT : OrientedTriangulation V) (c : V → ℂ) (r : V → ℝ)
    (hreal : OT.IsRealized c r) {u v : V} (hadj : OT.toTriangulation.graph.Adj u v) :
    ‖c u - c v‖ = r u + r v := by
  rcases hadj with ⟨huv, t, ht, hu, hv⟩
  obtain ⟨f, hf_mem, hft⟩ := OT.faces_of_ofaces t ht
  rw [← hft] at hu hv
  have hr := hreal.1
  obtain ⟨h12, h3⟩ := hreal.2 f hf_mem
  have h13 : ‖c f.2.2 - c f.1‖ = r f.1 + r f.2.2 := by
    rw [h3]
    exact norm_thirdVertex_sub_left (c f.1) (c f.2.1) (hr f.1) (hr f.2.1) (hr f.2.2) h12
  have h23 : ‖c f.2.2 - c f.2.1‖ = r f.2.1 + r f.2.2 := by
    rw [h3]
    exact norm_thirdVertex_sub_right (c f.1) (c f.2.1) (hr f.1) (hr f.2.1) (hr f.2.2) h12
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · rw [norm_sub_rev, h12]
  · rw [norm_sub_rev, h13]
  · rw [h12, add_comm]
  · exact (huv rfl).elim
  · rw [norm_sub_rev, h23]
  · rw [h13, add_comm]
  · rw [h23, add_comm]
  · exact (huv rfl).elim

/-- Star holonomy lemma: if `d` consecutive triangles laid out around a vertex `p` of
radius `rv` have angles summing to `2π`, the closing triangle returns to the initial
neighbor `qs 0`. -/
lemma star_holonomy_eq_one (p : ℂ) {rv : ℝ} (hrv : 0 < rv) {d : ℕ} (hd : 0 < d)
    (rs : Fin d → ℝ) (hrs : ∀ i, 0 < rs i) (qs : Fin d → ℂ)
    (_hnorm0 : ‖qs ⟨0, hd⟩ - p‖ = rv + rs ⟨0, hd⟩)
    (hstep : ∀ (i : Fin d) (hi : i.1 + 1 < d),
      qs ⟨i.1 + 1, hi⟩ = thirdVertex p (qs i) rv (rs i) (rs ⟨i.1 + 1, hi⟩))
    (hsum : (∑ i : Fin d,
      triangleAngle rv (rs i) (rs ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩)) = 2 * Real.pi) :
    thirdVertex p (qs ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) rv
      (rs ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩) (rs ⟨0, hd⟩) = qs ⟨0, hd⟩ := by
  let α : Fin d → ℝ := fun i =>
    triangleAngle rv (rs i) (rs ⟨(i.1 + 1) % d, Nat.mod_lt _ hd⟩)
  have hpos : ∀ i : Fin d, rv + rs i ≠ 0 := fun i => ne_of_gt (add_pos hrv (hrs i))
  have hrec : ∀ (k : ℕ) (hk : k < d),
      qs ⟨k, hk⟩ - p =
        (((rv + rs ⟨k, hk⟩) / (rv + rs ⟨0, hd⟩) : ℝ) : ℂ) *
          Complex.exp (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), α j) * Complex.I) *
          (qs ⟨0, hd⟩ - p) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : Finset.univ.filter (fun j : Fin d => j.1 < 0) = ∅ := by
        ext j
        simp
      rw [hfilt, Finset.sum_empty, div_self (hpos ⟨0, hd⟩)]
      simp
    | succ k ih =>
      intro hk1
      have hk : k < d := Nat.lt_of_succ_lt hk1
      have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hk1
      have hαk : triangleAngle rv (rs ⟨k, hk⟩) (rs ⟨k + 1, hk1⟩) = α ⟨k, hk⟩ := by
        simp only [α, hmod]
      have hfilt : Finset.univ.filter (fun j : Fin d => j.1 < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin d => j.1 < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨k, hk⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 < k) := by
        simp
      have hsum_succ :
          ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k + 1), α j =
            α ⟨k, hk⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), α j := by
        rw [hfilt, Finset.sum_insert hnotmem]
      rw [hstep ⟨k, hk⟩ hk1, thirdVertex, add_sub_cancel_left, hαk, ih hk]
      have hdiv :
          ((rv + rs ⟨k + 1, hk1⟩) / (rv + rs ⟨k, hk⟩)) *
            ((rv + rs ⟨k, hk⟩) / (rv + rs ⟨0, hd⟩)) =
          (rv + rs ⟨k + 1, hk1⟩) / (rv + rs ⟨0, hd⟩) := by
        field_simp [hpos ⟨k, hk⟩, hpos ⟨0, hd⟩]
      rw [hsum_succ]
      calc
        (((rv + rs ⟨k + 1, hk1⟩) / (rv + rs ⟨k, hk⟩) : ℝ) : ℂ) *
            Complex.exp (↑(α ⟨k, hk⟩) * Complex.I) *
            ((((rv + rs ⟨k, hk⟩) / (rv + rs ⟨0, hd⟩) : ℝ) : ℂ) *
              Complex.exp
                (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), α j) * Complex.I) *
              (qs ⟨0, hd⟩ - p))
          = (((((rv + rs ⟨k + 1, hk1⟩) / (rv + rs ⟨k, hk⟩)) *
              ((rv + rs ⟨k, hk⟩) / (rv + rs ⟨0, hd⟩)) : ℝ) : ℂ)) *
            (Complex.exp (↑(α ⟨k, hk⟩) * Complex.I) *
              Complex.exp
                (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), α j) * Complex.I)) *
            (qs ⟨0, hd⟩ - p) := by
              push_cast
              ring
        _ = (((rv + rs ⟨k + 1, hk1⟩) / (rv + rs ⟨0, hd⟩) : ℝ) : ℂ) *
            Complex.exp
              (↑(α ⟨k, hk⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < k), α j) *
                Complex.I) *
            (qs ⟨0, hd⟩ - p) := by
              rw [hdiv, ← Complex.exp_add]
              congr 3
              push_cast
              ring
  have hd1 : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  have hmod_last : (d - 1 + 1) % d = 0 := by
    rw [Nat.sub_add_cancel hd, Nat.mod_self]
  have hαlast : triangleAngle rv (rs ⟨d - 1, hd1⟩) (rs ⟨0, hd⟩) = α ⟨d - 1, hd1⟩ := by
    simp only [α, hmod_last]
  have hfilt_last : Finset.univ =
      insert (⟨d - 1, hd1⟩ : Fin d) (Finset.univ.filter (fun j : Fin d => j.1 < d - 1)) := by
    ext j
    have hj := j.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      true_iff]
    omega
  have hnotmem_last :
      (⟨d - 1, hd1⟩ : Fin d) ∉ Finset.univ.filter (fun j : Fin d => j.1 < d - 1) := by
    simp
  have hsum_last :
      α ⟨d - 1, hd1⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < d - 1), α j =
        2 * Real.pi := by
    rw [← Finset.sum_insert hnotmem_last, ← hfilt_last]
    exact hsum
  have hdiv_last :
      ((rv + rs ⟨0, hd⟩) / (rv + rs ⟨d - 1, hd1⟩)) *
        ((rv + rs ⟨d - 1, hd1⟩) / (rv + rs ⟨0, hd⟩)) = 1 := by
    field_simp [hpos ⟨d - 1, hd1⟩, hpos ⟨0, hd⟩]
  rw [thirdVertex, hαlast, hrec (d - 1) hd1]
  have hexp :
      Complex.exp (↑(α ⟨d - 1, hd1⟩) * Complex.I) *
        Complex.exp
          (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < d - 1), α j) * Complex.I) =
      1 := by
    rw [← Complex.exp_add]
    have harg :
        (↑(α ⟨d - 1, hd1⟩) * Complex.I +
          ↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < d - 1), α j) * Complex.I) =
        2 * Real.pi * Complex.I := by
      rw [← add_mul, ← Complex.ofReal_add, hsum_last]
      push_cast
      ring
    rw [harg, Complex.exp_two_pi_mul_I]
  calc
    p + (((rv + rs ⟨0, hd⟩) / (rv + rs ⟨d - 1, hd1⟩) : ℝ) : ℂ) *
        Complex.exp (↑(α ⟨d - 1, hd1⟩) * Complex.I) *
        ((((rv + rs ⟨d - 1, hd1⟩) / (rv + rs ⟨0, hd⟩) : ℝ) : ℂ) *
          Complex.exp
            (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < d - 1), α j) * Complex.I) *
          (qs ⟨0, hd⟩ - p))
      = p + (((((rv + rs ⟨0, hd⟩) / (rv + rs ⟨d - 1, hd1⟩)) *
          ((rv + rs ⟨d - 1, hd1⟩) / (rv + rs ⟨0, hd⟩)) : ℝ) : ℂ)) *
        (Complex.exp (↑(α ⟨d - 1, hd1⟩) * Complex.I) *
          Complex.exp
            (↑(∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 < d - 1), α j) * Complex.I)) *
        (qs ⟨0, hd⟩ - p) := by
          push_cast
          ring
    _ = qs ⟨0, hd⟩ := by
          rw [hdiv_last, hexp]
          simp

/-- Face-adjacency graph on oriented faces: two distinct oriented faces are adjacent
when they share at least two vertices (an edge). -/
def faceAdj {V : Type*} [DecidableEq V] (OT : OrientedTriangulation V) :
    SimpleGraph {f // f ∈ OT.ofaces} where
  Adj f g := f ≠ g ∧
    2 ≤ (({f.1.1, f.1.2.1, f.1.2.2} : Finset V) ∩ {g.1.1, g.1.2.1, g.1.2.2}).card
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If an orientation-preserving similarity maps two vertices of an oriented face of
`c₁` to the corresponding vertices of `c₂`, it also maps the third vertex. -/
lemma similarity_eq_on_face {V : Type*} [DecidableEq V]
    (OT : OrientedTriangulation V) (c₁ c₂ : V → ℂ) (r₁ r₂ : V → ℝ)
    (h₁ : OT.IsRealized c₁ r₁) (h₂ : OT.IsRealized c₂ r₂)
    (α β : ℂ) (hα : α ≠ 0) (hscale : ∀ v, r₂ v = ‖α‖ * r₁ v)
    (f : V × V × V) (hf : f ∈ OT.ofaces)
    (x y : V) (hxy : x ≠ y)
    (hx : x ∈ ({f.1, f.2.1, f.2.2} : Finset V))
    (hy : y ∈ ({f.1, f.2.1, f.2.2} : Finset V))
    (hcx : c₂ x = α * c₁ x + β) (hcy : c₂ y = α * c₁ y + β) :
    ∀ z ∈ ({f.1, f.2.1, f.2.2} : Finset V), c₂ z = α * c₁ z + β := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨hd₁, hc₁⟩ := h₁.2 (a, b, c) hf
  obtain ⟨hd₂, hc₂⟩ := h₂.2 (a, b, c) hf
  have ha₁ : c₁ a = thirdVertex (c₁ b) (c₁ c) (r₁ b) (r₁ c) (r₁ a) := by
    rw [hc₁]
    exact (thirdVertex_cycle_left (c₁ a) (c₁ b) (h₁.1 a) (h₁.1 b) (h₁.1 c) hd₁).symm
  have hb₁ : c₁ b = thirdVertex (c₁ c) (c₁ a) (r₁ c) (r₁ a) (r₁ b) := by
    rw [hc₁]
    exact (thirdVertex_cycle_right (c₁ a) (c₁ b) (h₁.1 a) (h₁.1 b) (h₁.1 c) hd₁).symm
  have ha₂ : c₂ a = thirdVertex (c₂ b) (c₂ c) (r₂ b) (r₂ c) (r₂ a) := by
    rw [hc₂]
    exact (thirdVertex_cycle_left (c₂ a) (c₂ b) (h₂.1 a) (h₂.1 b) (h₂.1 c) hd₂).symm
  have hb₂ : c₂ b = thirdVertex (c₂ c) (c₂ a) (r₂ c) (r₂ a) (r₂ b) := by
    rw [hc₂]
    exact (thirdVertex_cycle_right (c₂ a) (c₂ b) (h₂.1 a) (h₂.1 b) (h₂.1 c) hd₂).symm
  have step_c (ha : c₂ a = α * c₁ a + β) (hb : c₂ b = α * c₁ b + β) :
      c₂ c = α * c₁ c + β := by
    rw [hc₂, hc₁, ha, hb, hscale a, hscale b, hscale c,
      thirdVertex_similarity α β (c₁ a) (c₁ b) hα (h₁.1 a) (h₁.1 b) (h₁.1 c)]
  have step_a (hb : c₂ b = α * c₁ b + β) (hc : c₂ c = α * c₁ c + β) :
      c₂ a = α * c₁ a + β := by
    rw [ha₂, ha₁, hb, hc, hscale b, hscale c, hscale a,
      thirdVertex_similarity α β (c₁ b) (c₁ c) hα (h₁.1 b) (h₁.1 c) (h₁.1 a)]
  have step_b (hc : c₂ c = α * c₁ c + β) (ha : c₂ a = α * c₁ a + β) :
      c₂ b = α * c₁ b + β := by
    rw [hb₂, hb₁, hc, ha, hscale c, hscale a, hscale b,
      thirdVertex_similarity α β (c₁ c) (c₁ a) hα (h₁.1 c) (h₁.1 a) (h₁.1 b)]
  have habc : c₂ a = α * c₁ a + β ∧ c₂ b = α * c₁ b + β ∧ c₂ c = α * c₁ c + β := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact ⟨hcx, hcy, step_c hcx hcy⟩
    · exact ⟨hcx, step_b hcy hcx, hcy⟩
    · exact ⟨hcy, hcx, step_c hcy hcx⟩
    · exact (hxy rfl).elim
    · exact ⟨step_a hcx hcy, hcx, hcy⟩
    · exact ⟨hcy, step_b hcx hcy, hcx⟩
    · exact ⟨step_a hcy hcx, hcy, hcx⟩
    · exact (hxy rfl).elim
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact habc.1
  · exact habc.2.1
  · exact habc.2.2

/-- Similarity rigidity: any two positively oriented realizations of a face-connected
triangulation with equal vertex angle sums are related by a unique orientation-preserving
Euclidean similarity. -/
theorem packing_rigid_up_to_similarity {V : Type*} [DecidableEq V] [Finite V]
    (OT : OrientedTriangulation V)
    (hconn : OT.toTriangulation.graph.Connected)
    (hfconn : (faceAdj OT).Connected)
    (hnonempty : OT.ofaces.Nonempty)
    (c₁ c₂ : V → ℂ) (r₁ r₂ : V → ℝ)
    (h₁ : OT.IsRealized c₁ r₁) (h₂ : OT.IsRealized c₂ r₂)
    (hang : ∀ v, OT.toTriangulation.angleSum r₁ v = OT.toTriangulation.angleSum r₂ v) :
    ∃! p : ℂ × ℂ, p.1 ≠ 0 ∧ (∀ v, c₂ v = p.1 * c₁ v + p.2) ∧
      (∀ v, r₂ v = ‖p.1‖ * r₁ v) ∧
      OT.IsRealized (fun v => p.1 * c₁ v + p.2) (fun v => ‖p.1‖ * r₁ v) := by
  obtain ⟨s, hs_pos, hs_eq⟩ :=
    unique_up_to_scale_of_angleSum_eq OT.toTriangulation hconn r₁ r₂ h₁.1 h₂.1 hang
  obtain ⟨f₀, hf₀⟩ := hnonempty
  have hdist₁ : ‖c₁ f₀.2.1 - c₁ f₀.1‖ = r₁ f₀.1 + r₁ f₀.2.1 := (h₁.2 f₀ hf₀).1
  have hdist₂ : ‖c₂ f₀.2.1 - c₂ f₀.1‖ = r₂ f₀.1 + r₂ f₀.2.1 := (h₂.2 f₀ hf₀).1
  have hsum₁_pos : 0 < r₁ f₀.1 + r₁ f₀.2.1 := add_pos (h₁.1 f₀.1) (h₁.1 f₀.2.1)
  have hdiff₁_ne : c₁ f₀.2.1 - c₁ f₀.1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdist₁
    linarith
  let α : ℂ := (c₂ f₀.2.1 - c₂ f₀.1) / (c₁ f₀.2.1 - c₁ f₀.1)
  let β : ℂ := c₂ f₀.1 - α * c₁ f₀.1
  have hα_norm : ‖α‖ = s := by
    simp only [α, norm_div, hdist₁, hdist₂, hs_eq]
    rw [← mul_add, mul_div_cancel_right₀ s hsum₁_pos.ne']
  have hα_ne : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα_norm
    linarith
  have hscale : ∀ v, r₂ v = ‖α‖ * r₁ v := fun v => by rw [hα_norm, hs_eq v]
  have hc_u₀ : c₂ f₀.1 = α * c₁ f₀.1 + β := by
    simp only [β]
    ring
  have hc_v₀ : c₂ f₀.2.1 = α * c₁ f₀.2.1 + β := by
    simp only [β, α]
    have h : (c₂ f₀.2.1 - c₂ f₀.1) / (c₁ f₀.2.1 - c₁ f₀.1) * (c₁ f₀.2.1 - c₁ f₀.1) =
        c₂ f₀.2.1 - c₂ f₀.1 := div_mul_cancel₀ _ hdiff₁_ne
    linear_combination -h
  have hface₀ : ∀ z ∈ ({f₀.1, f₀.2.1, f₀.2.2} : Finset V), c₂ z = α * c₁ z + β :=
    similarity_eq_on_face OT c₁ c₂ r₁ r₂ h₁ h₂ α β hα_ne hscale f₀ hf₀
      f₀.1 f₀.2.1 (OT.ofaces_nodup f₀ hf₀).1 (by simp) (by simp) hc_u₀ hc_v₀
  have hwalk : ∀ {a b : {f // f ∈ OT.ofaces}}, (faceAdj OT).Walk a b →
      (∀ z ∈ ({a.1.1, a.1.2.1, a.1.2.2} : Finset V), c₂ z = α * c₁ z + β) →
      ∀ z ∈ ({b.1.1, b.1.2.1, b.1.2.2} : Finset V), c₂ z = α * c₁ z + β := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      apply ih
      have hcard : 1 < (({a.1.1, a.1.2.1, a.1.2.2} : Finset V) ∩ {b.1.1, b.1.2.1, b.1.2.2}).card :=
        lt_of_lt_of_le one_lt_two hab.2
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
      rw [Finset.mem_inter] at hx hy
      exact similarity_eq_on_face OT c₁ c₂ r₁ r₂ h₁ h₂ α β hα_ne hscale b.1 b.2
        x y hxy hx.2 hy.2 (ha x hx.1) (ha y hy.1)
  have hall : ∀ v : V, c₂ v = α * c₁ v + β := by
    intro v
    obtain ⟨w⟩ := hconn v f₀.1
    cases w with
    | nil => exact hface₀ f₀.1 (by simp)
    | @cons _ u _ huv _ =>
      obtain ⟨t, ht, hv, _⟩ := huv.2
      obtain ⟨f, hf, rfl⟩ := OT.faces_of_ofaces t ht
      exact hwalk (hfconn ⟨f₀, hf₀⟩ ⟨f, hf⟩).some hface₀ v hv
  refine ⟨(α, β), ⟨hα_ne, hall, hscale, ?_⟩, ?_⟩
  · have hc_eq : (fun v => α * c₁ v + β) = c₂ := funext fun v => (hall v).symm
    have hr_eq : (fun v => ‖α‖ * r₁ v) = r₂ := funext fun v => (hscale v).symm
    rw [hc_eq, hr_eq]
    exact h₂
  · rintro ⟨α', β'⟩ ⟨_, hc', _, _⟩
    have hα' : α' = α := by
      have h1 : α' * (c₁ f₀.2.1 - c₁ f₀.1) = c₂ f₀.2.1 - c₂ f₀.1 := by
        rw [hc' f₀.2.1, hc' f₀.1]
        ring
      exact eq_div_of_mul_eq hdiff₁_ne h1
    have hβ' : β' = β := by
      rw [hα'] at hc'
      have h2 := hc' f₀.1
      simp only [β]
      linear_combination -h2
    exact Prod.ext hα' hβ'

/-- Inductive shelling predicate for an oriented set of triangular faces `F` with
closed interior vertex set `I`: built from a single triangle by attaching boundary ears
and closing vertex stars. -/
inductive Shellable {V : Type*} [DecidableEq V] :
    Finset (V × V × V) → Finset V → Prop
  | single (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Shellable {(a, b, c)} ∅
  | addEar {F : Finset (V × V × V)} {I : Finset V} (u v w : V) :
      Shellable F I →
      u ≠ v → u ≠ w → v ≠ w →
      u ∉ I → v ∉ I → w ∉ I →
      (∃ f ∈ F, u ∈ ({f.1, f.2.1, f.2.2} : Finset V) ∧
        v ∈ ({f.1, f.2.1, f.2.2} : Finset V)) →
      (∀ f ∈ F, w ∉ ({f.1, f.2.1, f.2.2} : Finset V)) →
      Shellable (insert (u, v, w) F) I
  | closeStar {F : Finset (V × V × V)} {I : Finset V}
      (v : V) (d : ℕ) (hd : 2 ≤ d) (q : Fin (d + 1) → V) :
      Shellable F I →
      Function.Injective q →
      (∀ i, q i ≠ v) →
      v ∉ I → q 0 ∉ I → q ⟨d, Nat.lt_succ_self d⟩ ∉ I →
      (F.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)) =
        Finset.univ.image (fun i : Fin d =>
          (v, q ⟨i.1, Nat.lt_succ_of_lt i.2⟩, q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))) →
      Shellable (insert (v, q ⟨d, Nat.lt_succ_self d⟩, q 0) F) (insert v I)

/-- Developing map existence: any positive radius vector with zero curvature (`2π` angle
sum) at every interior vertex `v ∈ I` of a shellable oriented face set `F` admits a
positively oriented Euclidean realization in `ℂ`. -/
lemma exists_realization_of_shellable {V : Type*} [DecidableEq V]
    {F : Finset (V × V × V)} {I : Finset V} (hs : Shellable F I)
    (r : V → ℝ) (hr : ∀ v, 0 < r v)
    (hzero : ∀ v ∈ I,
      (∑ f ∈ F.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)),
        faceAngle r v {f.1, f.2.1, f.2.2}) = 2 * Real.pi) :
    ∃ c : V → ℂ, ∀ f ∈ F,
      ‖c f.2.1 - c f.1‖ = r f.1 + r f.2.1 ∧
      c f.2.2 = thirdVertex (c f.1) (c f.2.1) (r f.1) (r f.2.1) (r f.2.2) := by
  induction hs with
  | single a b c hab hac hbc =>
    refine ⟨fun x => if x = a then 0 else if x = b then ((r a + r b : ℝ) : ℂ)
      else if x = c then thirdVertex 0 ((r a + r b : ℝ) : ℂ) (r a) (r b) (r c) else 0, ?_⟩
    intro f hf
    rw [Finset.mem_singleton] at hf
    subst hf
    simp only [↓reduceIte, hab.symm, hac.symm, hbc.symm, sub_zero, and_true]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos (hr a) (hr b))]
  | @addEar F0 I0 u v w hs_prev huv huw hvw huI hvI hwI h_uv h_w ih =>
    have hzero' : ∀ x ∈ I0,
        (∑ f ∈ F0.filter (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)),
          faceAngle r x {f.1, f.2.1, f.2.2}) = 2 * Real.pi := by
      intro x hx
      have hne_u : x ≠ u := fun h => huI (h ▸ hx)
      have hne_v : x ≠ v := fun h => hvI (h ▸ hx)
      have hne_w : x ≠ w := fun h => hwI (h ▸ hx)
      have hnot : x ∉ ({u, v, w} : Finset V) := by simp [hne_u, hne_v, hne_w]
      have hfilt : (insert (u, v, w) F0).filter (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)) =
          F0.filter (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)) := by
        rw [Finset.filter_insert, ite_eq_right hnot]
      rw [← hfilt]
      exact hzero x hx
    obtain ⟨c, hc⟩ := ih hzero'
    refine ⟨Function.update c w (thirdVertex (c u) (c v) (r u) (r v) (r w)), ?_⟩
    intro f hf
    rw [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · simp only [Function.update_of_ne huw, Function.update_of_ne hvw, Function.update_self,
        and_true]
      obtain ⟨g, hg, hu_g, hv_g⟩ := h_uv
      obtain ⟨h12, h3⟩ := hc g hg
      have h13 : ‖c g.2.2 - c g.1‖ = r g.1 + r g.2.2 := by
        rw [h3]
        exact norm_thirdVertex_sub_left (c g.1) (c g.2.1) (hr g.1) (hr g.2.1) (hr g.2.2) h12
      have h23 : ‖c g.2.2 - c g.2.1‖ = r g.2.1 + r g.2.2 := by
        rw [h3]
        exact norm_thirdVertex_sub_right (c g.1) (c g.2.1) (hr g.1) (hr g.2.1) (hr g.2.2) h12
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_g hv_g
      rcases hu_g with rfl | rfl | rfl <;> rcases hv_g with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact h12
      · exact h13
      · rw [norm_sub_rev, add_comm]; exact h12
      · exact (huv rfl).elim
      · exact h23
      · rw [norm_sub_rev, add_comm]; exact h13
      · rw [norm_sub_rev, add_comm]; exact h23
      · exact (huv rfl).elim
    · have hwf : w ∉ ({f.1, f.2.1, f.2.2} : Finset V) := h_w f hf
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwf
      obtain ⟨hw1, hw2, hw3⟩ := hwf
      simp only [Function.update_of_ne (Ne.symm hw1), Function.update_of_ne (Ne.symm hw2),
        Function.update_of_ne (Ne.symm hw3)]
      exact hc f hf
  | @closeStar F0 I0 v d hd q hs_prev hq_inj hq_ne hvI hq0I hqdI hfilter ih =>
    have hzero' : ∀ x ∈ I0,
        (∑ f ∈ F0.filter (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)),
          faceAngle r x {f.1, f.2.1, f.2.2}) = 2 * Real.pi := by
      intro x hx
      have hne_v : x ≠ v := fun h => hvI (h ▸ hx)
      have hne_q0 : x ≠ q 0 := fun h => hq0I (h ▸ hx)
      have hne_qd : x ≠ q ⟨d, Nat.lt_succ_self d⟩ := fun h => hqdI (h ▸ hx)
      have hnot : x ∉ ({v, q ⟨d, Nat.lt_succ_self d⟩, q 0} : Finset V) := by
        simp [hne_v, hne_qd, hne_q0]
      have hfilt : (insert (v, q ⟨d, Nat.lt_succ_self d⟩, q 0) F0).filter
            (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)) =
          F0.filter (fun f => x ∈ ({f.1, f.2.1, f.2.2} : Finset V)) := by
        rw [Finset.filter_insert, ite_eq_right hnot]
      rw [← hfilt]
      exact hzero x (Finset.mem_insert_of_mem hx)
    obtain ⟨c, hc⟩ := ih hzero'
    refine ⟨c, ?_⟩
    intro f hf
    rw [Finset.mem_insert] at hf
    rcases hf with rfl | hf
    · have hface_mem : ∀ i : Fin d,
          (v, q ⟨i.1, Nat.lt_succ_of_lt i.2⟩, q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ∈ F0 := by
        intro i
        have hmem : (v, q ⟨i.1, Nat.lt_succ_of_lt i.2⟩, q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) ∈
            F0.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)) := by
          rw [hfilter]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        exact (Finset.mem_filter.mp hmem).1
      have hnorm0 : ‖c (q ⟨0, Nat.succ_pos d⟩) - c v‖ = r v + r (q ⟨0, Nat.succ_pos d⟩) := by
        have h0 := hc _ (hface_mem ⟨0, by omega⟩)
        exact h0.1
      have hstep : ∀ (i : Fin (d + 1)) (hi : i.1 + 1 < d + 1),
          c (q ⟨i.1 + 1, hi⟩) =
            thirdVertex (c v) (c (q i)) (r v) (r (q i)) (r (q ⟨i.1 + 1, hi⟩)) := by
        intro i hi
        have hid : i.1 < d := Nat.lt_of_succ_lt_succ hi
        have h := hc _ (hface_mem ⟨i.1, hid⟩)
        exact h.2
      have hnormd : ‖c (q ⟨d, Nat.lt_succ_self d⟩) - c v‖ =
          r v + r (q ⟨d, Nat.lt_succ_self d⟩) := by
        have hd1 : d - 1 < d := by omega
        have h := hc _ (hface_mem ⟨d - 1, hd1⟩)
        have hsub : (⟨d - 1 + 1, Nat.succ_lt_succ hd1⟩ : Fin (d + 1)) =
            ⟨d, Nat.lt_succ_self d⟩ := by
          ext; dsimp; omega
        have hdist := norm_thirdVertex_sub_left (c v) (c (q ⟨d - 1, Nat.lt_succ_of_lt hd1⟩))
          (hr v) (hr (q ⟨d - 1, Nat.lt_succ_of_lt hd1⟩))
          (hr (q ⟨d - 1 + 1, Nat.succ_lt_succ hd1⟩)) h.1
        rw [← h.2, hsub] at hdist
        exact hdist
      have hnotmem : (v, q ⟨d, Nat.lt_succ_self d⟩, q 0) ∉
          F0.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)) := by
        rw [hfilter, Finset.mem_image]
        rintro ⟨i, -, heq⟩
        have hqeq : q ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = q ⟨d, Nat.lt_succ_self d⟩ := by
          have := congrArg (fun x => x.2.1) heq
          exact this
        have hfin := hq_inj hqeq
        have : i.1 = d := congrArg Fin.val hfin
        omega
      have hsum : (∑ i : Fin (d + 1),
          triangleAngle (r v) (r (q i))
            (r (q ⟨(i.1 + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩))) = 2 * Real.pi := by
        have hz := hzero v (Finset.mem_insert_self v I0)
        have hv_in : v ∈ ({v, q ⟨d, Nat.lt_succ_self d⟩, q 0} : Finset V) := by simp
        rw [Finset.filter_insert, ite_eq_left hv_in, Finset.sum_insert hnotmem, hfilter] at hz
        have hinj : Function.Injective (fun i : Fin d =>
            (v, q ⟨i.1, Nat.lt_succ_of_lt i.2⟩, q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)) := by
          intro i j hij
          have h1 : q ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = q ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
            congrArg (fun x => x.2.1) hij
          have h2 := congrArg Fin.val (hq_inj h1)
          exact Fin.ext h2
        rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hz
        rw [Fin.sum_univ_castSucc]
        have hlast : triangleAngle (r v) (r (q (Fin.last d)))
            (r (q ⟨((Fin.last d).1 + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩)) =
            faceAngle r v {v, q ⟨d, Nat.lt_succ_self d⟩, q 0} := by
          have hmod : (⟨((Fin.last d).1 + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ :
              Fin (d + 1)) = 0 := by
            ext; simp [Fin.last]
          rw [hmod]
          have hlast_eq : Fin.last d = ⟨d, Nat.lt_succ_self d⟩ := rfl
          rw [hlast_eq, faceAngle_eq_triangleAngle]
          · exact (hq_ne _).symm
          · exact (hq_ne _).symm
          · intro h
            have := congrArg Fin.val (hq_inj h)
            dsimp at this
            omega
        have hbody : (∑ i : Fin d,
            triangleAngle (r v) (r (q i.castSucc))
              (r (q ⟨(i.castSucc.1 + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩))) =
            ∑ i : Fin d,
              faceAngle r v {v, q ⟨i.1, Nat.lt_succ_of_lt i.2⟩,
                q ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmod : (⟨(i.castSucc.1 + 1) % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩ :
              Fin (d + 1)) = ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
            ext
            simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ i.2)]
          rw [hmod]
          have hcast : i.castSucc = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := rfl
          rw [hcast, faceAngle_eq_triangleAngle]
          · exact (hq_ne _).symm
          · exact (hq_ne _).symm
          · intro h
            have := congrArg Fin.val (hq_inj h)
            dsimp at this
            omega
        rw [hbody, hlast, add_comm]
        exact hz
      have hhol := star_holonomy_eq_one (c v) (hr v) (Nat.succ_pos d)
        (fun i => r (q i)) (fun i => hr (q i)) (fun i => c (q i)) hnorm0 hstep hsum
      refine ⟨hnormd, ?_⟩
      simpa using hhol.symm
    · exact hc f hf

/-- Koebe-Andreev-Thurston Circle Packing Theorem for shellable oriented triangulations:
under Thurston's combinatorial condition, there exists a positively oriented Euclidean
realization with zero interior curvature and prescribed boundary angles, and any two
such realizations are related by a unique orientation-preserving Euclidean similarity. -/
theorem koebe_andreev_thurston_triangulation {V : Type*} [DecidableEq V] [Fintype V]
    (OT : OrientedTriangulation V) (I : Finset V) (θB : V → ℝ)
    (hconn : OT.toTriangulation.graph.Connected)
    (hfconn : (faceAdj OT).Connected)
    (hnonempty : OT.ofaces.Nonempty)
    (hshell : Shellable OT.ofaces I)
    (hinj : Set.InjOn (fun f : V × V × V => ({f.1, f.2.1, f.2.2} : Finset V))
      (OT.ofaces : Set (V × V × V)))
    (hT : SatisfiesThurstonCondition OT.toTriangulation I θB) :
    (∃ c : V → ℂ, ∃ r ∈ NormalizedPosRadius V,
      OT.IsRealized c r ∧
      IsZeroCurvature OT.toTriangulation I r ∧
      (∀ b, b ∉ I → OT.toTriangulation.angleSum r b = θB b) ∧
      (∀ {u v}, OT.toTriangulation.graph.Adj u v → ‖c u - c v‖ = r u + r v)) ∧
    (∀ c₁ c₂ : V → ℂ, ∀ r₁ r₂ : V → ℝ,
      OT.IsRealized c₁ r₁ → OT.IsRealized c₂ r₂ →
      IsZeroCurvature OT.toTriangulation I r₁ →
      IsZeroCurvature OT.toTriangulation I r₂ →
      (∀ b, b ∉ I → OT.toTriangulation.angleSum r₁ b = θB b) →
      (∀ b, b ∉ I → OT.toTriangulation.angleSum r₂ b = θB b) →
      ∃! p : ℂ × ℂ, p.1 ≠ 0 ∧ (∀ v, c₂ v = p.1 * c₁ v + p.2) ∧
        (∀ v, r₂ v = ‖p.1‖ * r₁ v)) := by
  constructor
  · obtain ⟨r, ⟨hr_norm, hr_zero, hr_bdry⟩, _⟩ :=
      existsUnique_zeroCurvature_radius OT.toTriangulation hconn I θB hT
    have hr_pos : ∀ v, 0 < r v := hr_norm.1
    have hzero : ∀ v ∈ I,
        (∑ f ∈ OT.ofaces.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)),
          faceAngle r v {f.1, f.2.1, f.2.2}) = 2 * Real.pi := by
      intro v hv
      have hsum :
          (∑ f ∈ OT.ofaces.filter (fun f => v ∈ ({f.1, f.2.1, f.2.2} : Finset V)),
            faceAngle r v {f.1, f.2.1, f.2.2}) =
          OT.toTriangulation.angleSum r v := by
        rw [Triangulation.angleSum, Triangulation.star]
        refine Finset.sum_nbij (fun f : V × V × V => ({f.1, f.2.1, f.2.2} : Finset V))
          ?_ ?_ ?_ ?_
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hf_mem, hvf⟩
          exact Finset.mem_filter.mpr ⟨OT.ofaces_to_faces f hf_mem, hvf⟩
        · intro f₁ hf₁ f₂ hf₂ heq
          exact hinj (Finset.mem_filter.mp hf₁).1 (Finset.mem_filter.mp hf₂).1 heq
        · intro t ht
          rcases Finset.mem_filter.mp ht with ⟨ht_mem, hvt⟩
          rcases OT.faces_of_ofaces t ht_mem with ⟨f, hf_mem, hft⟩
          exact ⟨f, Finset.mem_filter.mpr ⟨hf_mem, hft.symm ▸ hvt⟩, hft⟩
        · intro _ _
          rfl
      rw [hsum]
      exact hr_zero v hv
    obtain ⟨c, hc⟩ := exists_realization_of_shellable hshell r hr_pos hzero
    have hreal : OT.IsRealized c r := ⟨hr_pos, hc⟩
    exact ⟨c, r, hr_norm, hreal, hr_zero, hr_bdry,
      fun hadj => tangent_of_isRealized OT c r hreal hadj⟩
  · intro c₁ c₂ r₁ r₂ h₁ h₂ hz₁ hz₂ hb₁ hb₂
    have hang : ∀ v, OT.toTriangulation.angleSum r₁ v = OT.toTriangulation.angleSum r₂ v := by
      intro v
      by_cases hv : v ∈ I
      · rw [hz₁ v hv, hz₂ v hv]
      · rw [hb₁ v hv, hb₂ v hv]
    obtain ⟨p, ⟨hp1, hp2, hp3, _⟩, huniq⟩ :=
      packing_rigid_up_to_similarity OT hconn hfconn hnonempty c₁ c₂ r₁ r₂ h₁ h₂ hang
    refine ⟨p, ⟨hp1, hp2, hp3⟩, ?_⟩
    rintro q ⟨hq1, hq2, hq3⟩
    refine huniq q ⟨hq1, hq2, hq3, ?_⟩
    have hc : (fun v => q.1 * c₁ v + q.2) = c₂ := funext fun v => (hq2 v).symm
    have hr : (fun v => ‖q.1‖ * r₁ v) = r₂ := funext fun v => (hq3 v).symm
    rw [hc, hr]
    exact h₂

end DevelopingAndRigidity

end PaperLib.Geometry.Euclidean.CirclePackingFdn.CirclePackingCapstone
