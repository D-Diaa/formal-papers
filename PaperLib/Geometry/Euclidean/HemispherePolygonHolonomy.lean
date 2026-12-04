module

public import PaperLib.Geometry.Euclidean.SphericalFanHolonomy
public import PaperLib.Geometry.Polygon.EarClipping

import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Spinor Holonomy of Simple Hemisphere Polygon Fans on `S²`

Building on `PaperLib.Geometry.Euclidean.SphericalFanHolonomy` and
`PaperLib.Geometry.Polygon.EarClipping`, this module proves that every unit spherical `k`-fan
(`3 ≤ k`) contained in an open hemisphere of `S²` whose gnomonic projection is a simple planar
polygon has nontrivial spinor holonomy `fanHolonomy r = TauCeti.SU2.torusHom (-1)`:

1. **Gnomonic projection and simple hemisphere fans**: `EuclideanGeometry.gnomonicProjZ`,
   `EuclideanGeometry.gnomonicPolygonZ`, and the `SO(3)`-invariant predicate
   `EuclideanGeometry.IsSimpleHemisphereFan` (with north-hemisphere constructor
   `EuclideanGeometry.isSimpleHemisphereFan_of_pos_z`).
2. **Non-collinearity, non-folding, and reversal invariance**:
   - `EuclideanGeometry.noncollinear_of_pos_z_isSimple` and
     `EuclideanGeometry.nonfolding_of_pos_z_isSimple`: simple gnomonic projection on `{z > 0}`
     prevents consecutive ray collinearity and face-normal folding.
   - `EuclideanGeometry.fanHolonomy_reverse`: reversing the cyclic order of any non-collinear,
     non-folding unit `k`-fan on `S²` preserves `fanHolonomy`.
3. **Universal hemisphere simple-polygon holonomy theorem**:
   - By internal-diagonal polygon splitting (`Polygon.IsInternalDiagonal`, `Polygon.splitLeft`,
     `Polygon.splitRight`) and the local spherical dihedral-angle splitting identity
     `θ_right + θ_left = θ_full + π` in `(r m)ᗮ`, cutting along an internal diagonal cancels the
     opposite diagonal `upsilonZ` factors and contributes `upsilonX (-(2 * π)) = -1`, yielding
     `EuclideanGeometry.fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan`.
4. **Concrete `[Nontrivial]` witnesses**:
   - `EuclideanGeometry.dartHemisphereFan`: non-convex reflex `4`-fan in `{z > 0}` lifting
     `Polygon.dartComplex`, satisfying `IsSimpleHemisphereFan` and `fanHolonomy = -1`.
   - `EuclideanGeometry.not_isSimpleHemisphereFan_bowtieFan`: `bowtieFan` lies strictly in
     `{z > 0}` with unit non-collinear non-folding rays, yet fails `IsSimpleHemisphereFan` since
     `fanHolonomy bowtieFan = 1 ≠ -1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `EuclideanGeometry.gnomonicProjZ`, `EuclideanGeometry.gnomonicPolygonZ`,
  `EuclideanGeometry.IsSimpleHemisphereFan`,
  `EuclideanGeometry.isSimpleHemisphereFan_of_pos_z`.
* `EuclideanGeometry.noncollinear_of_pos_z_isSimple`,
  `EuclideanGeometry.nonfolding_of_pos_z_isSimple`,
  `EuclideanGeometry.fanHolonomy_reverse`.
* `EuclideanGeometry.fanHolonomy_eq_neg_one_of_pos_z_isSimple`,
  `EuclideanGeometry.fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan`.
* `EuclideanGeometry.dartHemisphereFan`,
  `EuclideanGeometry.isSimpleHemisphereFan_dartHemisphereFan`,
  `EuclideanGeometry.fanHolonomy_dartHemisphereFan`,
  `EuclideanGeometry.bowtieFan_pos_z`,
  `EuclideanGeometry.not_isSimpleHemisphereFan_bowtieFan`.
-/

public section

open Matrix Real Complex Polygon
open scoped Quaternion

namespace EuclideanGeometry

/-! ### 1. Gnomonic projection onto `ℂ` and simple hemisphere fans -/

/-- Gnomonic projection from the open north hemisphere `{v | 0 < v 2}` onto the tangent plane
`{z = 1} ≅ ℂ`, sending `v ↦ (v 0 / v 2) + (v 1 / v 2) I`. -/
noncomputable def gnomonicProjZ (v : Fin 3 → ℝ) : ℂ :=
  ⟨v 0 / v 2, v 1 / v 2⟩

/-- Definitional unfolding of `EuclideanGeometry.gnomonicProjZ`. -/
theorem gnomonicProjZ_def (v : Fin 3 → ℝ) :
    gnomonicProjZ v = ⟨v 0 / v 2, v 1 / v 2⟩ := by rfl

@[simp, grind =] theorem gnomonicProjZ_re (v : Fin 3 → ℝ) :
    (gnomonicProjZ v).re = v 0 / v 2 := by rfl

@[simp, grind =] theorem gnomonicProjZ_im (v : Fin 3 → ℝ) :
    (gnomonicProjZ v).im = v 1 / v 2 := by rfl

/-- `gnomonicProjZ` is invariant under nonzero real rescaling. -/
theorem gnomonicProjZ_smul {c : ℝ} (hc : c ≠ 0) (v : Fin 3 → ℝ) :
    gnomonicProjZ (c • v) = gnomonicProjZ v := by
  apply Complex.ext <;> simp [mul_div_mul_left _ _ hc]

/-- The planar `k`-gon in `ℂ` obtained by gnomonically projecting each ray of `r` from `{z > 0}`. -/
noncomputable def gnomonicPolygonZ {k : ℕ} (r : Fin k → Fin 3 → ℝ) : Polygon ℂ k :=
  ⟨fun m ↦ gnomonicProjZ (r m)⟩

/-- Definitional unfolding of `EuclideanGeometry.gnomonicPolygonZ`. -/
theorem gnomonicPolygonZ_def {k : ℕ} (r : Fin k → Fin 3 → ℝ) :
    gnomonicPolygonZ r = ⟨fun m ↦ gnomonicProjZ (r m)⟩ := by rfl

@[simp, grind =] theorem gnomonicPolygonZ_apply {k : ℕ} (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    gnomonicPolygonZ r m = gnomonicProjZ (r m) := by rfl

/-- A spherical `k`-fan `r : Fin k → Fin 3 → ℝ` is a **simple hemisphere fan** if `3 ≤ k`, all
rays are unit vectors, and after some global `SO(3)` rotation all rays lie in the open north
hemisphere `{z > 0}` with simple gnomonic polygon in `ℂ`. -/
def IsSimpleHemisphereFan {k : ℕ} (r : Fin k → Fin 3 → ℝ) : Prop :=
  3 ≤ k ∧ (∀ m, r m ⬝ᵥ r m = 1) ∧
    ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ m, 0 < (F.1 *ᵥ r m) 2) ∧ (gnomonicPolygonZ (fun m ↦ F.1 *ᵥ r m)).IsSimple ℝ

/-- Definitional unfolding of `EuclideanGeometry.IsSimpleHemisphereFan`. -/
theorem isSimpleHemisphereFan_def {k : ℕ} (r : Fin k → Fin 3 → ℝ) :
    IsSimpleHemisphereFan r =
      (3 ≤ k ∧ (∀ m, r m ⬝ᵥ r m = 1) ∧
        ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (∀ m, 0 < (F.1 *ᵥ r m) 2) ∧ (gnomonicPolygonZ (fun m ↦ F.1 *ᵥ r m)).IsSimple ℝ) := by
  rfl

@[simp, grind =] theorem isSimpleHemisphereFan_iff {k : ℕ} {r : Fin k → Fin 3 → ℝ} :
    IsSimpleHemisphereFan r ↔
      3 ≤ k ∧ (∀ m, r m ⬝ᵥ r m = 1) ∧
        ∃ F : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
          (∀ m, 0 < (F.1 *ᵥ r m) 2) ∧ (gnomonicPolygonZ (fun m ↦ F.1 *ᵥ r m)).IsSimple ℝ := by
  rfl

/-- Direct north-hemisphere constructor for `IsSimpleHemisphereFan` (using `F = 1 ∈ SO(3)`). -/
theorem isSimpleHemisphereFan_of_pos_z {k : ℕ} {r : Fin k → Fin 3 → ℝ}
    (hk : 3 ≤ k) (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hz : ∀ m, 0 < r m 2)
    (hsimp : (gnomonicPolygonZ r).IsSimple ℝ) : IsSimpleHemisphereFan r := by
  refine ⟨hk, hunit, 1, ?_, ?_⟩
  · intro m; simpa using hz m
  · simpa using hsimp

/-! ### 2. Orthogonal-plane gnomonic shear, non-folding, and reversal invariance -/

section LocalOrthogonalGeometry

private theorem polygon_ext {P : Type*} {n : ℕ} {p q : Polygon P n}
    (h : ∀ i, p i = q i) : p = q := by
  cases p; cases q; congr; exact funext h

private theorem dot_self_pos_of_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  refine lt_of_le_of_ne hnn fun h ↦ hw ?_
  have hsum : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h.symm
  ext i; fin_cases i
  · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 2 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private theorem cross_ne_zero_swap {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) : v ⨯₃ u ≠ 0 :=
  fun hv ↦ h (by rw [← cross_anticomm, hv, neg_zero])

private theorem cross_self_cross_of_unit {r₀ v : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) :
    r₀ ⨯₃ (r₀ ⨯₃ v) = (r₀ ⬝ᵥ v) • r₀ - v := by
  rw [← cross_anticomm (r₀ ⨯₃ v) r₀, cross_cross_eq_smul_sub_smul, hunit, one_smul,
    dotProduct_comm v r₀, neg_sub]

private theorem unitVecCrossNorm_swap (u v : Fin 3 → ℝ) :
    unitVecCrossNorm v u = -unitVecCrossNorm u v := by
  have hnorm : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) := by
    rw [← cross_anticomm v u, neg_dotProduct, dotProduct_neg, neg_neg]
  rw [unitVecCrossNorm_def, unitVecCrossNorm_def, hnorm, ← cross_anticomm v u, smul_neg]

private theorem unitVecCrossNorm_pos_smul {c : ℝ} (hc : 0 < c) (v : Fin 3 → ℝ) :
    (√((c • v) ⬝ᵥ (c • v)))⁻¹ • (c • v) = (√(v ⬝ᵥ v))⁻¹ • v := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, smul_smul, mul_right_comm,
    inv_mul_cancel₀ hc.ne', one_mul]

private theorem cross_gnomonic_diff {r₀ r₁ : Fin 3 → ℝ} (hz₀ : 0 < r₀ 2) (hz₁ : 0 < r₁ 2) :
    let u := gnomonicProjZ r₁ - gnomonicProjZ r₀
    r₁ ⨯₃ r₀ = (r₁ 2) • (![u.re, u.im, 0] ⨯₃ r₀) := by
  intro u
  have h0 : r₀ 2 ≠ 0 := hz₀.ne'
  have h1 : r₁ 2 ≠ 0 := hz₁.ne'
  have hvec : (![u.re, u.im, 0] : Fin 3 → ℝ) = (r₁ 2)⁻¹ • r₁ - (r₀ 2)⁻¹ • r₀ := by
    ext i; fin_cases i
    · simp [u, div_eq_inv_mul]
    · simp [u, div_eq_inv_mul]
    · simp [inv_mul_cancel₀ h0, inv_mul_cancel₀ h1]
  rw [hvec, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, cross_self, smul_zero, sub_zero, smul_smul, mul_inv_cancel₀ h1, one_smul]

private noncomputable def orthBasis1 (r₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√((![1, 0, 0] ⨯₃ r₀) ⬝ᵥ (![1, 0, 0] ⨯₃ r₀)))⁻¹ • (![1, 0, 0] ⨯₃ r₀)

private noncomputable def orthBasis2 (r₀ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  r₀ ⨯₃ orthBasis1 r₀

private noncomputable def orthCoord (r₀ w : Fin 3 → ℝ) : ℂ :=
  ⟨orthBasis1 r₀ ⬝ᵥ w, orthBasis2 r₀ ⬝ᵥ w⟩

private noncomputable def gnomonicShear (r₀ : Fin 3 → ℝ) (u : ℂ) : ℂ :=
  orthCoord r₀ (![u.re, u.im, 0] ⨯₃ r₀)

private theorem orthBasis_props {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) :
    let b₁ := orthBasis1 r₀
    let b₂ := orthBasis2 r₀
    r₀ ⬝ᵥ b₁ = 0 ∧ b₁ ⬝ᵥ b₁ = 1 ∧ r₀ ⬝ᵥ b₂ = 0 ∧ b₁ ⬝ᵥ b₂ = 0 ∧ b₂ ⬝ᵥ b₂ = 1 ∧
      (∀ w : Fin 3 → ℝ, r₀ ⬝ᵥ w = 0 → w = (orthCoord r₀ w).re • b₁ + (orthCoord r₀ w).im • b₂) := by
  intro b₁ b₂
  have hv_ne : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ r₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [cross_apply] at h1
    linarith
  have hv_pos : 0 < ((![1, 0, 0] : Fin 3 → ℝ) ⨯₃ r₀) ⬝ᵥ ((![1, 0, 0] : Fin 3 → ℝ) ⨯₃ r₀) :=
    dot_self_pos_of_ne_zero hv_ne
  have hr₀b₁ : r₀ ⬝ᵥ b₁ = 0 := by
    dsimp only [b₁, orthBasis1]; rw [dotProduct_smul, dot_cross_self, smul_zero]
  have hb₁b₁ : b₁ ⬝ᵥ b₁ = 1 := by
    dsimp only [b₁, orthBasis1]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
      Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  have hr₀b₂ : r₀ ⬝ᵥ b₂ = 0 := dot_self_cross r₀ b₁
  have hb₁b₂ : b₁ ⬝ᵥ b₂ = 0 := dot_cross_self r₀ b₁
  have hb₂b₂ : b₂ ⬝ᵥ b₂ = 1 := by
    dsimp only [b₂, orthBasis2]
    rw [cross_dot_cross, hunit, hb₁b₁, dotProduct_comm b₁ r₀, hr₀b₁]; ring
  refine ⟨hr₀b₁, hb₁b₁, hr₀b₂, hb₁b₂, hb₂b₂, fun w hr₀w ↦ ?_⟩
  set d := w - ((orthCoord r₀ w).re • b₁ + (orthCoord r₀ w).im • b₂)
  have hd0 : r₀ ⬝ᵥ d = 0 := by
    simp [d, orthCoord, dotProduct_sub, dotProduct_add, dotProduct_smul, hr₀w, hr₀b₁, hr₀b₂]
  have hd1 : b₁ ⬝ᵥ d = 0 := by
    change b₁ ⬝ᵥ (w - ((b₁ ⬝ᵥ w) • b₁ + (b₂ ⬝ᵥ w) • b₂)) = 0
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, hb₁b₁, hb₁b₂]
  have hd2 : b₂ ⬝ᵥ d = 0 := by
    change b₂ ⬝ᵥ (w - ((b₁ ⬝ᵥ w) • b₁ + (b₂ ⬝ᵥ w) • b₂)) = 0
    simp [dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_comm b₂ b₁, hb₁b₂, hb₂b₂]
  have hdet : (Matrix.of ![r₀, b₁, b₂]).det = 1 := by
    have htp := triple_product_eq_det r₀ b₁ b₂
    rw [triple_product_permutation, triple_product_permutation] at htp
    exact htp.symm.trans hb₂b₂
  have hmul : Matrix.of ![r₀, b₁, b₂] *ᵥ d = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, hd0, hd1, hd2]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; norm_num) hmul)

private theorem orthCoord_norm_eq_one {r₀ m : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2)
    (hm : m ⬝ᵥ m = 1) (hrm : r₀ ⬝ᵥ m = 0) : ‖orthCoord r₀ m‖ = 1 := by
  obtain ⟨_, hb₁b₁, _, hb₁b₂, hb₂b₂, hexp⟩ := orthBasis_props hunit hz₀
  have hm_exp := hexp m hrm
  have hdot := congrArg (· ⬝ᵥ m) hm_exp
  rw [hm, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
  change ‖(⟨orthBasis1 r₀ ⬝ᵥ m, orthBasis2 r₀ ⬝ᵥ m⟩ : ℂ)‖ = 1
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : (orthBasis1 r₀ ⬝ᵥ m) * (orthBasis1 r₀ ⬝ᵥ m) +
      (orthBasis2 r₀ ⬝ᵥ m) * (orthBasis2 r₀ ⬝ᵥ m) = 1 := by
    simpa [orthCoord] using hdot.symm
  rw [hsq, Real.sqrt_one]

private theorem orthCoord_div_eq_dihedralComplex {r₀ m₁ m₂ : Fin 3 → ℝ}
    (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2)
    (hm₁ : m₁ ⬝ᵥ m₁ = 1) (hrm₁ : r₀ ⬝ᵥ m₁ = 0) (hrm₂ : r₀ ⬝ᵥ m₂ = 0) :
    orthCoord r₀ m₂ / orthCoord r₀ m₁ = ⟨m₁ ⬝ᵥ m₂, (r₀ ⨯₃ m₁) ⬝ᵥ m₂⟩ := by
  obtain ⟨hr₀b₁, hb₁b₁, _, hb₁b₂, hb₂b₂, hexp⟩ := orthBasis_props hunit hz₀
  set b₁ := orthBasis1 r₀; set b₂ := orthBasis2 r₀
  set z₁ := orthCoord r₀ m₁; set z₂ := orthCoord r₀ m₂
  have hnorm1 : Complex.normSq z₁ = 1 := by
    have hn := orthCoord_norm_eq_one hunit hz₀ hm₁ hrm₁
    rw [Complex.norm_def] at hn
    nlinarith [Complex.normSq_nonneg z₁, Real.sq_sqrt (Complex.normSq_nonneg z₁)]
  have hm₁_exp := hexp m₁ hrm₁
  have hm₂_exp := hexp m₂ hrm₂
  have hrb₂ : r₀ ⨯₃ b₂ = -b₁ := by
    dsimp only [b₂, orthBasis2]
    rw [cross_self_cross_of_unit hunit, hr₀b₁, zero_smul, zero_sub]
  have hcross_m₁ : r₀ ⨯₃ m₁ = (-z₁.im) • b₁ + z₁.re • b₂ := by
    conv_lhs => rw [hm₁_exp]
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, hrb₂, smul_neg]
    change z₁.re • b₂ + -(z₁.im • b₁) = (-z₁.im) • b₁ + z₁.re • b₂
    rw [neg_smul]; abel
  have hdiv : z₂ / z₁ = z₂ * star z₁ := by
    rw [div_eq_mul_inv, Complex.inv_def, hnorm1, inv_one, Complex.ofReal_one, mul_one,
      ← Complex.star_def]
  rw [hdiv]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    conv_rhs => rw [hm₁_exp, hm₂_exp]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hb₁b₁, hb₂b₂, hb₁b₂, dotProduct_comm b₂ b₁]; ring
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [hcross_m₁]; conv_rhs => rw [hm₂_exp]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hb₁b₁, hb₂b₂, hb₁b₂, dotProduct_comm b₂ b₁]; ring

private theorem gnomonicShear_add (r₀ : Fin 3 → ℝ) (u v : ℂ) :
    gnomonicShear r₀ (u + v) = gnomonicShear r₀ u + gnomonicShear r₀ v := by
  have hvec : (![(u + v).re, (u + v).im, 0] : Fin 3 → ℝ) =
      ![u.re, u.im, 0] + ![v.re, v.im, 0] := by
    ext i; fin_cases i <;> simp
  simp only [gnomonicShear, orthCoord, hvec, map_add, LinearMap.add_apply, dotProduct_add]
  apply Complex.ext <;> simp

private theorem gnomonicShear_smul (r₀ : Fin 3 → ℝ) (c : ℝ) (u : ℂ) :
    gnomonicShear r₀ (c • u) = c • gnomonicShear r₀ u := by
  have hvec : (![(c • u).re, (c • u).im, 0] : Fin 3 → ℝ) = c • ![u.re, u.im, 0] := by
    ext i; fin_cases i <;> simp
  simp only [gnomonicShear, orthCoord, hvec, map_smul, LinearMap.smul_apply, dotProduct_smul,
    smul_eq_mul]
  apply Complex.ext <;> simp

private theorem gnomonicShear_det {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2)
    (u v : ℂ) :
    (gnomonicShear r₀ u).re * (gnomonicShear r₀ v).im -
        (gnomonicShear r₀ u).im * (gnomonicShear r₀ v).re =
      r₀ 2 * (u.re * v.im - u.im * v.re) := by
  obtain ⟨hr₀b₁, hb₁b₁, _, hb₁b₂, hb₂b₂, hexp⟩ := orthBasis_props hunit hz₀
  set b₁ := orthBasis1 r₀; set b₂ := orthBasis2 r₀
  set w_u : Fin 3 → ℝ := ![u.re, u.im, 0] ⨯₃ r₀
  set w_v : Fin 3 → ℝ := ![v.re, v.im, 0] ⨯₃ r₀
  have hru : r₀ ⬝ᵥ w_u = 0 := dot_cross_self _ _
  have hrv : r₀ ⬝ᵥ w_v = 0 := dot_cross_self _ _
  have hrb₂ : r₀ ⨯₃ b₂ = -b₁ := by
    dsimp only [b₂, orthBasis2]
    rw [cross_self_cross_of_unit hunit, hr₀b₁, zero_smul, zero_sub]
  have htp_orth : (r₀ ⨯₃ w_u) ⬝ᵥ w_v =
      (gnomonicShear r₀ u).re * (gnomonicShear r₀ v).im -
        (gnomonicShear r₀ u).im * (gnomonicShear r₀ v).re := by
    conv_lhs => rw [hexp w_u hru, hexp w_v hrv]
    rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, hrb₂, smul_neg]
    change ((b₁ ⬝ᵥ w_u) • b₂ + -((b₂ ⬝ᵥ w_u) • b₁)) ⬝ᵥ
        ((b₁ ⬝ᵥ w_v) • b₁ + (b₂ ⬝ᵥ w_v) • b₂) =
      (b₁ ⬝ᵥ w_u) * (b₂ ⬝ᵥ w_v) - (b₂ ⬝ᵥ w_u) * (b₁ ⬝ᵥ w_v)
    simp only [add_dotProduct, dotProduct_add, neg_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hb₁b₁, hb₂b₂, hb₁b₂, dotProduct_comm b₂ b₁]; ring
  rw [← htp_orth]
  have hcross_wu : r₀ ⨯₃ w_u = ![u.re, u.im, 0] - (r₀ ⬝ᵥ ![u.re, u.im, 0]) • r₀ := by
    dsimp only [w_u]
    rw [← cross_anticomm r₀ ![u.re, u.im, 0], LinearMap.map_neg,
      cross_self_cross_of_unit hunit, neg_sub]
  rw [hcross_wu, sub_dotProduct, smul_dotProduct, hrv, smul_zero, sub_zero]
  simp [w_v, cross_apply, dotProduct, Fin.sum_univ_three]; ring

private theorem gnomonicShear_ne_zero {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2)
    {u : ℂ} (hu : u ≠ 0) : gnomonicShear r₀ u ≠ 0 := by
  intro h0
  have hdet := gnomonicShear_det hunit hz₀ u (Complex.I * u)
  simp only [h0, Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im] at hdet
  have hmul : r₀ 2 * (u.re * u.re + u.im * u.im) = 0 := by linear_combination -hdet
  have hsq : u.re * u.re + u.im * u.im = 0 := (mul_eq_zero.mp hmul).resolve_left hz₀.ne'
  apply hu; apply Complex.ext
  · change u.re = 0; nlinarith [sq_nonneg u.re, sq_nonneg u.im]
  · change u.im = 0; nlinarith [sq_nonneg u.re, sq_nonneg u.im]

private theorem orthCoord_unitVecCrossNorm_right {r₀ r₁ : Fin 3 → ℝ}
    (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) (hz₁ : 0 < r₁ 2)
    (hu : gnomonicProjZ r₁ - gnomonicProjZ r₀ ≠ 0) :
    let F_u := gnomonicShear r₀ (gnomonicProjZ r₁ - gnomonicProjZ r₀)
    r₀ ⨯₃ r₁ ≠ 0 ∧
      orthCoord r₀ (unitVecCrossNorm r₀ r₁) = F_u / (‖F_u‖ : ℂ) := by
  intro F_u
  set u := gnomonicProjZ r₁ - gnomonicProjZ r₀
  set w : Fin 3 → ℝ := ![u.re, u.im, 0] ⨯₃ r₀
  have hF_eq : F_u = orthCoord r₀ w := rfl
  have hF_ne : F_u ≠ 0 := gnomonicShear_ne_zero hunit hz₀ hu
  have hcr : r₁ ⨯₃ r₀ = (r₁ 2) • w := cross_gnomonic_diff hz₀ hz₁
  have hw_ne : w ≠ 0 := fun hw0 ↦ hF_ne (by rw [hF_eq, hw0]; apply Complex.ext <;> simp [orthCoord])
  have hr₀r₁_ne : r₀ ⨯₃ r₁ ≠ 0 := fun h0 ↦ hw_ne <| by
    have h10 : r₁ ⨯₃ r₀ = 0 := by rw [← cross_anticomm r₀ r₁, h0, neg_zero]
    rw [hcr] at h10
    exact (smul_eq_zero.mp h10).resolve_left hz₁.ne'
  refine ⟨hr₀r₁_ne, ?_⟩
  have hnorm_eq : unitVecCrossNorm r₀ r₁ = (√(w ⬝ᵥ w))⁻¹ • w := by
    rw [unitVecCrossNorm_def, hcr]
    exact unitVecCrossNorm_pos_smul hz₁ w
  have hw_pos : 0 < √(w ⬝ᵥ w) := Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero hw_ne)
  have hm_unit : unitVecCrossNorm r₀ r₁ ⬝ᵥ unitVecCrossNorm r₀ r₁ = 1 :=
    dot_self_unitVecCrossNorm hr₀r₁_ne
  have hm_orth : r₀ ⬝ᵥ unitVecCrossNorm r₀ r₁ = 0 := dot_left_unitVecCrossNorm r₀ r₁
  have hcoord_smul : orthCoord r₀ (unitVecCrossNorm r₀ r₁) = (√(w ⬝ᵥ w))⁻¹ • F_u := by
    rw [hnorm_eq, hF_eq]
    apply Complex.ext <;> simp [orthCoord, dotProduct_smul]
  have hnorm_coord : ‖orthCoord r₀ (unitVecCrossNorm r₀ r₁)‖ = 1 :=
    orthCoord_norm_eq_one hunit hz₀ hm_unit hm_orth
  rw [hcoord_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)] at hnorm_coord
  have hnorm_Fu : ‖F_u‖ = √(w ⬝ᵥ w) := by
    have hmul := congrArg (√(w ⬝ᵥ w) * ·) hnorm_coord
    rwa [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul, mul_one] at hmul
  rw [hcoord_smul, hnorm_Fu, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

private theorem orthCoord_unitVecCrossNorm_left {r₀ r₁ : Fin 3 → ℝ}
    (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) (hz₁ : 0 < r₁ 2)
    (hu : gnomonicProjZ r₁ - gnomonicProjZ r₀ ≠ 0) :
    let F_u := gnomonicShear r₀ (gnomonicProjZ r₁ - gnomonicProjZ r₀)
    orthCoord r₀ (unitVecCrossNorm r₁ r₀) = -(F_u / (‖F_u‖ : ℂ)) := by
  intro F_u
  rw [unitVecCrossNorm_swap]
  have hneg : ∀ v : Fin 3 → ℝ, orthCoord r₀ (-v) = -orthCoord r₀ v := fun v ↦ by
    apply Complex.ext <;> simp [orthCoord]
  rw [hneg, (orthCoord_unitVecCrossNorm_right hunit hz₀ hz₁ hu).2]

private theorem im_div_gnomonicShear_pos_iff {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1)
    (hz₀ : 0 < r₀ 2) {x y : ℂ} (hx : x ≠ 0) :
    0 < (gnomonicShear r₀ y / gnomonicShear r₀ x).im ↔ 0 < (y / x).im := by
  have hFx : gnomonicShear r₀ x ≠ 0 := gnomonicShear_ne_zero hunit hz₀ hx
  have him : ∀ a b : ℂ, b ≠ 0 →
      (a / b).im = (b.re * a.im - b.im * a.re) / Complex.normSq b := fun a b _ ↦ by
    rw [Complex.div_im]; ring
  have hnx : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  have hnFx : 0 < Complex.normSq (gnomonicShear r₀ x) := Complex.normSq_pos.mpr hFx
  rw [him _ _ hFx, him _ _ hx, gnomonicShear_det hunit hz₀ x y, div_pos_iff_of_pos_right hnFx,
    div_pos_iff_of_pos_right hnx, mul_pos_iff_of_pos_left hz₀]

private theorem im_div_gnomonicShear_neg_iff {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1)
    (hz₀ : 0 < r₀ 2) {x y : ℂ} (hx : x ≠ 0) :
    (gnomonicShear r₀ y / gnomonicShear r₀ x).im < 0 ↔ (y / x).im < 0 := by
  have h := im_div_gnomonicShear_pos_iff hunit hz₀ (x := x) (y := -y) hx
  have hneg : gnomonicShear r₀ (-y) = -gnomonicShear r₀ y := by
    simpa using gnomonicShear_smul r₀ (-1) y
  rw [hneg, neg_div, Complex.neg_im, neg_pos, neg_div, Complex.neg_im, neg_pos] at h
  exact h

private theorem gnomonicShear_injective {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) :
    Function.Injective (gnomonicShear r₀) := by
  intro x y hxy
  by_contra hne
  have hsub : gnomonicShear r₀ (x - y) = 0 := by
    have h1 := gnomonicShear_add r₀ (x - y) y
    rw [sub_add_cancel, hxy] at h1
    exact add_right_cancel (h1.symm.trans (zero_add _).symm)
  exact gnomonicShear_ne_zero hunit hz₀ (sub_ne_zero.mpr hne) hsub

private theorem inOpenCCWSector_gnomonicShear {r₀ : Fin 3 → ℝ} (hunit : r₀ ⬝ᵥ r₀ = 1)
    (hz₀ : 0 < r₀ 2) {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hsec : InOpenCCWSector u v w) :
    InOpenCCWSector (gnomonicShear r₀ u) (gnomonicShear r₀ v) (gnomonicShear r₀ w) := by
  rw [inOpenCCWSector_iff] at hsec ⊢
  obtain ⟨hw, huw_pos, huw_lt⟩ := hsec
  set Fu := gnomonicShear r₀ u; set Fv := gnomonicShear r₀ v; set Fw := gnomonicShear r₀ w
  have hFu : Fu ≠ 0 := gnomonicShear_ne_zero hunit hz₀ hu
  have hFv : Fv ≠ 0 := gnomonicShear_ne_zero hunit hz₀ hv
  have hFw : Fw ≠ 0 := gnomonicShear_ne_zero hunit hz₀ hw
  have hinj := gnomonicShear_injective hunit hz₀
  have hFuw_pos : 0 < ccwAngle Fu Fw := by
    refine lt_of_le_of_ne (ccwAngle_nonneg Fu Fw) fun h0 ↦ huw_pos.ne ?_
    obtain ⟨c, hc, hcw⟩ := (ccwAngle_eq_zero_iff hFu hFw).mp h0.symm
    exact ((ccwAngle_eq_zero_iff hu hw).mpr
      ⟨c, hc, hinj (by rw [gnomonicShear_smul]; exact hcw)⟩).symm
  refine ⟨hFw, hFuw_pos, ?_⟩
  have hpi_iff : ∀ {a b : ℂ} (ha : a ≠ 0),
      ccwAngle (gnomonicShear r₀ a) (gnomonicShear r₀ b) = π ↔ ccwAngle a b = π :=
    fun {a b} ha ↦ by
      have hFa : gnomonicShear r₀ a ≠ 0 := gnomonicShear_ne_zero hunit hz₀ ha
      rw [ccwAngle_eq_pi_iff hFa, ccwAngle_eq_pi_iff ha]
      refine ⟨fun ⟨c, hc, hcb⟩ ↦ ⟨c, hc, hinj ?_⟩, fun ⟨c, hc, hcb⟩ ↦ ⟨c, hc, ?_⟩⟩
      · have hneg : gnomonicShear r₀ (-(c • a)) = -(c • gnomonicShear r₀ a) := by
          simpa using (gnomonicShear_smul r₀ (-1) (c • a)).trans (by rw [gnomonicShear_smul]; simp)
        rw [hneg]; exact hcb
      · rw [hcb]; simpa using (gnomonicShear_smul r₀ (-1) (c • a)).trans
          (by rw [gnomonicShear_smul]; simp)
  have hlt_pi_iff : ∀ {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0), 0 < ccwAngle a b →
      0 < ccwAngle (gnomonicShear r₀ a) (gnomonicShear r₀ b) →
      (ccwAngle (gnomonicShear r₀ a) (gnomonicShear r₀ b) < π ↔ ccwAngle a b < π) :=
    fun {a b} ha _ hab hFab ↦ by
      have h1 := ccwAngle_mem_Ioo_pi_iff (gnomonicShear r₀ a) (gnomonicShear r₀ b)
      have h2 := ccwAngle_mem_Ioo_pi_iff a b
      have him := im_div_gnomonicShear_pos_iff hunit hz₀ (x := a) (y := b) ha
      exact ⟨fun h ↦ (h2.mpr (him.mp (h1.mp ⟨hFab, h⟩))).2,
        fun h ↦ (h1.mpr (him.mpr (h2.mp ⟨hab, h⟩))).2⟩
  have hgt_pi_iff : ∀ {a b : ℂ} (ha : a ≠ 0),
      (π < ccwAngle (gnomonicShear r₀ a) (gnomonicShear r₀ b) ↔ π < ccwAngle a b) :=
    fun {a b} ha ↦ by
      rw [pi_lt_ccwAngle_iff, pi_lt_ccwAngle_iff]
      exact im_div_gnomonicShear_neg_iff hunit hz₀ ha
  have huv_pos : 0 < ccwAngle u v := lt_trans huw_pos huw_lt
  have hFuv_pos : 0 < ccwAngle Fu Fv := by
    refine lt_of_le_of_ne (ccwAngle_nonneg Fu Fv) fun h0 ↦ huv_pos.ne ?_
    obtain ⟨c, hc, hcv⟩ := (ccwAngle_eq_zero_iff hFu hFv).mp h0.symm
    exact ((ccwAngle_eq_zero_iff hu hv).mpr
      ⟨c, hc, hinj (by rw [gnomonicShear_smul]; exact hcv)⟩).symm
  rcases lt_trichotomy (ccwAngle u w) π with huw_lt_pi | huw_eq_pi | huw_gt_pi
  · have hFuw_lt_pi : ccwAngle Fu Fw < π := (hlt_pi_iff hu hw huw_pos hFuw_pos).mpr huw_lt_pi
    rcases lt_trichotomy (ccwAngle u v) π with huv_lt_pi | huv_eq_pi | huv_gt_pi
    · have hadd := ccwAngle_add_ccwAngle hu hv hw huw_lt.le
      have hwv_ioo : 0 < ccwAngle w v ∧ ccwAngle w v < π := ⟨by linarith, by linarith⟩
      have hFwv_ioo : 0 < ccwAngle Fw Fv ∧ ccwAngle Fw Fv < π :=
        (ccwAngle_mem_Ioo_pi_iff Fw Fv).mpr
          ((im_div_gnomonicShear_pos_iff hunit hz₀ hw).mpr
            ((ccwAngle_mem_Ioo_pi_iff w v).mp hwv_ioo))
      by_contra hge; push Not at hge
      have haddF := ccwAngle_add_ccwAngle hFu hFw hFv hge
      rcases eq_or_lt_of_le (ccwAngle_nonneg Fv Fw) with h0 | hpos
      · obtain ⟨c, hc, hcw⟩ := (ccwAngle_eq_zero_iff hFv hFw).mp h0.symm
        have : ccwAngle Fw Fv = 0 :=
          (ccwAngle_eq_zero_iff hFw hFv).mpr ⟨c⁻¹, inv_pos.mpr hc, by rw [hcw, smul_smul,
            inv_mul_cancel₀ hc.ne', one_smul]⟩
        linarith [hFwv_ioo.1]
      · have hsymm := ccwAngle_add_symm hFv hFw hpos.ne'
        linarith [hFwv_ioo.2, hFuw_lt_pi]
    · have : ccwAngle Fu Fv = π := (hpi_iff hu).mpr huv_eq_pi
      linarith
    · have : π < ccwAngle Fu Fv := (hgt_pi_iff hu).mpr huv_gt_pi
      linarith
  · have hFuw_eq_pi : ccwAngle Fu Fw = π := (hpi_iff hu).mpr huw_eq_pi
    have huv_gt_pi : π < ccwAngle u v := by linarith
    have hFuv_gt_pi : π < ccwAngle Fu Fv := (hgt_pi_iff hu).mpr huv_gt_pi
    linarith
  · have hFuw_gt_pi : π < ccwAngle Fu Fw := (hgt_pi_iff hu).mpr huw_gt_pi
    have huv_gt_pi : π < ccwAngle u v := lt_trans huw_gt_pi huw_lt
    have hFuv_gt_pi : π < ccwAngle Fu Fv := (hgt_pi_iff hu).mpr huv_gt_pi
    have hadd := ccwAngle_add_ccwAngle hu hv hw huw_lt.le
    have hwv_ioo : 0 < ccwAngle w v ∧ ccwAngle w v < π :=
      ⟨by linarith, by linarith [ccwAngle_lt_two_pi u v]⟩
    have hFwv_ioo : 0 < ccwAngle Fw Fv ∧ ccwAngle Fw Fv < π :=
      (ccwAngle_mem_Ioo_pi_iff Fw Fv).mpr
        ((im_div_gnomonicShear_pos_iff hunit hz₀ hw).mpr
          ((ccwAngle_mem_Ioo_pi_iff w v).mp hwv_ioo))
    by_contra hge; push Not at hge
    have haddF := ccwAngle_add_ccwAngle hFu hFw hFv hge
    rcases eq_or_lt_of_le (ccwAngle_nonneg Fv Fw) with h0 | hpos
    · obtain ⟨c, hc, hcw⟩ := (ccwAngle_eq_zero_iff hFv hFw).mp h0.symm
      have : ccwAngle Fw Fv = 0 :=
        (ccwAngle_eq_zero_iff hFw hFv).mpr ⟨c⁻¹, inv_pos.mpr hc, by rw [hcw, smul_smul,
          inv_mul_cancel₀ hc.ne', one_smul]⟩
      linarith [hFwv_ioo.1]
    · have hsymm := ccwAngle_add_symm hFv hFw hpos.ne'
      linarith [hFwv_ioo.2, hFuv_gt_pi, ccwAngle_lt_two_pi Fu Fw]

private theorem arg_neg_unit_div_eq_pi_sub_ccwAngle {A B : ℂ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hpos : 0 < ccwAngle B A) :
    Complex.arg ((B / (‖B‖ : ℂ)) / (-(A / (‖A‖ : ℂ)))) = π - ccwAngle B A := by
  have hnA : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hA)
  have hnB : (‖B‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hB)
  have hexp := Polygon.exp_ccwAngle_mul_I hB hA
  rw [norm_div, Complex.ofReal_div] at hexp
  have hdiv_inv : (B / (‖B‖ : ℂ)) / (A / (‖A‖ : ℂ)) =
      (Complex.exp ((ccwAngle B A : ℂ) * Complex.I))⁻¹ := by
    rw [hexp]; field_simp [hA, hB, hnA, hnB]
  have hexp_eq : (B / (‖B‖ : ℂ)) / (-(A / (‖A‖ : ℂ))) =
      Complex.exp (((π - ccwAngle B A : ℝ) : ℂ) * Complex.I) := by
    rw [div_neg, hdiv_inv, ← Complex.exp_neg,
      show (((π - ccwAngle B A : ℝ) : ℂ) * Complex.I) =
        (π : ℂ) * Complex.I + -((ccwAngle B A : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [hexp_eq, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨by linarith [ccwAngle_lt_two_pi B A], by linarith⟩

private theorem orientedDihedralAngle_gnomonic_eq_pi_sub {r₀ r_in r_out : Fin 3 → ℝ}
    (hunit₀ : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) (hz_in : 0 < r_in 2) (hz_out : 0 < r_out 2)
    (hu_out : gnomonicProjZ r_out - gnomonicProjZ r₀ ≠ 0)
    (hu_in : gnomonicProjZ r_in - gnomonicProjZ r₀ ≠ 0)
    (hangle_pos : 0 < ccwAngle (gnomonicShear r₀ (gnomonicProjZ r_out - gnomonicProjZ r₀))
      (gnomonicShear r₀ (gnomonicProjZ r_in - gnomonicProjZ r₀))) :
    orientedDihedralAngle r₀ (unitVecCrossNorm r_in r₀) (unitVecCrossNorm r₀ r_out) =
      π - ccwAngle (gnomonicShear r₀ (gnomonicProjZ r_out - gnomonicProjZ r₀))
        (gnomonicShear r₀ (gnomonicProjZ r_in - gnomonicProjZ r₀)) := by
  set u_out := gnomonicProjZ r_out - gnomonicProjZ r₀
  set u_in := gnomonicProjZ r_in - gnomonicProjZ r₀
  set B := gnomonicShear r₀ u_out
  set A := gnomonicShear r₀ u_in
  have hB : B ≠ 0 := gnomonicShear_ne_zero hunit₀ hz₀ hu_out
  have hA : A ≠ 0 := gnomonicShear_ne_zero hunit₀ hz₀ hu_in
  obtain ⟨_, hc_out⟩ := orthCoord_unitVecCrossNorm_right hunit₀ hz₀ hz_out hu_out
  obtain ⟨hcr_in, _⟩ := orthCoord_unitVecCrossNorm_right hunit₀ hz₀ hz_in hu_in
  have hc_in := orthCoord_unitVecCrossNorm_left hunit₀ hz₀ hz_in hu_in
  have hm₁ : unitVecCrossNorm r_in r₀ ⬝ᵥ unitVecCrossNorm r_in r₀ = 1 :=
    dot_self_unitVecCrossNorm (cross_ne_zero_swap hcr_in)
  have hrm₁ : r₀ ⬝ᵥ unitVecCrossNorm r_in r₀ = 0 := dot_right_unitVecCrossNorm r_in r₀
  have hrm₂ : r₀ ⬝ᵥ unitVecCrossNorm r₀ r_out = 0 := dot_left_unitVecCrossNorm r₀ r_out
  rw [orientedDihedralAngle_def,
    ← orthCoord_div_eq_dihedralComplex hunit₀ hz₀ hm₁ hrm₁ hrm₂, hc_out, hc_in]
  exact arg_neg_unit_div_eq_pi_sub_ccwAngle hA hB hangle_pos

private theorem dihedral_split_sum_eq_add_pi {r₀ r_in r_out r_diag : Fin 3 → ℝ}
    (hunit₀ : r₀ ⬝ᵥ r₀ = 1) (hz₀ : 0 < r₀ 2) (hz_in : 0 < r_in 2)
    (hz_out : 0 < r_out 2) (hz_diag : 0 < r_diag 2)
    (hu_out : gnomonicProjZ r_out - gnomonicProjZ r₀ ≠ 0)
    (hu_in : gnomonicProjZ r_in - gnomonicProjZ r₀ ≠ 0)
    (hsec : InOpenCCWSector (gnomonicProjZ r_out - gnomonicProjZ r₀)
      (gnomonicProjZ r_in - gnomonicProjZ r₀) (gnomonicProjZ r_diag - gnomonicProjZ r₀)) :
    orientedDihedralAngle r₀ (unitVecCrossNorm r_in r₀) (unitVecCrossNorm r₀ r_diag) +
      orientedDihedralAngle r₀ (unitVecCrossNorm r_diag r₀) (unitVecCrossNorm r₀ r_out) =
      orientedDihedralAngle r₀ (unitVecCrossNorm r_in r₀) (unitVecCrossNorm r₀ r_out) + π := by
  have hFsec := inOpenCCWSector_gnomonicShear hunit₀ hz₀ hu_out hu_in hsec
  rw [inOpenCCWSector_iff] at hsec hFsec
  set Fu_out := gnomonicShear r₀ (gnomonicProjZ r_out - gnomonicProjZ r₀)
  set Fu_in := gnomonicShear r₀ (gnomonicProjZ r_in - gnomonicProjZ r₀)
  set Fu_diag := gnomonicShear r₀ (gnomonicProjZ r_diag - gnomonicProjZ r₀)
  have hFu_out : Fu_out ≠ 0 := gnomonicShear_ne_zero hunit₀ hz₀ hu_out
  have hFu_in : Fu_in ≠ 0 := gnomonicShear_ne_zero hunit₀ hz₀ hu_in
  obtain ⟨hFu_diag, h1_pos, h1_lt⟩ := hFsec
  have hfull_pos : 0 < ccwAngle Fu_out Fu_in := lt_trans h1_pos h1_lt
  have hadd := ccwAngle_add_ccwAngle hFu_out hFu_in hFu_diag h1_lt.le
  have h2_pos : 0 < ccwAngle Fu_diag Fu_in := by linarith
  rw [orientedDihedralAngle_gnomonic_eq_pi_sub hunit₀ hz₀ hz_in hz_diag hsec.1 hu_in h2_pos,
    orientedDihedralAngle_gnomonic_eq_pi_sub hunit₀ hz₀ hz_diag hz_out hu_out hsec.1 h1_pos,
    orientedDihedralAngle_gnomonic_eq_pi_sub hunit₀ hz₀ hz_in hz_out hu_out hu_in hfull_pos]
  linarith

end LocalOrthogonalGeometry

section RegularityAndReversal

variable {k : ℕ}

/-- If `r` lies in `{z > 0}` and `gnomonicPolygonZ r` is simple, consecutive rays of `r` are
non-collinear. -/
theorem noncollinear_of_pos_z_isSimple {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hz : ∀ m, 0 < r m 2)
    (hsimp : (gnomonicPolygonZ r).IsSimple ℝ) (m : Fin k) :
    r m ⨯₃ r (finRotate k m) ≠ 0 := by
  have hout : (gnomonicPolygonZ r).outVec m ≠ 0 := hsimp.outVec_ne_zero m
  rw [Polygon.outVec_def, gnomonicPolygonZ_apply, gnomonicPolygonZ_apply] at hout
  exact (orthCoord_unitVecCrossNorm_right (hunit m) (hz m) (hz (finRotate k m)) hout).1

/-- If `r` lies in `{z > 0}` and `gnomonicPolygonZ r` is simple, consecutive face normals of `r`
are non-folding (`fanNormal r ((finRotate k).symm m) ≠ -fanNormal r m`). -/
theorem nonfolding_of_pos_z_isSimple {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hz : ∀ m, 0 < r m 2)
    (hsimp : (gnomonicPolygonZ r).IsSimple ℝ) (m : Fin k) :
    fanNormal r ((finRotate k).symm m) ≠ -fanNormal r m := by
  intro hfold
  have hout : (gnomonicPolygonZ r).outVec m ≠ 0 := hsimp.outVec_ne_zero m
  have hin : (gnomonicPolygonZ r).inVec m ≠ 0 := hsimp.inVec_ne_zero m
  have hpos_ang : 0 < ccwAngle ((gnomonicPolygonZ r).outVec m) ((gnomonicPolygonZ r).inVec m) :=
    hsimp.ccwAngle_outVec_inVec_pos m
  rw [Polygon.outVec_def, gnomonicPolygonZ_apply, gnomonicPolygonZ_apply] at hout
  rw [Polygon.inVec_def, gnomonicPolygonZ_apply, gnomonicPolygonZ_apply] at hin
  have hc_out := (orthCoord_unitVecCrossNorm_right (hunit m) (hz m) (hz (finRotate k m)) hout).2
  have hc_in := orthCoord_unitVecCrossNorm_left (hunit m) (hz m)
    (hz ((finRotate k).symm m)) hin
  have hfn_in : fanNormal r ((finRotate k).symm m) =
      unitVecCrossNorm (r ((finRotate k).symm m)) (r m) := by
    rw [fanNormal_def, Equiv.apply_symm_apply]
  have hfn_out : -fanNormal r m = -unitVecCrossNorm (r m) (r (finRotate k m)) := by
    rw [fanNormal_def]
  have hcoord_eq : orthCoord (r m) (fanNormal r ((finRotate k).symm m)) =
      orthCoord (r m) (-fanNormal r m) := congrArg (orthCoord (r m)) hfold
  have hneg_c : orthCoord (r m) (-unitVecCrossNorm (r m) (r (finRotate k m))) =
      -orthCoord (r m) (unitVecCrossNorm (r m) (r (finRotate k m))) := by
    apply Complex.ext <;> simp [orthCoord]
  rw [hfn_in, hfn_out, hneg_c, hc_in, hc_out, neg_inj] at hcoord_eq
  set Fu_out := gnomonicShear (r m) (gnomonicProjZ (r (finRotate k m)) - gnomonicProjZ (r m))
  set Fu_in := gnomonicShear (r m) (gnomonicProjZ (r ((finRotate k).symm m)) - gnomonicProjZ (r m))
  have hFu_out : Fu_out ≠ 0 := gnomonicShear_ne_zero (hunit m) (hz m) hout
  have hFu_in : Fu_in ≠ 0 := gnomonicShear_ne_zero (hunit m) (hz m) hin
  have hn_pos : 0 < ‖Fu_in‖ / ‖Fu_out‖ :=
    div_pos (norm_pos_iff.mpr hFu_in) (norm_pos_iff.mpr hFu_out)
  have hsmul_F : Fu_in = (‖Fu_in‖ / ‖Fu_out‖) • Fu_out := by
    have hn1 : (‖Fu_in‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFu_in)
    rw [Complex.real_smul, Complex.ofReal_div]
    calc Fu_in = (‖Fu_in‖ : ℂ) * (Fu_in / (‖Fu_in‖ : ℂ)) := (mul_div_cancel₀ _ hn1).symm
      _ = (‖Fu_in‖ : ℂ) * (Fu_out / (‖Fu_out‖ : ℂ)) := by rw [hcoord_eq]
      _ = (‖Fu_in‖ : ℂ) / (‖Fu_out‖ : ℂ) * Fu_out := by ring
  have hsmul_u :
      (gnomonicPolygonZ r).inVec m = (‖Fu_in‖ / ‖Fu_out‖) • (gnomonicPolygonZ r).outVec m :=
    gnomonicShear_injective (hunit m) (hz m) <| by
      rw [gnomonicShear_smul]
      simpa [Polygon.inVec_def, Polygon.outVec_def, Fu_in, Fu_out] using hsmul_F
  have h0 : ccwAngle ((gnomonicPolygonZ r).outVec m) ((gnomonicPolygonZ r).inVec m) = 0 :=
    (ccwAngle_eq_zero_iff (hsimp.outVec_ne_zero m) (hsimp.inVec_ne_zero m)).mpr
      ⟨‖Fu_in‖ / ‖Fu_out‖, hn_pos, hsmul_u⟩
  exact hpos_ang.ne' h0

private theorem upsilonX_pi_conj_upsilonZ (γ : ℝ) :
    upsilonX π * upsilonZ γ * (upsilonX π)⁻¹ = upsilonZ (-γ) := by
  rw [← upsilonX_neg]
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_upsilonX, coe_upsilonX,
    coe_upsilonZ, coe_upsilonZ, neg_div, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div]

private theorem torusHom_neg_one_comm (U : TauCeti.SU2) :
    TauCeti.SU2.torusHom (-1) * U = U * TauCeti.SU2.torusHom (-1) := by
  have hcoe : (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    rw [TauCeti.SU2.coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hcoe, neg_mul, one_mul, mul_neg, mul_one]

private theorem torusHom_neg_one_mul_self :
    TauCeti.SU2.torusHom (-1) * TauCeti.SU2.torusHom (-1) = 1 := by
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

private theorem orientedDihedralAngle_neg_swap {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (h2 : n₂ ⬝ᵥ n₂ = 1)
    (ha1 : axis ⬝ᵥ n₁ = 0) (ha2 : axis ⬝ᵥ n₂ = 0) (hne : n₁ ≠ -n₂) :
    orientedDihedralAngle axis (-n₂) (-n₁) = -orientedDihedralAngle axis n₁ n₂ := by
  set z : ℂ := ⟨n₁ ⬝ᵥ n₂, (axis ⨯₃ n₁) ⬝ᵥ n₂⟩
  have hw : (⟨(-n₂) ⬝ᵥ (-n₁), (axis ⨯₃ (-n₂)) ⬝ᵥ (-n₁)⟩ : ℂ) = star z := by
    apply Complex.ext
    · simp [z, dotProduct_comm]
    · simp only [z, Complex.star_def, Complex.conj_im, map_neg, neg_dotProduct,
        dotProduct_neg, neg_neg]
      rw [dotProduct_comm (axis ⨯₃ n₂) n₁, triple_product_permutation n₁ axis n₂,
        triple_product_permutation axis n₂ n₁, ← cross_anticomm axis n₁, dotProduct_comm,
        neg_dotProduct]
  have hnot_pi : Complex.arg z ≠ π := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    obtain ⟨hc, hs⟩ := cos_sin_orientedDihedralAngle ha h1 h2 ha1 ha2
    have hexp := eq_cos_smul_add_sin_smul_cross_of_orientedDihedralAngle ha h1 h2 ha1 ha2
    rw [hc, hs, show (axis ⨯₃ n₁) ⬝ᵥ n₂ = 0 from hpi.2, zero_smul, add_zero] at hexp
    have hdot := congrArg (· ⬝ᵥ n₂) hexp
    rw [h2, smul_dotProduct, smul_eq_mul] at hdot
    have hneg1 : n₁ ⬝ᵥ n₂ = -1 := by
      have : n₁ ⬝ᵥ n₂ < 0 := hpi.1
      nlinarith
    rw [hneg1, neg_one_smul] at hexp
    exact hne (by rw [hexp, neg_neg])
  rw [orientedDihedralAngle_def, orientedDihedralAngle_def, hw, Complex.star_def,
    Complex.arg_conj, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pi]

private theorem foldl_mul_left_shift {G : Type*} [Monoid G] {α : Type*} (f : α → G)
    (l : List α) (a b : G) :
    a * l.foldl (fun acc x ↦ acc * f x) b = l.foldl (fun acc x ↦ acc * f x) (a * b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, ih, mul_assoc]

private theorem foldl_mul_congr {G : Type*} [Monoid G] {α : Type*} (f g : α → G)
    (h : ∀ x, f x = g x) (l : List α) (init : G) :
    l.foldl (fun acc x ↦ acc * f x) init = l.foldl (fun acc x ↦ acc * g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, h x, ih]

/-- **Order-reversal invariance of spherical fan holonomy**: for every non-collinear, non-folding
unit `k`-fan `r` on `S²`, reversing the vertex order `m ↦ r (-m)` preserves `fanHolonomy`. -/
theorem fanHolonomy_reverse [NeZero k] {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1)
    (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0)
    (hnf : ∀ m, fanNormal r ((finRotate k).symm m) ≠ -fanNormal r m) :
    fanHolonomy (fun m ↦ r (-m)) = fanHolonomy r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  cases n with
  | zero => exfalso; exact hnc 0 (cross_self _)
  | succ m =>
    let r_rev : Fin (m + 2) → Fin 3 → ℝ := fun i ↦ r (-i)
    have hrot_neg : ∀ i : Fin (m + 2), -finRotate (m + 2) i = (finRotate (m + 2)).symm (-i) :=
      fun i ↦ by
        apply (finRotate (m + 2)).injective
        rw [Equiv.apply_symm_apply, finRotate_apply, finRotate_apply, neg_add_rev,
          add_comm (-1), add_assoc, neg_add_cancel, add_zero]
    have hsymm_neg : ∀ i : Fin (m + 2), -(finRotate (m + 2)).symm i = finRotate (m + 2) (-i) :=
      fun i ↦ by
        apply (finRotate (m + 2)).symm.injective
        rw [Equiv.symm_apply_apply, ← hrot_neg, Equiv.apply_symm_apply]
    have hnorm_rev : ∀ i : Fin (m + 2),
        fanNormal r_rev i = -fanNormal r ((finRotate (m + 2)).symm (-i)) := fun i ↦ by
      simp only [r_rev, fanNormal_def, hrot_neg]
      conv_rhs => rw [Equiv.apply_symm_apply]
      exact unitVecCrossNorm_swap _ _
    have hnorm_rev_symm : ∀ i : Fin (m + 2),
        fanNormal r_rev ((finRotate (m + 2)).symm i) = -fanNormal r (-i) := fun i ↦ by
      rw [hnorm_rev, hsymm_neg, Equiv.symm_apply_apply]
    have hang_rev : ∀ i : Fin (m + 2),
        fanAngle r_rev i = fanAngle r ((finRotate (m + 2)).symm (-i)) := fun i ↦ by
      simp only [r_rev, fanAngle_def, hrot_neg]
      conv_rhs => rw [Equiv.apply_symm_apply]
      exact congrArg arccos (dotProduct_comm _ _)
    have hdih_rev : ∀ i : Fin (m + 2), fanDihedral r_rev i = -fanDihedral r (-i) := fun i ↦ by
      rw [fanDihedral_def, fanDihedral_def, hnorm_rev_symm, hnorm_rev]
      exact orientedDihedralAngle_neg_swap (hunit (-i))
        (by rw [fanNormal_def]; exact dot_self_unitVecCrossNorm (hnc _))
        (by rw [fanNormal_def]; exact dot_self_unitVecCrossNorm (hnc (-i)))
        (by rw [fanNormal_def, Equiv.apply_symm_apply]; exact dot_right_unitVecCrossNorm _ _)
        (by rw [fanNormal_def]; exact dot_left_unitVecCrossNorm _ _)
        (hnf (-i))
    have hstep_rev : ∀ i : Fin (m + 2),
        fanStep r_rev i = upsilonX π *
          (upsilonX (-fanDihedral r (-i)) *
            upsilonZ (fanAngle r ((finRotate (m + 2)).symm (-i)))) *
          (upsilonX π)⁻¹ := fun i ↦ by
      have hcommX : upsilonX (-fanDihedral r (-i)) * upsilonX π =
          upsilonX π * upsilonX (-fanDihedral r (-i)) := by
        rw [← upsilonX_add, ← upsilonX_add, add_comm]
      calc fanStep r_rev i
        _ = upsilonX (-fanDihedral r (-i)) *
              (upsilonX π * upsilonZ (fanAngle r ((finRotate (m + 2)).symm (-i))) *
                (upsilonX π)⁻¹) := by
            rw [fanStep_def, hdih_rev, hang_rev, upsilonX_pi_conj_upsilonZ]
        _ = (upsilonX (-fanDihedral r (-i)) * upsilonX π) *
              upsilonZ (fanAngle r ((finRotate (m + 2)).symm (-i))) * (upsilonX π)⁻¹ := by group
        _ = _ := by rw [hcommX]; group
    let gStep : Fin (m + 2) → TauCeti.SU2 := fun j ↦
      upsilonZ (fanAngle r j) * upsilonX (-fanDihedral r j)
    have hgStep_inv : ∀ j : Fin (m + 2), gStep j = (fanStep r j)⁻¹ := fun j ↦ by
      dsimp only [gStep]
      rw [fanStep_def, _root_.mul_inv_rev, ← upsilonZ_neg, ← upsilonX_neg, neg_neg]
    have hfold_inv : ∀ l : List (Fin (m + 2)),
        (l.foldl (fun acc j ↦ acc * fanStep r j) 1)⁻¹ =
          l.reverse.foldl (fun acc j ↦ acc * gStep j) 1 := fun l ↦ by
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l a ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, _root_.mul_inv_rev, ih,
          List.reverse_append, List.reverse_singleton, List.cons_append, List.nil_append,
          List.foldl_cons, one_mul, ← hgStep_inv, foldl_mul_left_shift, mul_one]
    have hshift : ∀ (l : List (Fin (m + 2))) (x : Fin (m + 2)),
        upsilonX (-fanDihedral r x) * l.foldl (fun acc j ↦ acc * gStep j) 1 =
          (List.zipWith (fun a b ↦ upsilonX (-fanDihedral r a) * upsilonZ (fanAngle r b))
            (x :: l) l).foldl (fun acc u ↦ acc * u) 1 *
            upsilonX (-fanDihedral r ((x :: l).getLast (List.cons_ne_nil x l))) := by
      intro l; induction l with
      | nil => intro x; simp
      | cons y t ih =>
        intro x
        calc upsilonX (-fanDihedral r x) * (y :: t).foldl (fun acc j ↦ acc * gStep j) 1
          _ = (upsilonX (-fanDihedral r x) * upsilonZ (fanAngle r y)) *
                (upsilonX (-fanDihedral r y) * t.foldl (fun acc j ↦ acc * gStep j) 1) := by
              rw [List.foldl_cons, show 1 * gStep y = gStep y * 1 by rw [one_mul, mul_one],
                ← foldl_mul_left_shift]
              dsimp only [gStep]; group
          _ = (upsilonX (-fanDihedral r x) * upsilonZ (fanAngle r y)) *
                ((List.zipWith
                    (fun a b ↦ upsilonX (-fanDihedral r a) * upsilonZ (fanAngle r b))
                    (y :: t) t).foldl (fun acc u ↦ acc * u) 1 *
                  upsilonX (-fanDihedral r ((y :: t).getLast (List.cons_ne_nil y t)))) := by
              rw [ih y]
          _ = _ := by
              simp only [List.zipWith_cons_cons, List.foldl_cons,
                List.getLast_cons (List.cons_ne_nil y t)]
              rw [show 1 * (upsilonX (-fanDihedral r x) * upsilonZ (fanAngle r y)) =
                    (upsilonX (-fanDihedral r x) * upsilonZ (fanAngle r y)) * 1 by
                  rw [one_mul, mul_one],
                ← foldl_mul_left_shift (fun u ↦ u)]; group
    set L := (List.finRange (m + 2)).reverse
    have hlast0 : ((0 : Fin (m + 2)) :: L).getLast (List.cons_ne_nil 0 L) = 0 := by
      have hne : L ≠ [] := by simp [L]
      rw [List.getLast_cons hne]
      simp [L, List.finRange_succ]
    have hzp_eq : List.zipWith
          (fun a b ↦ upsilonX (-fanDihedral r a) * upsilonZ (fanAngle r b)) (0 :: L) L =
        (List.finRange (m + 2)).map (fun i : Fin (m + 2) ↦
          upsilonX (-fanDihedral r (-i)) *
            upsilonZ (fanAngle r ((finRotate (m + 2)).symm (-i)))) := by
      apply List.ext_getElem (by simp [L])
      intro q hq1 hq2
      have hq : q < m + 2 := by simpa using hq2
      rw [List.getElem_map, List.getElem_finRange, List.getElem_zipWith]
      congr 2
      · congr 2
        cases q with
        | zero => simp
        | succ q' =>
          simp only [List.getElem_cons_succ, L]
          rw [List.getElem_reverse, List.getElem_finRange]
          apply Fin.ext
          simp only [List.length_finRange, Fin.val_cast, Fin.neg_def]
          rw [Nat.mod_eq_of_lt (show m + 2 - (q' + 1) < m + 2 by omega)]; omega
      · congr 1
        simp only [L]
        rw [List.getElem_reverse, List.getElem_finRange]
        apply (finRotate (m + 2)).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        simp only [List.length_finRange, Fin.val_cast, finRotate_apply, Fin.val_add,
          Fin.val_one', Fin.neg_def]
        cases q with
        | zero => simp
        | succ q' =>
          rw [Nat.mod_eq_of_lt (show 1 < m + 2 by omega),
            Nat.mod_eq_of_lt (show m + 2 - 1 - (q' + 1) + 1 < m + 2 by omega),
            Nat.mod_eq_of_lt (show m + 2 - (q' + 1) < m + 2 by omega)]; omega
    have hprod_rel : (List.finRange (m + 2)).foldl
          (fun acc i ↦ acc *
            (upsilonX (-fanDihedral r (-i)) *
              upsilonZ (fanAngle r ((finRotate (m + 2)).symm (-i))))) 1 =
        upsilonX (-fanDihedral r 0) * (fanHolonomy r)⁻¹ * (upsilonX (-fanDihedral r 0))⁻¹ := by
      have h1 := hshift L 0
      rw [hlast0, hzp_eq, List.foldl_map, ← hfold_inv, ← fanHolonomy_def] at h1
      rw [h1, mul_assoc, mul_inv_cancel, mul_one]
    have hconj_fold : ∀ (g : TauCeti.SU2) (f : Fin (m + 2) → TauCeti.SU2)
        (l : List (Fin (m + 2))),
        l.foldl (fun acc i ↦ acc * (g * f i * g⁻¹)) 1 =
          g * l.foldl (fun acc i ↦ acc * f i) 1 * g⁻¹ := fun g f l ↦ by
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l x ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ih]
        group
    have hrev_eq : fanHolonomy r_rev =
        (upsilonX π * upsilonX (-fanDihedral r 0)) * (fanHolonomy r)⁻¹ *
          (upsilonX π * upsilonX (-fanDihedral r 0))⁻¹ := by
      rw [fanHolonomy_def, foldl_mul_congr _ _ hstep_rev, hconj_fold, hprod_rel]
      group
    rw [hrev_eq]
    rcases fanHolonomy_eq_one_or_neg_one hunit hnc with h1 | hneg1
    · rw [h1, inv_one, mul_one, mul_inv_cancel]
    · rw [hneg1, inv_eq_of_mul_eq_one_left torusHom_neg_one_mul_self,
        ← torusHom_neg_one_comm, mul_assoc, mul_inv_cancel, mul_one]

end RegularityAndReversal

/-! ### 3. Diagonal splitting in `SU(2)` and main hemisphere holonomy theorem -/

section MainTheorem

private theorem finRotate_mk_lt {n a : ℕ} (ha : a + 1 < n) :
    finRotate n ⟨a, by omega⟩ = ⟨a + 1, by omega⟩ := by
  have _ : NeZero n := ⟨by omega⟩
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one']
  dsimp
  rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt ha]

private theorem finRotate_symm_mk_succ {n a : ℕ} (ha : a + 1 < n) :
    (finRotate n).symm ⟨a + 1, by omega⟩ = ⟨a, by omega⟩ :=
  (Equiv.symm_apply_eq _).mpr (finRotate_mk_lt ha).symm

private theorem iterate_finRotate_val {n : ℕ} (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, finRotate_apply, Fin.val_add, Fin.val_one',
      Nat.mod_add_mod, add_assoc, add_comm (1 % n) t, ← add_assoc, Nat.add_mod_mod, add_assoc]

private theorem gnomonicPolygonZ_comp_finRotate {n : ℕ} (r : Fin n → Fin 3 → ℝ) :
    gnomonicPolygonZ (r ∘ finRotate n) = (gnomonicPolygonZ r).rotate :=
  polygon_ext fun i ↦ by simp [Polygon.rotate_apply]

private theorem gnomonicPolygonZ_iterate_rotate {n : ℕ} (t : ℕ) (r : Fin n → Fin 3 → ℝ) :
    gnomonicPolygonZ (r ∘ (finRotate n)^[t]) = Polygon.rotate^[t] (gnomonicPolygonZ r) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have hcomm : r ∘ (finRotate n)^[t + 1] = (r ∘ finRotate n) ∘ (finRotate n)^[t] :=
      funext fun i ↦ congrArg r (Function.iterate_succ_apply' (finRotate n) t i)
    rw [hcomm, ih (r ∘ finRotate n), gnomonicPolygonZ_comp_finRotate,
      ← Function.iterate_succ_apply Polygon.rotate t]

private theorem fanHolonomy_comp_iterate_finRotate {n : ℕ} (t : ℕ) {r : Fin n → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate n m) ≠ 0) :
    fanHolonomy (r ∘ (finRotate n)^[t]) = fanHolonomy r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have hunit' : ∀ m, (r ∘ finRotate n) m ⬝ᵥ (r ∘ finRotate n) m = 1 := fun m ↦ hunit _
    have hnc' : ∀ m, (r ∘ finRotate n) m ⨯₃ (r ∘ finRotate n) (finRotate n m) ≠ 0 :=
      fun m ↦ hnc (finRotate n m)
    have hcomm : r ∘ (finRotate n)^[t + 1] = (r ∘ finRotate n) ∘ (finRotate n)^[t] :=
      funext fun i ↦ congrArg r (Function.iterate_succ_apply' (finRotate n) t i)
    rw [hcomm, ih hunit' hnc', fanHolonomy_comp_finRotate hunit hnc]

private theorem fanHolonomy_ends_eq {n : ℕ} (hn : 3 ≤ n) (s : Fin n → Fin 3 → ℝ) :
    fanHolonomy s =
      upsilonX (fanDihedral s ⟨0, by omega⟩) *
        (upsilonZ (-fanAngle s ⟨0, by omega⟩) *
          ((List.finRange (n - 2)).map
            (fun i : Fin (n - 2) ↦ (⟨i.val + 1, by omega⟩ : Fin n))).foldl
            (fun acc x ↦ acc * fanStep s x) 1) *
        upsilonX (fanDihedral s ⟨n - 1, by omega⟩) *
        upsilonZ (-fanAngle s ⟨n - 1, by omega⟩) := by
  have hfr : List.finRange n =
      (⟨0, by omega⟩ : Fin n) ::
        (((List.finRange (n - 2)).map
          (fun i : Fin (n - 2) ↦ (⟨i.val + 1, by omega⟩ : Fin n))) ++
          [⟨n - 1, by omega⟩]) := by
    apply List.ext_getElem (by simp; omega)
    intro idx h1 _
    have hlt : idx < n := by simpa using h1
    rw [List.getElem_finRange]
    cases idx with
    | zero => simp
    | succ idx' =>
      simp only [List.getElem_cons_succ]
      by_cases hlt' : idx' < n - 2
      · rw [List.getElem_append_left (by simpa using hlt'), List.getElem_map,
          List.getElem_finRange]; rfl
      · have heq' : idx' = n - 2 := by omega
        subst heq'
        rw [List.getElem_append_right (by simp), List.getElem_singleton]
        ext; dsimp; omega
  rw [fanHolonomy_def, hfr, List.foldl_cons, one_mul, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show fanStep s ⟨0, by omega⟩ = fanStep s ⟨0, by omega⟩ * 1 from
      (mul_one _).symm, ← foldl_mul_left_shift,
    fanStep_def s ⟨0, by omega⟩, fanStep_def s ⟨n - 1, by omega⟩]
  group

private theorem fanHolonomy_pos_oriented_pos_z :
    ∀ {k : ℕ} {r : Fin k → Fin 3 → ℝ},
      (∀ m, r m ⬝ᵥ r m = 1) → (∀ m, 0 < r m 2) →
      (gnomonicPolygonZ r).IsPositivelyOriented →
      fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hunit hz hpos
    have h3 : 3 ≤ k := hpos.three_le
    have _ : NeZero k := ⟨by omega⟩
    have hnc := noncollinear_of_pos_z_isSimple hunit hz hpos.isSimple
    have hnf := nonfolding_of_pos_z_isSimple hunit hz hpos.isSimple
    rcases eq_or_lt_of_le h3 with rfl | h4
    · exact fanHolonomy_fin3_eq_neg_one hunit hnc hnf
    · obtain ⟨i₀, j₀, hdiag0⟩ := hpos.exists_internalDiagonal h4
      let r' : Fin k → Fin 3 → ℝ := r ∘ (finRotate k)^[i₀.val]
      have hr'_unit : ∀ m, r' m ⬝ᵥ r' m = 1 := fun m ↦ hunit _
      have hr'_z : ∀ m, 0 < r' m 2 := fun m ↦ hz _
      have hpoly' : gnomonicPolygonZ r' = Polygon.rotate^[i₀.val] (gnomonicPolygonZ r) :=
        gnomonicPolygonZ_iterate_rotate i₀.val r
      have hpos' : (gnomonicPolygonZ r').IsPositivelyOriented := by
        rw [hpoly']; exact hpos.iterate_rotate i₀.val
      have hiter_inv : ∀ (t : ℕ) (P : Polygon ℂ k) (a b : Fin k),
          P.IsInternalDiagonal ((finRotate k)^[t] a) ((finRotate k)^[t] b) →
          (Polygon.rotate^[t] P).IsInternalDiagonal a b := fun t ↦ by
        induction t with
        | zero => intro _ _ _ h; exact h
        | succ t iht =>
          intro P a b h; rw [Function.iterate_succ_apply]
          refine iht P.rotate a b ?_; rw [Polygon.isInternalDiagonal_rotate_iff]
          simpa [Function.iterate_succ_apply'] using h
      let j : Fin k := ((finRotate k).symm)^[i₀.val] j₀
      have hj_diag : (gnomonicPolygonZ r').IsInternalDiagonal ⟨0, by omega⟩ j := by
        rw [hpoly']
        refine hiter_inv i₀.val (gnomonicPolygonZ r) ⟨0, by omega⟩ j ?_
        have h1 : (finRotate k)^[i₀.val] ⟨0, by omega⟩ = i₀ :=
          Fin.ext (by rw [iterate_finRotate_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt i₀.isLt])
        have h2 : (finRotate k)^[i₀.val] j = j₀ :=
          ((finRotate k).right_inv.iterate i₀.val) j₀
        rwa [h1, h2]
      rw [Polygon.isInternalDiagonal_iff] at hj_diag
      have hj2 : 2 ≤ j.val := by
        have hne0 : j.val ≠ 0 := fun h ↦ hj_diag.1.symm (Fin.ext h)
        have hne1 : j.val ≠ 1 := fun h ↦ by
          have h1 := hj_diag.2.1
          rw [finRotate_mk_lt (by omega)] at h1
          exact h1 (Fin.ext h)
        omega
      have hjk : j.val + 2 ≤ k := by
        have hne_last : j.val ≠ k - 1 := fun h ↦ hj_diag.2.2.1 <|
          (Fin.ext (by
            rw [finRotate_apply, Fin.val_add, Fin.val_one', h,
              Nat.mod_eq_of_lt (show 1 < k by omega),
              show k - 1 + 1 = k by omega, Nat.mod_self])).symm
        have := j.isLt; omega
      obtain ⟨hLpos, hRpos⟩ := hpos'.split_isPositivelyOriented hj2 hjk hj_diag.2.2.2
      let rLeft : Fin (j.val + 1) → Fin 3 → ℝ := fun m ↦ r' ⟨m.val, by omega⟩
      let rRight : Fin (k - j.val + 1) → Fin 3 → ℝ := fun m ↦
        if h : m.val < k - j.val then r' ⟨j.val + m.val, by omega⟩ else r' ⟨0, by omega⟩
      have hpolyL : gnomonicPolygonZ rLeft = (gnomonicPolygonZ r').splitLeft j :=
        polygon_ext fun m ↦ by simp [Polygon.splitLeft_apply, rLeft]
      have hpolyR : gnomonicPolygonZ rRight = (gnomonicPolygonZ r').splitRight j :=
        polygon_ext fun m ↦ by
          simp only [gnomonicPolygonZ_apply, Polygon.splitRight_apply, rRight]
          split_ifs <;> rfl
      have hunitL : ∀ m, rLeft m ⬝ᵥ rLeft m = 1 := fun m ↦ hr'_unit _
      have hzL : ∀ m, 0 < rLeft m 2 := fun m ↦ hr'_z _
      have hunitR : ∀ m, rRight m ⬝ᵥ rRight m = 1 := fun m ↦ by
        dsimp only [rRight]; split_ifs <;> exact hr'_unit _
      have hzR : ∀ m, 0 < rRight m 2 := fun m ↦ by
        dsimp only [rRight]; split_ifs <;> exact hr'_z _
      have hHL : fanHolonomy rLeft = TauCeti.SU2.torusHom (-1) :=
        ih (j.val + 1) (by omega) hunitL hzL (by rwa [hpolyL])
      have hHR : fanHolonomy rRight = TauCeti.SU2.torusHom (-1) :=
        ih (k - j.val + 1) (by omega) hunitR hzR (by rwa [hpolyR])
      set p0 : Fin k := ⟨0, by omega⟩
      have hrR_pos : ∀ {t : ℕ} (ht : t < k - j.val),
          rRight ⟨t, by omega⟩ = r' ⟨j.val + t, by omega⟩ := fun {t} ht ↦ by
        dsimp only [rRight]; split_ifs; rfl
      have hrR_last : rRight (Fin.last (k - j.val)) = r' p0 := by
        dsimp only [rRight]; split_ifs with h
        · exfalso; simp at h
        · rfl
      have hrR_0 : rRight 0 = r' j :=
        (hrR_pos (t := 0) (by omega)).trans (congrArg r' (Fin.ext (by simp)))
      have hstepL : ∀ i : Fin (j.val - 1),
          fanStep rLeft ⟨i.val + 1, by omega⟩ = fanStep r' ⟨i.val + 1, by omega⟩ := fun i ↦ by
        simp only [fanStep_def, fanDihedral_def, fanAngle_def, fanNormal_def,
          finRotate_mk_lt (n := j.val + 1) (a := i.val + 1) (by omega),
          finRotate_mk_lt (n := k) (a := i.val + 1) (by omega),
          finRotate_symm_mk_succ (n := j.val + 1) (a := i.val) (by omega),
          finRotate_symm_mk_succ (n := k) (a := i.val) (by omega),
          finRotate_mk_lt (n := j.val + 1) (a := i.val) (by omega),
          finRotate_mk_lt (n := k) (a := i.val) (by omega), rLeft]
      have hstepR : ∀ i : Fin (k - j.val - 1),
          fanStep rRight ⟨i.val + 1, by omega⟩ =
            fanStep r' ⟨j.val + i.val + 1, by omega⟩ := fun i ↦ by
        have hrR_i : rRight ⟨i.val, by omega⟩ = r' ⟨j.val + i.val, by omega⟩ := hrR_pos (by omega)
        have hrR_i1 : rRight ⟨i.val + 1, by omega⟩ = r' ⟨j.val + i.val + 1, by omega⟩ :=
          (hrR_pos (by omega)).trans (congrArg r' (Fin.ext (by dsimp; omega)))
        have hrR_i2 : rRight ⟨i.val + 2, by omega⟩ =
            r' (finRotate k ⟨j.val + i.val + 1, by omega⟩) := by
          by_cases hlt2 : i.val + 2 < k - j.val
          · rw [hrR_pos hlt2, finRotate_mk_lt (a := j.val + i.val + 1) (by omega)]
            exact congrArg r' (Fin.ext (by dsimp; omega))
          · have hlastR : (⟨i.val + 2, by omega⟩ : Fin (k - j.val + 1)) =
                Fin.last (k - j.val) := Fin.ext (by dsimp; omega)
            have hlastP : (⟨j.val + i.val + 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hrot_last : finRotate k ⟨k - 1, by omega⟩ = p0 := Fin.ext (by
              rw [finRotate_apply, Fin.val_add, Fin.val_one']; dsimp [p0]
              rw [Nat.mod_eq_of_lt (show 1 < k by omega),
                show k - 1 + 1 = k by omega, Nat.mod_self])
            rw [hlastR, hrR_last, hlastP, hrot_last]
        simp only [fanStep_def, fanDihedral_def, fanAngle_def, fanNormal_def,
          finRotate_mk_lt (n := k - j.val + 1) (a := i.val + 1) (by omega),
          finRotate_symm_mk_succ (n := k - j.val + 1) (a := i.val) (by omega),
          finRotate_symm_mk_succ (n := k) (a := j.val + i.val) (by omega),
          finRotate_mk_lt (n := k - j.val + 1) (a := i.val) (by omega),
          finRotate_mk_lt (n := k) (a := j.val + i.val) (by omega), hrR_i, hrR_i1, hrR_i2]
      have h0j_ne : gnomonicPolygonZ r' j ≠ gnomonicPolygonZ r' p0 := fun heq ↦
        hj_diag.1.symm (hpos'.isSimple.injective heq)
      have hsec0 : InOpenCCWSector ((gnomonicPolygonZ r').outVec p0)
          ((gnomonicPolygonZ r').inVec p0) (gnomonicPolygonZ r' j - gnomonicPolygonZ r' p0) :=
        hpos'.inOpenCCWSector_of_openSegment_subset p0 h0j_ne hj_diag.2.2.2
      have hsecj : InOpenCCWSector ((gnomonicPolygonZ r').outVec j)
          ((gnomonicPolygonZ r').inVec j) (gnomonicPolygonZ r' p0 - gnomonicPolygonZ r' j) :=
        hpos'.inOpenCCWSector_of_openSegment_subset j h0j_ne.symm
          (by rw [openSegment_symm]; exact hj_diag.2.2.2)
      have hL_last : rLeft (Fin.last j.val) = r' j := congrArg r' (Fin.ext (by simp))
      have hL_0 : rLeft 0 = r' p0 := rfl
      have hdih_0 : fanDihedral rRight (Fin.last (k - j.val)) + fanDihedral rLeft 0 =
          fanDihedral r' p0 + π := by
        have hrotR_prev : finRotate (k - j.val + 1) ⟨k - j.val - 1, by omega⟩ =
            Fin.last (k - j.val) :=
          (finRotate_mk_lt (n := k - j.val + 1) (a := k - j.val - 1) (by omega)).trans
            (Fin.ext (by dsimp; omega))
        have hsymmR_last : (finRotate (k - j.val + 1)).symm (Fin.last (k - j.val)) =
            ⟨k - j.val - 1, by omega⟩ := (Equiv.symm_apply_eq _).mpr hrotR_prev.symm
        have hrR_prev : rRight ⟨k - j.val - 1, by omega⟩ = r' ((finRotate k).symm p0) := by
          rw [hrR_pos (by omega)]; congr 1; apply (finRotate k).injective
          rw [Equiv.apply_symm_apply]; apply Fin.ext
          rw [finRotate_apply, Fin.val_add, Fin.val_one']; dsimp [p0]
          rw [Nat.mod_eq_of_lt (show 1 < k by omega),
            show j.val + (k - j.val - 1) + 1 = k by omega, Nat.mod_self]
        have hsymmL_0 : (finRotate (j.val + 1)).symm 0 = Fin.last j.val :=
          (Equiv.symm_apply_eq _).mpr finRotate_last.symm
        have hdR : fanDihedral rRight (Fin.last (k - j.val)) =
            orientedDihedralAngle (r' p0)
              (unitVecCrossNorm (r' ((finRotate k).symm p0)) (r' p0))
              (unitVecCrossNorm (r' p0) (r' j)) := by
          simp only [fanDihedral_def, fanNormal_def, hsymmR_last, hrotR_prev, finRotate_last,
            hrR_last, hrR_prev, hrR_0]
        have hdL : fanDihedral rLeft 0 =
            orientedDihedralAngle (r' p0)
              (unitVecCrossNorm (r' j) (r' p0))
              (unitVecCrossNorm (r' p0) (r' (finRotate k p0))) := by
          have hL_1 : rLeft ⟨1, by omega⟩ = r' ⟨1, by omega⟩ := rfl
          simp only [fanDihedral_def, fanNormal_def, hsymmL_0, finRotate_last,
            show finRotate (j.val + 1) 0 = ⟨1, by omega⟩ from finRotate_mk_lt (a := 0) (by omega),
            show finRotate k p0 = ⟨1, by omega⟩ from finRotate_mk_lt (a := 0) (by omega),
            hL_last, hL_0, hL_1]
        have hdP : fanDihedral r' p0 =
            orientedDihedralAngle (r' p0)
              (unitVecCrossNorm (r' ((finRotate k).symm p0)) (r' p0))
              (unitVecCrossNorm (r' p0) (r' (finRotate k p0))) := by
          simp only [fanDihedral_def, fanNormal_def, Equiv.apply_symm_apply]
        rw [hdR, hdL, hdP]
        exact dihedral_split_sum_eq_add_pi (hr'_unit p0) (hr'_z p0) (hr'_z _) (hr'_z _) (hr'_z j)
          (by simpa [Polygon.outVec_def] using hpos'.isSimple.outVec_ne_zero p0)
          (by simpa [Polygon.inVec_def] using hpos'.isSimple.inVec_ne_zero p0)
          (by simpa [Polygon.outVec_def, Polygon.inVec_def] using hsec0)
      have hdih_j : fanDihedral rLeft (Fin.last j.val) + fanDihedral rRight 0 =
          fanDihedral r' j + π := by
        have hrotL_prev : finRotate (j.val + 1) ⟨j.val - 1, by omega⟩ = Fin.last j.val :=
          (finRotate_mk_lt (n := j.val + 1) (a := j.val - 1) (by omega)).trans
            (Fin.ext (by dsimp; omega))
        have hsymmL_last : (finRotate (j.val + 1)).symm (Fin.last j.val) = ⟨j.val - 1, by omega⟩ :=
          (Equiv.symm_apply_eq _).mpr hrotL_prev.symm
        have hrL_prev : rLeft ⟨j.val - 1, by omega⟩ = r' ((finRotate k).symm j) := by
          dsimp only [rLeft]; congr 1; apply (finRotate k).injective; rw [Equiv.apply_symm_apply]
          exact (finRotate_mk_lt (n := k) (a := j.val - 1) (by omega)).trans
            (Fin.ext (by dsimp; omega))
        have hsymmR_0 : (finRotate (k - j.val + 1)).symm 0 = Fin.last (k - j.val) :=
          (Equiv.symm_apply_eq _).mpr finRotate_last.symm
        have hrR_1 : rRight ⟨1, by omega⟩ = r' (finRotate k j) := by
          rw [hrR_pos (by omega), show finRotate k j = ⟨j.val + 1, by omega⟩ from
            finRotate_mk_lt (a := j.val) (by omega)]
        have hdL : fanDihedral rLeft (Fin.last j.val) =
            orientedDihedralAngle (r' j)
              (unitVecCrossNorm (r' ((finRotate k).symm j)) (r' j))
              (unitVecCrossNorm (r' j) (r' p0)) := by
          simp only [fanDihedral_def, fanNormal_def, hsymmL_last, hrotL_prev, finRotate_last,
            hrL_prev, hL_last, hL_0]
        have hdR : fanDihedral rRight 0 =
            orientedDihedralAngle (r' j)
              (unitVecCrossNorm (r' p0) (r' j))
              (unitVecCrossNorm (r' j) (r' (finRotate k j))) := by
          simp only [fanDihedral_def, fanNormal_def, hsymmR_0, finRotate_last,
            show finRotate (k - j.val + 1) 0 = ⟨1, by omega⟩ from
              finRotate_mk_lt (a := 0) (by omega),
            hrR_last, hrR_0, hrR_1]
        have hdP : fanDihedral r' j =
            orientedDihedralAngle (r' j)
              (unitVecCrossNorm (r' ((finRotate k).symm j)) (r' j))
              (unitVecCrossNorm (r' j) (r' (finRotate k j))) := by
          simp only [fanDihedral_def, fanNormal_def, Equiv.apply_symm_apply]
        rw [hdL, hdR, hdP]
        exact dihedral_split_sum_eq_add_pi (hr'_unit j) (hr'_z j) (hr'_z _) (hr'_z _) (hr'_z p0)
          (by simpa [Polygon.outVec_def] using hpos'.isSimple.outVec_ne_zero j)
          (by simpa [Polygon.inVec_def] using hpos'.isSimple.inVec_ne_zero j)
          (by simpa [Polygon.outVec_def, Polygon.inVec_def] using hsecj)
      set γ_diag := arccos (r' p0 ⬝ᵥ r' j)
      have hangL_0 : fanAngle rLeft 0 = fanAngle r' p0 := by
        simp only [fanAngle_def,
          show finRotate (j.val + 1) 0 = ⟨1, by omega⟩ from finRotate_mk_lt (a := 0) (by omega),
          show finRotate k p0 = ⟨1, by omega⟩ from finRotate_mk_lt (a := 0) (by omega)]; rfl
      have hangL_last : fanAngle rLeft (Fin.last j.val) = γ_diag := by
        rw [fanAngle_def, finRotate_last, hL_last, hL_0, dotProduct_comm]
      have hangR_0 : fanAngle rRight 0 = fanAngle r' j := by
        simp only [fanAngle_def,
          show finRotate (k - j.val + 1) 0 = ⟨1, by omega⟩ from finRotate_mk_lt (a := 0) (by omega),
          show finRotate k j = ⟨j.val + 1, by omega⟩ from finRotate_mk_lt (a := j.val) (by omega),
          hrR_0, hrR_pos (t := 1) (by omega)]
      have hangR_last : fanAngle rRight (Fin.last (k - j.val)) = γ_diag := by
        simp only [fanAngle_def, finRotate_last, hrR_last, hrR_0, γ_diag]
      set listL := (List.finRange (j.val + 1 - 2)).map
        (fun i : Fin (j.val + 1 - 2) ↦ (⟨i.val + 1, by omega⟩ : Fin k))
      set listR := (List.finRange (k - j.val + 1 - 2)).map
        (fun i : Fin (k - j.val + 1 - 2) ↦ (⟨j.val + i.val + 1, by omega⟩ : Fin k))
      set PL := listL.foldl (fun acc x ↦ acc * fanStep r' x) 1
      set PR := listR.foldl (fun acc x ↦ acc * fanStep r' x) 1
      set ML := upsilonZ (-fanAngle r' p0) * PL
      set MR := upsilonZ (-fanAngle r' j) * PR
      have hHL_decomp : fanHolonomy rLeft =
          upsilonX (fanDihedral rLeft 0) * ML *
            upsilonX (fanDihedral rLeft (Fin.last j.val)) * upsilonZ (-γ_diag) := by
        rw [fanHolonomy_ends_eq (by omega) rLeft]
        have hPL : (List.finRange (j.val + 1 - 2)).foldl
              (fun acc i ↦ acc * fanStep rLeft ⟨i.val + 1, by omega⟩) 1 = PL := by
          dsimp only [PL, listL]; rw [List.foldl_map]
          exact foldl_mul_congr _ _ (fun (i : Fin (j.val + 1 - 2)) ↦ hstepL ⟨i.val, by omega⟩) _ _
        change upsilonX (fanDihedral rLeft 0) *
            (upsilonZ (-fanAngle rLeft 0) * _) *
            upsilonX (fanDihedral rLeft (Fin.last j.val)) *
            upsilonZ (-fanAngle rLeft (Fin.last j.val)) = _
        rw [hangL_0, hangL_last, List.foldl_map, hPL]
      have hHR_decomp : fanHolonomy rRight =
          upsilonX (fanDihedral rRight 0) * MR *
            upsilonX (fanDihedral rRight (Fin.last (k - j.val))) * upsilonZ (-γ_diag) := by
        rw [fanHolonomy_ends_eq (by omega) rRight]
        have hPR : (List.finRange (k - j.val + 1 - 2)).foldl
              (fun acc i ↦ acc * fanStep rRight ⟨i.val + 1, by omega⟩) 1 = PR := by
          dsimp only [PR, listR]; rw [List.foldl_map]
          exact foldl_mul_congr _ _
            (fun (i : Fin (k - j.val + 1 - 2)) ↦ hstepR ⟨i.val, by omega⟩) _ _
        change upsilonX (fanDihedral rRight 0) *
            (upsilonZ (-fanAngle rRight 0) * _) *
            upsilonX (fanDihedral rRight (Fin.last (k - j.val))) *
            upsilonZ (-fanAngle rRight (Fin.last (k - j.val))) = _
        rw [hangR_0, hangR_last, List.foldl_map, hPR]
      have hP_decomp : fanHolonomy r' =
          upsilonX (fanDihedral r' p0) * ML * upsilonX (fanDihedral r' j) * MR := by
        have hfr : List.finRange k = p0 :: listL ++ (j :: listR) := by
          apply List.ext_getElem (by simp [listL, listR]; omega)
          intro idx h1 _
          have hlt : idx < k := by simpa using h1
          rw [List.getElem_finRange]
          by_cases hltj : idx < j.val
          · rw [List.getElem_append_left (by simp [listL]; omega)]
            cases idx with
            | zero => rfl
            | succ idx' =>
              simp only [List.getElem_cons_succ, listL]
              rw [List.getElem_map, List.getElem_finRange]; rfl
          · rw [List.getElem_append_right (by simp [listL]; omega)]
            have hlenL : (p0 :: listL).length = j.val := by simp [listL]; omega
            simp only [hlenL]
            by_cases heqj : idx = j.val
            · subst heqj; simp
            · obtain ⟨d, hd⟩ : ∃ d, idx - j.val = d + 1 := ⟨idx - j.val - 1, by omega⟩
              simp only [hd, List.getElem_cons_succ, listR]
              rw [List.getElem_map, List.getElem_finRange]
              ext; dsimp; omega
        have hfL : (p0 :: listL).foldl (fun acc x ↦ acc * fanStep r' x) 1 =
            upsilonX (fanDihedral r' p0) * ML := by
          rw [List.foldl_cons, one_mul,
            show fanStep r' p0 = fanStep r' p0 * 1 from (mul_one _).symm,
            ← foldl_mul_left_shift, fanStep_def r' p0]
          dsimp only [ML]; exact mul_assoc _ _ _
        have hfR : (j :: listR).foldl (fun acc x ↦ acc * fanStep r' x)
            (upsilonX (fanDihedral r' p0) * ML) =
            upsilonX (fanDihedral r' p0) * ML * upsilonX (fanDihedral r' j) * MR := by
          rw [List.foldl_cons,
            show upsilonX (fanDihedral r' p0) * ML * fanStep r' j =
              (upsilonX (fanDihedral r' p0) * ML * fanStep r' j) * 1 from (mul_one _).symm,
            ← foldl_mul_left_shift, fanStep_def r' j]
          dsimp only [MR]
          change (upsilonX (fanDihedral r' p0) * ML *
              (upsilonX (fanDihedral r' j) * upsilonZ (-fanAngle r' j))) * PR = _
          group
        rw [fanHolonomy_def, hfr, List.foldl_append, hfL, hfR]
      have hML_eq : ML = (upsilonX (fanDihedral rLeft 0))⁻¹ * fanHolonomy rLeft *
          upsilonZ γ_diag * (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ := by
        rw [hHL_decomp, upsilonZ_neg γ_diag]; group
      have hMR_eq : MR = (upsilonX (fanDihedral rRight 0))⁻¹ * fanHolonomy rRight *
          upsilonZ γ_diag * (upsilonX (fanDihedral rRight (Fin.last (k - j.val))))⁻¹ := by
        rw [hHR_decomp, upsilonZ_neg γ_diag]; group
      have hr'_hol : fanHolonomy r' = TauCeti.SU2.torusHom (-1) := by
        rw [hP_decomp, hML_eq, hMR_eq, hHL, hHR]
        have hpull :
            upsilonX (fanDihedral r' p0) *
              ((upsilonX (fanDihedral rLeft 0))⁻¹ * TauCeti.SU2.torusHom (-1) *
                upsilonZ γ_diag * (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹) *
              upsilonX (fanDihedral r' j) *
              ((upsilonX (fanDihedral rRight 0))⁻¹ * TauCeti.SU2.torusHom (-1) *
                upsilonZ γ_diag * (upsilonX (fanDihedral rRight (Fin.last (k - j.val))))⁻¹) =
            upsilonX (fanDihedral r' p0) * (upsilonX (fanDihedral rLeft 0))⁻¹ *
              (upsilonZ γ_diag *
                ((upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ *
                  upsilonX (fanDihedral r' j) *
                  (upsilonX (fanDihedral rRight 0))⁻¹) *
                upsilonZ γ_diag) *
              (upsilonX (fanDihedral rRight (Fin.last (k - j.val))))⁻¹ := by
          have hc1 := torusHom_neg_one_comm
            (upsilonZ γ_diag * (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ *
              upsilonX (fanDihedral r' j) * (upsilonX (fanDihedral rRight 0))⁻¹)
          calc _ = upsilonX (fanDihedral r' p0) * (upsilonX (fanDihedral rLeft 0))⁻¹ *
                (TauCeti.SU2.torusHom (-1) *
                  (upsilonZ γ_diag * (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ *
                    upsilonX (fanDihedral r' j) * (upsilonX (fanDihedral rRight 0))⁻¹)) *
                TauCeti.SU2.torusHom (-1) * upsilonZ γ_diag *
                (upsilonX (fanDihedral rRight (Fin.last (k - j.val))))⁻¹ := by group
            _ = upsilonX (fanDihedral r' p0) * (upsilonX (fanDihedral rLeft 0))⁻¹ *
                ((upsilonZ γ_diag * (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ *
                    upsilonX (fanDihedral r' j) * (upsilonX (fanDihedral rRight 0))⁻¹) *
                  (TauCeti.SU2.torusHom (-1) * TauCeti.SU2.torusHom (-1))) *
                upsilonZ γ_diag *
                (upsilonX (fanDihedral rRight (Fin.last (k - j.val))))⁻¹ := by rw [hc1]; group
            _ = _ := by rw [torusHom_neg_one_mul_self]; group
        rw [hpull]
        have hmidX : (upsilonX (fanDihedral rLeft (Fin.last j.val)))⁻¹ *
            upsilonX (fanDihedral r' j) * (upsilonX (fanDihedral rRight 0))⁻¹ =
            upsilonX (-π) := by
          rw [← upsilonX_neg, ← upsilonX_neg, ← upsilonX_add, ← upsilonX_add]
          congr 1; linarith [hdih_j]
        have hmidZ : upsilonZ γ_diag * upsilonX (-π) * upsilonZ γ_diag = upsilonX (-π) := by
          have hconj2 := upsilonX_pi_conj_upsilonZ γ_diag
          calc upsilonZ γ_diag * upsilonX (-π) * upsilonZ γ_diag
              = (upsilonX π)⁻¹ * (upsilonX π * upsilonZ γ_diag * (upsilonX π)⁻¹) *
                  upsilonZ γ_diag := by rw [upsilonX_neg π]; group
            _ = (upsilonX π)⁻¹ * (upsilonZ (-γ_diag) * upsilonZ γ_diag) := by rw [hconj2]; group
            _ = upsilonX (-π) := by
                rw [← upsilonZ_add, neg_add_cancel, upsilonZ_zero, mul_one, ← upsilonX_neg]
        rw [hmidX, hmidZ, ← upsilonX_neg (fanDihedral rLeft 0),
          ← upsilonX_neg (fanDihedral rRight (Fin.last (k - j.val))),
          ← upsilonX_add, ← upsilonX_add, ← upsilonX_add]
        have hang_tot : fanDihedral r' p0 + -fanDihedral rLeft 0 + -π +
            -fanDihedral rRight (Fin.last (k - j.val)) = -(2 * π) := by linarith [hdih_0]
        rw [hang_tot, upsilonX_neg, upsilonX_two_pi]
        exact inv_eq_of_mul_eq_one_left torusHom_neg_one_mul_self
      rwa [← fanHolonomy_comp_iterate_finRotate i₀.val hunit hnc]

/-- **North-hemisphere simple-polygon holonomy theorem**: every unit spherical `k`-fan (`3 ≤ k`)
in the open north hemisphere `{z > 0}` whose gnomonic projection onto `ℂ` is a simple polygon has
`fanHolonomy r = TauCeti.SU2.torusHom (-1)`. -/
theorem fanHolonomy_eq_neg_one_of_pos_z_isSimple {k : ℕ} {r : Fin k → Fin 3 → ℝ}
    (hk : 3 ≤ k) (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hz : ∀ m, 0 < r m 2)
    (hsimp : (gnomonicPolygonZ r).IsSimple ℝ) :
    fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  have _ : NeZero k := ⟨by omega⟩
  rcases hsimp.isPositivelyOriented_or_reverse with hpos | hrev
  · exact fanHolonomy_pos_oriented_pos_z hunit hz hpos
  · have hnc := noncollinear_of_pos_z_isSimple hunit hz hsimp
    have hnf := nonfolding_of_pos_z_isSimple hunit hz hsimp
    have hpoly_rev : gnomonicPolygonZ (fun m ↦ r (-m)) = (gnomonicPolygonZ r).reverse :=
      polygon_ext fun m ↦ by simp [Polygon.reverse_apply]
    rw [← fanHolonomy_reverse hunit hnc hnf]
    exact fanHolonomy_pos_oriented_pos_z (fun m ↦ hunit (-m)) (fun m ↦ hz (-m))
      (by rwa [hpoly_rev])

/-- **Simple hemisphere polygon holonomy theorem**: every unit spherical `k`-fan (`3 ≤ k`)
satisfying `IsSimpleHemisphereFan r` has spinor holonomy
`fanHolonomy r = TauCeti.SU2.torusHom (-1)`. -/
theorem fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan {k : ℕ} {r : Fin k → Fin 3 → ℝ}
    (h : IsSimpleHemisphereFan r) :
    fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  obtain ⟨hk, hunit, F, hzF, hsimpF⟩ := isSimpleHemisphereFan_iff.mp h
  have hunitF : ∀ m, (F.1 *ᵥ r m) ⬝ᵥ (F.1 *ᵥ r m) = 1 := fun m ↦ by
    rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp F.2.1]; exact hunit m
  rw [← fanHolonomy_mulVec_of_mem_SO3 F r]
  exact fanHolonomy_eq_neg_one_of_pos_z_isSimple hk hunitF hzF hsimpF

end MainTheorem

/-! ### 4. Concrete `[Nontrivial]` positive (non-convex dart) and negative (bow-tie) witnesses -/

section ConcreteWitnesses

/-- A non-convex `4`-fan on the open north hemisphere `{z > 0}` of `S²` whose gnomonic projection
is `Polygon.dartComplex = ![0, 3, 1 + I, 3 * I]` (which has a reflex interior angle `> π` at
vertex `2`). -/
noncomputable def dartHemisphereFan : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 1], (√10)⁻¹ • ![3, 0, 1], (√3)⁻¹ • ![1, 1, 1], (√10)⁻¹ • ![0, 3, 1]]

/-- Definitional unfolding of `EuclideanGeometry.dartHemisphereFan`. -/
theorem dartHemisphereFan_def :
    dartHemisphereFan =
      ![![0, 0, 1], (√10)⁻¹ • ![3, 0, 1], (√3)⁻¹ • ![1, 1, 1], (√10)⁻¹ • ![0, 3, 1]] := by
  rfl

@[simp, grind =] theorem gnomonicPolygonZ_dartHemisphereFan :
    gnomonicPolygonZ dartHemisphereFan = Polygon.dartComplex := by
  have h10 : (√10 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3 : (√3 : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  apply polygon_ext; intro m
  fin_cases m
  · change gnomonicProjZ ![0, 0, 1] = Polygon.dartComplex 0
    rw [Polygon.dartComplex_zero]; apply Complex.ext <;> simp [gnomonicProjZ]
  · change gnomonicProjZ ((√10)⁻¹ • ![3, 0, 1]) = Polygon.dartComplex 1
    rw [gnomonicProjZ_smul h10, Polygon.dartComplex_one]
    apply Complex.ext <;> simp [gnomonicProjZ]
  · change gnomonicProjZ ((√3)⁻¹ • ![1, 1, 1]) = Polygon.dartComplex 2
    rw [gnomonicProjZ_smul h3, Polygon.dartComplex_two]
    apply Complex.ext <;> simp [gnomonicProjZ]
  · change gnomonicProjZ ((√10)⁻¹ • ![0, 3, 1]) = Polygon.dartComplex 3
    rw [gnomonicProjZ_smul h10, Polygon.dartComplex_three]
    apply Complex.ext <;> simp [gnomonicProjZ]

/-- **Positive `[Nontrivial]` witness**: the non-convex reflex `4`-fan `dartHemisphereFan`
satisfies `IsSimpleHemisphereFan`. -/
theorem isSimpleHemisphereFan_dartHemisphereFan :
    IsSimpleHemisphereFan dartHemisphereFan := by
  have hsq10 : (√10 : ℝ) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h10_ne : (√10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3_ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h10_pos : (0 : ℝ) < (√10)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h3_pos : (0 : ℝ) < (√3)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine isSimpleHemisphereFan_of_pos_z (by omega) (fun m ↦ ?_) (fun m ↦ ?_) ?_
  · fin_cases m
    · simp [dartHemisphereFan, dotProduct, Fin.sum_univ_three]
    · simp [dartHemisphereFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq10]
    · simp [dartHemisphereFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3]
    · simp [dartHemisphereFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq10]
  · fin_cases m <;> simp [dartHemisphereFan, h10_pos, h3_pos]
  · rw [gnomonicPolygonZ_dartHemisphereFan]
    exact Polygon.isSimple_dartComplex

/-- The non-convex reflex `4`-fan `dartHemisphereFan` has `fanHolonomy = -1`. -/
theorem fanHolonomy_dartHemisphereFan :
    fanHolonomy dartHemisphereFan = TauCeti.SU2.torusHom (-1) :=
  fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan isSimpleHemisphereFan_dartHemisphereFan

/-- Every ray of `bowtieFan` lies strictly in the open north hemisphere `{z > 0}`. -/
theorem bowtieFan_pos_z (m : Fin 4) : 0 < bowtieFan m 2 := by
  fin_cases m <;> simp [bowtieFan_def]

/-- **Negative `[Nontrivial]` witness**: although `bowtieFan` consists of unit, non-collinear,
non-folding rays strictly inside `{z > 0}`, it fails `IsSimpleHemisphereFan` because its gnomonic
projection self-intersects and `fanHolonomy bowtieFan = 1 ≠ TauCeti.SU2.torusHom (-1)`. -/
theorem not_isSimpleHemisphereFan_bowtieFan : ¬ IsSimpleHemisphereFan bowtieFan := by
  intro h
  have hhol := fanHolonomy_eq_neg_one_of_isSimpleHemisphereFan h
  rw [fanHolonomy_bowtieFan] at hhol
  have h00 := congrFun (congrFun (congrArg Subtype.val hhol) 0) 0
  rw [Submonoid.coe_one, Matrix.one_apply_eq, TauCeti.SU2.coe_torusHom] at h00
  simp at h00
  norm_num at h00

end ConcreteWitnesses

end EuclideanGeometry
