/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PlanarWeb.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Projective Cross-Ratio of Planar 4-Webs and Constant Cross-Ratio Abelian Relations

Local analytic theory of the projective cross-ratio of planar 4-webs over `[RCLike 𝕜]`, harmonic
4-webs (`crossRatio = -1`), the normal-form model `W_C = (dx, dy, dy - p dx, dy - C p dx)` of
constant cross-ratio `C ∉ {0, 1}`, and the linear equivalence between abelian relations of `W_C`
and analytic germ solutions `(r(x), s(y))` of the first-order PDE
`r'(x) p - r(x) ∂_x p + C (s'(y) p^3 + s(y) p^2 ∂_y p) = 0`.

## Main declarations

* `PaperLib.PlanarWeb.crossRatioForm`, `PaperLib.PlanarWeb.det2_plucker`,
  `PaperLib.PlanarWeb.crossRatioForm_smul`,
  `PaperLib.PlanarWeb.crossRatioForm_compContinuousLinearMap`,
  `PaperLib.PlanarWeb.crossRatioForm_mkOneForm_eq`,
  `PaperLib.PlanarWeb.crossRatioForm_diffForm_eq_neg_one_iff`.
* `PaperLib.PlanarWeb.crossRatio`, `PaperLib.PlanarWeb.analyticAt_crossRatio`,
  `PaperLib.PlanarWeb.crossRatio_ne_zero`, `PaperLib.PlanarWeb.crossRatio_ne_one`,
  `PaperLib.PlanarWeb.crossRatio_pullback`, `PaperLib.PlanarWeb.crossRatio_rescale`.
* `PaperLib.PlanarWeb.HasConstCrossRatio`, `PaperLib.PlanarWeb.IsHarmonic`,
  `PaperLib.PlanarWeb.IsOrderedIso.hasConstCrossRatio`,
  `PaperLib.PlanarWeb.IsOrderedIso.isHarmonic`.
* `PaperLib.PlanarWeb.constCrossRatioWeb`,
  `PaperLib.PlanarWeb.hasConstCrossRatio_constCrossRatioWeb`,
  `PaperLib.PlanarWeb.constCrossRatioWeb_neg_one_isHarmonic`.
* `PaperLib.PlanarWeb.IsConstCrossRatioPDE`, `PaperLib.PlanarWeb.constCrossRatioPDESpace`,
  `PaperLib.PlanarWeb.constCrossRatioAbelianEquivPDE`,
  `PaperLib.PlanarWeb.constCrossRatioAbelianRelationEquiv`,
  `PaperLib.PlanarWeb.rank_constCrossRatioWeb_eq`,
  `PaperLib.PlanarWeb.rank_constCrossRatioWeb_const_one`,
  `PaperLib.PlanarWeb.nonConstCrossRatioWeb`, `PaperLib.PlanarWeb.not_hasConstCrossRatio_example`.

## References

* W. Blaschke and G. Bol, *Geometrie der Gewebe*, Springer, Berlin, 1938.
* A. Hénaut, *On planar web geometry through abelian relations and connections*,
  Ann. of Math. **159** (2004), 425–440, doi:10.4007/annals.2004.159.425.
* L. Pirio, *Abelian functional equations, planar web geometry and polylogarithms*,
  Selecta Math. (2006), doi:10.1007/s00029-005-0012-y.
* J. V. Pereira and L. Pirio, *An Invitation to Web Geometry*, IMPA Monographs 2,
  Springer, Cham, 2015, doi:10.1007/978-3-319-14562-4.
-/

public section
noncomputable section
open Filter Topology
open scoped BigOperators
namespace PaperLib.PlanarWeb

section CrossRatioForm
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The projective cross-ratio `(det2 α₀ α₂ * det2 α₁ α₃) / (det2 α₁ α₂ * det2 α₀ α₃)` of four
planar 1-forms at a point. -/
def crossRatioForm (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) : 𝕜 :=
  (det2 α₀ α₂ * det2 α₁ α₃) / (det2 α₁ α₂ * det2 α₀ α₃)

theorem crossRatioForm_def (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm α₀ α₁ α₂ α₃ = (det2 α₀ α₂ * det2 α₁ α₃) / (det2 α₁ α₂ * det2 α₀ α₃) := by rfl

/-- Three-term Grassmann–Plücker identity for four planar 1-forms. -/
theorem det2_plucker (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    det2 α₀ α₂ * det2 α₁ α₃ - det2 α₁ α₂ * det2 α₀ α₃ = det2 α₀ α₁ * det2 α₂ α₃ := by
  simp only [det2_def]; ring

/-- Plücker formula for `crossRatioForm α₀ α₁ α₂ α₃ - 1` under nonzero denominator determinants. -/
theorem crossRatioForm_sub_one {α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜}
    (h12 : det2 α₁ α₂ ≠ 0) (h03 : det2 α₀ α₃ ≠ 0) :
    crossRatioForm α₀ α₁ α₂ α₃ - 1 = (det2 α₀ α₁ * det2 α₂ α₃) / (det2 α₁ α₂ * det2 α₀ α₃) := by
  rw [crossRatioForm_def, div_sub_one (mul_ne_zero h12 h03), det2_plucker]

/-- `crossRatioForm` is invariant under independent nonzero scalar multiplications. -/
theorem crossRatioForm_smul {c₀ c₁ c₂ c₃ : 𝕜}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm (c₀ • α₀) (c₁ • α₁) (c₂ • α₂) (c₃ • α₃) = crossRatioForm α₀ α₁ α₂ α₃ := by
  rw [crossRatioForm_def, crossRatioForm_def, det2_smul_left, det2_smul_right, det2_smul_left,
    det2_smul_right, det2_smul_left, det2_smul_right, det2_smul_left, det2_smul_right]
  have hc : c₀ * c₁ * c₂ * c₃ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hc₁) hc₂) hc₃
  rw [show c₀ * (c₂ * det2 α₀ α₂) * (c₁ * (c₃ * det2 α₁ α₃)) =
      (c₀ * c₁ * c₂ * c₃) * (det2 α₀ α₂ * det2 α₁ α₃) by ring,
    show c₁ * (c₂ * det2 α₁ α₂) * (c₀ * (c₃ * det2 α₀ α₃)) =
      (c₀ * c₁ * c₂ * c₃) * (det2 α₁ α₂ * det2 α₀ α₃) by ring, mul_div_mul_left _ _ hc]

/-- Pullback along a linear endomorphism `T` of nonzero determinant preserves `crossRatioForm`. -/
theorem crossRatioForm_compContinuousLinearMap_of_det_ne_zero {T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)}
    (hdet : LinearMap.det (T : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜)) ≠ 0)
    (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm (α₀.compContinuousLinearMap T) (α₁.compContinuousLinearMap T)
      (α₂.compContinuousLinearMap T) (α₃.compContinuousLinearMap T) =
      crossRatioForm α₀ α₁ α₂ α₃ := by
  rw [crossRatioForm_def, crossRatioForm_def, det2_compContinuousLinearMap,
    det2_compContinuousLinearMap, det2_compContinuousLinearMap, det2_compContinuousLinearMap]
  set d := LinearMap.det (T : (𝕜 × 𝕜) →ₗ[𝕜] (𝕜 × 𝕜))
  rw [show d * det2 α₀ α₂ * (d * det2 α₁ α₃) = (d * d) * (det2 α₀ α₂ * det2 α₁ α₃) by ring,
    show d * det2 α₁ α₂ * (d * det2 α₀ α₃) = (d * d) * (det2 α₁ α₂ * det2 α₀ α₃) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hdet hdet)]

/-- Pullback along an invertible continuous linear endomorphism `T` preserves `crossRatioForm`. -/
theorem crossRatioForm_compContinuousLinearMap {T : (𝕜 × 𝕜) →L[𝕜] (𝕜 × 𝕜)}
    (hT : T.IsInvertible) (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm (α₀.compContinuousLinearMap T) (α₁.compContinuousLinearMap T)
      (α₂.compContinuousLinearMap T) (α₃.compContinuousLinearMap T) =
      crossRatioForm α₀ α₁ α₂ α₃ :=
  crossRatioForm_compContinuousLinearMap_of_det_ne_zero
    (by rw [linearMap_det_prod]; exact (isInvertible_prod_iff_det_ne_zero T).mp hT) α₀ α₁ α₂ α₃

/-- Swapping the first two 1-forms inverts `crossRatioForm`. -/
theorem crossRatioForm_swap_zero_one (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm α₁ α₀ α₂ α₃ = (crossRatioForm α₀ α₁ α₂ α₃)⁻¹ := by
  rw [crossRatioForm_def, crossRatioForm_def, inv_div]

/-- Swapping the last two 1-forms inverts `crossRatioForm`. -/
theorem crossRatioForm_swap_two_three (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm α₀ α₁ α₃ α₂ = (crossRatioForm α₀ α₁ α₂ α₃)⁻¹ := by
  rw [crossRatioForm_def, crossRatioForm_def, inv_div, mul_comm (det2 α₀ α₃), mul_comm (det2 α₁ α₃)]

/-- Applying the double transposition `(0 2)(1 3)` leaves `crossRatioForm` unchanged. -/
theorem crossRatioForm_swap_zero_two_one_three (α₀ α₁ α₂ α₃ : (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) :
    crossRatioForm α₂ α₃ α₀ α₁ = crossRatioForm α₀ α₁ α₂ α₃ := by
  rw [crossRatioForm_def, crossRatioForm_def, det2_antisymm α₂ α₀, det2_antisymm α₃ α₁,
    det2_antisymm α₃ α₀, det2_antisymm α₂ α₁, neg_mul_neg, neg_mul_neg, mul_comm (det2 α₀ α₃)]

@[simp, grind =] theorem crossRatioForm_dxForm_dyForm_mkOneForm (A B C D : (𝕜 × 𝕜) → 𝕜)
    (p p' q r : 𝕜 × 𝕜) :
    crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p') (mkOneForm A B q) (mkOneForm C D r) =
      (B q * C r) / (A q * D r) := by
  simp only [crossRatioForm_def, det2_def, dxForm_apply, dyForm_apply, mkOneForm_apply,
    Matrix.cons_val_zero]
  rw [show ((1 : 𝕜) * (A q * 0 + B q * 1) - 0 * (A q * 1 + B q * 0)) *
        (0 * (C r * 0 + D r * 1) - 1 * (C r * 1 + D r * 0)) = -(B q * C r) by ring,
    show (0 * (A q * 0 + B q * 1) - 1 * (A q * 1 + B q * 0)) *
        (1 * (C r * 0 + D r * 1) - 0 * (C r * 1 + D r * 0)) = -(A q * D r) by ring, neg_div_neg_eq]

@[simp, grind =] theorem crossRatioForm_dyForm_dxForm_mkOneForm (A B C D : (𝕜 × 𝕜) → 𝕜)
    (p p' q r : 𝕜 × 𝕜) :
    crossRatioForm (dyForm 𝕜 p) (dxForm 𝕜 p') (mkOneForm A B q) (mkOneForm C D r) =
      (A q * D r) / (B q * C r) := by
  rw [crossRatioForm_swap_zero_one, crossRatioForm_dxForm_dyForm_mkOneForm, inv_div]

/-- Slope formula for the cross-ratio of `(dx, dy, dy - a dx, dy - b dx)`. -/
@[grind =] theorem crossRatioForm_mkOneForm_eq (a b : (𝕜 × 𝕜) → 𝕜) (p q : 𝕜 × 𝕜) :
    crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p) (mkOneForm (-a) 1 q) (mkOneForm (-b) 1 q) =
      b q / a q := by simp [neg_div_neg_eq]

/-- Constant-slope specialization of `crossRatioForm_mkOneForm_eq`. -/
theorem crossRatioForm_mkOneForm_const_eq (a b : 𝕜) (p q : 𝕜 × 𝕜) :
    crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p) (mkOneForm (fun _ ↦ -a) (fun _ ↦ 1) q)
      (mkOneForm (fun _ ↦ -b) (fun _ ↦ 1) q) = b / a := by simp [neg_div_neg_eq]

@[simp, grind =] theorem diffForm_fst : diffForm (Prod.fst : 𝕜 × 𝕜 → 𝕜) = dxForm 𝕜 := by
  ext p v; rw [diffForm_apply, dxForm_apply, fderiv_fst]; rfl

@[simp, grind =] theorem diffForm_snd : diffForm (Prod.snd : 𝕜 × 𝕜 → 𝕜) = dyForm 𝕜 := by
  ext p v; rw [diffForm_apply, dyForm_apply, fderiv_snd]; rfl

/-- Partial-derivative formula for `crossRatioForm (dyForm 𝕜 p) (dxForm 𝕜 p) (df) (dg)`. -/
theorem crossRatioForm_dyForm_dxForm_diffForm {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p) :
    crossRatioForm (dyForm 𝕜 p) (dxForm 𝕜 p) (diffForm f p) (diffForm g p) =
      (partialX f p * partialY g p) / (partialY f p * partialX g p) := by
  rw [diffForm_eq_mkOneForm hf, diffForm_eq_mkOneForm hg, crossRatioForm_dyForm_dxForm_mkOneForm]

/-- Partial-derivative formula for `crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p) (df) (dg)`. -/
theorem crossRatioForm_dxForm_dyForm_diffForm {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p) :
    crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p) (diffForm f p) (diffForm g p) =
      (partialY f p * partialX g p) / (partialX f p * partialY g p) := by
  rw [diffForm_eq_mkOneForm hf, diffForm_eq_mkOneForm hg, crossRatioForm_dxForm_dyForm_mkOneForm]

/-- Harmonicity criterion for `(dy, dx, df, dg)` at `p` in terms of first partial derivatives. -/
theorem crossRatioForm_diffForm_eq_neg_one_iff {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p)
    (hfy : partialY f p ≠ 0) (hgx : partialX g p ≠ 0) :
    crossRatioForm (dyForm 𝕜 p) (dxForm 𝕜 p) (diffForm f p) (diffForm g p) = -1 ↔
      partialX f p * partialY g p + partialX g p * partialY f p = 0 := by
  rw [crossRatioForm_dyForm_dxForm_diffForm hf hg, div_eq_iff (mul_ne_zero hfy hgx)]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Harmonicity criterion for `(dx, dy, df, dg)` at `p` in terms of first partial derivatives. -/
theorem crossRatioForm_dxForm_dyForm_diffForm_eq_neg_one_iff {f g : 𝕜 × 𝕜 → 𝕜} {p : 𝕜 × 𝕜}
    (hf : DifferentiableAt 𝕜 f p) (hg : DifferentiableAt 𝕜 g p)
    (hfx : partialX f p ≠ 0) (hgy : partialY g p ≠ 0) :
    crossRatioForm (dxForm 𝕜 p) (dyForm 𝕜 p) (diffForm f p) (diffForm g p) = -1 ↔
      partialX f p * partialY g p + partialX g p * partialY f p = 0 := by
  rw [crossRatioForm_dxForm_dyForm_diffForm hf hg, div_eq_iff (mul_ne_zero hfx hgy)]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
end CrossRatioForm

section WebCrossRatio
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The pointwise cross-ratio function of an ordered planar 4-web `W` on `𝕜 × 𝕜`. -/
def crossRatio (W : PlanarWeb 𝕜 4) (p : 𝕜 × 𝕜) : 𝕜 :=
  crossRatioForm (W.form 0 p) (W.form 1 p) (W.form 2 p) (W.form 3 p)

theorem crossRatio_def (W : PlanarWeb 𝕜 4) (p : 𝕜 × 𝕜) :
    W.crossRatio p = crossRatioForm (W.form 0 p) (W.form 1 p) (W.form 2 p) (W.form 3 p) := by rfl

/-- A planar 4-web `W` has constant cross-ratio `C` near `(0, 0)` if `W.crossRatio =ᶠ C`. -/
def HasConstCrossRatio (W : PlanarWeb 𝕜 4) (C : 𝕜) : Prop :=
  W.crossRatio =ᶠ[𝓝 (0, 0)] fun _ ↦ C

theorem hasConstCrossRatio_def (W : PlanarWeb 𝕜 4) (C : 𝕜) :
    W.HasConstCrossRatio C ↔ W.crossRatio =ᶠ[𝓝 (0, 0)] fun _ ↦ C := by rfl

theorem hasConstCrossRatio_iff (W : PlanarWeb 𝕜 4) (C : 𝕜) :
    W.HasConstCrossRatio C ↔ ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), W.crossRatio p = C := by rfl

/-- A planar 4-web `W` is *harmonic* if its cross-ratio is constantly `-1` near `(0, 0)`. -/
def IsHarmonic (W : PlanarWeb 𝕜 4) : Prop := W.HasConstCrossRatio (-1)

theorem isHarmonic_def (W : PlanarWeb 𝕜 4) : W.IsHarmonic ↔ W.HasConstCrossRatio (-1) := by rfl

theorem isHarmonic_iff (W : PlanarWeb 𝕜 4) :
    W.IsHarmonic ↔ W.crossRatio =ᶠ[𝓝 (0, 0)] fun _ ↦ -1 := by rfl

/-- Pointwise `det2` of two analytic planar 1-forms is analytic. -/
theorem analyticAt_det2 {ω₁ ω₂ : (𝕜 × 𝕜) → (𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜} {p : 𝕜 × 𝕜}
    (hω₁ : AnalyticAt 𝕜 ω₁ p) (hω₂ : AnalyticAt 𝕜 ω₂ p) :
    AnalyticAt 𝕜 (fun q ↦ det2 (ω₁ q) (ω₂ q)) p := by
  obtain ⟨hx₁, hy₁⟩ := analyticAt_oneForm_iff.mp hω₁
  obtain ⟨hx₂, hy₂⟩ := analyticAt_oneForm_iff.mp hω₂
  rw [show (fun q ↦ det2 (ω₁ q) (ω₂ q)) =
    fun q ↦ coeffX ω₁ q * coeffY ω₂ q - coeffY ω₁ q * coeffX ω₂ q by
      ext q; simp only [det2_def, coeffX_def, coeffY_def]]
  exact (hx₁.mul hy₂).sub (hy₁.mul hx₂)

/-- The cross-ratio of a planar 4-web `W` is analytic at `(0, 0)`. -/
theorem analyticAt_crossRatio (W : PlanarWeb 𝕜 4) : AnalyticAt 𝕜 W.crossRatio (0, 0) :=
  ((analyticAt_det2 (W.analyticAt 0) (W.analyticAt 2)).mul
    (analyticAt_det2 (W.analyticAt 1) (W.analyticAt 3))).div
    ((analyticAt_det2 (W.analyticAt 1) (W.analyticAt 2)).mul
      (analyticAt_det2 (W.analyticAt 0) (W.analyticAt 3)))
    (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))

/-- At `(0, 0)`, the cross-ratio of any planar 4-web is nonzero. -/
theorem crossRatio_ne_zero (W : PlanarWeb 𝕜 4) : W.crossRatio (0, 0) ≠ 0 := by
  rw [crossRatio_def, crossRatioForm_def]
  exact div_ne_zero (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))
    (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))

/-- At `(0, 0)`, the cross-ratio of any planar 4-web is distinct from `1`. -/
theorem crossRatio_ne_one (W : PlanarWeb 𝕜 4) : W.crossRatio (0, 0) ≠ 1 := by
  rw [← sub_ne_zero, crossRatio_def,
    crossRatioForm_sub_one (W.transverse (by decide)) (W.transverse (by decide))]
  exact div_ne_zero (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))
    (mul_ne_zero (W.transverse (by decide)) (W.transverse (by decide)))

/-- If `W` has constant cross-ratio `C`, then `W.crossRatio (0, 0) = C`. -/
theorem HasConstCrossRatio.eq_origin {W : PlanarWeb 𝕜 4} {C : 𝕜} (h : W.HasConstCrossRatio C) :
    W.crossRatio (0, 0) = C := h.self_of_nhds

/-- A constant cross-ratio `C` of a planar 4-web is necessarily nonzero. -/
theorem HasConstCrossRatio.ne_zero {W : PlanarWeb 𝕜 4} {C : 𝕜} (h : W.HasConstCrossRatio C) :
    C ≠ 0 := h.eq_origin ▸ W.crossRatio_ne_zero

/-- A constant cross-ratio `C` of a planar 4-web is necessarily distinct from `1`. -/
theorem HasConstCrossRatio.ne_one {W : PlanarWeb 𝕜 4} {C : 𝕜} (h : W.HasConstCrossRatio C) :
    C ≠ 1 := h.eq_origin ▸ W.crossRatio_ne_one

private lemma eventually_isInvertible_fderiv {Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜}
    (hΦ : AnalyticAt 𝕜 Φ (0, 0)) (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    ∀ᶠ p in 𝓝 ((0 : 𝕜), (0 : 𝕜)), (fderiv 𝕜 Φ p).IsInvertible := by
  have hev (v : 𝕜 × 𝕜) : ContinuousAt (fun p ↦ fderiv 𝕜 Φ p v) (0, 0) := by
    rw [show (fun p ↦ fderiv 𝕜 Φ p v) =
      (ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) v) ∘ fderiv 𝕜 Φ from rfl]
    exact (ContinuousLinearMap.apply 𝕜 (𝕜 × 𝕜) v).continuous.continuousAt.comp
      hΦ.fderiv.continuousAt
  have hdet_cont : ContinuousAt
      (fun p ↦ (fderiv 𝕜 Φ p (1, 0)).1 * (fderiv 𝕜 Φ p (0, 1)).2 -
        (fderiv 𝕜 Φ p (0, 1)).1 * (fderiv 𝕜 Φ p (1, 0)).2) (0, 0) :=
    ((hev (1, 0)).fst.mul (hev (0, 1)).snd).sub ((hev (0, 1)).fst.mul (hev (1, 0)).snd)
  exact (hdet_cont.eventually_ne ((isInvertible_prod_iff_det_ne_zero _).mp hinv)).mono
    fun _ hp ↦ (isInvertible_prod_iff_det_ne_zero _).mpr hp

/-- Cross-ratio of a pulled-back 4-web equals `W.crossRatio ∘ Φ` near `(0, 0)`. -/
theorem crossRatio_pullback (W : PlanarWeb 𝕜 4) (Φ : 𝕜 × 𝕜 → 𝕜 × 𝕜)
    (hΦ0 : Φ (0, 0) = (0, 0)) (hΦ : AnalyticAt 𝕜 Φ (0, 0))
    (hinv : (fderiv 𝕜 Φ (0, 0)).IsInvertible) :
    (W.pullback Φ hΦ0 hΦ hinv).crossRatio =ᶠ[𝓝 (0, 0)] W.crossRatio ∘ Φ := by
  filter_upwards [eventually_isInvertible_fderiv hΦ hinv] with p hp
  simp only [crossRatio_def, pullback_form, pullbackOneForm_def, Function.comp_apply]
  exact crossRatioForm_compContinuousLinearMap hp _ _ _ _

/-- Rescaling the defining 1-forms of a 4-web leaves `crossRatio` unchanged near `(0, 0)`. -/
theorem crossRatio_rescale (W : PlanarWeb 𝕜 4) (lam : Fin 4 → (𝕜 × 𝕜) → 𝕜)
    (hlam : ∀ i, AnalyticAt 𝕜 (lam i) (0, 0)) (hlam0 : ∀ i, lam i (0, 0) ≠ 0) :
    (W.rescale lam hlam hlam0).crossRatio =ᶠ[𝓝 (0, 0)] W.crossRatio := by
  filter_upwards [Filter.eventually_all.mpr fun i ↦
    (hlam i).continuousAt.eventually_ne (hlam0 i)] with p hp
  simp only [crossRatio_def, rescale_form]
  exact crossRatioForm_smul (hp 0) (hp 1) (hp 2) (hp 3) _ _ _ _

/-- Ordered web isomorphism preserves `HasConstCrossRatio`. -/
theorem IsOrderedIso.hasConstCrossRatio {W₁ W₂ : PlanarWeb 𝕜 4} {C : 𝕜}
    (h : W₁.IsOrderedIso W₂) (hW₁ : W₁.HasConstCrossRatio C) : W₂.HasConstCrossRatio C := by
  obtain ⟨Φ, u, hΦ0, hΦ, hinv, hu, hu0, heq⟩ :=
    (isOrderedIso_def _ _).mp h.symm; rw [hasConstCrossRatio_iff] at hW₁ ⊢
  filter_upwards [eventually_isInvertible_fderiv hΦ hinv,
    Filter.eventually_all.mpr fun i ↦ (hu i).continuousAt.eventually_ne (hu0 i),
    Filter.eventually_all.mpr heq,
    hΦ.continuousAt.tendsto.eventually (by rw [hΦ0]; exact hW₁)] with p hp_inv hup hp_eq hpC
  calc W₂.crossRatio p
      = crossRatioForm (u 0 p • W₂.form 0 p) (u 1 p • W₂.form 1 p)
          (u 2 p • W₂.form 2 p) (u 3 p • W₂.form 3 p) := by
        rw [crossRatio_def, crossRatioForm_smul (hup 0) (hup 1) (hup 2) (hup 3)]
    _ = crossRatioForm (pullbackOneForm Φ (W₁.form 0) p) (pullbackOneForm Φ (W₁.form 1) p)
          (pullbackOneForm Φ (W₁.form 2) p) (pullbackOneForm Φ (W₁.form 3) p) := by
        rw [hp_eq 0, hp_eq 1, hp_eq 2, hp_eq 3]
    _ = W₁.crossRatio (Φ p) := by
        simp only [pullbackOneForm_def, crossRatio_def]
        exact crossRatioForm_compContinuousLinearMap hp_inv _ _ _ _
    _ = C := hpC

theorem IsOrderedIso.hasConstCrossRatio_iff {W₁ W₂ : PlanarWeb 𝕜 4} {C : 𝕜}
    (h : W₁.IsOrderedIso W₂) : W₁.HasConstCrossRatio C ↔ W₂.HasConstCrossRatio C :=
  ⟨h.hasConstCrossRatio, h.symm.hasConstCrossRatio⟩

/-- Ordered web isomorphism preserves `IsHarmonic`. -/
theorem IsOrderedIso.isHarmonic {W₁ W₂ : PlanarWeb 𝕜 4}
    (h : W₁.IsOrderedIso W₂) (hW₁ : W₁.IsHarmonic) : W₂.IsHarmonic := h.hasConstCrossRatio hW₁

theorem IsOrderedIso.isHarmonic_iff {W₁ W₂ : PlanarWeb 𝕜 4} (h : W₁.IsOrderedIso W₂) :
    W₁.IsHarmonic ↔ W₂.IsHarmonic := h.hasConstCrossRatio_iff

/-- Permuting indices `(0 1)` inverts `W.crossRatio` pointwise. -/
theorem crossRatio_permute_swap_zero_one (W : PlanarWeb 𝕜 4) (p : 𝕜 × 𝕜) :
    (W.permute (Equiv.swap 0 1)).crossRatio p = (W.crossRatio p)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, permute_form, permute_form, permute_form, permute_form,
    show Equiv.swap (0 : Fin 4) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 4) 1 1 = 0 by decide,
    show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide,
    crossRatioForm_swap_zero_one]

/-- Permuting indices `(2 3)` inverts `W.crossRatio` pointwise. -/
theorem crossRatio_permute_swap_two_three (W : PlanarWeb 𝕜 4) (p : 𝕜 × 𝕜) :
    (W.permute (Equiv.swap 2 3)).crossRatio p = (W.crossRatio p)⁻¹ := by
  rw [crossRatio_def, crossRatio_def, permute_form, permute_form, permute_form, permute_form,
    show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide,
    show Equiv.swap (2 : Fin 4) 3 2 = 3 by decide, show Equiv.swap (2 : Fin 4) 3 3 = 2 by decide,
    crossRatioForm_swap_two_three]

/-- Permuting indices by `(0 2)(1 3)` preserves `W.crossRatio` pointwise. -/
theorem crossRatio_permute_swap_zero_two_one_three (W : PlanarWeb 𝕜 4) (p : 𝕜 × 𝕜) :
    (W.permute (Equiv.swap 0 2 * Equiv.swap 1 3)).crossRatio p = W.crossRatio p := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  change (W.permute σ).crossRatio p = W.crossRatio p
  rw [crossRatio_def, crossRatio_def, permute_form, permute_form, permute_form, permute_form,
    show σ 0 = 2 by decide, show σ 1 = 3 by decide,
    show σ 2 = 0 by decide, show σ 3 = 1 by decide, crossRatioForm_swap_zero_two_one_three]

/-- Permuting indices `(0 1)` sends `HasConstCrossRatio C` to `HasConstCrossRatio C⁻¹`. -/
theorem HasConstCrossRatio.permute_swap_zero_one {W : PlanarWeb 𝕜 4} {C : 𝕜}
    (h : W.HasConstCrossRatio C) : (W.permute (Equiv.swap 0 1)).HasConstCrossRatio C⁻¹ :=
  h.mono fun p hp ↦ by rw [crossRatio_permute_swap_zero_one, hp]

/-- Permuting indices `(2 3)` sends `HasConstCrossRatio C` to `HasConstCrossRatio C⁻¹`. -/
theorem HasConstCrossRatio.permute_swap_two_three {W : PlanarWeb 𝕜 4} {C : 𝕜}
    (h : W.HasConstCrossRatio C) : (W.permute (Equiv.swap 2 3)).HasConstCrossRatio C⁻¹ :=
  h.mono fun p hp ↦ by rw [crossRatio_permute_swap_two_three, hp]

/-- Permuting indices `(0 2)(1 3)` preserves `HasConstCrossRatio C`. -/
theorem HasConstCrossRatio.permute_swap_zero_two_one_three {W : PlanarWeb 𝕜 4} {C : 𝕜}
    (h : W.HasConstCrossRatio C) :
    (W.permute (Equiv.swap 0 2 * Equiv.swap 1 3)).HasConstCrossRatio C :=
  h.mono fun p hp ↦ by rw [crossRatio_permute_swap_zero_two_one_three, hp]

/-- Harmonicity is preserved under the transposition `(0 1)`. -/
theorem IsHarmonic.permute_swap_zero_one {W : PlanarWeb 𝕜 4} (h : W.IsHarmonic) :
    (W.permute (Equiv.swap 0 1)).IsHarmonic := by
  rw [isHarmonic_def] at h ⊢; simpa using h.permute_swap_zero_one

@[simp, grind =] theorem isHarmonic_permute_swap_zero_one_iff (W : PlanarWeb 𝕜 4) :
    (W.permute (Equiv.swap 0 1)).IsHarmonic ↔ W.IsHarmonic :=
  ⟨fun h ↦ by simpa [permute_mul] using h.permute_swap_zero_one, IsHarmonic.permute_swap_zero_one⟩

/-- Harmonicity is preserved under the transposition `(2 3)`. -/
theorem IsHarmonic.permute_swap_two_three {W : PlanarWeb 𝕜 4} (h : W.IsHarmonic) :
    (W.permute (Equiv.swap 2 3)).IsHarmonic := by
  rw [isHarmonic_def] at h ⊢; simpa using h.permute_swap_two_three

@[simp, grind =] theorem isHarmonic_permute_swap_two_three_iff (W : PlanarWeb 𝕜 4) :
    (W.permute (Equiv.swap 2 3)).IsHarmonic ↔ W.IsHarmonic :=
  ⟨fun h ↦ by simpa [permute_mul] using h.permute_swap_two_three, IsHarmonic.permute_swap_two_three⟩

/-- Harmonicity is preserved under the double transposition `(0 2)(1 3)`. -/
theorem IsHarmonic.permute_swap_zero_two_one_three {W : PlanarWeb 𝕜 4} (h : W.IsHarmonic) :
    (W.permute (Equiv.swap 0 2 * Equiv.swap 1 3)).IsHarmonic := by
  rw [isHarmonic_def] at h ⊢; exact h.permute_swap_zero_two_one_three

@[simp, grind =] theorem isHarmonic_permute_swap_zero_two_one_three_iff (W : PlanarWeb 𝕜 4) :
    (W.permute (Equiv.swap 0 2 * Equiv.swap 1 3)).IsHarmonic ↔ W.IsHarmonic := by
  have hsq : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) *
      (Equiv.swap 0 2 * Equiv.swap 1 3) = 1 := by decide
  exact ⟨fun h ↦ by simpa [permute_mul, hsq] using h.permute_swap_zero_two_one_three,
    IsHarmonic.permute_swap_zero_two_one_three⟩
end WebCrossRatio

section ConstCrossRatioModel
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The normal-form planar 4-web `W_C = (dx, dy, dy - p dx, dy - C p dx)` of constant cross-ratio
`C ∉ {0, 1}` associated with an analytic function `p` nonvanishing at `(0, 0)`. -/
def constCrossRatioWeb (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) : PlanarWeb 𝕜 4 where
  form := ![dxForm 𝕜, dyForm 𝕜, mkOneForm (-p) (fun _ ↦ 1),
    mkOneForm (fun q ↦ -(C * p q)) (fun _ ↦ 1)]
  analyticAt' i := by
    fin_cases i
    · rw [dxForm_def]; exact analyticAt_const
    · rw [dyForm_def]; exact analyticAt_const
    · exact analyticAt_mkOneForm hp.neg analyticAt_const
    · exact analyticAt_mkOneForm (analyticAt_const.mul hp).neg analyticAt_const
  ne_zero' i := by
    fin_cases i <;> first
    | exact dxForm_ne_zero (0, 0)
    | exact dyForm_ne_zero (0, 0)
    | (intro h; exact (one_ne_zero (α := 𝕜)) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))])
  transverse' i j hij := by
    have hCp0 : C * p (0, 0) ≠ 0 := mul_ne_zero hC0 hp0
    have hC1p0 : (C - 1) * p (0, 0) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hC1) hp0
    have h1Cp0 : (1 - C) * p (0, 0) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hC1.symm) hp0
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      dsimp; rw [det2_def]
      simp only [dxForm_apply, dyForm_apply, mkOneForm_apply, Pi.neg_apply, Matrix.cons_val_zero,
        mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_sub,
        neg_neg, neg_ne_zero]
      first
      | exact one_ne_zero | exact hp0 | exact hCp0
      | rwa [show -p (0, 0) - -(C * p (0, 0)) = (C - 1) * p (0, 0) by ring]
      | rwa [show -(C * p (0, 0)) - -p (0, 0) = (1 - C) * p (0, 0) by ring]

@[simp, grind =] theorem constCrossRatioWeb_form_zero (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).form 0 = dxForm 𝕜 := by rfl

@[simp, grind =] theorem constCrossRatioWeb_form_one (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).form 1 = dyForm 𝕜 := by rfl

@[simp, grind =] theorem constCrossRatioWeb_form_two (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).form 2 = mkOneForm (-p) (fun _ ↦ 1) := by rfl

@[simp, grind =] theorem constCrossRatioWeb_form_three (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).form 3 =
      mkOneForm (fun q ↦ -(C * p q)) (fun _ ↦ 1) := by rfl

/-- At any point `q` where `p q ≠ 0`, `constCrossRatioWeb` has cross-ratio equal to `C`. -/
theorem crossRatio_constCrossRatioWeb_of_ne_zero (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1)
    {q : 𝕜 × 𝕜} (hq : p q ≠ 0) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).crossRatio q = C := by
  rw [crossRatio_def, constCrossRatioWeb_form_zero, constCrossRatioWeb_form_one,
    constCrossRatioWeb_form_two, constCrossRatioWeb_form_three,
    crossRatioForm_dxForm_dyForm_mkOneForm]
  simp only [Pi.neg_apply, one_mul, mul_one, neg_div_neg_eq, mul_div_cancel_right₀ C hq]

/-- `constCrossRatioWeb C p ...` has constant cross-ratio `C` near `(0, 0)`. -/
theorem hasConstCrossRatio_constCrossRatioWeb (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).HasConstCrossRatio C :=
  (hp.continuousAt.eventually_ne hp0).mono fun _ hq ↦
    crossRatio_constCrossRatioWeb_of_ne_zero C p hp hp0 hC0 hC1 hq

/-- For `C = -1`, `constCrossRatioWeb (-1) p ...` is harmonic. -/
theorem constCrossRatioWeb_neg_one_isHarmonic (p : 𝕜 × 𝕜 → 𝕜) (hp : AnalyticAt 𝕜 p (0, 0))
    (hp0 : p (0, 0) ≠ 0) (h0 : (-1 : 𝕜) ≠ 0 := by norm_num) (h1 : (-1 : 𝕜) ≠ 1 := by norm_num) :
    (constCrossRatioWeb (-1) p hp hp0 h0 h1).IsHarmonic :=
  hasConstCrossRatio_constCrossRatioWeb (-1) p hp hp0 h0 h1
end ConstCrossRatioModel

section ConstCrossRatioPDE
variable {𝕜 : Type*} [RCLike 𝕜]
/-- The constant-cross-ratio abelian relation PDE at `(0, 0)` for univariate `r` and `s`:
`r'(x) p - r(x) ∂_x p + C (s'(y) p^3 + s(y) p^2 ∂_y p) = 0` eventually near `(0, 0)`. -/
def IsConstCrossRatioPDE (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜) (r s : 𝕜 → 𝕜) : Prop :=
  (fun q : 𝕜 × 𝕜 ↦ deriv r q.1 * p q - r q.1 * partialX p q +
    C * (deriv s q.2 * p q ^ 3 + s q.2 * p q ^ 2 * partialY p q)) =ᶠ[𝓝 (0, 0)] 0

theorem isConstCrossRatioPDE_def (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜) (r s : 𝕜 → 𝕜) :
    IsConstCrossRatioPDE C p r s ↔
      (fun q : 𝕜 × 𝕜 ↦ deriv r q.1 * p q - r q.1 * partialX p q +
        C * (deriv s q.2 * p q ^ 3 + s q.2 * p q ^ 2 * partialY p q)) =ᶠ[𝓝 (0, 0)] 0 := by rfl

theorem isConstCrossRatioPDE_iff (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜) (r s : 𝕜 → 𝕜) :
    IsConstCrossRatioPDE C p r s ↔ ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      deriv r q.1 * p q - r q.1 * partialX p q +
        C * (deriv s q.2 * p q ^ 3 + s q.2 * p q ^ 2 * partialY p q) = 0 := by rfl

/-- `IsConstCrossRatioPDE` depends only on the germs of `r` and `s` at `0` and `p` at `(0, 0)`. -/
theorem IsConstCrossRatioPDE.congr {C : 𝕜} {p₁ p₂ : 𝕜 × 𝕜 → 𝕜} {r₁ r₂ s₁ s₂ : 𝕜 → 𝕜}
    (hp : p₁ =ᶠ[𝓝 (0, 0)] p₂) (hr : r₁ =ᶠ[𝓝 0] r₂) (hs : s₁ =ᶠ[𝓝 0] s₂)
    (h : IsConstCrossRatioPDE C p₁ r₁ s₁) : IsConstCrossRatioPDE C p₂ r₂ s₂ := by
  obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hp
  have hpx : partialX p₁ =ᶠ[𝓝 (0, 0)] partialX p₂ := by
    filter_upwards [hU_open.mem_nhds h0U] with q hq
    have hsl : (fun x ↦ p₁ (x, q.2)) =ᶠ[𝓝 q.1] fun x ↦ p₂ (x, q.2) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.tendsto
        (hU_open.mem_nhds hq)] with _ hx; exact hU_sub hx
    rw [partialX_def, partialX_def, hsl.deriv_eq]
  have hpy : partialY p₁ =ᶠ[𝓝 (0, 0)] partialY p₂ := by
    filter_upwards [hU_open.mem_nhds h0U] with q hq
    have hsl : (fun y ↦ p₁ (q.1, y)) =ᶠ[𝓝 q.2] fun y ↦ p₂ (q.1, y) := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto
        (hU_open.mem_nhds hq)] with _ hy; exact hU_sub hy
    rw [partialY_def, partialY_def, hsl.deriv_eq]
  have tfst : Tendsto (Prod.fst : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.continuousAt
  have tsnd : Tendsto (Prod.snd : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.continuousAt
  rw [isConstCrossRatioPDE_iff] at h ⊢
  filter_upwards [h, hp, hpx, hpy, hr.comp_tendsto tfst, hr.deriv.comp_tendsto tfst,
    hs.comp_tendsto tsnd, hs.deriv.comp_tendsto tsnd] with q hq hpq hpxq hpyq hrq hdrq hsq hdsq
  change r₁ q.1 = r₂ q.1 at hrq; change deriv r₁ q.1 = deriv r₂ q.1 at hdrq
  change s₁ q.2 = s₂ q.2 at hsq; change deriv s₁ q.2 = deriv s₂ q.2 at hdsq
  rwa [← hpq, ← hpxq, ← hpyq, ← hrq, ← hdrq, ← hsq, ← hdsq]

/-- The `𝕜`-submodule of pairs of univariate analytic germs `(r, s)` at `0 ∈ 𝕜` solving
`IsConstCrossRatioPDE C p r s`. -/
def constCrossRatioPDESpace (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜) :
    Submodule 𝕜 (Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 × Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) where
  carrier := {g | ∃ r s : 𝕜 → 𝕜, AnalyticAt 𝕜 r 0 ∧ AnalyticAt 𝕜 s 0 ∧
    g = ((r : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜), (s : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜)) ∧
    IsConstCrossRatioPDE C p r s}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ 0, analyticAt_const, analyticAt_const, rfl,
    .of_forall fun _ ↦ by simp [deriv_const']⟩
  add_mem' := by
    rintro g₁ g₂ ⟨r₁, s₁, hr₁, hs₁, rfl, hpde₁⟩ ⟨r₂, s₂, hr₂, hs₂, rfl, hpde₂⟩
    refine ⟨r₁ + r₂, s₁ + s₂, hr₁.add hr₂, hs₁.add hs₂, by ext <;> rfl, ?_⟩
    have hdr : deriv (r₁ + r₂) =ᶠ[𝓝 0] fun x ↦ deriv r₁ x + deriv r₂ x :=
      (hr₁.eventually_analyticAt.and hr₂.eventually_analyticAt).mono fun _ ⟨h1, h2⟩ ↦
        deriv_add h1.differentiableAt h2.differentiableAt
    have hds : deriv (s₁ + s₂) =ᶠ[𝓝 0] fun y ↦ deriv s₁ y + deriv s₂ y :=
      (hs₁.eventually_analyticAt.and hs₂.eventually_analyticAt).mono fun _ ⟨h1, h2⟩ ↦
        deriv_add h1.differentiableAt h2.differentiableAt
    have tfst : Tendsto (Prod.fst : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.continuousAt
    have tsnd : Tendsto (Prod.snd : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.continuousAt
    rw [isConstCrossRatioPDE_iff] at hpde₁ hpde₂ ⊢
    filter_upwards [hpde₁, hpde₂, hdr.comp_tendsto tfst, hds.comp_tendsto tsnd] with
      q h1 h2 hrq hsq
    change deriv (r₁ + r₂) q.1 = deriv r₁ q.1 + deriv r₂ q.1 at hrq
    change deriv (s₁ + s₂) q.2 = deriv s₁ q.2 + deriv s₂ q.2 at hsq
    dsimp only [Pi.add_apply]; rw [hrq, hsq]; linear_combination h1 + h2
  smul_mem' := by
    rintro c g ⟨r, s, hr, hs, rfl, hpde⟩
    refine ⟨c • r, c • s, analyticAt_const.smul hr, analyticAt_const.smul hs, by ext <;> rfl, ?_⟩
    rw [isConstCrossRatioPDE_iff] at hpde ⊢; filter_upwards [hpde] with q hq
    simp only [Pi.smul_apply, deriv_const_smul_field, smul_eq_mul]; linear_combination c * hq

theorem mem_constCrossRatioPDESpace_iff (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (g : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 × Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) :
    g ∈ constCrossRatioPDESpace C p ↔ ∃ r s : 𝕜 → 𝕜, AnalyticAt 𝕜 r 0 ∧ AnalyticAt 𝕜 s 0 ∧
      g = ((r : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜), (s : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜)) ∧
      IsConstCrossRatioPDE C p r s := by rfl

private lemma eventually_eq_fst_of_partialY_eq_zero {u : 𝕜 × 𝕜 → 𝕜}
    (hu : AnalyticAt 𝕜 u (0, 0)) (hy : partialY u =ᶠ[𝓝 (0, 0)] 0) :
    u =ᶠ[𝓝 (0, 0)] fun q ↦ u (q.1, 0) := by
  obtain ⟨r, hr_pos, hr_an⟩ := hu.exists_ball_analyticOnNhd
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.eventually_nhds_iff_ball.mp hy
  let R : ℝ := min r r'; have hR_pos : 0 < R := lt_min hr_pos hr'_pos
  filter_upwards [Metric.ball_mem_nhds ((0 : 𝕜), (0 : 𝕜)) hR_pos] with q hq
  rw [Metric.mem_ball, show ((0 : 𝕜), (0 : 𝕜)) = 0 from rfl, dist_zero_right] at hq
  have hmem {s : ℝ} (hs : R ≤ s) {y : 𝕜} (hy_b : y ∈ Metric.ball (0 : 𝕜) R) :
      (q.1, y) ∈ Metric.ball ((0 : 𝕜), (0 : 𝕜)) s := by
    rw [Metric.mem_ball, show ((0 : 𝕜), (0 : 𝕜)) = 0 from rfl, dist_zero_right, Prod.norm_def]
    exact max_lt (lt_of_lt_of_le (lt_of_le_of_lt (norm_fst_le q) hq) hs)
      (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hy_b) hs)
  have hdiff_sl : DifferentiableOn 𝕜 (fun y ↦ u (q.1, y)) (Metric.ball 0 R) := fun y hy_b ↦
    ((hr_an (q.1, y) (hmem (min_le_left _ _) hy_b)).differentiableAt.comp y
      ((differentiableAt_const q.1).prodMk differentiableAt_id)).differentiableWithinAt
  have hderiv_zero : ∀ y ∈ Metric.ball (0 : 𝕜) R,
      fderivWithin 𝕜 (fun t ↦ u (q.1, t)) (Metric.ball 0 R) y = 0 := fun y hy_b ↦ by
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy_b]
    have hd_sl := (hdiff_sl y hy_b).differentiableAt (Metric.isOpen_ball.mem_nhds hy_b)
    have hpy : deriv (fun t ↦ u (q.1, t)) y = 0 := by
      rw [← partialY_def u (q.1, y)]; exact hr' (q.1, y) (hmem (min_le_right _ _) hy_b)
    apply ContinuousLinearMap.ext; intro t
    rw [congrArg (· t) hd_sl.hasDerivAt.hasFDerivAt.fderiv]; simp [hpy]
  exact (convex_ball (0 : 𝕜) R).is_const_of_fderivWithin_eq_zero hdiff_sl hderiv_zero
    (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_le_of_lt (norm_snd_le q) hq)
    (Metric.mem_ball_self hR_pos)

private lemma eventually_eq_snd_of_partialX_eq_zero {u : 𝕜 × 𝕜 → 𝕜}
    (hu : AnalyticAt 𝕜 u (0, 0)) (hx : partialX u =ᶠ[𝓝 (0, 0)] 0) :
    u =ᶠ[𝓝 (0, 0)] fun q ↦ u (0, q.2) := by
  let v : 𝕜 × 𝕜 → 𝕜 := fun q ↦ u (q.2, q.1)
  have hv_an : AnalyticAt 𝕜 v (0, 0) := hu.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hswap : Tendsto (Prod.swap : 𝕜 × 𝕜 → 𝕜 × 𝕜) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    continuous_swap.continuousAt
  have hv_y : partialY v =ᶠ[𝓝 (0, 0)] 0 := (hx.comp_tendsto hswap).mono fun p hp ↦ by
    change partialX u (p.2, p.1) = 0 at hp
    rw [partialY_def]; simpa [partialX_def, v] using hp
  exact ((eventually_eq_fst_of_partialY_eq_zero hv_an hv_y).comp_tendsto hswap).mono
    fun _ hq ↦ hq

private lemma partialX_cCoeff_add_partialY_mul (C : 𝕜) {p : 𝕜 × 𝕜 → 𝕜} {r s : 𝕜 → 𝕜} {q : 𝕜 × 𝕜}
    (hp_an : AnalyticAt 𝕜 p q) (hpq : p q ≠ 0) (hr : DifferentiableAt 𝕜 r q.1)
    (hs : DifferentiableAt 𝕜 s q.2) :
    let u₂ : 𝕜 × 𝕜 → 𝕜 := fun z ↦ (C * s z.2 + r z.1 / p z) / (1 - C)
    partialX u₂ q + partialY (u₂ * p) q =
      (deriv r q.1 * p q - r q.1 * partialX p q +
        C * (deriv s q.2 * p q ^ 3 + s q.2 * p q ^ 2 * partialY p q)) /
        ((1 - C) * p q ^ 2) := by
  intro u₂
  have hp_sl_x : DifferentiableAt 𝕜 (fun x ↦ p (x, q.2)) q.1 :=
    hp_an.differentiableAt.comp q.1 (differentiableAt_id.prodMk (differentiableAt_const q.2))
  have hp_sl_y : DifferentiableAt 𝕜 (fun y ↦ p (q.1, y)) q.2 :=
    hp_an.differentiableAt.comp q.2 ((differentiableAt_const q.1).prodMk differentiableAt_id)
  have hx : partialX u₂ q = ((deriv r q.1 * p q - r q.1 * partialX p q) / p q ^ 2) / (1 - C) := by
    rw [partialX_def, partialX_def]
    exact (((hr.hasDerivAt.div hp_sl_x.hasDerivAt hpq).const_add (C * s q.2)).div_const
      (1 - C)).deriv
  have hy_eq : (fun y ↦ (u₂ * p) (q.1, y)) =ᶠ[𝓝 q.2]
      fun y ↦ (C * (s y * p (q.1, y)) + r q.1) / (1 - C) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto
      (hp_an.continuousAt.eventually_ne hpq)] with y hy
    change p (q.1, y) ≠ 0 at hy; dsimp only [Pi.mul_apply, u₂]
    by_cases h1C : 1 - C = 0 <;> [simp [h1C]; field_simp [hy, h1C]]
  have hy : partialY (u₂ * p) q = (C * (deriv s q.2 * p q + s q.2 * partialY p q)) / (1 - C) := by
    rw [partialY_def, hy_eq.deriv_eq, partialY_def]
    exact ((((hs.hasDerivAt.mul hp_sl_y.hasDerivAt).const_mul C).add_const (r q.1)).div_const
      (1 - C)).deriv
  rw [hx, hy]; by_cases hC1 : 1 - C = 0 <;> [simp [hC1]; field_simp [hpq, hC1]]

private lemma extDeriv_u2_eq_zero_iff_pde {C : 𝕜} {p : 𝕜 × 𝕜 → 𝕜} {r s : 𝕜 → 𝕜}
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC1 : C ≠ 1)
    (hr : AnalyticAt 𝕜 r 0) (hs : AnalyticAt 𝕜 s 0) :
    extDeriv (fun q ↦ ((C * s q.2 + r q.1 / p q) / (1 - C)) •
      mkOneForm (-p) (fun _ ↦ 1) q) =ᶠ[𝓝 (0, 0)] 0 ↔ IsConstCrossRatioPDE C p r s := by
  let u₂ : 𝕜 × 𝕜 → 𝕜 := fun z ↦ (C * s z.2 + r z.1 / p z) / (1 - C)
  have h1C : 1 - C ≠ 0 := sub_ne_zero.mpr hC1.symm
  have hu₂_an : AnalyticAt 𝕜 u₂ (0, 0) :=
    ((analyticAt_const.mul (hs.comp_of_eq analyticAt_snd rfl)).add
      ((hr.comp_of_eq analyticAt_fst rfl).div hp hp0)).div analyticAt_const h1C
  have hform : (fun q ↦ u₂ q • mkOneForm (-p) (fun _ ↦ 1) q) = mkOneForm (-(u₂ * p)) u₂ := by
    ext q v; simp only [ContinuousAlternatingMap.smul_apply, mkOneForm_apply, Pi.neg_apply,
      Pi.mul_apply, smul_eq_mul]; ring
  rw [hform, isConstCrossRatioPDE_iff]
  have hev := (hp.eventually_analyticAt.and (hp.continuousAt.eventually_ne hp0)).and
    (hu₂_an.eventually_analyticAt.and
      ((continuous_fst.continuousAt.tendsto.eventually hr.eventually_analyticAt).and
       (continuous_snd.continuousAt.tendsto.eventually hs.eventually_analyticAt)))
  refine ⟨fun hd ↦ ?_, fun hpde ↦ ?_⟩
  · filter_upwards [hev, hd] with q ⟨⟨hpq_an, hpq0⟩, hu₂q, hrq, hsq⟩ hdq
    have hd_iff := (extDeriv_mkOneForm_eq_zero_iff
      (hu₂q.mul hpq_an).neg.differentiableAt hu₂q.differentiableAt).mp hdq
    rw [partialY_def, show (fun y ↦ (-(u₂ * p)) (q.1, y)) = -(fun y ↦ (u₂ * p) (q.1, y)) from rfl,
      deriv.neg, ← partialY_def] at hd_iff
    have hsum : partialX u₂ q + partialY (u₂ * p) q = 0 := by linear_combination hd_iff
    rw [partialX_cCoeff_add_partialY_mul C hpq_an hpq0 hrq.differentiableAt hsq.differentiableAt,
      div_eq_zero_iff] at hsum
    exact hsum.resolve_right (mul_ne_zero h1C (pow_ne_zero 2 hpq0))
  · filter_upwards [hev, hpde] with q ⟨⟨hpq_an, hpq0⟩, hu₂q, hrq, hsq⟩ hpde_q
    change extDeriv (mkOneForm (-(u₂ * p)) u₂) q = 0
    rw [extDeriv_mkOneForm_eq_zero_iff
      (hu₂q.mul hpq_an).neg.differentiableAt hu₂q.differentiableAt,
      partialY_def, show (fun y ↦ (-(u₂ * p)) (q.1, y)) = -(fun y ↦ (u₂ * p) (q.1, y)) from rfl,
      deriv.neg, ← partialY_def]
    have hsum := partialX_cCoeff_add_partialY_mul C hpq_an hpq0
      hrq.differentiableAt hsq.differentiableAt
    rw [hpde_q, zero_div] at hsum; linear_combination hsum

private lemma extDeriv_u3_eq_zero_of_pde {C : 𝕜} {p : 𝕜 × 𝕜 → 𝕜} {r s : 𝕜 → 𝕜}
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC1 : C ≠ 1)
    (hr : AnalyticAt 𝕜 r 0) (hs : AnalyticAt 𝕜 s 0) (hpde : IsConstCrossRatioPDE C p r s) :
    extDeriv (fun q ↦ (-(s q.2 + r q.1 / p q) / (1 - C)) •
      mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q) =ᶠ[𝓝 (0, 0)] 0 := by
  let u₂ : 𝕜 × 𝕜 → 𝕜 := fun z ↦ (C * s z.2 + r z.1 / p z) / (1 - C)
  let u₃ : 𝕜 × 𝕜 → 𝕜 := fun z ↦ -(s z.2 + r z.1 / p z) / (1 - C)
  have h1C : 1 - C ≠ 0 := sub_ne_zero.mpr hC1.symm
  have hu₃_an : AnalyticAt 𝕜 u₃ (0, 0) :=
    ((hs.comp_of_eq analyticAt_snd rfl).add
      ((hr.comp_of_eq analyticAt_fst rfl).div hp hp0)).neg.div analyticAt_const h1C
  let A₃ : 𝕜 × 𝕜 → 𝕜 := fun q ↦ -(C * (u₃ q * p q))
  have hform : (fun q ↦ u₃ q • mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q) =
      mkOneForm A₃ u₃ := by
    ext q v; simp only [ContinuousAlternatingMap.smul_apply, mkOneForm_apply, smul_eq_mul, A₃]; ring
  rw [hform]; rw [isConstCrossRatioPDE_iff] at hpde
  filter_upwards [hp.eventually_analyticAt, hp.continuousAt.eventually_ne hp0,
    hu₃_an.eventually_analyticAt,
    continuous_fst.continuousAt.tendsto.eventually hr.eventually_analyticAt,
    continuous_snd.continuousAt.tendsto.eventually hs.eventually_analyticAt, hpde] with
      q hpq_an hpq0 hu₃q hrq hsq hpde_q
  change extDeriv (mkOneForm A₃ u₃) q = 0
  have hA₃_diff : DifferentiableAt 𝕜 A₃ q :=
    (analyticAt_const.mul (hu₃q.mul hpq_an)).neg.differentiableAt
  rw [extDeriv_mkOneForm_eq_zero_iff hA₃_diff hu₃q.differentiableAt]
  have hx_rel : partialX u₃ q = -partialX u₂ q := by
    have hsl : (fun x ↦ u₃ (x, q.2)) = fun x ↦ (-(fun t ↦ u₂ (t, q.2))) x - s q.2 := by
      ext x; dsimp only [Pi.neg_apply, u₂, u₃]; field_simp [h1C]; ring
    rw [partialX_def, hsl, deriv_sub_const, deriv.neg, ← partialX_def]
  have hy_rel : partialY A₃ q = partialY (u₂ * p) q := by
    have hsl : (fun y ↦ A₃ (q.1, y)) =ᶠ[𝓝 q.2] fun y ↦ (u₂ * p) (q.1, y) - r q.1 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto
        (hpq_an.continuousAt.eventually_ne hpq0)] with y hy
      change p (q.1, y) ≠ 0 at hy; dsimp only [A₃, Pi.mul_apply, u₂, u₃]; field_simp [hy, h1C]; ring
    rw [partialY_def, hsl.deriv_eq, deriv_sub_const, ← partialY_def]
  rw [hx_rel, hy_rel]
  have hsum := partialX_cCoeff_add_partialY_mul C hpq_an hpq0
    hrq.differentiableAt hsq.differentiableAt
  rw [hpde_q, zero_div] at hsum; linear_combination -hsum

/-- Every abelian relation `α` of `constCrossRatioWeb C p ...` comes from univariate analytic
germs `(r, s)` at `0` solving `IsConstCrossRatioPDE C p r s`. -/
theorem exists_pde_of_mem_abelianRelationSpace {C : 𝕜} {p : 𝕜 × 𝕜 → 𝕜}
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1)
    {α : Fin 4 → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)}
    (hα : α ∈ (constCrossRatioWeb C p hp hp0 hC0 hC1).abelianRelationSpace) :
    ∃ r s : 𝕜 → 𝕜, AnalyticAt 𝕜 r 0 ∧ AnalyticAt 𝕜 s 0 ∧ IsConstCrossRatioPDE C p r s ∧
      α 0 = ↑(fun q ↦ r q.1 • dxForm 𝕜 q) ∧ α 1 = ↑(fun q ↦ s q.2 • dyForm 𝕜 q) ∧
      α 2 = ↑(fun q ↦ ((C * s q.2 + r q.1 / p q) / (1 - C)) • mkOneForm (-p) (fun _ ↦ 1) q) ∧
      α 3 = ↑(fun q ↦ (-(s q.2 + r q.1 / p q) / (1 - C)) •
        mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q) := by
  obtain ⟨hforms, hsum⟩ := (mem_abelianRelationSpace_iff _ _).mp hα
  obtain ⟨u₀, hu₀, hα₀, hd₀⟩ := hforms 0; obtain ⟨u₁, hu₁, hα₁, hd₁⟩ := hforms 1
  obtain ⟨u₂, _, hα₂, hd₂⟩ := hforms 2; obtain ⟨u₃, _, hα₃, _⟩ := hforms 3
  simp only [constCrossRatioWeb_form_zero, constCrossRatioWeb_form_one] at hα₀ hd₀ hα₁ hd₁
  simp only [constCrossRatioWeb_form_two, constCrossRatioWeb_form_three] at hα₂ hd₂ hα₃
  have hpy₀ : partialY u₀ =ᶠ[𝓝 (0, 0)] 0 := by
    rw [show (fun q ↦ u₀ q • dxForm 𝕜 q) = mkOneForm u₀ (fun _ ↦ 0) by
      ext q v; simp [mkOneForm_apply]] at hd₀
    filter_upwards [hu₀.eventually_analyticAt, hd₀] with q hq hdq
    exact ((extDeriv_mkOneForm_eq_zero_iff hq.differentiableAt (differentiableAt_const _)).mp
      hdq).symm.trans (by simp [partialX_def, deriv_const'])
  have hpx₁ : partialX u₁ =ᶠ[𝓝 (0, 0)] 0 := by
    rw [show (fun q ↦ u₁ q • dyForm 𝕜 q) = mkOneForm (fun _ ↦ 0) u₁ by
      ext q v; simp [mkOneForm_apply]] at hd₁
    filter_upwards [hu₁.eventually_analyticAt, hd₁] with q hq hdq
    exact ((extDeriv_mkOneForm_eq_zero_iff (differentiableAt_const _) hq.differentiableAt).mp
      hdq).trans (by simp [partialY_def, deriv_const'])
  let r : 𝕜 → 𝕜 := fun x ↦ u₀ (x, 0); let s : 𝕜 → 𝕜 := fun y ↦ u₁ (0, y)
  have hr_an : AnalyticAt 𝕜 r 0 := hu₀.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hs_an : AnalyticAt 𝕜 s 0 := hu₁.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hu₀_eq : u₀ =ᶠ[𝓝 (0, 0)] fun q ↦ r q.1 := eventually_eq_fst_of_partialY_eq_zero hu₀ hpy₀
  have hu₁_eq : u₁ =ᶠ[𝓝 (0, 0)] fun q ↦ s q.2 := eventually_eq_snd_of_partialX_eq_zero hu₁ hpx₁
  have hsum_ev : (fun q ↦ u₀ q • dxForm 𝕜 q + u₁ q • dyForm 𝕜 q +
      u₂ q • mkOneForm (-p) (fun _ ↦ 1) q +
      u₃ q • mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q) =ᶠ[𝓝 (0, 0)] 0 := by
    rw [Fin.sum_univ_four, hα₀, hα₁, hα₂, hα₃, ← Filter.Germ.coe_add, ← Filter.Germ.coe_add,
      ← Filter.Germ.coe_add] at hsum; exact Filter.Germ.coe_eq.mp hsum
  have h1C : 1 - C ≠ 0 := sub_ne_zero.mpr hC1.symm
  have hu₂₃_eq : ∀ᶠ q in 𝓝 ((0 : 𝕜), (0 : 𝕜)),
      u₂ q = (C * s q.2 + r q.1 / p q) / (1 - C) ∧
      u₃ q = -(s q.2 + r q.1 / p q) / (1 - C) := by
    filter_upwards [hsum_ev, hu₀_eq, hu₁_eq, hp.continuousAt.eventually_ne hp0] with
      q hsq h0q h1q hpq
    have hx := DFunLike.congr_fun hsq ![((1 : 𝕜), 0)]
    have hy := DFunLike.congr_fun hsq ![(0, (1 : 𝕜))]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, dxForm_apply, dyForm_apply,
      mkOneForm_apply, Pi.neg_apply, Matrix.cons_val_zero, smul_eq_mul, h0q, h1q] at hx hy
    exact ⟨by field_simp [hpq, h1C]; linear_combination -hx - C * p q * hy,
      by field_simp [hpq, h1C]; linear_combination hx + p q * hy⟩
  have hu₂_form : (fun q ↦ ((C * s q.2 + r q.1 / p q) / (1 - C)) •
      mkOneForm (-p) (fun _ ↦ 1) q) =ᶠ[𝓝 (0, 0)]
      fun q ↦ u₂ q • mkOneForm (-p) (fun _ ↦ 1) q :=
    hu₂₃_eq.mono fun q hq ↦ by dsimp only; rw [hq.1]
  exact ⟨r, s, hr_an, hs_an,
    (extDeriv_u2_eq_zero_iff_pde hp hp0 hC1 hr_an hs_an).mp
      ((Filter.EventuallyEq.extDeriv hu₂_form).trans hd₂),
    hα₀.trans (Filter.Germ.coe_eq.mpr (hu₀_eq.mono fun q hq ↦ by dsimp only; rw [hq])),
    hα₁.trans (Filter.Germ.coe_eq.mpr (hu₁_eq.mono fun q hq ↦ by dsimp only; rw [hq])),
    hα₂.trans (Filter.Germ.coe_eq.mpr hu₂_form.symm),
    hα₃.trans (Filter.Germ.coe_eq.mpr (hu₂₃_eq.mono fun q hq ↦ by dsimp only; rw [hq.2]))⟩

/-- Analytic univariate functions `(r, s)` at `0` solving `IsConstCrossRatioPDE C p r s` determine
an abelian relation of `constCrossRatioWeb C p ...`. -/
theorem abelianRelation_of_isConstCrossRatioPDE {C : 𝕜} {p : 𝕜 × 𝕜 → 𝕜}
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1)
    {r s : 𝕜 → 𝕜} (hr : AnalyticAt 𝕜 r 0) (hs : AnalyticAt 𝕜 s 0)
    (hpde : IsConstCrossRatioPDE C p r s) :
    (![↑(fun q ↦ r q.1 • dxForm 𝕜 q), ↑(fun q ↦ s q.2 • dyForm 𝕜 q),
       ↑(fun q ↦ ((C * s q.2 + r q.1 / p q) / (1 - C)) • mkOneForm (-p) (fun _ ↦ 1) q),
       ↑(fun q ↦ (-(s q.2 + r q.1 / p q) / (1 - C)) •
         mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q)] :
      Fin 4 → Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜)) ∈
      (constCrossRatioWeb C p hp hp0 hC0 hC1).abelianRelationSpace := by
  have h1C : 1 - C ≠ 0 := sub_ne_zero.mpr hC1.symm
  rw [mem_abelianRelationSpace_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · refine ⟨fun q ↦ r q.1, hr.comp_of_eq analyticAt_fst rfl, rfl, ?_⟩
      change extDeriv (fun q ↦ r q.1 • dxForm 𝕜 q) =ᶠ[𝓝 (0, 0)] 0
      rw [show (fun q : 𝕜 × 𝕜 ↦ r q.1 • dxForm 𝕜 q) = mkOneForm (fun q ↦ r q.1) (fun _ ↦ 0) by
        ext q v; simp [mkOneForm_apply]]
      filter_upwards [(hr.comp_of_eq analyticAt_fst rfl).eventually_analyticAt] with q hq
      change extDeriv (mkOneForm (fun q ↦ r q.1) (fun _ ↦ 0)) q = 0
      have hqd : DifferentiableAt 𝕜 (fun z : 𝕜 × 𝕜 ↦ r z.1) q := hq.differentiableAt
      rw [extDeriv_mkOneForm_eq_zero_iff hqd (differentiableAt_const _)]
      simp [partialX_def, partialY_def, deriv_const']
    · refine ⟨fun q ↦ s q.2, hs.comp_of_eq analyticAt_snd rfl, rfl, ?_⟩
      change extDeriv (fun q ↦ s q.2 • dyForm 𝕜 q) =ᶠ[𝓝 (0, 0)] 0
      rw [show (fun q : 𝕜 × 𝕜 ↦ s q.2 • dyForm 𝕜 q) = mkOneForm (fun _ ↦ 0) (fun q ↦ s q.2) by
        ext q v; simp [mkOneForm_apply]]
      filter_upwards [(hs.comp_of_eq analyticAt_snd rfl).eventually_analyticAt] with q hq
      change extDeriv (mkOneForm (fun _ ↦ 0) (fun q ↦ s q.2)) q = 0
      have hqd : DifferentiableAt 𝕜 (fun z : 𝕜 × 𝕜 ↦ s z.2) q := hq.differentiableAt
      rw [extDeriv_mkOneForm_eq_zero_iff (differentiableAt_const _) hqd]
      simp [partialX_def, partialY_def, deriv_const']
    · exact ⟨fun q ↦ (C * s q.2 + r q.1 / p q) / (1 - C),
        ((analyticAt_const.mul (hs.comp_of_eq analyticAt_snd rfl)).add
          ((hr.comp_of_eq analyticAt_fst rfl).div hp hp0)).div analyticAt_const h1C, rfl,
        (extDeriv_u2_eq_zero_iff_pde hp hp0 hC1 hr hs).mpr hpde⟩
    · exact ⟨fun q ↦ -(s q.2 + r q.1 / p q) / (1 - C),
        ((hs.comp_of_eq analyticAt_snd rfl).add
          ((hr.comp_of_eq analyticAt_fst rfl).div hp hp0)).neg.div analyticAt_const h1C, rfl,
        extDeriv_u3_eq_zero_of_pde hp hp0 hC1 hr hs hpde⟩
  · rw [Fin.sum_univ_four]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← Filter.Germ.coe_add, ← Filter.Germ.coe_add, ← Filter.Germ.coe_add]
    refine Filter.Germ.coe_eq.mpr ((hp.continuousAt.eventually_ne hp0).mono fun q hpq ↦ ?_)
    ext v; simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      dxForm_apply, dyForm_apply, mkOneForm_apply, Pi.neg_apply, smul_eq_mul]
    field_simp [hpq, h1C]; ring

/-- Canonical `𝕜`-linear equivalence between the abelian relation space of
`constCrossRatioWeb C p ...` and `constCrossRatioPDESpace C p`. -/
def constCrossRatioAbelianEquivPDE (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).abelianRelationSpace ≃ₗ[𝕜]
      constCrossRatioPDESpace C p := by
  let sx : Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) →ₗ[𝕜]
      Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 :=
    { toFun := fun γ ↦ γ.liftOn (fun ω ↦ (↑(fun x ↦ coeffX ω (x, 0)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜))
        fun _ _ h ↦ Filter.Germ.coe_eq.mpr <|
          ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h).mono
            fun _ hx ↦ by simp only [coeffX_def]; exact congrArg (· ![((1 : 𝕜), 0)]) hx
      map_add' := fun γ₁ γ₂ ↦ Filter.Germ.inductionOn₂ γ₁ γ₂ fun ω₁ ω₂ ↦ by
        rw [← Filter.Germ.coe_add]
        change (↑(fun x ↦ coeffX (ω₁ + ω₂) (x, 0)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) =
          ↑(fun x ↦ coeffX ω₁ (x, 0)) + ↑(fun x ↦ coeffX ω₂ (x, 0))
        rw [coeffX_add, ← Filter.Germ.coe_add]; rfl
      map_smul' := fun c γ ↦ Filter.Germ.inductionOn γ fun ω ↦ by
        rw [← Filter.Germ.coe_smul, RingHom.id_apply]
        change (↑(fun x ↦ coeffX (c • ω) (x, 0)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) =
          c • ↑(fun x ↦ coeffX ω (x, 0))
        rw [coeffX_smul, ← Filter.Germ.coe_smul]; rfl }
  let sy : Filter.Germ (𝓝 ((0 : 𝕜), (0 : 𝕜))) ((𝕜 × 𝕜) [⋀^Fin 1]→L[𝕜] 𝕜) →ₗ[𝕜]
      Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 :=
    { toFun := fun γ ↦ γ.liftOn (fun ω ↦ (↑(fun y ↦ coeffY ω (0, y)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜))
        fun _ _ h ↦ Filter.Germ.coe_eq.mpr <|
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually h).mono
            fun _ hy ↦ by simp only [coeffY_def]; exact congrArg (· ![(0, (1 : 𝕜))]) hy
      map_add' := fun γ₁ γ₂ ↦ Filter.Germ.inductionOn₂ γ₁ γ₂ fun ω₁ ω₂ ↦ by
        rw [← Filter.Germ.coe_add]
        change (↑(fun y ↦ coeffY (ω₁ + ω₂) (0, y)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) =
          ↑(fun y ↦ coeffY ω₁ (0, y)) + ↑(fun y ↦ coeffY ω₂ (0, y))
        rw [coeffY_add, ← Filter.Germ.coe_add]; rfl
      map_smul' := fun c γ ↦ Filter.Germ.inductionOn γ fun ω ↦ by
        rw [← Filter.Germ.coe_smul, RingHom.id_apply]
        change (↑(fun y ↦ coeffY (c • ω) (0, y)) : Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) =
          c • ↑(fun y ↦ coeffY ω (0, y))
        rw [coeffY_smul, ← Filter.Germ.coe_smul]; rfl }
  let φ : (constCrossRatioWeb C p hp hp0 hC0 hC1).abelianRelationSpace →ₗ[𝕜]
      constCrossRatioPDESpace C p :=
    { toFun := fun α ↦ ⟨(sx (α.1 0), sy (α.1 1)), by
        obtain ⟨r, s, hr, hs, hpde, h0, h1, -, -⟩ :=
          exists_pde_of_mem_abelianRelationSpace hp hp0 hC0 hC1 α.2
        exact ⟨r, s, hr, hs, Prod.ext
          (by rw [h0]; exact Filter.Germ.coe_eq.mpr (.of_forall fun x ↦ by simp [coeffX_def]))
          (by rw [h1]; exact Filter.Germ.coe_eq.mpr (.of_forall fun y ↦ by simp [coeffY_def])),
          hpde⟩⟩
      map_add' := fun α₁ α₂ ↦ Subtype.ext <| Prod.ext (map_add sx _ _) (map_add sy _ _)
      map_smul' := fun c α ↦ Subtype.ext <| Prod.ext (map_smul sx c _) (map_smul sy c _) }
  refine LinearEquiv.ofBijective φ ⟨fun α₁ α₂ hφ ↦ ?_, fun g ↦ ?_⟩
  · rw [← sub_eq_zero]; have h0 : φ (α₁ - α₂) = 0 := by rw [map_sub φ α₁ α₂, hφ, sub_self]
    obtain ⟨r, s, -, -, -, hα0, hα1, hα2, hα3⟩ :=
      exists_pde_of_mem_abelianRelationSpace hp hp0 hC0 hC1 (α₁ - α₂).2
    have hr0 : r =ᶠ[𝓝 0] 0 := by
      have hx : sx ((α₁ - α₂).1 0) = 0 := congrArg (Prod.fst ∘ Subtype.val) h0; rw [hα0] at hx
      exact (Filter.Germ.coe_eq.mp hx).mono fun _ hx' ↦ by simpa [coeffX_def] using hx'
    have hs0 : s =ᶠ[𝓝 0] 0 := by
      have hy : sy ((α₁ - α₂).1 1) = 0 := congrArg (Prod.snd ∘ Subtype.val) h0; rw [hα1] at hy
      exact (Filter.Germ.coe_eq.mp hy).mono fun _ hy' ↦ by simpa [coeffY_def] using hy'
    have tfst : Tendsto (Prod.fst : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_fst.continuousAt
    have tsnd : Tendsto (Prod.snd : 𝕜 × 𝕜 → 𝕜) (𝓝 (0, 0)) (𝓝 0) := continuous_snd.continuousAt
    have hr_fst := hr0.comp_tendsto tfst; have hs_snd := hs0.comp_tendsto tsnd
    apply Subtype.ext; ext i; fin_cases i
    · exact hα0.trans <| Filter.Germ.coe_eq.mpr <| hr_fst.mono fun q hq ↦ by
        change r q.1 = 0 at hq; ext v; simp [hq]
    · exact hα1.trans <| Filter.Germ.coe_eq.mpr <| hs_snd.mono fun q hq ↦ by
        change s q.2 = 0 at hq; ext v; simp [hq]
    · exact hα2.trans <| Filter.Germ.coe_eq.mpr <| (hr_fst.and hs_snd).mono fun q ⟨hrq, hsq⟩ ↦ by
        change r q.1 = 0 at hrq; change s q.2 = 0 at hsq; ext v; simp [hrq, hsq]
    · exact hα3.trans <| Filter.Germ.coe_eq.mpr <| (hr_fst.and hs_snd).mono fun q ⟨hrq, hsq⟩ ↦ by
        change r q.1 = 0 at hrq; change s q.2 = 0 at hsq; ext v; simp [hrq, hsq]
  · obtain ⟨r, s, hr, hs, hg, hpde⟩ := g.2
    refine ⟨⟨![↑(fun q ↦ r q.1 • dxForm 𝕜 q), ↑(fun q ↦ s q.2 • dyForm 𝕜 q),
      ↑(fun q ↦ ((C * s q.2 + r q.1 / p q) / (1 - C)) • mkOneForm (-p) (fun _ ↦ 1) q),
      ↑(fun q ↦ (-(s q.2 + r q.1 / p q) / (1 - C)) •
        mkOneForm (fun z ↦ -(C * p z)) (fun _ ↦ 1) q)],
      abelianRelation_of_isConstCrossRatioPDE hp hp0 hC0 hC1 hr hs hpde⟩, Subtype.ext ?_⟩
    rw [hg]; exact Prod.ext (Filter.Germ.coe_eq.mpr (.of_forall fun _ ↦ by simp [coeffX_def]))
      (Filter.Germ.coe_eq.mpr (.of_forall fun _ ↦ by simp [coeffY_def]))

/-- Scaling `(r, s) ↦ (r, (C / D) • s)` maps `IsConstCrossRatioPDE C p` to `D` when `D ≠ 0`. -/
theorem IsConstCrossRatioPDE.scale_snd {C D : 𝕜} {p : 𝕜 × 𝕜 → 𝕜} {r s : 𝕜 → 𝕜} (hD0 : D ≠ 0)
    (h : IsConstCrossRatioPDE C p r s) : IsConstCrossRatioPDE D p r ((C / D) • s) := by
  rw [isConstCrossRatioPDE_iff] at h ⊢; filter_upwards [h] with q hq
  simp only [Pi.smul_apply, deriv_const_smul_field, smul_eq_mul]
  calc deriv r q.1 * p q - r q.1 * partialX p q +
        D * (C / D * deriv s q.2 * p q ^ 3 + C / D * s q.2 * p q ^ 2 * partialY p q)
      = deriv r q.1 * p q - r q.1 * partialX p q +
          (D * (C / D)) * (deriv s q.2 * p q ^ 3 + s q.2 * p q ^ 2 * partialY p q) := by ring
    _ = 0 := by rw [mul_div_cancel₀ C hD0]; exact hq

/-- Linear equivalence `constCrossRatioPDESpace C p ≃ₗ[𝕜] constCrossRatioPDESpace D p` given by
`(r, s) ↦ (r, (C / D) • s)` for nonzero `C` and `D`. -/
def constCrossRatioPDESpaceEquiv {C D : 𝕜} (hC0 : C ≠ 0) (hD0 : D ≠ 0) (p : 𝕜 × 𝕜 → 𝕜) :
    constCrossRatioPDESpace C p ≃ₗ[𝕜] constCrossRatioPDESpace D p where
  toFun g := ⟨(g.1.1, (C / D) • g.1.2), by
    obtain ⟨r, s, hr, hs, hg, hpde⟩ := g.2
    exact ⟨r, (C / D) • s, hr, analyticAt_const.smul hs, by rw [hg]; rfl, hpde.scale_snd hD0⟩⟩
  invFun g := ⟨(g.1.1, (D / C) • g.1.2), by
    obtain ⟨r, s, hr, hs, hg, hpde⟩ := g.2
    exact ⟨r, (D / C) • s, hr, analyticAt_const.smul hs, by rw [hg]; rfl, hpde.scale_snd hC0⟩⟩
  map_add' g₁ g₂ := Subtype.ext <| Prod.ext rfl (smul_add (C / D) g₁.1.2 g₂.1.2)
  map_smul' c g := Subtype.ext <| Prod.ext rfl (smul_comm (C / D) c g.1.2)
  left_inv g := Subtype.ext <| Prod.ext rfl <| by
    dsimp only; rw [smul_smul, show D / C * (C / D) = 1 by field_simp [hC0, hD0], one_smul]
  right_inv g := Subtype.ext <| Prod.ext rfl <| by
    dsimp only; rw [smul_smul, show C / D * (D / C) = 1 by field_simp [hC0, hD0], one_smul]

@[simp, grind =] theorem constCrossRatioPDESpaceEquiv_apply_coe {C D : 𝕜} (hC0 : C ≠ 0)
    (hD0 : D ≠ 0) (p : 𝕜 × 𝕜 → 𝕜) (g : constCrossRatioPDESpace C p) :
    ((constCrossRatioPDESpaceEquiv hC0 hD0 p g : constCrossRatioPDESpace D p) :
      Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 × Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) = (g.1.1, (C / D) • g.1.2) := by rfl

@[simp, grind =] theorem constCrossRatioPDESpaceEquiv_symm_apply_coe {C D : 𝕜} (hC0 : C ≠ 0)
    (hD0 : D ≠ 0) (p : 𝕜 × 𝕜 → 𝕜) (g : constCrossRatioPDESpace D p) :
    (((constCrossRatioPDESpaceEquiv hC0 hD0 p).symm g : constCrossRatioPDESpace C p) :
      Filter.Germ (𝓝 (0 : 𝕜)) 𝕜 × Filter.Germ (𝓝 (0 : 𝕜)) 𝕜) = (g.1.1, (D / C) • g.1.2) := by rfl

/-- Canonical `𝕜`-linear equivalence between the abelian relation spaces of `W_C` and `W_D`. -/
def constCrossRatioAbelianRelationEquiv (C D : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0)
    (hC0 : C ≠ 0) (hC1 : C ≠ 1) (hD0 : D ≠ 0) (hD1 : D ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).abelianRelationSpace ≃ₗ[𝕜]
      (constCrossRatioWeb D p hp hp0 hD0 hD1).abelianRelationSpace :=
  (constCrossRatioAbelianEquivPDE C p hp hp0 hC0 hC1).trans <|
    (constCrossRatioPDESpaceEquiv hC0 hD0 p).trans
      (constCrossRatioAbelianEquivPDE D p hp hp0 hD0 hD1).symm

/-- The rank of `constCrossRatioWeb C p` equals `finrank 𝕜 (constCrossRatioPDESpace C p)`. -/
theorem rank_constCrossRatioWeb_eq_finrank_pde (C : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).rank =
      Module.finrank 𝕜 (constCrossRatioPDESpace C p) := by
  rw [rank_def, (constCrossRatioAbelianEquivPDE C p hp hp0 hC0 hC1).finrank_eq]

/-- Independence of the web rank of `W_C` from the constant cross-ratio `C ∉ {0, 1}`. -/
theorem rank_constCrossRatioWeb_eq (C D : 𝕜) (p : 𝕜 × 𝕜 → 𝕜)
    (hp : AnalyticAt 𝕜 p (0, 0)) (hp0 : p (0, 0) ≠ 0)
    (hC0 : C ≠ 0) (hC1 : C ≠ 1) (hD0 : D ≠ 0) (hD1 : D ≠ 1) :
    (constCrossRatioWeb C p hp hp0 hC0 hC1).rank =
      (constCrossRatioWeb D p hp hp0 hD0 hD1).rank := by
  rw [rank_def, rank_def,
    (constCrossRatioAbelianRelationEquiv C D p hp hp0 hC0 hC1 hD0 hD1).finrank_eq]
end ConstCrossRatioPDE

section Witnesses
/-- Planar 4-web `(dx, dy, dy - dx, dy - (2 + x) dx)` with non-constant cross-ratio `2 + x`. -/
def nonConstCrossRatioWeb (𝕜 : Type*) [RCLike 𝕜] : PlanarWeb 𝕜 4 where
  form := ![dxForm 𝕜, dyForm 𝕜, mkOneForm (fun _ ↦ -1) (fun _ ↦ 1),
    mkOneForm (fun q ↦ -(2 + q.1)) (fun _ ↦ 1)]
  analyticAt' i := by
    fin_cases i
    · rw [dxForm_def]; exact analyticAt_const
    · rw [dyForm_def]; exact analyticAt_const
    · exact analyticAt_mkOneForm analyticAt_const analyticAt_const
    · exact analyticAt_mkOneForm (analyticAt_const.add analyticAt_fst).neg analyticAt_const
  ne_zero' i := by
    fin_cases i <;> first
    | exact dxForm_ne_zero (0, 0)
    | exact dyForm_ne_zero (0, 0)
    | (intro h; exact (one_ne_zero (α := 𝕜)) <| by simpa using DFunLike.congr_fun h ![(0, (1 : 𝕜))])
  transverse' i j hij := by
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [det2_def]; norm_num
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma eq_affine_eventually_of_deriv_eq_const {f : 𝕜 → 𝕜} {m : 𝕜}
    (hf : AnalyticAt 𝕜 f 0) (hdf : deriv f =ᶠ[𝓝 0] fun _ ↦ m) :
    f =ᶠ[𝓝 0] fun z ↦ f 0 + m * z := by
  let F : 𝕜 → 𝕜 := fun z ↦ f z - (f 0 + m * z)
  have hF_an : AnalyticAt 𝕜 F 0 :=
    hf.sub (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hF_fd : fderiv 𝕜 F =ᶠ[𝓝 0] 0 := by
    filter_upwards [hf.eventually_analyticAt, hF_an.eventually_analyticAt, hdf] with z hfz hFz hdz
    apply ContinuousLinearMap.ext; intro t
    rw [congrArg (· t) hFz.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
    have hd0 : deriv F z = 0 := by
      have hd := (hfz.differentiableAt.hasDerivAt.sub
        (((hasDerivAt_id z).const_mul m).const_add (f 0))).deriv
      rw [show F = f - fun x ↦ f 0 + m * id x from rfl, hd, hdz, mul_one, sub_self]
    simp [hd0]
  exact (eq_const_eventually_of_fderiv_eq_zero hF_an hF_fd).mono fun z hz ↦ by
    dsimp only [F] at hz; linear_combination hz

/-- Analytic solutions `(r, s)` of `IsConstCrossRatioPDE C (fun _ ↦ 1) r s` (`C ≠ 0`) are locally
affine of the form `(r 0 + c x, s 0 - (c / C) y)`. -/
theorem isConstCrossRatioPDE_const_one_iff_affine {C : 𝕜} (hC0 : C ≠ 0) {r s : 𝕜 → 𝕜}
    (hr : AnalyticAt 𝕜 r 0) (hs : AnalyticAt 𝕜 s 0) :
    IsConstCrossRatioPDE C (fun _ ↦ 1) r s ↔
      ∃ c : 𝕜, r =ᶠ[𝓝 0] (fun x ↦ r 0 + c * x) ∧ s =ᶠ[𝓝 0] (fun y ↦ s 0 - (c / C) * y) := by
  refine ⟨fun hpde ↦ ?_, fun ⟨c, hr_eq, hs_eq⟩ ↦ ?_⟩
  · rw [isConstCrossRatioPDE_iff] at hpde
    have hpde' : ∀ᶠ q : 𝕜 × 𝕜 in 𝓝 ((0 : 𝕜), (0 : 𝕜)), deriv r q.1 + C * deriv s q.2 = 0 :=
      hpde.mono fun q hq ↦ by simpa [partialX_def, partialY_def, deriv_const'] using hq
    have hpde0 : deriv r 0 + C * deriv s 0 = 0 := hpde'.self_of_nhds
    let c : 𝕜 := deriv r 0
    have hdr_eq : deriv r =ᶠ[𝓝 0] fun _ ↦ c :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hpde').mono
        fun x hx ↦ by dsimp at hx; linear_combination hx - hpde0
    have hds_eq : deriv s =ᶠ[𝓝 0] fun _ ↦ -(c / C) :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hpde').mono
        fun y hy ↦ by dsimp at hy; field_simp [hC0]; linear_combination hy
    exact ⟨c, eq_affine_eventually_of_deriv_eq_const hr hdr_eq,
      (eq_affine_eventually_of_deriv_eq_const hs hds_eq).mono fun y hy ↦ by
        dsimp at hy; linear_combination hy⟩
  · refine IsConstCrossRatioPDE.congr .rfl hr_eq.symm hs_eq.symm (.of_forall fun q ↦ ?_)
    have hdr : deriv (fun x : 𝕜 ↦ r 0 + c * x) q.1 = c := by
      rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have hds : deriv (fun y : 𝕜 ↦ s 0 - (c / C) * y) q.2 = -(c / C) := by
      rw [deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    simp only [hdr, hds, partialX_def, partialY_def, deriv_const', Pi.zero_apply, mul_zero,
      sub_zero, add_zero, mul_one, one_pow]
    rw [mul_neg, mul_div_cancel₀ _ hC0, add_neg_cancel]

/-- Linear equivalence `constCrossRatioPDESpace C (fun _ ↦ 1) ≃ₗ[𝕜] (Fin 3 → 𝕜)`. -/
def constCrossRatioPDESpaceConstOneEquiv (C : 𝕜) (hC0 : C ≠ 0) :
    constCrossRatioPDESpace C (fun _ ↦ 1) ≃ₗ[𝕜] (Fin 3 → 𝕜) := by
  let φ : (Fin 3 → 𝕜) →ₗ[𝕜] constCrossRatioPDESpace C (fun _ ↦ 1) :=
    { toFun := fun v ↦ ⟨(↑(fun x : 𝕜 ↦ v 0 + v 2 * x), ↑(fun y : 𝕜 ↦ v 1 - (v 2 / C) * y)),
        ⟨fun x ↦ v 0 + v 2 * x, fun y ↦ v 1 - (v 2 / C) * y,
          analyticAt_const.add (analyticAt_const.mul analyticAt_id),
          analyticAt_const.sub (analyticAt_const.mul analyticAt_id), rfl,
          (isConstCrossRatioPDE_const_one_iff_affine hC0
            (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
            (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))).mpr
            ⟨v 2, .of_forall fun _ ↦ by simp, .of_forall fun _ ↦ by simp⟩⟩⟩
      map_add' := fun v w ↦ Subtype.ext <| Prod.ext
        (by dsimp only [Submodule.coe_add, Prod.fst_add, ← Filter.Germ.coe_add]
            exact Filter.Germ.coe_eq.mpr (.of_forall fun x ↦ by simp; ring))
        (by dsimp only [Submodule.coe_add, Prod.snd_add, ← Filter.Germ.coe_add]
            exact Filter.Germ.coe_eq.mpr (.of_forall fun y ↦ by simp [add_div]; ring))
      map_smul' := fun k v ↦ Subtype.ext <| Prod.ext
        (by dsimp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_fst, ← Filter.Germ.coe_smul]
            exact Filter.Germ.coe_eq.mpr (.of_forall fun x ↦ by simp; ring))
        (by dsimp only [RingHom.id_apply, Submodule.coe_smul, Prod.smul_snd, ← Filter.Germ.coe_smul]
            exact Filter.Germ.coe_eq.mpr (.of_forall fun y ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hC0])) }
  refine LinearEquiv.symm <| LinearEquiv.ofBijective φ ⟨fun v₁ v₂ hv ↦ ?_, fun g ↦ ?_⟩
  · rw [← sub_eq_zero]; have h0 : φ (v₁ - v₂) = 0 := by rw [LinearMap.map_sub, hv, sub_self]
    set d := v₁ - v₂
    have hr : (fun x : 𝕜 ↦ d 0 + d 2 * x) =ᶠ[𝓝 0] 0 :=
      Filter.Germ.coe_eq.mp (congrArg (Prod.fst ∘ Subtype.val) h0)
    have hs : (fun y : 𝕜 ↦ d 1 - (d 2 / C) * y) =ᶠ[𝓝 0] 0 :=
      Filter.Germ.coe_eq.mp (congrArg (Prod.snd ∘ Subtype.val) h0)
    have hd2 : d 2 = 0 := by
      have hd := hr.deriv_eq
      rwa [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
        deriv_zero] at hd
    ext i; fin_cases i
    · simpa using hr.self_of_nhds
    · simpa using hs.self_of_nhds
    · exact hd2
  · obtain ⟨r, s, hr, hs, hg, hpde⟩ := g.2
    obtain ⟨c, hr_lin, hs_lin⟩ := (isConstCrossRatioPDE_const_one_iff_affine hC0 hr hs).mp hpde
    exact ⟨![r 0, s 0, c], Subtype.ext <| hg ▸ Prod.ext
      (Filter.Germ.coe_eq.mpr hr_lin.symm) (Filter.Germ.coe_eq.mpr hs_lin.symm)⟩

/-- Positive witness: `(dx, dy, dy - dx, dy - C dx)` has rank `3` for every `C ∉ {0, 1}`. -/
theorem rank_constCrossRatioWeb_const_one (C : 𝕜) (hC0 : C ≠ 0) (hC1 : C ≠ 1)
    (hp : AnalyticAt 𝕜 (fun _ : 𝕜 × 𝕜 ↦ (1 : 𝕜)) (0, 0) := analyticAt_const)
    (hp0 : (fun _ : 𝕜 × 𝕜 ↦ (1 : 𝕜)) (0, 0) ≠ 0 := one_ne_zero) :
    (constCrossRatioWeb C (fun _ ↦ 1) hp hp0 hC0 hC1).rank = 3 := by
  rw [rank_constCrossRatioWeb_eq_finrank_pde,
    (constCrossRatioPDESpaceConstOneEquiv C hC0).finrank_eq, Module.finrank_fin_fun]

@[simp, grind =] theorem crossRatio_nonConstCrossRatioWeb (q : 𝕜 × 𝕜) :
    (nonConstCrossRatioWeb 𝕜).crossRatio q = 2 + q.1 := by
  rw [crossRatio_def]; change crossRatioForm (dxForm 𝕜 q) (dyForm 𝕜 q)
    (mkOneForm (fun _ ↦ -1) (fun _ ↦ 1) q) (mkOneForm (fun r ↦ -(2 + r.1)) (fun _ ↦ 1) q) = 2 + q.1
  rw [crossRatioForm_dxForm_dyForm_mkOneForm]; ring

/-- Negative witness: `nonConstCrossRatioWeb 𝕜` does not have constant cross-ratio for any `C`. -/
theorem not_hasConstCrossRatio_example (C : 𝕜) :
    ¬ (nonConstCrossRatioWeb 𝕜).HasConstCrossRatio C := by
  intro h
  have hsl : (fun x : 𝕜 ↦ (nonConstCrossRatioWeb 𝕜).crossRatio (x, 0)) =ᶠ[𝓝 0] fun _ ↦ C :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually h
  simp only [crossRatio_nonConstCrossRatioWeb] at hsl
  have hd := hsl.deriv_eq; rw [deriv_const_add, deriv_id'', deriv_const] at hd; exact one_ne_zero hd

theorem not_isHarmonic_nonConstCrossRatioWeb : ¬ (nonConstCrossRatioWeb 𝕜).IsHarmonic :=
  not_hasConstCrossRatio_example (-1)
end Witnesses

end PaperLib.PlanarWeb
