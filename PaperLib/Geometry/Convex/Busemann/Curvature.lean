module

public import PaperLib.Geometry.Convex.Busemann.Basic
public import PaperLib.Geometry.Euclidean.PlanarCurve

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Planar Busemann Curvature, Three-Point Limits, and Finsler Osculating Comparison

Planar Busemann curvature in `(EuclideanSpace ℝ (Fin 2), B)`, higher-order simplex-chord
factorizations in `EuclideanSpace ℝ (Fin d)`, and Busemann's comparison with Finsler's
osculating-ellipsoid curvature via the planar isoperimetrix.

## Main declarations

- **Planar Busemann curvature**: `busemannSignedCurvature`, `busemannCurvature`,
  `busemannCurvatureRadius`, Euclidean/submodule/affine comparison formulas, `GL(2)`,
  translation, and positive $C^2$ reparametrization invariance, unit-disk specialization.
- **Three-point & higher-order ratios**: `busemannThreePointRatio`, `busemannSecantSineRatio`,
  `busemannHigherCurvatureCoeff`, `busemannSimplexChordProduct`, `busemannSimplexChordRatio`,
  `busemannHigherSimplexCurvatureRatio`, `busemannHigherSimplexCurvatureRatio_eq_chordRatio_div`,
  `tendsto_busemannThreePointRatio`, `tendsto_busemannSecantSineRatio`.
- **Finsler osculating ellipsoid & Busemann's identity**: `finslerOsculatingEllipsoid`,
  `finslerOsculatingDet`, `isCenteredSymmetricConvexBody_finslerOsculatingEllipsoid`,
  `gauge_finslerOsculatingEllipsoid_sq`, `eq_fundamentalTensor_of_contact`,
  `eq_finslerOsculatingEllipsoid_of_contact`, `finslerCurvature`, `isoperimetrixDualPoint`,
  `isoperimetrixDualCurve`, `isoperimetrixDualPoint_mem_frontier`, `deriv_isoperimetrixDualCurve`,
  `busemannCurvature_isoperimetrixDualCurve`,
  `finslerCurvature_sq_eq_busemannCurvature_sq_div_isoperimetrix`.
- **Witnesses**: `busemannCurvature_circle_closedBall`, `busemannCurvature_circle_ellipticDiskTwo`.
-/

@[expose] public section

open Filter Metric Set Topology EuclideanGeometry FinslerGeometry
open PaperLib
open scoped Pointwise RealInnerProductSpace

namespace Convex

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private Euclidean and calculus helpers -/

private lemma fin2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]

private lemma fin2_inner_eq (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma fin2_decomp (u : E2) :
    u = u 0 • EuclideanSpace.single 0 (1 : ℝ) + u 1 • EuclideanSpace.single 1 (1 : ℝ) :=
  fin2_ext (by simp) (by simp)

private lemma planarCross_rot90_right (u v : E2) : planarCross u (rot90 v) = ⟪u, v⟫ := by
  rw [planarCross_antisymm, planarCross_eq_inner_rot90, rot90_rot90, inner_neg_left, neg_neg,
    real_inner_comm]

private lemma gauge_closedBall_fin2 (v : E2) : gauge (closedBall (0 : E2) 1) v = ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · rw [gauge_eq_busemannSigmaLine_mul_norm _ hv, busemannSigmaLine_closedBall_fin_two hv, one_mul]

private lemma gauge_image_cle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E ≃L[ℝ] F) (B : Set E) (x : E) :
    gauge (Φ '' B) (Φ x) = gauge B x := by
  have heq : {r : ℝ | 0 < r ∧ Φ x ∈ r • (Φ '' B)} = {r | 0 < r ∧ x ∈ r • B} := by
    ext r; simp only [mem_ofPred_eq, mem_smul_set, mem_image]
    exact ⟨fun ⟨hr, _, ⟨y, hy, rfl⟩, hxy⟩ ↦ ⟨hr, y, hy, Φ.injective (by simpa using hxy)⟩,
      fun ⟨hr, y, hy, hxy⟩ ↦ ⟨hr, Φ y, ⟨y, hy, rfl⟩, by rw [← map_smul, hxy]⟩⟩
  simp only [gauge, heq]

private lemma planarCross_map_cle (Φ : E2 ≃L[ℝ] E2) (u v : E2) :
    planarCross (Φ u) (Φ v) = LinearMap.det Φ.toLinearMap * planarCross u v := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb : ∀ k : Fin 2, b k = EuclideanSpace.single k (1 : ℝ) := fun k ↦
    fin2_ext (by fin_cases k <;> simp [b]) (by fin_cases k <;> simp [b])
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b Φ.toLinearMap i j = Φ (b j) i :=
    fun i j ↦ by simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_repr]
  have hdet : LinearMap.det Φ.toLinearMap =
      planarCross (Φ (EuclideanSpace.single 0 1)) (Φ (EuclideanSpace.single 1 1)) := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two, planarCross_def,
      hrep 0 0, hrep 1 1, hrep 0 1, hrep 1 0, hb 0, hb 1]; ring
  rw [hdet]; conv_lhs => rw [fin2_decomp u, fin2_decomp v]
  simp only [map_add, map_smul, planarCross_add_left, planarCross_add_right, planarCross_smul_left,
    planarCross_smul_right, planarCross_self, planarCross_antisymm (Φ (EuclideanSpace.single 1 1)),
    planarCross_def u v]; ring

private lemma eq_smul_of_planarCross_eq_zero {u v : E2} (hv : v ≠ 0) (hc0 : planarCross u v = 0) :
    ∃ c : ℝ, u = c • v := by
  rw [planarCross_def] at hc0
  rcases ne_or_eq (v 0) 0 with hv0 | hv0
  · exact ⟨u 0 / v 0, fin2_ext (by simp [div_mul_cancel₀ _ hv0]) <| by
      simp only [PiLp.smul_apply, smul_eq_mul]; field_simp [hv0]; linarith⟩
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (fin2_ext hv0 hv1)
    simp only [hv0, mul_zero, sub_zero] at hc0
    exact ⟨u 1 / v 1, fin2_ext (by simp [(mul_eq_zero.mp hc0).resolve_right hv1, hv0])
      (by simp [div_mul_cancel₀ _ hv1])⟩

private lemma hasDerivAt_planarCross {f g : ℝ → E2} {f' g' : E2} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ planarCross (f s) (g s))
      (planarCross f' (g t) + planarCross (f t) g') t := by
  have hr : HasDerivAt (fun s ↦ rot90CLM (f s)) (rot90CLM f') t :=
    rot90CLM.hasFDerivAt.comp_hasDerivAt t hf
  rw [show (fun s ↦ planarCross (f s) (g s)) = fun s ↦ ⟪rot90CLM (f s), g s⟫ from
    funext fun s ↦ by rw [planarCross_eq_inner_rot90, rot90CLM_apply]]
  convert hr.inner ℝ hg using 1; simp only [planarCross_eq_inner_rot90, rot90CLM_apply, add_comm]

/-! ### 1. Planar Busemann Curvature and Comparison Formulas -/

section PlanarBusemannCurvature

variable (B : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)

/-- Signed Busemann curvature $\chi^{\pm}_B(\gamma, t) = \sigma_B(\top) \,
(\gamma'(t) \times_2 \gamma''(t)) / \gamma_B(\gamma'(t))^3$ of a planar curve $\gamma$ at $t$. -/
noncomputable def busemannSignedCurvature : ℝ :=
  busemannSigmaTop B * planarCross (deriv γ t) (deriv (deriv γ) t) / (gauge B (deriv γ t)) ^ 3

theorem busemannSignedCurvature_def : busemannSignedCurvature B γ t =
    busemannSigmaTop B * planarCross (deriv γ t) (deriv (deriv γ) t) /
      (gauge B (deriv γ t)) ^ 3 := rfl

/-- Unsigned Busemann curvature $\chi_B(\gamma, t) = |\chi^{\pm}_B(\gamma, t)|$. -/
noncomputable def busemannCurvature : ℝ := |busemannSignedCurvature B γ t|

theorem busemannCurvature_def : busemannCurvature B γ t = |busemannSignedCurvature B γ t| := rfl

theorem busemannCurvature_nonneg : 0 ≤ busemannCurvature B γ t := abs_nonneg _

/-- Busemann curvature radius $r_B(\gamma, t) = \chi_B(\gamma, t)^{-1}$
(evaluating to $0$ when $\chi_B(\gamma, t) = 0$). -/
noncomputable def busemannCurvatureRadius : ℝ := (busemannCurvature B γ t)⁻¹

theorem busemannCurvatureRadius_def :
    busemannCurvatureRadius B γ t = (busemannCurvature B γ t)⁻¹ := rfl

theorem busemannCurvatureRadius_nonneg : 0 ≤ busemannCurvatureRadius B γ t :=
  inv_nonneg.mpr (busemannCurvature_nonneg B γ t)

/-- Product identity `r_B(γ, t) * χ_B(γ, t) = 1` when `busemannCurvature B γ t ≠ 0`. -/
theorem busemannCurvatureRadius_mul_busemannCurvature {B γ t} (hκ : busemannCurvature B γ t ≠ 0) :
    busemannCurvatureRadius B γ t * busemannCurvature B γ t = 1 := inv_mul_cancel₀ hκ

/-- **Signed Euclidean Curvature Comparison**:
$\chi^{\pm}_B(\gamma, t) = (\sigma_B(\top) / \sigma_B(\gamma'(t))^3) \, \kappa_E(\gamma, t)$. -/
theorem busemannSignedCurvature_eq_sigma_ratio_mul_euclidean {B γ t}
    (hB : IsCenteredSymmetricConvexBody B) (hreg : deriv γ t ≠ 0) :
    busemannSignedCurvature B γ t =
      (busemannSigmaTop B / (busemannSigmaLine B (deriv γ t)) ^ 3) * planarSignedCurvature γ t := by
  rw [busemannSignedCurvature_def, planarSignedCurvature_def,
    gauge_eq_busemannSigmaLine_mul_norm B hreg, mul_pow]
  field_simp [(busemannSigmaLine_pos hB hreg).ne', norm_ne_zero_iff.mpr hreg]

/-- **Unsigned Euclidean Curvature Comparison**:
$\chi_B(\gamma, t) = (\sigma_B(\top) / \sigma_B(\gamma'(t))^3) \, \chi_E(\gamma, t)$. -/
theorem busemannCurvature_eq_sigma_ratio_mul_euclidean {B γ t}
    (hB : IsCenteredSymmetricConvexBody B) (hreg : deriv γ t ≠ 0) :
    busemannCurvature B γ t =
      (busemannSigmaTop B / (busemannSigmaLine B (deriv γ t)) ^ 3) * planarCurvature γ t := by
  rw [busemannCurvature_def, busemannSignedCurvature_eq_sigma_ratio_mul_euclidean hB hreg,
    planarCurvature_def, abs_mul,
    abs_of_pos (div_pos (busemannSigmaTop_pos hB) (pow_pos (busemannSigmaLine_pos hB hreg) 3))]

/-- **Linear-Subspace Curvature Comparison**:
$\chi_B(\gamma, t) = (\sigma_B(\top) / \sigma_B(\mathbb{R} \gamma'(t))^3) \, \chi_E(\gamma, t)$. -/
theorem busemannCurvature_eq_sigmaSubmodule_ratio_mul_euclidean {B γ t}
    (hB : IsCenteredSymmetricConvexBody B) (hreg : deriv γ t ≠ 0) :
    busemannCurvature B γ t =
      (busemannSigmaSubmodule B ⊤ /
          (busemannSigmaSubmodule B (Submodule.span ℝ ({deriv γ t} : Set _))) ^ 3) *
        planarCurvature γ t := by
  rw [busemannSigmaSubmodule_top, busemannSigmaSubmodule_span_singleton hB hreg]
  exact busemannCurvature_eq_sigma_ratio_mul_euclidean hB hreg

/-- **Affine-Subspace Curvature Comparison**: in terms of $\top$ and the affine tangent line
$t_P = \mathrm{aff}\{\gamma(t), \gamma(t) + \gamma'(t)\}$. -/
theorem busemannCurvature_eq_sigmaAffine_ratio_mul_euclidean {B γ t}
    (hB : IsCenteredSymmetricConvexBody B) (hreg : deriv γ t ≠ 0) :
    busemannCurvature B γ t =
      (busemannSigmaAffine B (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) /
          (busemannSigmaAffine B (affineSpan ℝ ({γ t, γ t + deriv γ t} : Set _))) ^ 3) *
        planarCurvature γ t := by
  have hdir : (affineSpan ℝ ({γ t, γ t + deriv γ t} : Set E2)).direction =
      Submodule.span ℝ ({deriv γ t} : Set E2) := by
    rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub, sub_add_cancel_left]
    ext x; simp only [Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩, fun ⟨a, ha⟩ ↦ ⟨-a, by simpa using ha⟩⟩
  rw [busemannSigmaAffine_def, busemannSigmaAffine_def, AffineSubspace.direction_top, hdir]
  exact busemannCurvature_eq_sigmaSubmodule_ratio_mul_euclidean hB hreg

private lemma deriv_deriv_comp_cle (Φ : E2 ≃L[ℝ] E2) {γ : ℝ → E2} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) :
    deriv (Φ ∘ γ) t = Φ (deriv γ t) ∧ deriv (deriv (Φ ∘ γ)) t = Φ (deriv (deriv γ) t) := by
  have hd : ∀ {s}, DifferentiableAt ℝ γ s → deriv (Φ ∘ γ) s = Φ (deriv γ s) :=
    fun hs ↦ (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hs.hasDerivAt).deriv
  have hev : deriv (Φ ∘ γ) =ᶠ[𝓝 t] fun s ↦ Φ (deriv γ s) :=
    (hγ.eventually (by norm_num)).mono fun _ hs ↦ hd (hs.differentiableAt (by norm_num))
  refine ⟨hd (hγ.differentiableAt (by norm_num)), by rw [hev.deriv_eq]; exact
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).deriv⟩

/-- **Orientation-preserving `GL(2)` invariance of signed Busemann curvature**. -/
theorem busemannSignedCurvature_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hdet : 0 < LinearMap.det Φ.toLinearMap) (B) {γ t} (hγ : ContDiffAt ℝ 2 γ t) :
    busemannSignedCurvature (Φ '' B) (Φ ∘ γ) t = busemannSignedCurvature B γ t := by
  obtain ⟨hd1, hd2⟩ := deriv_deriv_comp_cle Φ hγ
  rw [busemannSignedCurvature_def, busemannSignedCurvature_def, hd1, hd2,
    busemannSigmaTop_image_continuousLinearEquiv, planarCross_map_cle,
    gauge_image_cle, abs_of_pos hdet]; field_simp [hdet.ne']

/-- **Full `GL(2)` invariance of unsigned Busemann curvature**. -/
theorem busemannCurvature_image_continuousLinearEquiv
    (Φ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (B) {γ t} (hγ : ContDiffAt ℝ 2 γ t) :
    busemannCurvature (Φ '' B) (Φ ∘ γ) t = busemannCurvature B γ t := by
  have hdet_ne : LinearMap.det Φ.toLinearMap ≠ 0 := by
    have h := congr_arg LinearMap.det (show Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id
      from LinearMap.ext fun x ↦ Φ.symm_apply_apply x)
    rw [LinearMap.det_comp, LinearMap.det_id] at h; exact right_ne_zero_of_mul_eq_one h
  obtain ⟨hd1, hd2⟩ := deriv_deriv_comp_cle Φ hγ
  rw [busemannCurvature_def, busemannCurvature_def, busemannSignedCurvature_def,
    busemannSignedCurvature_def, hd1, hd2, busemannSigmaTop_image_continuousLinearEquiv,
    planarCross_map_cle, gauge_image_cle, abs_div, abs_div, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_inv, abs_abs]; field_simp [abs_ne_zero.mpr hdet_ne]

/-- **Translation invariance** of signed Busemann curvature. -/
theorem busemannSignedCurvature_const_add (c : EuclideanSpace ℝ (Fin 2)) :
    busemannSignedCurvature B (fun s ↦ c + γ s) t = busemannSignedCurvature B γ t := by
  rw [busemannSignedCurvature_def, busemannSignedCurvature_def, deriv_const_add']

/-- **Translation invariance** of unsigned Busemann curvature. -/
theorem busemannCurvature_const_add (c : EuclideanSpace ℝ (Fin 2)) :
    busemannCurvature B (fun s ↦ c + γ s) t = busemannCurvature B γ t := by
  rw [busemannCurvature_def, busemannCurvature_def, busemannSignedCurvature_const_add]

/-- **Positive $C^2$ reparametrization invariance** of signed Busemann curvature. -/
theorem busemannSignedCurvature_comp_of_pos {B γ} (hB : IsCenteredSymmetricConvexBody B)
    {φ : ℝ → ℝ} {s : ℝ} (hφ : ContDiffAt ℝ 2 φ s) (hφ' : 0 < deriv φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) :
    busemannSignedCurvature B (γ ∘ φ) s = busemannSignedCurvature B γ (φ s) := by
  have hφ_has : HasDerivAt φ (deriv φ s) s := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hd1 : deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) :=
    ((hγ.differentiableAt (by norm_num)).hasDerivAt.scomp s hφ_has).deriv
  by_cases hreg : deriv γ (φ s) = 0
  · simp [busemannSignedCurvature_def, hd1, hreg]
  · have hreg' : deriv (γ ∘ φ) s ≠ 0 := hd1 ▸ smul_ne_zero hφ'.ne' hreg
    rw [busemannSignedCurvature_eq_sigma_ratio_mul_euclidean hB hreg',
      busemannSignedCurvature_eq_sigma_ratio_mul_euclidean hB hreg, hd1,
      busemannSigmaLine_smul hB hφ'.ne', planarSignedCurvature_comp_of_pos hφ_has hφ' hφ hγ]

/-- **Positive $C^2$ reparametrization invariance** of unsigned Busemann curvature. -/
theorem busemannCurvature_comp_of_pos {B γ} (hB : IsCenteredSymmetricConvexBody B)
    {φ : ℝ → ℝ} {s : ℝ} (hφ : ContDiffAt ℝ 2 φ s) (hφ' : 0 < deriv φ s)
    (hγ : ContDiffAt ℝ 2 γ (φ s)) :
    busemannCurvature B (γ ∘ φ) s = busemannCurvature B γ (φ s) := by
  rw [busemannCurvature_def, busemannCurvature_def,
    busemannSignedCurvature_comp_of_pos hB hφ hφ' hγ]

/-- **Euclidean unit-disk specialization** for signed Busemann curvature. -/
@[simp, grind =] theorem busemannSignedCurvature_closedBall_zero_one :
    busemannSignedCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) γ t =
      planarSignedCurvature γ t := by
  rw [busemannSignedCurvature_def, planarSignedCurvature_def,
    busemannSigmaTop_closedBall_zero_one, one_mul, gauge_closedBall_fin2]

/-- **Euclidean unit-disk specialization** for unsigned Busemann curvature. -/
@[simp, grind =] theorem busemannCurvature_closedBall_zero_one :
    busemannCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) γ t = planarCurvature γ t := by
  rw [busemannCurvature_def, planarCurvature_def, busemannSignedCurvature_closedBall_zero_one]

end PlanarBusemannCurvature

/-! ### 2. Three-Point Simplex, Higher-Order Factorization, and Secant-Sine Limits -/

section ThreePointAndHigherSimplex

/-- Planar three-point Busemann triangle-area / chord-product ratio
$4 \, \mathrm{area}_B(\Delta(p_0, p_1, p_2)) /
(\gamma_B(p_1 - p_0) \gamma_B(p_2 - p_1) \gamma_B(p_2 - p_0))$. -/
noncomputable def busemannThreePointRatio (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * busemannSimplexArea B p₀ p₁ p₂ /
    (gauge B (p₁ - p₀) * gauge B (p₂ - p₁) * gauge B (p₂ - p₀))

theorem busemannThreePointRatio_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : busemannThreePointRatio B p₀ p₁ p₂ =
    4 * busemannSimplexArea B p₀ p₁ p₂ /
      (gauge B (p₁ - p₀) * gauge B (p₂ - p₁) * gauge B (p₂ - p₀)) := rfl

/-- Planar Busemann secant-sine curvature quotient
$2 \, \mathrm{sm}_B(p_1 - p_0, p_2 - p_1) / \gamma_B(p_2 - p_0)$. -/
noncomputable def busemannSecantSineRatio (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * busemannSineVec B (p₁ - p₀) (p₂ - p₁) / gauge B (p₂ - p₀)

theorem busemannSecantSineRatio_def (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : busemannSecantSineRatio B p₀ p₁ p₂ =
    2 * busemannSineVec B (p₁ - p₀) (p₂ - p₁) / gauge B (p₂ - p₀) := rfl

private lemma planarCross_sub_eq (p₀ p₁ p₂ : E2) :
    planarCross (p₁ - p₀) (p₂ - p₀) = planarCross (p₁ - p₀) (p₂ - p₁) := by
  rw [show p₂ - p₀ = (p₂ - p₁) + (p₁ - p₀) by abel,
    planarCross_add_right, planarCross_self, add_zero]

/-- Exact algebraic equivalence between the three-point simplex ratio and the secant-sine ratio. -/
theorem busemannThreePointRatio_eq_busemannSecantSineRatio (B : Set (EuclideanSpace ℝ (Fin 2)))
    (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    busemannThreePointRatio B p₀ p₁ p₂ = busemannSecantSineRatio B p₀ p₁ p₂ := by
  rw [busemannThreePointRatio_def, busemannSecantSineRatio_def, busemannSimplexArea_def,
    busemannSineVec_def, busemannParallelogramArea_def, busemannParallelogramArea_def,
    planarCross_sub_eq, mul_div_assoc', div_div]; ring

/-- Factorial normalization constant $r! \prod_{i = 1}^r i!$ in Busemann's invariant $D_r$. -/
def busemannHigherCurvatureCoeff (r : ℕ) : ℕ :=
  r.factorial * ∏ i ∈ Finset.Icc 1 r, i.factorial

theorem busemannHigherCurvatureCoeff_def (r : ℕ) :
    busemannHigherCurvatureCoeff r = r.factorial * ∏ i ∈ Finset.Icc 1 r, i.factorial := rfl

@[simp, grind =] theorem busemannHigherCurvatureCoeff_zero :
    busemannHigherCurvatureCoeff 0 = 1 := rfl

@[simp, grind =] theorem busemannHigherCurvatureCoeff_one :
    busemannHigherCurvatureCoeff 1 = 1 := rfl

@[simp, grind =] theorem busemannHigherCurvatureCoeff_two :
    busemannHigherCurvatureCoeff 2 = 4 := rfl

section HigherSimplex

variable {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
  (T : ∀ k : ℕ, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) → ℝ)

/-- Product $\prod_{0 \le i < j \le r} \gamma_B(p_j - p_i)$ of all pairwise Minkowski chord
lengths of an $(r + 1)$-tuple $p_0, \dots, p_r \in \mathbb{R}^d$. -/
noncomputable def busemannSimplexChordProduct {r : ℕ}
    (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter (fun ij ↦ ij.1 < ij.2),
    gauge B (p ij.2 - p ij.1)

theorem busemannSimplexChordProduct_def {r : ℕ} (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) :
    busemannSimplexChordProduct B p =
      ∏ ij ∈ (Finset.univ : Finset (Fin (r + 1) × Fin (r + 1))).filter
        (fun ij ↦ ij.1 < ij.2), gauge B (p ij.2 - p ij.1) := rfl

@[simp, grind =] theorem busemannSimplexChordProduct_zero
    (p : Fin 1 → EuclideanSpace ℝ (Fin d)) : busemannSimplexChordProduct B p = 1 := by
  rw [busemannSimplexChordProduct_def]; convert Finset.prod_empty
  ext ⟨i, j⟩; simp [Fin.eq_zero i, Fin.eq_zero j]

/-- Pre-limit Busemann simplex-chord ratio $D_r(p) = c_r T_r(p) / \prod_{i < j} \gamma_B(p_j - p_i)$
parametrized by a simplex volume functional $T$ on $(r + 1)$-tuples in $\mathbb{R}^d$. -/
noncomputable def busemannSimplexChordRatio {r : ℕ}
    (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (busemannHigherCurvatureCoeff r : ℝ) * T r p / busemannSimplexChordProduct B p

theorem busemannSimplexChordRatio_def {r : ℕ} (p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)) :
    busemannSimplexChordRatio B T p =
      (busemannHigherCurvatureCoeff r : ℝ) * T r p / busemannSimplexChordProduct B p := rfl

/-- Pre-limit Busemann $(r - 1)$-th simplex curvature ratio ($r = m + 2 \ge 2$). -/
noncomputable def busemannHigherSimplexCurvatureRatio {m : ℕ}
    (p : Fin (m + 3) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) - 1)) *
    (gauge B (p (Fin.last (m + 2)) - p 0))⁻¹ *
    (T (m + 2) p * T m (fun i : Fin (m + 1) ↦ p i.castSucc.succ) /
      (T (m + 1) (fun i : Fin (m + 2) ↦ p i.castSucc) *
        T (m + 1) (fun i : Fin (m + 2) ↦ p i.succ)))

theorem busemannHigherSimplexCurvatureRatio_def {m : ℕ}
    (p : Fin (m + 3) → EuclideanSpace ℝ (Fin d)) : busemannHigherSimplexCurvatureRatio B T p =
    (((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) - 1)) *
      (gauge B (p (Fin.last (m + 2)) - p 0))⁻¹ *
      (T (m + 2) p * T m (fun i : Fin (m + 1) ↦ p i.castSucc.succ) /
        (T (m + 1) (fun i : Fin (m + 2) ↦ p i.castSucc) *
          T (m + 1) (fun i : Fin (m + 2) ↦ p i.succ))) := rfl

private lemma busemannSimplexChordProduct_ne_zero {r : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsCenteredSymmetricConvexBody B) {p : Fin (r + 1) → EuclideanSpace ℝ (Fin d)}
    (hp : Pairwise fun i j ↦ p i ≠ p j) : busemannSimplexChordProduct B p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun ⟨_, _⟩ hab ↦
    (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr (hp (Finset.mem_filter.mp hab).2.ne'))).ne'

private lemma busemannSimplexChordProduct_comp {k n : ℕ}
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {e : Fin (k + 1) → Fin (n + 1)}
    (he : StrictMono e) (S : Finset (Fin (n + 1) × Fin (n + 1)))
    (hS : ∀ ij, ij ∈ S ↔ ij.1 < ij.2 ∧ ij.1 ∈ Set.range e ∧ ij.2 ∈ Set.range e) :
    ∏ ij ∈ S, gauge B (p ij.2 - p ij.1) =
      busemannSimplexChordProduct B (fun i ↦ p (e i)) := by
  symm; rw [busemannSimplexChordProduct_def]
  refine Finset.prod_bij (fun ab _ ↦ (e ab.1, e ab.2))
    (fun ab h ↦ (hS _).mpr ⟨he (Finset.mem_filter.mp h).2, ⟨ab.1, rfl⟩, ⟨ab.2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ Prod.ext (he.injective (Prod.mk.inj h).1) (he.injective (Prod.mk.inj h).2))
    (fun ij h ↦ let ⟨hlt, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (hS ij).mp h
      ⟨(a, b), by simpa [← ha, ← hb] using he.lt_iff_lt.mp (ha ▸ hb ▸ hlt), Prod.ext ha hb⟩)
    fun _ _ ↦ rfl

/-- **Higher-Order Simplex-Chord Algebraic Factorization**: for every $r = m + 2 \ge 2$, any
centered symmetric convex body $B \subseteq \mathbb{R}^d$, any simplex volume functional $T$, and
any pairwise distinct $(r + 1)$-tuple $p_0, \dots, p_r \in \mathbb{R}^d$,
$\chi_{r - 1} = D_r D_{r - 2} / (D_{r - 1} D_{r - 1}^*)$. -/
theorem busemannHigherSimplexCurvatureRatio_eq_chordRatio_div {m : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsCenteredSymmetricConvexBody B)
    {p : Fin (m + 3) → EuclideanSpace ℝ (Fin d)} (hp : Pairwise fun i j ↦ p i ≠ p j) :
    busemannHigherSimplexCurvatureRatio B T p =
      busemannSimplexChordRatio B T p *
        busemannSimplexChordRatio B T (fun i : Fin (m + 1) ↦ p i.castSucc.succ) /
        (busemannSimplexChordRatio B T (fun i : Fin (m + 2) ↦ p i.castSucc) *
          busemannSimplexChordRatio B T (fun i : Fin (m + 2) ↦ p i.succ)) := by
  let U := (Finset.univ : Finset (Fin (m + 3) × Fin (m + 3))).filter (fun ij ↦ ij.1 < ij.2)
  let S_L := U.filter (fun ij ↦ ij.2 ≠ Fin.last (m + 2))
  let S_R := U.filter (fun ij ↦ ij.1 ≠ 0)
  have hprod_ui := Finset.prod_union_inter (s₁ := S_L) (s₂ := S_R)
    (f := fun ij ↦ gauge B (p ij.2 - p ij.1))
  rw [show S_L ∪ S_R = U.erase (0, Fin.last (m + 2)) by
    ext ⟨i, j⟩; simp only [S_L, S_R, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, ne_eq, Prod.mk.injEq, not_and_or]; tauto] at hprod_ui
  have hprod_U : busemannSimplexChordProduct B p = gauge B (p (Fin.last (m + 2)) - p 0) *
      ∏ ij ∈ U.erase (0, Fin.last (m + 2)), gauge B (p ij.2 - p ij.1) :=
    (Finset.mul_prod_erase U (fun ij ↦ gauge B (p ij.2 - p ij.1))
      (a := (0, Fin.last (m + 2))) (by simp [U, Fin.last_pos])).symm
  have hrc : ∀ x : Fin (m + 3),
      x ∈ Set.range (Fin.castSucc : Fin (m + 2) → _) ↔ x ≠ Fin.last (m + 2) := fun x ↦
    ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.castSucc_ne_last, fun hx ↦ Fin.eq_castSucc_of_ne_last hx⟩
  have hrs : ∀ x : Fin (m + 3),
      x ∈ Set.range (Fin.succ : Fin (m + 2) → _) ↔ x ≠ 0 := fun x ↦
    ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.succ_ne_zero,
      fun hx ↦ let ⟨a, ha⟩ := Fin.eq_succ_of_ne_zero hx; ⟨a, ha.symm⟩⟩
  have hrm : ∀ x : Fin (m + 3),
      x ∈ Set.range ((Fin.succ : Fin (m + 2) → _) ∘ Fin.castSucc) ↔
        x ≠ 0 ∧ x ≠ Fin.last (m + 2) := fun x ↦
    ⟨fun ⟨a, ha⟩ ↦ ha ▸ ⟨Fin.succ_ne_zero _, fun h ↦ a.castSucc_ne_last
        (Fin.succ_injective _ (h.trans (Fin.succ_last (m + 1)).symm))⟩,
     fun ⟨h0, hl⟩ ↦ let ⟨y, hy⟩ := Fin.eq_succ_of_ne_zero h0
      let ⟨a, ha⟩ := Fin.eq_castSucc_of_ne_last (x := y)
        (fun h ↦ hl (hy.trans (by rw [h, Fin.succ_last])))
      ⟨a, by simp [ha, hy]⟩⟩
  rw [busemannSimplexChordProduct_comp B p Fin.strictMono_castSucc S_L (fun ⟨i, j⟩ ↦ by
        simp only [S_L, U, Finset.mem_filter, Finset.mem_univ, true_and, hrc]
        exact ⟨fun ⟨h, hj⟩ ↦ ⟨h, ne_of_lt (h.trans_le (Fin.le_last _)), hj⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩),
      busemannSimplexChordProduct_comp B p Fin.strictMono_succ S_R (fun ⟨i, j⟩ ↦ by
        simp only [S_R, U, Finset.mem_filter, Finset.mem_univ, true_and, hrs]
        exact ⟨fun ⟨h, hi⟩ ↦ ⟨h, hi, ne_of_gt ((Fin.pos_iff_ne_zero.mpr hi).trans h)⟩,
          fun h ↦ ⟨h.1, h.2.1⟩⟩),
      busemannSimplexChordProduct_comp B p (Fin.strictMono_succ.comp Fin.strictMono_castSucc)
        (S_L ∩ S_R) (fun ⟨i, j⟩ ↦ by
          simp only [S_L, S_R, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
            true_and, hrm]
          exact ⟨fun ⟨⟨h, hj⟩, _, hi⟩ ↦ ⟨h, ⟨hi, ne_of_lt (h.trans_le (Fin.le_last _))⟩,
              ⟨ne_of_gt ((Fin.pos_iff_ne_zero.mpr hi).trans h), hj⟩⟩,
            fun ⟨h, hi, hj⟩ ↦ ⟨⟨h, hj.2⟩, ⟨h, hi.1⟩⟩⟩)] at hprod_ui
  have hcoeff : (busemannHigherCurvatureCoeff (m + 2) : ℝ) * busemannHigherCurvatureCoeff m /
      ((busemannHigherCurvatureCoeff (m + 1) : ℝ) * busemannHigherCurvatureCoeff (m + 1)) =
      ((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) - 1) := by
    rw [busemannHigherCurvatureCoeff_def, busemannHigherCurvatureCoeff_def,
      busemannHigherCurvatureCoeff_def, Finset.prod_Icc_succ_top (Nat.succ_pos (m + 1)),
      Finset.prod_Icc_succ_top (Nat.succ_pos m)]; push_cast
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast
    field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ Nat.cast_ne_zero.mpr x.factorial_ne_zero :
        (∏ x ∈ Finset.Icc 1 m, (x.factorial : ℝ)) ≠ 0),
      (by linarith : ((m : ℝ) + 2 - 1) ≠ 0), (by positivity : ((m : ℝ) + 1) ≠ 0)]; ring
  have hSL_ne := busemannSimplexChordProduct_ne_zero hB fun _ _ h ↦
    hp ((Fin.castSucc_injective _).ne h)
  have hSR_ne := busemannSimplexChordProduct_ne_zero hB fun _ _ h ↦ hp ((Fin.succ_injective _).ne h)
  have hinter_ne : busemannSimplexChordProduct B (fun i : Fin (m + 1) ↦ p i.castSucc.succ) ≠ 0 :=
    fun h0 ↦ mul_ne_zero hSL_ne hSR_ne (by
      rw [← hprod_ui]; dsimp only [Function.comp_apply]; rw [h0, mul_zero])
  rw [busemannHigherSimplexCurvatureRatio_def, busemannSimplexChordRatio_def,
    busemannSimplexChordRatio_def, busemannSimplexChordRatio_def, busemannSimplexChordRatio_def,
    ← hcoeff, hprod_U, eq_div_of_mul_eq hinter_ne hprod_ui]
  field_simp [(Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)) :
      (busemannHigherCurvatureCoeff (m + 1) : ℝ) ≠ 0),
    (hB.pos_gauge_of_ne_zero (sub_ne_zero.mpr (hp (Fin.last_pos (n := m + 1)).ne'))).ne',
    (fun h0 ↦ busemannSimplexChordProduct_ne_zero hB hp (by rw [hprod_U, h0, mul_zero]) :
      (∏ ij ∈ U.erase (0, Fin.last (m + 2)), gauge B (p ij.2 - p ij.1)) ≠ 0),
    hSL_ne, hSR_ne, hinter_ne]
end HigherSimplex

private lemma tendsto_secant_quotient {γ : ℝ → E2} {t₀ : ℝ} (hγ : ContDiffAt ℝ 2 γ t₀) :
    Tendsto (fun p : ℝ × ℝ ↦ (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ p.2}] (t₀, t₀)) (𝓝 (deriv γ t₀)) := by
  have hstrict := hasStrictFDerivAt_iff_isLittleO.mp (hγ.hasStrictDerivAt_deriv (by norm_num))
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_nhdsWithin_iff]
  filter_upwards [((continuous_snd.prodMk continuous_fst).continuousAt (x := (t₀, t₀))).eventually
    (by simpa [Real.norm_eq_abs] using hstrict.bound (half_pos hε))] with p hp hne
  have hsub : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [dist_eq_norm, show (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1) - deriv γ t₀ =
      (p.2 - p.1)⁻¹ • (γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀) by
    symm; rw [smul_sub, smul_smul, inv_mul_cancel₀ hsub, one_smul],
    norm_smul, norm_inv, Real.norm_eq_abs]
  calc |p.2 - p.1|⁻¹ * ‖γ p.2 - γ p.1 - (p.2 - p.1) • deriv γ t₀‖
      ≤ |p.2 - p.1|⁻¹ * ((ε / 2) * |p.2 - p.1|) := by gcongr
    _ = ε / 2 := by field_simp [abs_ne_zero.mpr hsub]
    _ < ε := half_lt_self hε

/-- **Three-Point Busemann Simplex Curvature Limit**: for a centered symmetric convex body
$B \subseteq \mathbb{R}^2$ and a regular $C^2$ curve $\gamma$ at $t_0$,
`busemannThreePointRatio B (γ t₁) (γ t₂) (γ t₃)` converges to `busemannCurvature B γ t₀`
as `(t₁, t₂, t₃) → (t₀, t₀, t₀)` along pairwise distinct triples. -/
theorem tendsto_busemannThreePointRatio {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hreg : deriv γ t₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦ busemannThreePointRatio B (γ p.1) (γ p.2.1) (γ p.2.2))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}]
        (t₀, t₀, t₀)) (𝓝 (busemannCurvature B γ t₀)) := by
  set S : Set (ℝ × ℝ × ℝ) := {p | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}
  set L := 𝓝[S] (t₀, t₀, t₀); let Q (a b : ℝ) : E2 := (b - a)⁻¹ • (γ b - γ a)
  have hpair : ∀ (pr : ℝ × ℝ × ℝ → ℝ × ℝ), Continuous pr → pr (t₀, t₀, t₀) = (t₀, t₀) →
      (∀ p ∈ S, (pr p).1 ≠ (pr p).2) →
      Tendsto (fun p : ℝ × ℝ × ℝ ↦ Q (pr p).1 (pr p).2) L (𝓝 (deriv γ t₀)) :=
    fun pr hpr hpr0 hne ↦ (tendsto_secant_quotient hγ).comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within pr
        ((hpr0 ▸ hpr.continuousAt.tendsto).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall hne)
  have hQ12 := hpair (fun p ↦ (p.1, p.2.1)) (by fun_prop) rfl (fun _ hp ↦ hp.1)
  have hQ23 := hpair (fun p ↦ (p.2.1, p.2.2)) (by fun_prop) rfl (fun _ hp ↦ hp.2.1)
  have hQ13 := hpair (fun p ↦ (p.1, p.2.2)) (by fun_prop) rfl (fun _ hp ↦ hp.2.2)
  have hσ : ContinuousAt (busemannSigmaLine B) (deriv γ t₀) :=
    (show Continuous (gauge B) by
      let e := (MinkowskiNormedSpace.continuousLinearEquiv B hB).symm
      rw [show gauge B = fun x ↦ ‖e x‖ from funext fun x ↦
        (MinkowskiNormedSpace.norm_eq_gauge (e x)).symm]
      exact continuous_norm.comp e.continuous).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hreg)
  have hmul := ((tendsto_const_nhds (x := busemannSigmaTop B)).div
    (show Tendsto (fun p : ℝ × ℝ × ℝ ↦ busemannSigmaLine B (Q p.1 p.2.1) *
          busemannSigmaLine B (Q p.2.1 p.2.2) * busemannSigmaLine B (Q p.1 p.2.2))
        L (𝓝 ((busemannSigmaLine B (deriv γ t₀)) ^ 3)) by
      simpa only [pow_three, mul_assoc, Function.comp_def] using
        ((hσ.tendsto.comp hQ12).mul (hσ.tendsto.comp hQ23)).mul (hσ.tendsto.comp hQ13))
    (pow_ne_zero 3 (busemannSigmaLine_pos hB hreg).ne')).mul (tendsto_threePoint_curvature hγ hreg)
  rw [← busemannCurvature_eq_sigma_ratio_mul_euclidean hB hreg] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hQ12.eventually (isOpen_ne.mem_nhds hreg),
    hQ23.eventually (isOpen_ne.mem_nhds hreg), hQ13.eventually (isOpen_ne.mem_nhds hreg)]
    with p ⟨h₁₂, h₂₃, h₁₃⟩ hq12 hq23 hq13
  have hd : ∀ {a b}, Q a b ≠ 0 → γ b - γ a ≠ 0 := fun h h0 ↦ h (by simp [Q, h0])
  have hd12 := hd hq12; have hd23 := hd hq23; have hd13 := hd hq13
  have hs : ∀ {a b}, a ≠ b → busemannSigmaLine B (Q a b) = busemannSigmaLine B (γ b - γ a) :=
    fun h ↦ busemannSigmaLine_smul hB (inv_ne_zero (sub_ne_zero.mpr h.symm)) _
  dsimp only [Pi.div_apply]
  rw [busemannThreePointRatio_def, busemannSimplexArea_def, busemannParallelogramArea_def,
    planarCross_sub_eq, hs h₁₂, hs h₂₃, hs h₁₃, gauge_eq_busemannSigmaLine_mul_norm B hd12,
    gauge_eq_busemannSigmaLine_mul_norm B hd23, gauge_eq_busemannSigmaLine_mul_norm B hd13]
  field_simp [(busemannSigmaLine_pos hB hd12).ne', (busemannSigmaLine_pos hB hd23).ne',
    (busemannSigmaLine_pos hB hd13).ne', norm_ne_zero_iff.mpr hd12,
    norm_ne_zero_iff.mpr hd23, norm_ne_zero_iff.mpr hd13]; ring

/-- **Secant-Sine Busemann Curvature Limit**:
$2 \, \mathrm{sm}_B(\gamma(t_2) - \gamma(t_1), \gamma(t_3) - \gamma(t_2)) /
\gamma_B(\gamma(t_3) - \gamma(t_1)) \to \chi_B(\gamma, t_0)$ along pairwise distinct triples. -/
theorem tendsto_busemannSecantSineRatio {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : IsCenteredSymmetricConvexBody B) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t₀) (hreg : deriv γ t₀ ≠ 0) :
    Tendsto (fun p : ℝ × ℝ × ℝ ↦
        2 * busemannSineVec B (γ p.2.1 - γ p.1) (γ p.2.2 - γ p.2.1) /
          gauge B (γ p.2.2 - γ p.1))
      (𝓝[{p : ℝ × ℝ × ℝ | p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2}]
        (t₀, t₀, t₀)) (𝓝 (busemannCurvature B γ t₀)) :=
  (tendsto_busemannThreePointRatio hB hγ hreg).congr fun p ↦
    busemannThreePointRatio_eq_busemannSecantSineRatio B (γ p.1) (γ p.2.1) (γ p.2.2)

end ThreePointAndHigherSimplex

/-! ### 3. Finsler Osculating Ellipsoid, Isoperimetrix Dual Map, and Busemann's Identity -/

section FinslerOsculatingAndIsoperimetrix

private lemma isPosHomogeneousOn_halfSq_gauge {B : Set E2} (hB : IsCenteredSymmetricConvexBody B) :
    LorentzFinsler.IsPosHomogeneousOn 2 Set.univ (halfSq (gauge B)) := fun x _ t ht ↦ by
  rw [halfSq_apply, halfSq_apply, hB.gauge_smul, abs_of_pos ht, Real.rpow_two, smul_eq_mul,
    mul_pow]; ring

private lemma fderiv_halfSq_gauge_self {B : Set E2} (hB : IsCenteredSymmetricConvexBody B)
    {x : E2} (hdiff : DifferentiableAt ℝ (halfSq (gauge B)) x) :
    fderiv ℝ (halfSq (gauge B)) x x = gauge B x ^ 2 := by
  rw [(isPosHomogeneousOn_halfSq_gauge hB).fderiv_apply_self_real (Set.mem_univ x) hdiff,
    two_mul_halfSq]

private lemma fundamentalTensor_gauge_self_left {B : Set E2} (hB : IsCenteredSymmetricConvexBody B)
    {q : E2} (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q) (v : E2) :
    fundamentalTensor (gauge B) q q v = fderiv ℝ (halfSq (gauge B)) q v := by
  obtain ⟨U, hU, hG_on⟩ := hG.contDiffOn (m := 2) le_rfl (by simp)
  have hhom := isPosHomogeneousOn_halfSq_gauge hB
  refine LorentzFinsler.fundamentalTensor_apply_self_left_apply
    (C := {x | ∃ t > 0, t • x ∈ interior U})
    (by
      rw [show {x : E2 | ∃ t : ℝ, t > 0 ∧ t • x ∈ interior U} =
        ⋃ (t : {t : ℝ // 0 < t}), (fun x : E2 ↦ t.1 • x) ⁻¹' interior U by ext x; simp]
      exact isOpen_iUnion fun t ↦ isOpen_interior.preimage (continuous_const_smul t.1))
    (fun x ⟨t, ht, htx⟩ s hs ↦ ⟨t * s⁻¹, mul_pos ht (inv_pos.mpr hs), by
      rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]⟩)
    (fun x ⟨t, ht, htx⟩ ↦ (((contDiffAt_const (c := (t ^ 2)⁻¹)).mul
      ((hG_on.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds htx)
        interior_subset)).comp x (contDiffAt_id.const_smul t))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by
        change halfSq (gauge B) y = (t ^ 2)⁻¹ * halfSq (gauge B) (t • y)
        rw [show halfSq (gauge B) (t • y) = t ^ 2 * halfSq (gauge B) y by
          simpa [Real.rpow_two, smul_eq_mul] using hhom (Set.mem_univ y) ht,
          inv_mul_cancel_left₀ (pow_ne_zero 2 ht.ne')])).contDiffWithinAt)
    (hhom.mono (subset_univ _)) ⟨1, one_pos, by simpa using mem_interior_iff_mem_nhds.mpr hU⟩ v

private lemma fundamentalTensor_gauge_self_self {B : Set E2} (hB : IsCenteredSymmetricConvexBody B)
    {q : E2} (hq : q ∈ frontier B) (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q) :
    fundamentalTensor (gauge B) q q q = 1 := by
  rw [fundamentalTensor_gauge_self_left hB hG,
    fderiv_halfSq_gauge_self hB (hG.differentiableAt (by norm_num)),
    hB.mem_frontier_iff_gauge_eq_one.mp hq, one_pow]

private lemma inner_gradient_halfSq_left (B : Set E2) (x v : E2) :
    ⟪gradient (halfSq (gauge B)) x, v⟫ = fderiv ℝ (halfSq (gauge B)) x v := by
  have h := DFunLike.congr_fun (toDual_gradient (𝕜 := ℝ) (f := halfSq (gauge B)) (x := x)) v
  rwa [InnerProductSpace.toDual_apply_apply] at h

private lemma inner_gradient_halfSq_deriv_frontier_eq_zero {B : Set E2}
    (hB : IsCenteredSymmetricConvexBody B) {c : ℝ → E2} {s₀ : ℝ}
    (hc_front : ∀ᶠ s in 𝓝 s₀, c s ∈ frontier B) (hc_diff : DifferentiableAt ℝ c s₀)
    (hG_diff : DifferentiableAt ℝ (halfSq (gauge B)) (c s₀)) :
    ⟪gradient (halfSq (gauge B)) (c s₀), deriv c s₀⟫ = 0 := by
  rw [inner_gradient_halfSq_left]
  exact (hG_diff.hasFDerivAt.comp_hasDerivAt s₀ hc_diff.hasDerivAt).unique
    ((hasDerivAt_const s₀ (2⁻¹ : ℝ)).congr_of_eventuallyEq <| hc_front.mono fun _ hs ↦ by
      dsimp only [Function.comp_apply]
      rw [halfSq_apply, hB.mem_frontier_iff_gauge_eq_one.mp hs, one_pow, mul_one])

section OsculatingDefs
variable (B : Set (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2))
/-- The **Finsler osculating ellipsoid** $\{x \in \mathbb{R}^2 \mid g_{B, q}(x, x) \le 1\}$ at
$q$, where $g_{B, q}$ is `FinslerGeometry.fundamentalTensor (gauge B) q`. -/
def finslerOsculatingEllipsoid : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | fundamentalTensor (gauge B) q x x ≤ 1}

theorem finslerOsculatingEllipsoid_def : finslerOsculatingEllipsoid B q =
    {x : EuclideanSpace ℝ (Fin 2) | fundamentalTensor (gauge B) q x x ≤ 1} := rfl

@[simp, grind =] theorem mem_finslerOsculatingEllipsoid_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ finslerOsculatingEllipsoid B q ↔ fundamentalTensor (gauge B) q x x ≤ 1 := Iff.rfl

/-- Determinant $\det(g_{B, q})$ of the osculating fundamental tensor in the standard basis. -/
noncomputable def finslerOsculatingDet : ℝ := (fundamentalMatrix (gauge B) q).det

theorem finslerOsculatingDet_def :
    finslerOsculatingDet B q = (fundamentalMatrix (gauge B) q).det := rfl

/-- The **Legendre–isoperimetrix dual boundary map**
$\bar{p}_B(q) = \sigma_B(\top)^{-1} J(\nabla (\frac{1}{2} \gamma_B^2)(q))$. -/
noncomputable def isoperimetrixDualPoint : EuclideanSpace ℝ (Fin 2) :=
  (busemannSigmaTop B)⁻¹ • rot90 (gradient (halfSq (gauge B)) q)

theorem isoperimetrixDualPoint_def : isoperimetrixDualPoint B q =
    (busemannSigmaTop B)⁻¹ • rot90 (gradient (halfSq (gauge B)) q) := rfl

/-- The dual boundary curve `s ↦ isoperimetrixDualPoint B (c s)` on $\partial T_B$. -/
noncomputable def isoperimetrixDualCurve (c : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) := isoperimetrixDualPoint B (c s)

theorem isoperimetrixDualCurve_def (c : ℝ → EuclideanSpace ℝ (Fin 2)) :
    isoperimetrixDualCurve B c = fun s ↦ isoperimetrixDualPoint B (c s) := rfl

@[simp, grind =] theorem isoperimetrixDualCurve_apply (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (s : ℝ) : isoperimetrixDualCurve B c s = isoperimetrixDualPoint B (c s) := rfl

/-- **Finsler Curvature** $\chi^f_B(\gamma, t)$ of a planar curve $\gamma$ at $t$: Euclidean
curvature of $\gamma$ with respect to the osculating inner product
`FinslerGeometry.fundamentalTensor (gauge B) q'` at $q' = \gamma_B(\gamma'(t))^{-1} \gamma'(t)$. -/
noncomputable def finslerCurvature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  let g := fundamentalTensor (gauge B) ((gauge B (deriv γ t))⁻¹ • deriv γ t)
  Real.sqrt (g (deriv γ t) (deriv γ t) * g (deriv (deriv γ) t) (deriv (deriv γ) t) -
      g (deriv γ t) (deriv (deriv γ) t) ^ 2) / Real.sqrt (g (deriv γ t) (deriv γ t)) ^ 3

theorem finslerCurvature_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    finslerCurvature B γ t =
      let g := fundamentalTensor (gauge B) ((gauge B (deriv γ t))⁻¹ • deriv γ t)
      Real.sqrt (g (deriv γ t) (deriv γ t) * g (deriv (deriv γ) t) (deriv (deriv γ) t) -
          g (deriv γ t) (deriv (deriv γ) t) ^ 2) / Real.sqrt (g (deriv γ t) (deriv γ t)) ^ 3 := rfl

theorem finslerCurvature_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 ≤ finslerCurvature B γ t :=
  div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3)
end OsculatingDefs

section OsculatingTheorems
variable {B : Set (EuclideanSpace ℝ (Fin 2))}

/-- Gram-determinant factorization for the planar osculating fundamental tensor. -/
theorem finslerOsculatingDet_mul_planarCross_sq {q : EuclideanSpace ℝ (Fin 2)}
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q) (u v : EuclideanSpace ℝ (Fin 2)) :
    fundamentalTensor (gauge B) q u u * fundamentalTensor (gauge B) q v v -
        fundamentalTensor (gauge B) q u v ^ 2 =
      finslerOsculatingDet B q * planarCross u v ^ 2 := by
  have hsymm := fundamentalTensor_symm hG (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  rw [finslerOsculatingDet_def, Matrix.det_fin_two]; simp only [fundamentalMatrix_apply, hsymm]
  conv_lhs => rw [fin2_decomp u, fin2_decomp v]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsymm, planarCross_def]; ring

private lemma finslerOsculatingEllipsoid_eq_image (hB : IsCenteredSymmetricConvexBody B)
    {q : E2} (hq : q ∈ frontier B) (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q)
    (hdet : 0 < finslerOsculatingDet B q) :
    ∃ Ψ : E2 ≃L[ℝ] E2, (∀ v, ‖Ψ v‖ ^ 2 = fundamentalTensor (gauge B) q v v) ∧
      finslerOsculatingEllipsoid B q = Ψ.symm '' closedBall (0 : E2) 1 := by
  have hq_ne : q ≠ 0 := fun h0 ↦
    zero_ne_one ((gauge_zero (s := B)).symm.trans (h0 ▸ hB.mem_frontier_iff_gauge_eq_one.mp hq))
  let s := Real.sqrt (finslerOsculatingDet B q)
  let toLin : E2 →ₗ[ℝ] E2 :=
    { toFun := fun v ↦ WithLp.toLp 2 ![fundamentalTensor (gauge B) q q v, s * planarCross q v]
      map_add' := fun _ _ ↦ fin2_ext (by simp) (by simp [planarCross_add_right, mul_add])
      map_smul' := fun _ _ ↦ fin2_ext (by simp) (by simp [planarCross_smul_right]; ring) }
  have hinj : Function.Injective toLin := fun u v huv ↦ by
    have h0 : toLin (u - v) = 0 := by rw [map_sub, huv, sub_self]
    have hc0 : fundamentalTensor (gauge B) q q (u - v) = 0 := congr_arg (fun z : E2 ↦ z 0) h0
    obtain ⟨c, hc⟩ := eq_smul_of_planarCross_eq_zero hq_ne <| by
      rw [planarCross_antisymm, neg_eq_zero]
      exact (mul_eq_zero.mp (congr_arg (fun z : E2 ↦ z 1) h0)).resolve_left
        (Real.sqrt_pos.mpr hdet).ne'
    rw [hc, map_smul, smul_eq_mul, fundamentalTensor_gauge_self_self hB hq hG, mul_one] at hc0
    exact sub_eq_zero.mp (by rw [hc, hc0, zero_smul])
  let Ψ := (LinearEquiv.ofInjectiveEndo toLin hinj).toContinuousLinearEquiv
  have hnorm : ∀ v, ‖Ψ v‖ ^ 2 = fundamentalTensor (gauge B) q v v := fun v ↦ by
    have hgram := finslerOsculatingDet_mul_planarCross_sq hG q v
    rw [fundamentalTensor_gauge_self_self hB hq hG, one_mul] at hgram
    rw [← real_inner_self_eq_norm_sq, fin2_inner_eq]
    change fundamentalTensor (gauge B) q q v * fundamentalTensor (gauge B) q q v +
      (s * planarCross q v) * (s * planarCross q v) = _
    rw [← sq, ← sq, mul_pow, Real.sq_sqrt hdet.le]; linarith
  refine ⟨Ψ, hnorm, Set.ext fun v ↦ ?_⟩
  rw [mem_finslerOsculatingEllipsoid_iff, ← hnorm v, mem_image]
  exact ⟨fun hv ↦ ⟨Ψ v, mem_closedBall_zero_iff.mpr
      (abs_le_of_sq_le_sq' (by simpa using hv) zero_le_one).2, Ψ.symm_apply_apply v⟩,
    fun ⟨u, hu, huv⟩ ↦ by
      subst huv; rw [Ψ.apply_symm_apply]; nlinarith [mem_closedBall_zero_iff.mp hu, norm_nonneg u]⟩

/-- Whenever $q \in \partial B$, `FinslerGeometry.halfSq (gauge B)` is $C^2$ at $q$, and
`FinslerGeometry.fundamentalTensor (gauge B) q` is positive definite,
`finslerOsculatingEllipsoid B q` is a centered symmetric convex body in $\mathbb{R}^2$. -/
theorem isCenteredSymmetricConvexBody_finslerOsculatingEllipsoid
    (hB : IsCenteredSymmetricConvexBody B) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ frontier B)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q)
    (hpos : ∀ w ≠ 0, 0 < fundamentalTensor (gauge B) q w w) :
    IsCenteredSymmetricConvexBody (finslerOsculatingEllipsoid B q) := by
  obtain ⟨Ψ, _, hE⟩ := finslerOsculatingEllipsoid_eq_image hB hq hG
    ((fundamentalMatrix_posDef_iff hG).mpr hpos).det_pos
  rw [hE]; exact (isCenteredSymmetricConvexBody_closedBall one_pos).image_continuousLinearEquiv _

/-- Squared Minkowski gauge of `finslerOsculatingEllipsoid B q` recovers
`FinslerGeometry.fundamentalTensor (gauge B) q v v`. -/
theorem gauge_finslerOsculatingEllipsoid_sq (hB : IsCenteredSymmetricConvexBody B)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ frontier B)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q)
    (hpos : ∀ w ≠ 0, 0 < fundamentalTensor (gauge B) q w w) (v : EuclideanSpace ℝ (Fin 2)) :
    gauge (finslerOsculatingEllipsoid B q) v ^ 2 = fundamentalTensor (gauge B) q v v := by
  obtain ⟨Ψ, hnorm, hE⟩ := finslerOsculatingEllipsoid_eq_image hB hq hG
    ((fundamentalMatrix_posDef_iff hG).mpr hpos).det_pos
  rw [hE, show gauge (Ψ.symm '' closedBall (0 : E2) 1) v = ‖Ψ v‖ by
      conv_lhs => rw [← Ψ.symm_apply_apply v]
      rw [gauge_image_cle, gauge_closedBall_fin2], hnorm]

/-- **Second-Order Contact Uniqueness of the Fundamental Tensor**: at $q \in \partial B$, any
symmetric continuous bilinear form $A$ on $\mathbb{R}^2$ with $A(q, q) = 1$, $A(q, w) = 0$ for a
nonzero tangent $w$ ($D(\frac{1}{2} \gamma_B^2)(q)(w) = 0$), and $A(w, w) = g_{B, q}(w, w)$
equals `FinslerGeometry.fundamentalTensor (gauge B) q`. -/
theorem eq_fundamentalTensor_of_contact (hB : IsCenteredSymmetricConvexBody B)
    {q w : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ frontier B)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q) (hw_ne : w ≠ 0)
    (hw_tan : fderiv ℝ (halfSq (gauge B)) q w = 0)
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hA_symm : ∀ u v, A u v = A v u) (hA_pt : A q q = 1) (hA_tan : A q w = 0)
    (hA_sec : A w w = fundamentalTensor (gauge B) q w w) :
    A = fundamentalTensor (gauge B) q := by
  have hH_pt := fundamentalTensor_gauge_self_self hB hq hG
  have hH_tan : fundamentalTensor (gauge B) q q w = 0 := by
    rw [fundamentalTensor_gauge_self_left hB hG, hw_tan]
  have hcross_ne : planarCross q w ≠ 0 := fun hc0 ↦ by
    obtain ⟨c, hqc⟩ := eq_smul_of_planarCross_eq_zero hw_ne hc0
    have h2 : fderiv ℝ (halfSq (gauge B)) q q = 0 := by
      rw [show fderiv ℝ (halfSq (gauge B)) q q = fderiv ℝ (halfSq (gauge B)) q (c • w) by
        rw [← hqc], map_smul, hw_tan, smul_zero]
    rw [fderiv_halfSq_gauge_self hB (hG.differentiableAt (by norm_num)),
      hB.mem_frontier_iff_gauge_eq_one.mp hq, one_pow] at h2; exact one_ne_zero h2
  have hbasis : ∀ u : E2, u = (planarCross u w / planarCross q w) • q +
      (planarCross q u / planarCross q w) • w := fun u ↦ by
    have hne : q 0 * w 1 - q 1 * w 0 ≠ 0 := by rwa [← planarCross_def]
    refine fin2_ext ?_ ?_ <;>
      (simp only [planarCross_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; ring)
  ext u v; rw [hbasis u, hbasis v]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hA_pt, hA_tan, hA_symm w q, hA_sec, hH_pt, hH_tan, fundamentalTensor_symm hG w q]

/-- **Second-Order Contact Uniqueness of the Osculating Ellipsoid**. -/
theorem eq_finslerOsculatingEllipsoid_of_contact (hB : IsCenteredSymmetricConvexBody B)
    {q w : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ frontier B)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) q) (hw_ne : w ≠ 0)
    (hw_tan : fderiv ℝ (halfSq (gauge B)) q w = 0)
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hA_symm : ∀ u v, A u v = A v u) (hA_pt : A q q = 1) (hA_tan : A q w = 0)
    (hA_sec : A w w = fundamentalTensor (gauge B) q w w) :
    {x : EuclideanSpace ℝ (Fin 2) | A x x ≤ 1} = finslerOsculatingEllipsoid B q := by
  rw [eq_fundamentalTensor_of_contact hB hq hG hw_ne hw_tan hA_symm hA_pt hA_tan hA_sec,
    finslerOsculatingEllipsoid_def]

/-- Explicit cross-product formula for the squared Finsler curvature. -/
theorem finslerCurvature_sq_eq_det_mul_cross_sq_div_gauge_pow
    (hB : IsCenteredSymmetricConvexBody B) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hreg : deriv γ t ≠ 0)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) ((gauge B (deriv γ t))⁻¹ • deriv γ t))
    (hdet : 0 ≤ finslerOsculatingDet B ((gauge B (deriv γ t))⁻¹ • deriv γ t)) :
    finslerCurvature B γ t ^ 2 =
      finslerOsculatingDet B ((gauge B (deriv γ t))⁻¹ • deriv γ t) *
        planarCross (deriv γ t) (deriv (deriv γ) t) ^ 2 / gauge B (deriv γ t) ^ 6 := by
  set v := deriv γ t; set q' := (gauge B v)⁻¹ • v
  have hgv : 0 < gauge B v := hB.pos_gauge_of_ne_zero hreg
  have hq'_front : q' ∈ frontier B := by
    rw [hB.mem_frontier_iff_gauge_eq_one, hB.gauge_smul, abs_of_pos (inv_pos.mpr hgv),
      inv_mul_cancel₀ hgv.ne']
  have hnorm_v : fundamentalTensor (gauge B) q' v v = gauge B v ^ 2 := by
    conv_lhs => rw [show v = gauge B v • q' by simp [q', smul_inv_smul₀ hgv.ne']]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      fundamentalTensor_gauge_self_self hB hq'_front hG]; ring
  rw [finslerCurvature_def]; dsimp only
  rw [finslerOsculatingDet_mul_planarCross_sq hG v, hnorm_v, Real.sqrt_sq hgv.le, div_pow,
    Real.sq_sqrt (mul_nonneg hdet (sq_nonneg _)), ← pow_mul]

/-- Every differentiable boundary point $q \in \partial B$ is mapped by `isoperimetrixDualPoint B`
into `frontier (planarIsoperimetrix B)`. -/
theorem isoperimetrixDualPoint_mem_frontier (hB : IsCenteredSymmetricConvexBody B)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ frontier B)
    (hdiff : DifferentiableAt ℝ (halfSq (gauge B)) q) :
    isoperimetrixDualPoint B q ∈ frontier (planarIsoperimetrix B) := by
  set w := gradient (halfSq (gauge B)) q; have hσ_pos := busemannSigmaTop_pos hB
  have hw_q : ⟪q, w⟫ = 1 := by
    rw [real_inner_comm, inner_gradient_halfSq_left, fderiv_halfSq_gauge_self hB hdiff,
      hB.mem_frontier_iff_gauge_eq_one.mp hq, one_pow]
  have hw_le : ∀ y ∈ B, ⟪w, y⟫ ≤ 1 := fun y hy ↦ by
    have hdir : HasDerivAt (fun t : ℝ ↦ halfSq (gauge B) (q + t • (y - q))) ⟪w, y - q⟫ 0 := by
      rw [inner_gradient_halfSq_left]
      exact (show HasFDerivAt (halfSq (gauge B)) (fderiv ℝ (halfSq (gauge B)) q)
        (q + (0 : ℝ) • (y - q)) by simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0
        (show HasDerivAt (fun t : ℝ ↦ q + t • (y - q)) (y - q) 0 by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - q)).const_add q)
    have hnonpos : ⟪w, y - q⟫ ≤ 0 := le_of_tendsto hdir.tendsto_slope_zero_right <| by
      filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with t (ht0 : 0 < t) ht1
      change t⁻¹ • (halfSq (gauge B) (q + (0 + t) • (y - q)) -
        halfSq (gauge B) (q + (0 : ℝ) • (y - q))) ≤ 0
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_le_iff₀ ht0, mul_zero,
        halfSq_apply, halfSq_apply, hB.mem_frontier_iff_gauge_eq_one.mp hq, one_pow]
      have hmem_B : q + t • (y - q) ∈ B := by
        rw [show q + t • (y - q) = (1 - t) • q + t • y by module]
        exact hB.convex (hB.isClosed.frontier_subset hq) hy (by linarith) ht0.le (by ring)
      nlinarith [hB.mem_iff_gauge_le_one.mp hmem_B, gauge_nonneg (s := B) (q + t • (y - q))]
    rw [inner_sub_right, sub_nonpos] at hnonpos
    exact hnonpos.trans_eq (by rw [real_inner_comm]; exact hw_q)
  rw [hB.isCenteredSymmetricConvexBody_planarIsoperimetrix.mem_frontier_iff_gauge_eq_one,
    gauge_planarIsoperimetrix hB, gauge_planarUnscaledIsoperimetrix hB, isoperimetrixDualPoint_def,
    show (fun y ↦ planarCross ((busemannSigmaTop B)⁻¹ • rot90 w) y) '' B =
        (busemannSigmaTop B)⁻¹ • ((fun y ↦ ⟪w, y⟫) '' B) by
      ext r; simp only [mem_image, mem_smul_set, smul_eq_mul, planarCross_eq_inner_rot90,
        rot90_smul, rot90_rot90, real_inner_smul_left, inner_neg_left]
      exact ⟨fun ⟨y, hy, hr⟩ ↦
          ⟨⟪w, -y⟫, ⟨-y, hB.neg_mem hy, rfl⟩, by simpa [inner_neg_right] using hr⟩,
        fun ⟨_, ⟨y, hy, rfl⟩, hr⟩ ↦ ⟨-y, hB.neg_mem hy, by simpa [inner_neg_right] using hr⟩⟩,
    Real.sSup_smul_of_nonneg (inv_nonneg.mpr hσ_pos.le), smul_eq_mul,
    show sSup ((fun y ↦ ⟪w, y⟫) '' B) = 1 from
      le_antisymm (csSup_le (hB.nonempty.image _) fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hw_le y hy) <| by
        rw [← hw_q, real_inner_comm]
        exact le_csSup ⟨1, fun _ ⟨y, hy, hr⟩ ↦ hr ▸ hw_le y hy⟩
          ⟨q, hB.isClosed.frontier_subset hq, rfl⟩, mul_one, mul_inv_cancel₀ hσ_pos.ne']

/-- **Tangent Parallelism of the Dual Isoperimetrix Curve**: for any differentiable curve $c$ on
$\partial B$ through $c(s_0)$, the velocity of `isoperimetrixDualCurve B c` at $s_0$ is parallel
to the radial vector $c(s_0)$. -/
theorem deriv_isoperimetrixDualCurve (hB : IsCenteredSymmetricConvexBody B)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hc_front : ∀ᶠ s in 𝓝 s₀, c s ∈ frontier B) (hc_diff : DifferentiableAt ℝ c s₀)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) (c s₀)) :
    deriv (isoperimetrixDualCurve B c) s₀ =
      (-(busemannSigmaTop B)⁻¹ * finslerOsculatingDet B (c s₀) *
          planarCross (c s₀) (deriv c s₀)) • c s₀ := by
  set q := c s₀; set w₀ := gradient (halfSq (gauge B)) q
  let toD := (InnerProductSpace.toDual ℝ E2).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S : E2 →L[ℝ] E2 := toD.comp (fundamentalTensor (gauge B) q)
  have hS_inner : ∀ u v, ⟪S u, v⟫ = fundamentalTensor (gauge B) q u v := fun _ _ ↦
    InnerProductSpace.toDual_symm_apply
  have hgrad_fderiv : HasFDerivAt (gradient (halfSq (gauge B))) S q := toD.hasFDerivAt.comp q
    ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hw₀_eq_Sq : w₀ = S q := ext_inner_right ℝ fun v ↦ by
    rw [hS_inner, fundamentalTensor_gauge_self_left hB hG, inner_gradient_halfSq_left]
  have hcr_eq : deriv c s₀ = planarCross q (deriv c s₀) • rot90 w₀ := by
    have h0 := inner_gradient_halfSq_deriv_frontier_eq_zero hB hc_front hc_diff
      (hG.differentiableAt (by norm_num))
    have h1 : ⟪w₀, q⟫ = 1 := by
      rw [inner_gradient_halfSq_left, fderiv_halfSq_gauge_self hB
        (hG.differentiableAt (by norm_num)),
        hB.mem_frontier_iff_gauge_eq_one.mp hc_front.self_of_nhds, one_pow]
    rw [fin2_inner_eq] at h0 h1
    refine fin2_ext ?_ ?_ <;>
      simp only [planarCross_def, PiLp.smul_apply, smul_eq_mul, rot90_apply_zero, rot90_apply_one]
    · linear_combination -(deriv c s₀) 0 * h1 + q 0 * h0
    · linear_combination -(deriv c s₀) 1 * h1 + q 1 * h0
  let Lmap : E2 →L[ℝ] E2 := (busemannSigmaTop B)⁻¹ • rot90CLM
  have hβ_deriv : HasDerivAt (isoperimetrixDualCurve B c) (Lmap (S (deriv c s₀))) s₀ := by
    rw [show isoperimetrixDualCurve B c = Lmap ∘ fun s ↦ gradient (halfSq (gauge B)) (c s) from
      funext fun s ↦ by simp [isoperimetrixDualCurve_apply, isoperimetrixDualPoint_def, Lmap]]
    exact Lmap.hasFDerivAt.comp_hasDerivAt s₀ (hgrad_fderiv.comp_hasDerivAt s₀ hc_diff.hasDerivAt)
  rw [hβ_deriv.deriv, show Lmap (S (deriv c s₀)) =
    (busemannSigmaTop B)⁻¹ • rot90 (S (deriv c s₀)) by simp [Lmap]]
  conv_lhs => rw [hcr_eq]
  have hsymm01 := fundamentalTensor_symm hG (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  have hcoord : ∀ (z : E2) (i : Fin 2), z i = ⟪z, EuclideanSpace.single i 1⟫ := fun z i ↦ by
    fin_cases i <;> simp [fin2_inner_eq]
  have hSx : ∀ z : E2, S z =
      z 0 • S (EuclideanSpace.single 0 1) + z 1 • S (EuclideanSpace.single 1 1) := fun z ↦ by
    conv_lhs => rw [fin2_decomp z]; rw [map_add, map_smul, map_smul]
  have hrot_sq : rot90 (S (rot90 (S q))) = -(finslerOsculatingDet B q • q) := by
    rw [hSx q, hSx (rot90 _), finslerOsculatingDet_def, Matrix.det_fin_two]
    refine fin2_ext ?_ ?_ <;> (simp only [rot90_apply_zero, rot90_apply_one, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, hcoord (S _), hS_inner,
      fundamentalMatrix_apply, hsymm01]; ring)
  rw [map_smul, rot90_smul, hw₀_eq_Sq, hrot_sq, smul_neg, smul_smul, ← neg_smul, smul_smul]
  congr 1; ring

/-- **Busemann Curvature of the Isoperimetrix**:
$\chi_B(\bar{p} \circ c, s_0) = \sigma_B(\top)^2 / \det(g_{B, c(s_0)})$. -/
theorem busemannCurvature_isoperimetrixDualCurve (hB : IsCenteredSymmetricConvexBody B)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ}
    (hc_front : ∀ᶠ s in 𝓝 s₀, c s ∈ frontier B)
    (hc_c1 : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 1 c s) (hc_reg : deriv c s₀ ≠ 0)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) (c s₀)) (hdet : 0 < finslerOsculatingDet B (c s₀))
    (hβ_c2 : ContDiffAt ℝ 2 (isoperimetrixDualCurve B c) s₀) :
    busemannCurvature B (isoperimetrixDualCurve B c) s₀ =
      busemannSigmaTop B ^ 2 / finslerOsculatingDet B (c s₀) := by
  set q := c s₀; set β := isoperimetrixDualCurve B c; set cr := planarCross q (deriv c s₀)
  have hc_diff0 := hc_c1.self_of_nhds.differentiableAt one_ne_zero
  have hhq := hc_front.self_of_nhds; have hσ_pos := busemannSigmaTop_pos hB
  have hβ'0 := deriv_isoperimetrixDualCurve hB hc_front hc_diff0 hG
  have hcr_ne : cr ≠ 0 := fun h0 ↦ by
    have hw_q : ⟪gradient (halfSq (gauge B)) q, q⟫ = 1 := by
      rw [inner_gradient_halfSq_left, fderiv_halfSq_gauge_self hB
        (hG.differentiableAt (by norm_num)), hB.mem_frontier_iff_gauge_eq_one.mp hhq, one_pow]
    have hw_c := inner_gradient_halfSq_deriv_frontier_eq_zero hB hc_front hc_diff0
      (hG.differentiableAt (by norm_num))
    obtain ⟨μ, hμ⟩ := eq_smul_of_planarCross_eq_zero
      (show q ≠ 0 from fun hq0 ↦ by rw [hq0, inner_zero_right] at hw_q; exact zero_ne_one hw_q)
      (by rw [planarCross_antisymm, neg_eq_zero]; exact h0)
    rw [hμ, real_inner_smul_right, hw_q, mul_one] at hw_c
    exact hc_reg (by rw [hμ, hw_c, zero_smul])
  have hc_near_q := hc_diff0.continuousAt.eventually (hG.eventually (by simp))
  have hcr_β : ∀ v s, planarCross v (β s) =
      (busemannSigmaTop B)⁻¹ * ⟪gradient (halfSq (gauge B)) (c s), v⟫ := fun v s ↦ by
    dsimp only [β]; rw [isoperimetrixDualCurve_apply, isoperimetrixDualPoint_def,
      planarCross_smul_right, planarCross_rot90_right, real_inner_comm]
  have hpair_const :
      (fun s ↦ planarCross (c s) (β s)) =ᶠ[𝓝 s₀] fun _ ↦ (busemannSigmaTop B)⁻¹ := by
    filter_upwards [hc_front, hc_near_q] with s hs_front hs_G
    rw [hcr_β, inner_gradient_halfSq_left, fderiv_halfSq_gauge_self hB
      (hs_G.differentiableAt (by norm_num)), hB.mem_frontier_iff_gauge_eq_one.mp hs_front,
      one_pow, mul_one]
  have hc_β'_zero : (fun s ↦ planarCross (c s) (deriv β s)) =ᶠ[𝓝 s₀] fun _ ↦ 0 := by
    filter_upwards [hβ_c2.eventually (by simp), eventually_eventually_nhds.mpr hpair_const,
      eventually_eventually_nhds.mpr hc_front, hc_c1, hc_near_q]
      with s hs_β hs_p hs_f hs_c1 hs_G
    have hsum0 := (hasDerivAt_planarCross (hs_c1.differentiableAt one_ne_zero).hasDerivAt
      (hs_β.differentiableAt (by norm_num)).hasDerivAt).unique
      ((hasDerivAt_const s (busemannSigmaTop B)⁻¹).congr_of_eventuallyEq hs_p)
    have hc'β : planarCross (deriv c s) (β s) = 0 := by
      rw [hcr_β, inner_gradient_halfSq_deriv_frontier_eq_zero hB hs_f
        (hs_c1.differentiableAt one_ne_zero) (hs_G.differentiableAt (by norm_num)), mul_zero]
    linarith
  have hsum2_zero := (hasDerivAt_planarCross hc_diff0.hasDerivAt
    ((hβ_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt).unique
    ((hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq hc_β'_zero)
  have hcross_β'_β'' : planarCross (deriv β s₀) (deriv (deriv β) s₀) =
      (busemannSigmaTop B)⁻¹ ^ 2 * finslerOsculatingDet B q ^ 2 * cr ^ 3 := by
    have hqβ'' : planarCross q (deriv (deriv β) s₀) = -planarCross (deriv c s₀) (deriv β s₀) := by
      linarith [hsum2_zero]
    rw [hβ'0, planarCross_smul_left, hqβ'', hβ'0, planarCross_smul_right,
      planarCross_antisymm (deriv c s₀) q]
    change (-(busemannSigmaTop B)⁻¹ * finslerOsculatingDet B q * cr) *
      -((-(busemannSigmaTop B)⁻¹ * finslerOsculatingDet B q * cr) * (-cr)) = _; ring
  have hg_β' : gauge B (deriv β s₀) =
      (busemannSigmaTop B)⁻¹ * finslerOsculatingDet B q * |cr| := by
    rw [hβ'0, hB.gauge_smul, hB.mem_frontier_iff_gauge_eq_one.mp hhq, mul_one,
      show -(busemannSigmaTop B)⁻¹ * finslerOsculatingDet B q * cr =
        -(((busemannSigmaTop B)⁻¹ * finslerOsculatingDet B q) * cr) by ring,
      abs_neg, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hσ_pos) hdet)]
  rw [busemannCurvature_def, busemannSignedCurvature_def]
  change |busemannSigmaTop B * planarCross (deriv β s₀) (deriv (deriv β) s₀) /
    gauge B (deriv β s₀) ^ 3| = _
  rw [hcross_β'_β'', hg_β']
  simp only [abs_div, abs_mul, abs_pow, abs_inv, abs_of_pos hσ_pos, abs_of_pos hdet, abs_abs]
  field_simp [hσ_pos.ne', hdet.ne', abs_ne_zero.mpr hcr_ne]

/-- **Busemann's Finsler–Isoperimetrix Curvature Identity**:
$(\chi^f_B(\gamma, t))^2 = \chi_B(\gamma, t)^2 / \chi_B(\bar{p} \circ c, s_0)$. -/
theorem finslerCurvature_sq_eq_busemannCurvature_sq_div_isoperimetrix
    (hB : IsCenteredSymmetricConvexBody B)
    {γ c : ℝ → EuclideanSpace ℝ (Fin 2)} {t s₀ : ℝ}
    (hreg : deriv γ t ≠ 0) (hc0 : c s₀ = (gauge B (deriv γ t))⁻¹ • deriv γ t)
    (hc_front : ∀ᶠ s in 𝓝 s₀, c s ∈ frontier B)
    (hc_c1 : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℝ 1 c s) (hc_reg : deriv c s₀ ≠ 0)
    (hG : ContDiffAt ℝ 2 (halfSq (gauge B)) (c s₀)) (hdet : 0 < finslerOsculatingDet B (c s₀))
    (hβ_c2 : ContDiffAt ℝ 2 (isoperimetrixDualCurve B c) s₀) :
    finslerCurvature B γ t ^ 2 =
      busemannCurvature B γ t ^ 2 / busemannCurvature B (isoperimetrixDualCurve B c) s₀ := by
  rw [finslerCurvature_sq_eq_det_mul_cross_sq_div_gauge_pow hB hreg (hc0 ▸ hG) (hc0 ▸ hdet.le),
    busemannCurvature_isoperimetrixDualCurve hB hc_front hc_c1 hc_reg hG hdet hβ_c2, ← hc0,
    busemannCurvature_def, busemannSignedCurvature_def, sq_abs, div_pow, mul_pow, ← pow_mul]
  field_simp [busemannSigmaTop_ne_zero hB, hdet.ne', (hB.pos_gauge_of_ne_zero hreg).ne']

end OsculatingTheorems
end FinslerOsculatingAndIsoperimetrix
/-! ### 4. Nontrivial Minkowski Circle Witnesses -/
section Witnesses
/-- Positive Euclidean witness: the circle $t \mapsto R (\cos t, \sin t)$ ($R > 0$) has constant
Busemann curvature $R^{-1}$ on $\overline{B}(0, 1)$. -/
theorem busemannCurvature_circle_closedBall {R : ℝ} (hR : 0 < R) (t : ℝ) :
    busemannCurvature (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun s ↦ R • WithLp.toLp 2 ![Real.cos s, Real.sin s]) t = R⁻¹ := by
  rw [show (fun s ↦ R • WithLp.toLp 2 ![Real.cos s, Real.sin s]) =
      fun s ↦ WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s] from
      funext fun s ↦ fin2_ext (by simp) (by simp),
    busemannCurvature_closedBall_zero_one, planarCurvature_circle hR]

/-- Non-Euclidean witness: the Minkowski circle $t \mapsto \Phi(R (\cos t, \sin t))$ ($R > 0$) in
`Convex.ellipticDiskTwo` has constant Busemann curvature $R^{-1}$. -/
theorem busemannCurvature_circle_ellipticDiskTwo {R : ℝ} (hR : 0 < R) (t : ℝ) :
    busemannCurvature ellipticDiskTwo
      (fun s ↦ horizontalScaleTwoEquiv (R • WithLp.toLp 2 ![Real.cos s, Real.sin s])) t = R⁻¹ := by
  have hγ₀ : ContDiffAt ℝ 2 (fun s ↦ R • WithLp.toLp 2 ![Real.cos s, Real.sin s] : ℝ → E2) t := by
    rw [show (fun s ↦ R • WithLp.toLp 2 ![Real.cos s, Real.sin s] : ℝ → E2) = fun s ↦
        (R * Real.cos s) • EuclideanSpace.single 0 (1 : ℝ) +
          (R * Real.sin s) • EuclideanSpace.single 1 (1 : ℝ) from
      funext fun s ↦ fin2_ext (by simp) (by simp)]
    exact ((contDiffAt_const.mul Real.contDiff_cos.contDiffAt).smul contDiffAt_const).add
      ((contDiffAt_const.mul Real.contDiff_sin.contDiffAt).smul contDiffAt_const)
  rw [ellipticDiskTwo_def]
  exact (busemannCurvature_image_continuousLinearEquiv horizontalScaleTwoEquiv
    (closedBall (0 : E2) 1) hγ₀).trans (busemannCurvature_circle_closedBall hR t)
end Witnesses
end Convex
