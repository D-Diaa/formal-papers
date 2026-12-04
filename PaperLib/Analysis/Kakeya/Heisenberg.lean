module

public import PaperLib.Analysis.Kakeya.HeisenbergGeometry

import PaperLib.Geometry.Convex.NonSymmetricJohn
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Convex.Measure

/-!
# Bounded Convex Packing Density and Failure of the 3D Complex Convex-Wolff Bound

This module completes the three-dimensional complex Heisenberg counterexample built atop
`PaperLib.Analysis.Kakeya.HeisenbergGeometry`. Using non-symmetric John ellipsoids, singular
value decompositions, a Gram--Schmidt frame adapted to small singular values, and the uniform
$O(4)$ determinant lower bound `MeasureTheory.exists_uniform_det_heisenbergCoeffMap`, it proves
that the $\delta^{-4}$-family `MeasureTheory.heisenbergTubeFamily` has uniformly bounded convex
packing density `maxConvexDensity ≤ C₀` and therefore refutes the three-dimensional complex
convex-Wolff Kakeya bound for every exponent $\varepsilon < 1$.

## Main declarations

- `MeasureTheory.heisenberg_maxConvexDensity_le`: uniform upper bound
  `maxConvexDensity (heisenbergTubeFamily δ hδ) ComplexTube.toSet ≤ C₀` for `0 < δ ≤ 1 / 16`.
- `MeasureTheory.not_complex_convexWolff_three`: refutation of the three-dimensional complex
  convex-Wolff Kakeya bound for every exponent `ε < 1` and constant `C > 0`.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. John SVD, Gram-Schmidt frame, bounded convex density, and convex-Wolff -/

section BoundedConvexDensity

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma rawDir_norm_sq (r β₁ β₂ : ℝ) :
    ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ ^ 2 =
      1 + r ^ 2 + β₁ ^ 2 + β₂ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    complex_norm_sq_eq, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im]
  ring

private lemma one_le_norm_rawDir (r β₁ β₂ : ℝ) :
    1 ≤ ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ := by
  have hsq : 1 ≤ ‖WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)]‖ ^ 2 := by
    rw [rawDir_norm_sq]; linarith [sq_nonneg r, sq_nonneg β₁, sq_nonneg β₂]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℂ), (r : ℂ), (β₁ : ℂ) - Complex.I * (β₂ : ℂ)])]

private lemma grid_coord_mem_Icc {δ : ℝ} (hδ : 0 < δ) (j : Fin (⌊1 / (4 * δ)⌋₊ + 1)) :
    (j : ℝ) * δ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hδ.le, ?_⟩
  have hj : (j : ℝ) ≤ ⌊1 / (4 * δ)⌋₊ := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have hle : (⌊1 / (4 * δ)⌋₊ : ℝ) ≤ 1 / (4 * δ) := Nat.floor_le (by positivity)
  calc (j : ℝ) * δ ≤ (1 / (4 * δ)) * δ := mul_le_mul_of_nonneg_right (hj.trans hle) hδ.le
    _ = 1 / 4 := by field_simp [hδ.ne']

private lemma complexEuclideanEquivReal_three_apply (z : EuclideanSpace ℂ (Fin 3)) :
    complexEuclideanEquivReal 3 z 0 = (z 0).re ∧
    complexEuclideanEquivReal 3 z 1 = (z 0).im ∧
    complexEuclideanEquivReal 3 z 2 = (z 1).re ∧
    complexEuclideanEquivReal 3 z 3 = (z 1).im ∧
    complexEuclideanEquivReal 3 z 4 = (z 2).re ∧
    complexEuclideanEquivReal 3 z 5 = (z 2).im := by
  rw [complexEuclideanEquivReal_def]
  have h0 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 0
  have h1 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 0
  have h2 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 1
  have h3 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 1
  have h4 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_re z 2
  have h5 := TauCeti.complexEuclideanRealLinearIsometryEquiv_apply_im z 2
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) = 0 from by decide] at h0
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2))) = 1 from by decide] at h1
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2))) = 2 from by decide] at h2
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2))) = 3 from by decide] at h3
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2))) = 4 from by decide] at h4
  rw [show Fin.cast (Nat.mul_comm 3 2)
    (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2))) = 5 from by decide] at h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private noncomputable def proj4 :
    EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun y := WithLp.toLp 2 fun | 0 => y 2 | 1 => y 3 | 2 => y 4 | 3 => y 5
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

private noncomputable def embed4 : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) where
  toFun x := WithLp.toLp 2 fun
    | 0 => 0 | 1 => 0 | 2 => x 0 | 3 => x 1 | 4 => x 2 | 5 => x 3
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> simp

private lemma inner_embed4_left (x : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 6)) :
    ⟪embed4 x, y⟫_ℝ = ⟪x, proj4 y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [embed4, proj4, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_add]

private lemma norm_sq_eq_add_norm_sq_proj4 (y : EuclideanSpace ℝ (Fin 6)) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 + ‖proj4 y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_six, Fin.sum_univ_four]
  simp only [proj4, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma norm_proj4_le (y : EuclideanSpace ℝ (Fin 6)) : ‖proj4 y‖ ≤ ‖y‖ := by
  have h := norm_sq_eq_add_norm_sq_proj4 y
  nlinarith [norm_nonneg (proj4 y), norm_nonneg y, sq_nonneg (y 0), sq_nonneg (y 1)]

private lemma heisenbergComplexLine_diff_eq_embed4 (r β₁ β₂ s r₀ β₁₀ β₂₀ s₀ : ℝ) (w : ℂ) :
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![r, β₁, β₂, s]
    let x₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![r₀, β₁₀, β₂₀, s₀]
    complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) -
        complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) =
      embed4 (heisenbergCoeffMap 0 (x - x₀) + w.re • heisenbergCoeffMap 1 (x - x₀) +
        w.im • heisenbergCoeffMap 2 (x - x₀)) := by
  intro x x₀
  have h1 := complexEuclideanEquivReal_three_apply (heisenbergComplexLine r β₁ β₂ s w)
  have h2 := complexEuclideanEquivReal_three_apply (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w)
  ext j; fin_cases j
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 0 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 0 = _
    rw [h1.1, h2.1]; simp [embed4]
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 1 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 1 = _
    rw [h1.2.1, h2.2.1]; simp [embed4]
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 2 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 2 = _
    rw [h1.2.2.1, h2.2.2.1]
    simp [embed4, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
      heisenbergCoeffMap_two, x, x₀]; ring
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 3 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 3 = _
    rw [h1.2.2.2.1, h2.2.2.2.1]
    simp [embed4, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
      heisenbergCoeffMap_two, x, x₀]; ring
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 4 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 4 = _
    rw [h1.2.2.2.2.1, h2.2.2.2.2.1]
    simp [embed4, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
      heisenbergCoeffMap_two, x, x₀]; ring
  · change complexEuclideanEquivReal 3 (heisenbergComplexLine r β₁ β₂ s w) 5 -
      complexEuclideanEquivReal 3 (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w) 5 = _
    rw [h1.2.2.2.2.2, h2.2.2.2.2.2]
    simp [embed4, heisenbergCoeffMap_zero, heisenbergCoeffMap_one,
      heisenbergCoeffMap_two, x, x₀]; ring

private lemma abs_det_linearIsometryEquiv_six
    (U : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6)) :
    |LinearMap.det (U.toLinearEquiv : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6))| =
      1 := by
  have hreal_pos : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) :=
    ENNReal.toReal_pos ((isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).measure_lt_top.ne
  have hvol1 : volume ((U.toLinearEquiv :
        EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6)) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) =
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
    change volume (U '' Metric.closedBall 0 1) = _; rw [LinearIsometryEquiv.image_eq_preimage_symm]
    exact U.symm.measurePreserving.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding _
  have hvol2 := Measure.addHaar_image_linearMap (volume : Measure (EuclideanSpace ℝ (Fin 6)))
    (U.toLinearEquiv : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6))
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1)
  rw [hvol1] at hvol2
  have hreal := congrArg ENNReal.toReal hvol2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  exact mul_right_cancel₀ hreal_pos.ne' (by simpa [Measure.real] using hreal.symm)

private lemma exists_ordered_john_ellipsoid_six {K₆ : Set (EuclideanSpace ℝ (Fin 6))}
    (hK_conv : Convex ℝ K₆) (hK_comp : IsCompact K₆) (hK_int : (interior K₆).Nonempty)
    {c₀ : EuclideanSpace ℝ (Fin 6)} {r_ball : ℝ} (hr : 0 < r_ball)
    (hball_sub : Metric.closedBall c₀ r_ball ⊆ K₆)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 6)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0)
    (hdisk : ∀ t₁ t₂ : ℝ, t₁ ^ 2 + t₂ ^ 2 = 1 → c₀ + (1 / 2 : ℝ) • (t₁ • u₁ + t₂ • u₂) ∈ K₆) :
    ∃ (lam : Fin 6 → ℝ) (f : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))),
      Monotone lam ∧ (∀ i, 0 < lam i) ∧ (∀ i, r_ball / 6 ≤ lam i) ∧
      (1 / 30 ≤ lam 4) ∧ (1 / 30 ≤ lam 5) ∧
      (∀ x ∈ K₆, ∀ y ∈ K₆, ∀ i, |⟪x - y, f i⟫_ℝ| ≤ 12 * lam i) ∧
      (∏ i : Fin 6, lam i) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) ≤ volume.real K₆ := by
  obtain ⟨e, hball_e, houter_e, _⟩ :=
    Convex.exists_affineEquiv_john_ellipsoid hK_conv hK_comp hK_int
  rw [finrank_euclideanSpace_fin] at houter_e
  let S : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) := e.symm.linear.toLinearMap
  have he_symm (y : EuclideanSpace ℝ (Fin 6)) : e.symm y = e.symm 0 + S y := by
    simpa [S, vadd_eq_add, add_comm] using e.symm.map_vadd (0 : EuclideanSpace ℝ (Fin 6)) y
  let T : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) := S ∘ₗ LinearMap.adjoint S
  have hT_sym : T.IsSymmetric := LinearMap.isSymmetric_self_comp_adjoint S
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 := finrank_euclideanSpace_fin
  let b₀ := hT_sym.eigenvectorBasis hrank; let μ₀ := hT_sym.eigenvalues hrank
  let f : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)) := b₀.reindex Fin.revPerm
  let μ : Fin 6 → ℝ := fun i ↦ μ₀ i.rev
  have hμ_mono : Monotone μ :=
    fun _ _ hij ↦ hT_sym.eigenvalues_antitone hrank (Fin.rev_le_rev.mpr hij)
  have hTf (i : Fin 6) : T (f i) = μ i • f i := by
    dsimp only [f, μ]
    rw [OrthonormalBasis.reindex_apply, show Fin.revPerm.symm i = i.rev from rfl]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT_sym.apply_eigenvectorBasis hrank i.rev
  have hμ_pos (i : Fin 6) : 0 < μ i := by
    have hnorm1 : ‖f i‖ = 1 := f.orthonormal.1 i
    let y : EuclideanSpace ℝ (Fin 6) := e.symm.linear.symm (f i)
    have hSy : S y = f i := e.symm.linear.apply_symm_apply (f i)
    have hadj_ne : LinearMap.adjoint S (f i) ≠ 0 := fun h0 ↦ by
      have h1 : ⟪y, LinearMap.adjoint S (f i)⟫_ℝ = 0 := by rw [h0, inner_zero_right]
      rw [LinearMap.adjoint_inner_right, hSy, real_inner_self_eq_norm_sq, hnorm1, one_pow] at h1
      norm_num at h1
    have hμ_eq : μ i = ‖LinearMap.adjoint S (f i)‖ ^ 2 := by
      have h1 : ⟪f i, T (f i)⟫_ℝ = μ i := by
        rw [hTf i, inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
      have h2 : ⟪f i, T (f i)⟫_ℝ = ‖LinearMap.adjoint S (f i)‖ ^ 2 := by
        change ⟪f i, S (LinearMap.adjoint S (f i))⟫_ℝ = _
        rw [real_inner_comm, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      exact h1.symm.trans h2
    rw [hμ_eq]; exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hadj_ne)
  let lam : Fin 6 → ℝ := fun i ↦ √(μ i)
  have hlam_mono : Monotone lam := fun _ _ hij ↦ Real.sqrt_le_sqrt (hμ_mono hij)
  have hlam_pos (i : Fin 6) : 0 < lam i := Real.sqrt_pos.mpr (hμ_pos i)
  let v : Fin 6 → EuclideanSpace ℝ (Fin 6) := fun i ↦ (lam i)⁻¹ • LinearMap.adjoint S (f i)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, LinearMap.adjoint_inner_right]
    change (lam i)⁻¹ * ((lam j)⁻¹ * ⟪T (f i), f j⟫_ℝ) = _
    rw [hTf i, inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp f.orthonormal i j]
    split_ifs with hij
    · subst hij; have hsq : lam i * lam i = μ i := Real.mul_self_sqrt (hμ_pos i).le
      field_simp [(hlam_pos i).ne']; rw [sq]; exact hsq.symm
    · simp
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).ge
  let bv : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)) :=
    OrthonormalBasis.mk hv_orth hv_span
  have hbv_apply (i : Fin 6) : bv i = v i := OrthonormalBasis.coe_mk hv_orth hv_span ▸ rfl
  have hSv (i : Fin 6) : S (bv i) = lam i • f i := by
    rw [hbv_apply, map_smul]; change (lam i)⁻¹ • T (f i) = _
    rw [hTf i, smul_smul, ← Real.sq_sqrt (hμ_pos i).le, sq, ← mul_assoc,
      inv_mul_cancel₀ (hlam_pos i).ne', one_mul]
  let U_bv : EuclideanSpace ℝ (Fin 6) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    bv.equiv f (Equiv.refl (Fin 6))
  let D : EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6) :=
    Matrix.toLin f.toBasis f.toBasis (Matrix.diagonal lam)
  have hS_comp : S = D ∘ₗ (U_bv.toLinearEquiv :
      EuclideanSpace ℝ (Fin 6) →ₗ[ℝ] EuclideanSpace ℝ (Fin 6)) := by
    refine bv.toBasis.ext fun i ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, U_bv, OrthonormalBasis.equiv_apply,
      OrthonormalBasis.repr_self, Equiv.refl_apply, hSv i]
    have hsum : ∑ j : Fin 6, (EuclideanSpace.single i (1 : ℝ)).ofLp j • f j = f i := by
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hsum]; simp [D, Matrix.toLin_apply, Matrix.mulVec_diagonal]
  have hdet_S : |LinearMap.det S| = ∏ i : Fin 6, lam i := by
    rw [hS_comp, LinearMap.det_comp, abs_mul, abs_det_linearIsometryEquiv_six U_bv, mul_one]
    have hD_det : LinearMap.det D = ∏ i : Fin 6, lam i := by
      dsimp only [D]; rw [← LinearMap.det_toMatrix f.toBasis, LinearMap.toMatrix_toLin,
        Matrix.det_diagonal]
    rw [hD_det, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (hlam_pos i).le)]
  have hvol : (∏ i : Fin 6, lam i) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) ≤ volume.real K₆ := by
    have he_sub : e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1 ⊆ K₆ := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hball_e hy
      rw [← hxy, e.symm_apply_apply]; exact hx
    have himg : e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1 =
        (fun y ↦ -(e.symm 0) + y) ⁻¹'
          (S '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
      ext z; simp only [Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, by rw [← hyz, he_symm y]; abel⟩,
        fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, by rw [he_symm y, hyz]; abel⟩⟩
    have hm : volume (e.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) =
        ENNReal.ofReal (∏ i : Fin 6, lam i) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1) := by
      rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap, hdet_S]
    simpa [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ ↦ (hlam_pos i).le)] using
      ENNReal.toReal_mono hK_comp.isBounded.measure_lt_top.ne
        (hm.symm.trans_le (measure_mono he_sub))
  have hwidth (x y : EuclideanSpace ℝ (Fin 6)) (hx : x ∈ K₆) (hy : y ∈ K₆) (i : Fin 6) :
      |⟪x - y, f i⟫_ℝ| ≤ 12 * lam i := by
    have hex : ‖e x‖ ≤ 6 := mem_closedBall_zero_iff.mp (houter_e ⟨x, hx, rfl⟩)
    have hey : ‖e y‖ ≤ 6 := mem_closedBall_zero_iff.mp (houter_e ⟨y, hy, rfl⟩)
    have hdiff : x - y = S (e x - e y) := by
      have hx' := he_symm (e x); have hy' := he_symm (e y)
      rw [e.symm_apply_apply] at hx' hy'; conv_lhs => rw [hx', hy']
      rw [map_sub]; abel
    have hadj : LinearMap.adjoint S (f i) = lam i • bv i := by
      rw [hbv_apply, smul_smul, mul_inv_cancel₀ (hlam_pos i).ne', one_smul]
    rw [hdiff, ← LinearMap.adjoint_inner_right, hadj, inner_smul_right, abs_mul,
      abs_of_pos (hlam_pos i)]
    have hcs : |⟪e x - e y, bv i⟫_ℝ| ≤ 12 :=
      (abs_real_inner_le_norm (e x - e y) (bv i)).trans
        (by rw [bv.orthonormal.1 i, mul_one]; exact (norm_sub_le (e x) (e y)).trans (by linarith))
    nlinarith [hlam_pos i]
  have hlam_ge_r (i : Fin 6) : r_ball / 6 ≤ lam i := by
    have hp : c₀ + r_ball • f i ∈ K₆ := hball_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, f.orthonormal.1 i, mul_one])
    have hm : c₀ - r_ball • f i ∈ K₆ := hball_sub (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr.le, f.orthonormal.1 i, mul_one])
    have hw := hwidth _ _ hp hm i
    rw [show (c₀ + r_ball • f i) - (c₀ - r_ball • f i) = (2 * r_ball) • f i by module,
      inner_smul_left, real_inner_self_eq_norm_sq, f.orthonormal.1 i, one_pow, mul_one,
      RCLike.conj_to_real, abs_of_pos (by positivity : 0 < 2 * r_ball)] at hw
    linarith
  have hlam4 : 1 / 30 ≤ lam 4 := by
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) :=
      Submodule.span ℝ (Set.range fun j : Fin 5 ↦ f j.castSucc)
    let P : Submodule ℝ (EuclideanSpace ℝ (Fin 6)) := Submodule.span ℝ (Set.range ![u₁, u₂])
    have hW : Module.finrank ℝ ↥W = 5 := by
      have hli : LinearIndependent ℝ (fun j : Fin 5 ↦ f j.castSucc) :=
        f.orthonormal.linearIndependent.comp _ (Fin.castSucc_injective (n := 5))
      simpa using finrank_span_eq_card hli
    have hP : Module.finrank ℝ ↥P = 2 := by
      have hli : LinearIndependent ℝ ![u₁, u₂] := by
        refine (orthonormal_iff_ite.mpr fun a b ↦ ?_).linearIndependent
        fin_cases a <;> fin_cases b <;> simp [hu₁, hu₂, hu₁₂, real_inner_comm]
      simpa using finrank_span_eq_card hli
    have hinter : 0 < Module.finrank ℝ ↥(W ⊓ P) := by
      have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq W P
      have hsup : Module.finrank ℝ ↥(W ⊔ P) ≤ 6 := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (W ⊔ P)
      omega
    have hne : W ⊓ P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hinter; omega
    obtain ⟨w, ⟨hwW, hwP⟩, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let u : EuclideanSpace ℝ (Fin 6) := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (P.smul_mem _ hwP)
    have htu : t 0 • u₁ + t 1 • u₂ = u := by simpa [Fin.sum_univ_two] using ht
    have ht_sq : t 0 ^ 2 + t 1 ^ 2 = 1 := by
      have h1 : ‖t 0 • u₁ + t 1 • u₂‖ ^ 2 = 1 := by rw [htu, hu_norm, one_pow]
      rw [norm_add_sq_real, norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hu₁₂] at h1
      linarith
    have hup : c₀ + (1 / 2 : ℝ) • u ∈ K₆ := htu ▸ hdisk (t 0) (t 1) ht_sq
    have hum : c₀ + (1 / 2 : ℝ) • (-u) ∈ K₆ :=
      (show (-t 0) • u₁ + (-t 1) • u₂ = -u by rw [← htu]; module) ▸
        hdisk (-t 0) (-t 1) (by linarith)
    have hwu (i : Fin 6) : |⟪u, f i⟫_ℝ| ≤ 12 * lam i := by
      have hdiff := hwidth _ _ hup hum i
      rwa [show (c₀ + (1 / 2 : ℝ) • u) - (c₀ + (1 / 2 : ℝ) • (-u)) = u by module] at hdiff
    have hu5 : ⟪u, f 5⟫_ℝ = 0 := by
      have huW : u ∈ W := W.smul_mem _ hwW
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huW
      rw [← hc, sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [real_inner_smul_left, show (5 : Fin 6) = Fin.last 5 from rfl,
        f.orthonormal.2 (Fin.castSucc_lt_last j).ne, mul_zero]
    have hparseval : 1 = ∑ i : Fin 6, ⟪u, f i⟫_ℝ ^ 2 := by
      rw [← one_pow 2, ← hu_norm, ← f.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
    have hsum_le : ∑ i : Fin 6, ⟪u, f i⟫_ℝ ^ 2 ≤ 5 * (12 * lam 4) ^ 2 := by
      rw [Fin.sum_univ_six, hu5, zero_pow two_ne_zero, add_zero]
      have hle_j (i : Fin 5) : ⟪u, f i.castSucc⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := by
        have h1 : |⟪u, f i.castSucc⟫_ℝ| ≤ 12 * lam 4 :=
          (hwu i.castSucc).trans (mul_le_mul_of_nonneg_left
            (hlam_mono (show i.castSucc ≤ (4 : Fin 6) from Nat.le_of_lt_succ i.isLt))
            (by norm_num))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h0 : ⟪u, f 0⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := hle_j 0
      have h1 : ⟪u, f 1⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := hle_j 1
      have h2 : ⟪u, f 2⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := hle_j 2
      have h3 : ⟪u, f 3⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := hle_j 3
      have h4 : ⟪u, f 4⟫_ℝ ^ 2 ≤ (12 * lam 4) ^ 2 := hle_j 4
      linarith
    have hsq30 : (1 / 30 : ℝ) ^ 2 ≤ lam 4 ^ 2 := by linarith
    nlinarith [hlam_pos 4]
  exact ⟨lam, f, hlam_mono, hlam_pos, hlam_ge_r, hlam4, hlam4.trans (hlam_mono (by decide)),
    fun x hx y hy i ↦ hwidth x y hx hy i, hvol⟩

private lemma heisenberg_gramSchmidt_bound {lam : Fin 6 → ℝ} (hlam_mono : Monotone lam)
    (hlam_pos : ∀ i, 0 < lam i) (f : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)))
    {v₀ iv₀ : EuclideanSpace ℝ (Fin 6)} (hv0 : v₀ 0 = 1) (hv1 : v₀ 1 = 0)
    (hiv0 : iv₀ 0 = 0) (hiv1 : iv₀ 1 = 1)
    (hq1 : ‖proj4 v₀‖ ≤ 1 / 2) (hq2 : ‖proj4 iv₀‖ ≤ 1 / 2)
    (hv_bd : ∀ i : Fin 6, |⟪v₀, f i⟫_ℝ| ≤ 15 * lam i)
    (hiv_bd : ∀ i : Fin 6, |⟪iv₀, f i⟫_ℝ| ≤ 15 * lam i) :
    ∃ U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      ∀ (y : EuclideanSpace ℝ (Fin 4)) {B : ℝ}, 0 ≤ B → ‖y‖ ≤ 1 / 2 →
        (∀ j : Fin 4, lam ⟨j.val, by omega⟩ < 1 / 64 →
          |⟪y, proj4 (f ⟨j.val, by omega⟩)⟫_ℝ| ≤ B * lam ⟨j.val, by omega⟩) →
        ∀ i : Fin 4, |⟪y, U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ| ≤
          (192 * B + 32) * lam ⟨i.val, by omega⟩ := by
  classical
  let smallSet := Finset.univ.filter fun j : Fin 4 ↦ lam ⟨j.val, by omega⟩ < 1 / 64
  let m : ℕ := smallSet.card
  have hm_lt (j : Fin 4) (hj : j.val < m) : lam ⟨j.val, by omega⟩ < 1 / 64 := by
    by_contra hge; push Not at hge
    have hsub : smallSet ⊆ Finset.univ.filter fun k : Fin 4 ↦ k < j := fun k hk ↦ by
      rw [Finset.mem_filter] at hk ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hkj; push Not at hkj
      exact absurd hk.2 (not_lt.mpr (hge.trans (hlam_mono hkj)))
    have hcard : (Finset.univ.filter fun k : Fin 4 ↦ k < j).card = j.val := by
      rw [show (Finset.univ.filter fun k : Fin 4 ↦ k < j) = Finset.Iio j by ext; simp,
        Fin.card_Iio]
    have hle := (Finset.card_le_card hsub).trans_eq hcard; omega
  have hm_ge (j : Fin 4) (hj : m ≤ j.val) : 1 / 64 ≤ lam ⟨j.val, by omega⟩ := by
    by_contra hlt; push Not at hlt
    have hsub : (Finset.univ.filter fun k : Fin 4 ↦ k ≤ j) ⊆ smallSet := fun k hk ↦ by
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hlam_mono hk.2) hlt⟩
    have hcard : (Finset.univ.filter fun k : Fin 4 ↦ k ≤ j).card = j.val + 1 := by
      rw [show (Finset.univ.filter fun k : Fin 4 ↦ k ≤ j) = Finset.Iic j by ext; simp,
        Fin.card_Iic]
    have hle := hcard.symm.le.trans (Finset.card_le_card hsub); omega
  let ftilde : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun j ↦ proj4 (f ⟨j.val, by omega⟩)
  have hft_le (j : Fin 4) : ‖ftilde j‖ ≤ 1 := (norm_proj4_le _).trans_eq (f.orthonormal.1 _)
  have hunit_comb (c : Fin 4 → ℝ) (hc0 : ∀ j : Fin 4, m ≤ j.val → c j = 0)
      (hc1 : ∑ j : Fin 4, c j ^ 2 = 1) : 1 / 3 ≤ ‖∑ j : Fin 4, c j • ftilde j‖ := by
    let u : EuclideanSpace ℝ (Fin 6) := ∑ j : Fin 4, c j • f ⟨j.val, by omega⟩
    have hu_norm_sq : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [u, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      rw [← hc1]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]
      have hrow : ∑ j : Fin 4, c j * ⟪f ⟨j.val, by omega⟩, f ⟨i.val, by omega⟩⟫_ℝ = c i := by
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq, f.orthonormal.1 _, one_pow, mul_one]
        · intro j _ hji; rw [f.orthonormal.2 (fun h ↦ hji (Fin.ext (Fin.mk.inj h))), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hrow, sq]
    have hsum_abs : ∑ j : Fin 4, |c j| ≤ 2 := by
      have hsq : (∑ j : Fin 4, |c j|) ^ 2 ≤ 4 * ∑ j : Fin 4, c j ^ 2 := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        nlinarith [sq_nonneg (|c 0| - |c 1|), sq_nonneg (|c 0| - |c 2|),
          sq_nonneg (|c 0| - |c 3|), sq_nonneg (|c 1| - |c 2|),
          sq_nonneg (|c 1| - |c 3|), sq_nonneg (|c 2| - |c 3|),
          sq_abs (c 0), sq_abs (c 1), sq_abs (c 2), sq_abs (c 3)]
      rw [hc1, mul_one] at hsq
      nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (c j)]
    have hvu (w : EuclideanSpace ℝ (Fin 6))
        (hw : ∀ i : Fin 6, |⟪w, f i⟫_ℝ| ≤ 15 * lam i) : |⟪w, u⟫_ℝ| ≤ 15 / 32 := by
      rw [show ⟪w, u⟫_ℝ = ∑ j : Fin 4, c j * ⟪w, f ⟨j.val, by omega⟩⟫_ℝ by
        simp only [u, inner_sum, real_inner_smul_right]]
      calc |∑ j : Fin 4, c j * ⟪w, f ⟨j.val, by omega⟩⟫_ℝ|
          ≤ ∑ j : Fin 4, |c j * ⟪w, f ⟨j.val, by omega⟩⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 4, |c j| * (15 / 64) := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; by_cases hj : j.val < m
            · exact mul_le_mul_of_nonneg_left
                ((hw _).trans (by linarith [hm_lt j hj])) (abs_nonneg _)
            · simp [hc0 j (not_lt.mp hj)]
        _ = (∑ j : Fin 4, |c j|) * (15 / 64) := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * (15 / 64) := by gcongr
        _ = 15 / 32 := by norm_num
    have hproj_u : proj4 u = ∑ j : Fin 4, c j • ftilde j := by
      simp only [u, ftilde, map_sum, map_smul]
    have hv_split : ⟪v₀, u⟫_ℝ = u 0 + ⟪proj4 v₀, proj4 u⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_six, Fin.sum_univ_four]
      simp only [proj4, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply,
        conj_trivial, hv0, hv1, mul_one, mul_zero, add_zero]; ring
    have hiv_split : ⟪iv₀, u⟫_ℝ = u 1 + ⟪proj4 iv₀, proj4 u⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_six, Fin.sum_univ_four]
      simp only [proj4, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, RCLike.inner_apply,
        conj_trivial, hiv0, hiv1, mul_one, mul_zero, zero_add]; ring
    have hu0 : |u 0| ≤ 15 / 32 + 1 / 2 * ‖proj4 u‖ := by
      have h1 := hvu v₀ hv_bd
      have h2 : |⟪proj4 v₀, proj4 u⟫_ℝ| ≤ 1 / 2 * ‖proj4 u‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq1 (norm_nonneg _))
      rw [show u 0 = ⟪v₀, u⟫_ℝ - ⟪proj4 v₀, proj4 u⟫_ℝ by linarith]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hu1 : |u 1| ≤ 15 / 32 + 1 / 2 * ‖proj4 u‖ := by
      have h1 := hvu iv₀ hiv_bd
      have h2 : |⟪proj4 iv₀, proj4 u⟫_ℝ| ≤ 1 / 2 * ‖proj4 u‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hq2 (norm_nonneg _))
      rw [show u 1 = ⟪iv₀, u⟫_ℝ - ⟪proj4 iv₀, proj4 u⟫_ℝ by linarith]
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    rw [← hproj_u]; by_contra hlt; push Not at hlt
    have h0sq : (u 0) ^ 2 ≤ (15 / 32 + 1 / 2 * (1 / 3)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu0.trans (by linarith)) 2
    have h1sq : (u 1) ^ 2 ≤ (15 / 32 + 1 / 2 * (1 / 3)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu1.trans (by linarith)) 2
    have hpsq : ‖proj4 u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith [norm_nonneg (proj4 u)]
    linarith [norm_sq_eq_add_norm_sq_proj4 u]
  let gs := InnerProductSpace.gramSchmidt ℝ ftilde
  let gn := InnerProductSpace.gramSchmidtNormed ℝ ftilde
  have hgs_lb (i : Fin 4) (hi : i.val < m) : 1 / 3 ≤ ‖gs i‖ := by
    have hdiff_mem : ftilde i - gs i ∈ Submodule.span ℝ (ftilde '' Set.Iio i) := by
      rw [sub_eq_of_eq_add (by rw [add_comm]; exact InnerProductSpace.gramSchmidt_def' ℝ ftilde i)]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      have hle_span : Submodule.span ℝ (ftilde '' Set.Iic k) ≤
          Submodule.span ℝ (ftilde '' Set.Iio i) :=
        Submodule.span_mono (Set.image_mono fun _ hx ↦ lt_of_le_of_lt hx (Finset.mem_Iio.mp hk))
      exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (hle_span (InnerProductSpace.gramSchmidt_mem_span ℝ ftilde le_rfl)))) (Submodule.coe_mem _)
    have hspan_comb : ∀ z ∈ Submodule.span ℝ (ftilde '' Set.Iio i),
        ∃ d : Fin 4 → ℝ, (∀ j, ¬ j < i → d j = 0) ∧ z = ∑ j : Fin 4, d j • ftilde j := by
      intro z hz; induction hz using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨j, hj, rfl⟩
        exact ⟨fun k ↦ if k = j then 1 else 0,
          fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hk, by simp [Finset.sum_ite_eq']⟩
      | zero => exact ⟨0, fun _ _ ↦ rfl, by simp⟩
      | add _ _ _ _ hx hy =>
        rcases hx with ⟨dx, hdx, rfl⟩; rcases hy with ⟨dy, hdy, rfl⟩
        exact ⟨dx + dy, fun j hj ↦ by simp [hdx j hj, hdy j hj],
          by simp [← Finset.sum_add_distrib, add_smul]⟩
      | smul r _ _ hx =>
        rcases hx with ⟨dx, hdx, rfl⟩
        exact ⟨fun j ↦ r * dx j, fun j hj ↦ by simp [hdx j hj],
          by simp [Finset.smul_sum, smul_smul]⟩
    obtain ⟨d, hd0, hdz⟩ := hspan_comb (ftilde i - gs i) hdiff_mem
    let c : Fin 4 → ℝ := fun j ↦ if j = i then 1 else -d j
    have hc_sum : gs i = ∑ j : Fin 4, c j • ftilde j := by
      have hi0 : d i = 0 := hd0 i (lt_irrefl i)
      have hsub : ∑ j : Fin 4, (c j + d j) • ftilde j = ftilde i := by
        have hterm (j : Fin 4) : (c j + d j) • ftilde j = if j = i then ftilde i else 0 := by
          by_cases hji : j = i <;> simp [c, hji, hi0]
        simp_rw [hterm]; simp
      have h1 : ∑ j : Fin 4, c j • ftilde j = ftilde i - ∑ j : Fin 4, d j • ftilde j := by
        rw [← hsub]; simp [add_smul, Finset.sum_add_distrib]
      rw [h1, ← hdz]; abel
    have hc0 : ∀ j : Fin 4, m ≤ j.val → c j = 0 := fun j hj ↦ by
      have hne : j ≠ i := fun h ↦ by subst h; omega
      have hlt : ¬ j < i := fun h ↦ by have : j.val < i.val := h; omega
      simp [c, hne, hd0 j hlt]
    set R2 : ℝ := ∑ j : Fin 4, c j ^ 2
    have hR2_ge : 1 ≤ R2 := by
      dsimp only [R2]
      simpa [c] using Finset.single_le_sum (f := fun j : Fin 4 ↦ c j ^ 2)
        (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ i)
    have hR_pos : 0 < √R2 := Real.sqrt_pos.mpr (by linarith)
    have hnorm_c : ∑ j : Fin 4, ((√R2)⁻¹ * c j) ^ 2 = 1 := by
      simp_rw [mul_pow, ← Finset.mul_sum, show ((√R2)⁻¹) ^ 2 = R2⁻¹ by
        rw [inv_pow, Real.sq_sqrt (by linarith)]]
      exact inv_mul_cancel₀ (by linarith)
    have hcomb := hunit_comb (fun j ↦ (√R2)⁻¹ * c j) (fun j hj ↦ by simp [hc0 j hj]) hnorm_c
    have hsm : ∑ j : Fin 4, ((√R2)⁻¹ * c j) • ftilde j = (√R2)⁻¹ • gs i := by
      rw [hc_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
    rw [hsm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)] at hcomb
    have hle_R : (√R2)⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (Real.one_le_sqrt.mpr hR2_ge))
    nlinarith [norm_nonneg (gs i)]
  let s : Set (Fin 4) := {i : Fin 4 | i.val < m}
  have hgn_ne : ∀ i ∈ s, gn i ≠ 0 := fun i hi ↦ by
    have hpos : 0 < ‖gs i‖ := lt_of_lt_of_le (by norm_num) (hgs_lb i hi)
    change (‖gs i‖ : ℝ)⁻¹ • gs i ≠ 0; simp [inv_ne_zero hpos.ne', norm_ne_zero_iff.mp hpos.ne']
  have hs_orth : Orthonormal ℝ (s.domRestrict gn) := by
    have hraw := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) ftilde
    rw [orthonormal_iff_ite] at hraw ⊢; intro i j
    have hi : gn i.1 ≠ 0 := hgn_ne i.1 i.2; have hj : gn j.1 ≠ 0 := hgn_ne j.1 j.2
    have heq := hraw ⟨i.1, hi⟩ ⟨j.1, hj⟩; simp only [Set.domRestrict_apply]
    convert heq using 2; simp [Subtype.ext_iff]
  obtain ⟨b4, hb4⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let U := (EuclideanSpace.basisFun (Fin 4) ℝ).equiv b4 (Equiv.refl (Fin 4))
  have hU_apply (i : Fin 4) : U (EuclideanSpace.basisFun (Fin 4) ℝ i) = b4 i := by
    simp [U, OrthonormalBasis.equiv_apply, EuclideanSpace.single, PiLp.single_apply]
  refine ⟨U, fun y {B} hB hy hsmall i ↦ ?_⟩
  rw [hU_apply i]
  by_cases hi : i.val < m
  · have hgeom : ∀ n : ℕ, (1 : ℝ) + ∑ k ∈ Finset.range n, 3 * (4 : ℝ) ^ k = (4 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
    have hind : ∀ n : ℕ, ∀ j : Fin 4, j.val = n → j.val < m →
        |⟪y, gn j⟫_ℝ| ≤ 3 * (4 : ℝ) ^ j.val * B * lam ⟨j.val, by omega⟩ := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro j rfl hj
        have hdef := InnerProductSpace.gramSchmidt_def' ℝ ftilde j
        have hsum_eq : ∑ k ∈ Finset.Iio j, (ℝ ∙ gs k).starProjection (ftilde j) =
            ∑ k ∈ Finset.Iio j, ⟪gn k, ftilde j⟫_ℝ • gn k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_pos : 0 < ‖gs k‖ := lt_of_lt_of_le (by norm_num)
            (hgs_lb k (lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hk)) hj))
          rw [Submodule.starProjection_singleton]
          have hgn_def : gn k = ‖gs k‖⁻¹ • gs k := rfl
          rw [hgn_def, inner_smul_left, smul_smul, RCLike.conj_to_real]
          congr 1; simp only [RCLike.ofReal_real_eq_id, id_eq]; field_simp [hk_pos.ne']
        have hgn_eq : ‖gs j‖ • gn j =
            ftilde j - ∑ k ∈ Finset.Iio j, ⟪gn k, ftilde j⟫_ℝ • gn k := by
          have h1 : ‖gs j‖ • gn j = gs j := by
            change ‖gs j‖ • (‖gs j‖⁻¹ • gs j) = gs j
            rw [smul_smul, mul_inv_cancel₀ (lt_of_lt_of_le (by norm_num) (hgs_lb j hj)).ne',
              one_smul]
          have h2 : gs j = ftilde j - ∑ k ∈ Finset.Iio j, (ℝ ∙ gs k).starProjection (ftilde j) :=
            eq_sub_of_add_eq hdef.symm
          rw [h1, h2, hsum_eq]
        have hinner_id : ‖gs j‖ * ⟪y, gn j⟫_ℝ =
            ⟪y, ftilde j⟫_ℝ - ∑ k ∈ Finset.Iio j, ⟪gn k, ftilde j⟫_ℝ * ⟪y, gn k⟫_ℝ := by
          rw [← inner_smul_right, hgn_eq, inner_sub_right, inner_sum]
          refine congrArg (⟪y, ftilde j⟫_ℝ - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [real_inner_smul_right]
        have hrec : ∑ k ∈ Finset.Iio j, |⟪gn k, ftilde j⟫_ℝ * ⟪y, gn k⟫_ℝ| ≤
            (∑ k ∈ Finset.Iio j, 3 * (4 : ℝ) ^ k.val) * (B * lam ⟨j.val, by omega⟩) := by
          rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_lt : k < j := Finset.mem_Iio.mp hk
          have hk_pos : 0 < ‖gs k‖ := lt_of_lt_of_le (by norm_num) (hgs_lb k (lt_trans hk_lt hj))
          have hgn_norm : ‖gn k‖ = 1 := by
            change ‖‖gs k‖⁻¹ • gs k‖ = 1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
              inv_mul_cancel₀ hk_pos.ne']
          have hcoef : |⟪gn k, ftilde j⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans (by rw [hgn_norm, one_mul]; exact hft_le j)
          have hk_bd : |⟪y, gn k⟫_ℝ| ≤ 3 * (4 : ℝ) ^ k.val * (B * lam ⟨j.val, by omega⟩) :=
            (ih k.val hk_lt k rfl (lt_trans hk_lt hj)).trans (by
              rw [mul_assoc (3 * (4 : ℝ) ^ k.val) B _]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hlam_mono (Fin.le_of_lt hk_lt)) hB) (by positivity))
          rw [abs_mul]
          exact (mul_le_mul hcoef hk_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hsum_range : ∑ k ∈ Finset.Iio j, 3 * (4 : ℝ) ^ k.val =
            ∑ k ∈ Finset.range j.val, 3 * (4 : ℝ) ^ k :=
          Finset.sum_nbij Fin.val
            (fun _ hk ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk)))
            (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ⟨⟨n, lt_trans (Finset.mem_range.mp hn)
              j.isLt⟩, Finset.mem_Iio.mpr (Finset.mem_range.mp hn), rfl⟩) (fun _ _ ↦ rfl)
        have hmul_abs : (1 / 3 : ℝ) * |⟪y, gn j⟫_ℝ| ≤
            (4 : ℝ) ^ j.val * (B * lam ⟨j.val, by omega⟩) := by
          calc (1 / 3 : ℝ) * |⟪y, gn j⟫_ℝ|
              ≤ ‖gs j‖ * |⟪y, gn j⟫_ℝ| := mul_le_mul_of_nonneg_right (hgs_lb j hj) (abs_nonneg _)
            _ = |‖gs j‖ * ⟪y, gn j⟫_ℝ| := by rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
            _ = |⟪y, ftilde j⟫_ℝ - ∑ k ∈ Finset.Iio j, ⟪gn k, ftilde j⟫_ℝ * ⟪y, gn k⟫_ℝ| := by
                rw [hinner_id]
            _ ≤ |⟪y, ftilde j⟫_ℝ| +
                  |∑ k ∈ Finset.Iio j, ⟪gn k, ftilde j⟫_ℝ * ⟪y, gn k⟫_ℝ| := abs_sub _ _
            _ ≤ B * lam ⟨j.val, by omega⟩ +
                  ∑ k ∈ Finset.Iio j, |⟪gn k, ftilde j⟫_ℝ * ⟪y, gn k⟫_ℝ| :=
                add_le_add (hsmall j (hm_lt j hj)) (Finset.abs_sum_le_sum_abs _ _)
            _ ≤ (1 + ∑ k ∈ Finset.range j.val, 3 * (4 : ℝ) ^ k) *
                  (B * lam ⟨j.val, by omega⟩) := by rw [← hsum_range]; linarith
            _ = (4 : ℝ) ^ j.val * (B * lam ⟨j.val, by omega⟩) := by rw [hgeom j.val]
        linarith
    rw [hb4 i hi]
    have h4pow : (4 : ℝ) ^ i.val ≤ 64 := by
      calc (4 : ℝ) ^ i.val ≤ (4 : ℝ) ^ 3 :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ i.isLt)
        _ = 64 := by norm_num
    calc |⟪y, gn i⟫_ℝ| ≤ 3 * (4 : ℝ) ^ i.val * B * lam ⟨i.val, by omega⟩ := hind i.val i rfl hi
      _ ≤ 3 * 64 * B * lam ⟨i.val, by omega⟩ := by gcongr; exact (hlam_pos _).le
      _ ≤ (192 * B + 32) * lam ⟨i.val, by omega⟩ := by
          have := (hlam_pos ⟨i.val, by omega⟩).le; nlinarith
  · have hge := hm_ge i (not_lt.mp hi)
    have hcs : |⟪y, b4 i⟫_ℝ| ≤ 1 / 2 :=
      (abs_real_inner_le_norm _ _).trans (by rw [b4.orthonormal.1 i, mul_one]; exact hy)
    have hB_nonneg : 0 ≤ 192 * B * lam ⟨i.val, by omega⟩ :=
      mul_nonneg (mul_nonneg (by norm_num) hB) (hlam_pos _).le
    nlinarith

private lemma heisenberg_tube_diff_bound {K₆ : Set (EuclideanSpace ℝ (Fin 6))}
    {lam : Fin 6 → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (f : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6)))
    (hwidth : ∀ x ∈ K₆, ∀ y ∈ K₆, ∀ i, |⟪x - y, f i⟫_ℝ| ≤ 12 * lam i)
    {U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hGS : ∀ (y : EuclideanSpace ℝ (Fin 4)) {B : ℝ}, 0 ≤ B → ‖y‖ ≤ 1 / 2 →
      (∀ j : Fin 4, lam ⟨j.val, by omega⟩ < 1 / 64 →
        |⟪y, proj4 (f ⟨j.val, by omega⟩)⟫_ℝ| ≤ B * lam ⟨j.val, by omega⟩) →
      ∀ i : Fin 4, |⟪y, U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ| ≤
        (192 * B + 32) * lam ⟨i.val, by omega⟩)
    {δ : ℝ} (hδ : 0 < δ) (p k₀ : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1))
    (hmem : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → complexEuclideanEquivReal 3
      (heisenbergComplexLine ((p 0 : ℝ) * δ) ((p 1 : ℝ) * δ)
        ((p 2 : ℝ) * δ) ((p 3 : ℝ) * δ) w) ∈ K₆)
    (hmem₀ : ∀ w : ℂ, ‖w‖ ≤ 1 / 4 → complexEuclideanEquivReal 3
      (heisenbergComplexLine ((k₀ 0 : ℝ) * δ) ((k₀ 1 : ℝ) * δ)
        ((k₀ 2 : ℝ) * δ) ((k₀ 3 : ℝ) * δ) w) ∈ K₆)
    (k : Fin 4 → Fin 3) (i : Fin 4) :
    let xVec (q : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![(q 0 : ℝ) * δ, (q 1 : ℝ) * δ, (q 2 : ℝ) * δ, (q 3 : ℝ) * δ]
    |heisenbergRowMap k U (xVec p - xVec k₀) i| ≤ 18464 * lam ⟨i.val, by omega⟩ := by
  intro xVec
  set r := (p 0 : ℝ) * δ; set β₁ := (p 1 : ℝ) * δ; set β₂ := (p 2 : ℝ) * δ; set s := (p 3 : ℝ) * δ
  set r₀ := (k₀ 0 : ℝ) * δ; set β₁₀ := (k₀ 1 : ℝ) * δ
  set β₂₀ := (k₀ 2 : ℝ) * δ; set s₀ := (k₀ 3 : ℝ) * δ
  let Φ := complexEuclideanEquivReal 3
  have hx_norm : ‖xVec p - xVec k₀‖ ≤ 1 / 2 := by
    have hsq : ‖xVec p - xVec k₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hc (j : Fin 4) : ((xVec p - xVec k₀) j) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        have h1 := grid_coord_mem_Icc hδ (p j); have h2 := grid_coord_mem_Icc hδ (k₀ j)
        have hval : (xVec p - xVec k₀) j = (p j : ℝ) * δ - (k₀ j : ℝ) * δ := by
          fin_cases j <;> rfl
        rw [hval]; have habs : |(p j : ℝ) * δ - (k₀ j : ℝ) * δ| ≤ 1 / 4 :=
          abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
      simp only [Real.norm_eq_abs, sq_abs] at *; linarith
    nlinarith [norm_nonneg (xVec p - xVec k₀)]
  have hmain (m : Fin 3) : |⟪heisenbergCoeffMap m (xVec p - xVec k₀),
      U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ| ≤ 18464 * lam ⟨i.val, by omega⟩ := by
    have hle := hGS (heisenbergCoeffMap m (xVec p - xVec k₀)) (B := 96) (by norm_num)
      ((heisenbergCoeffMap_norm_le m _).trans hx_norm) (fun j _ ↦ ?_) i
    · linarith
    · rw [← inner_embed4_left]
      have hd0 := heisenbergComplexLine_diff_eq_embed4 r β₁ β₂ s r₀ β₁₀ β₂₀ s₀ 0
      simp only [Complex.zero_re, Complex.zero_im, zero_smul, add_zero] at hd0
      have hw0 := hwidth _ (hmem 0 (by norm_num)) _ (hmem₀ 0 (by norm_num)) ⟨j.val, by omega⟩
      have hsec : ∀ {w : ℂ} (hw : ‖w‖ ≤ 1 / 4) {m' : Fin 3},
          embed4 (heisenbergCoeffMap m' (xVec p - xVec k₀)) =
            (4 : ℝ) • ((Φ (heisenbergComplexLine r β₁ β₂ s w) -
              Φ (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w)) -
              (Φ (heisenbergComplexLine r β₁ β₂ s 0) -
              Φ (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ 0))) →
          |⟪embed4 (heisenbergCoeffMap m' (xVec p - xVec k₀)),
            f ⟨j.val, by omega⟩⟫_ℝ| ≤ 96 * lam ⟨j.val, by omega⟩ := by
        intro w hw m' hlin
        rw [hlin, inner_smul_left, inner_sub_left, RCLike.conj_to_real, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have ww := hwidth _ (hmem w hw) _ (hmem₀ w hw) ⟨j.val, by omega⟩
        linarith [abs_sub ⟪Φ (heisenbergComplexLine r β₁ β₂ s w) -
          Φ (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ w), f ⟨j.val, by omega⟩⟫_ℝ
          ⟪Φ (heisenbergComplexLine r β₁ β₂ s 0) -
          Φ (heisenbergComplexLine r₀ β₁₀ β₂₀ s₀ 0), f ⟨j.val, by omega⟩⟫_ℝ]
      fin_cases m <;> dsimp
      · change |⟪embed4 (heisenbergCoeffMap 0 (WithLp.toLp 2 ![r, β₁, β₂, s] -
          WithLp.toLp 2 ![r₀, β₁₀, β₂₀, s₀])), f ⟨j.val, by omega⟩⟫_ℝ| ≤ _
        rw [← hd0]; exact hw0.trans (by linarith [hlam_pos ⟨j.val, by omega⟩])
      · refine hsec (w := 1 / 4) (by norm_num) ?_
        have hd1 := heisenbergComplexLine_diff_eq_embed4 r β₁ β₂ s r₀ β₁₀ β₂₀ s₀ (1 / 4)
        dsimp only at hd1
        rw [show ((1 / 4 : ℂ)).re = 1 / 4 by norm_num,
          show ((1 / 4 : ℂ)).im = 0 by norm_num, zero_smul, add_zero] at hd1
        change embed4 (heisenbergCoeffMap 1 (WithLp.toLp 2 ![r, β₁, β₂, s] -
          WithLp.toLp 2 ![r₀, β₁₀, β₂₀, s₀])) = _
        rw [hd1, hd0, ← map_sub, ← map_smul]; congr 1; module
      · refine hsec (w := Complex.I / 4) (by simp) ?_
        have hd2 := heisenbergComplexLine_diff_eq_embed4 r β₁ β₂ s r₀ β₁₀ β₂₀ s₀ (Complex.I / 4)
        dsimp only at hd2
        rw [show (Complex.I / 4).re = 0 by simp,
          show (Complex.I / 4).im = 1 / 4 by simp, zero_smul, add_zero] at hd2
        change embed4 (heisenbergCoeffMap 2 (WithLp.toLp 2 ![r, β₁, β₂, s] -
          WithLp.toLp 2 ![r₀, β₁₀, β₂₀, s₀])) = _
        rw [hd2, hd0, ← map_sub, ← map_smul]; congr 1; module
  rw [heisenbergRowMap_apply]; exact hmain (k i)

private lemma heisenberg_box_pack_bound {δ c_det : ℝ} (hδ : 0 < δ) (hc : 0 < c_det)
    {k : Fin 4 → Fin 3} {U : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hk_det : c_det ≤ |LinearMap.det (heisenbergRowMap k U)|)
    {lam : Fin 6 → ℝ} (hlam_pos : ∀ i, 0 < lam i) (hlam_ge_δ : ∀ i, δ / 6 ≤ lam i)
    (X_K : Finset (Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1))) (k₀ : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1))
    (hL_bd : ∀ p ∈ X_K, ∀ i : Fin 4,
      |heisenbergRowMap k U (WithLp.toLp 2 ![(p 0 : ℝ) * δ, (p 1 : ℝ) * δ,
        (p 2 : ℝ) * δ, (p 3 : ℝ) * δ] -
        WithLp.toLp 2 ![(k₀ 0 : ℝ) * δ, (k₀ 1 : ℝ) * δ, (k₀ 2 : ℝ) * δ, (k₀ 3 : ℝ) * δ]) i| ≤
        18464 * lam ⟨i.val, by omega⟩) :
    (X_K.card : ℝ) * (c_det * (16 / 81) * δ ^ 4) ≤
      36940 ^ 4 * (lam 0 * lam 1 * lam 2 * lam 3) := by
  let L := heisenbergRowMap k U
  let xVec (q : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![(q 0 : ℝ) * δ, (q 1 : ℝ) * δ, (q 2 : ℝ) * δ, (q 3 : ℝ) * δ]
  let box (p : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) : EuclideanBox 4 :=
    EuclideanBox.axisBox (xVec p - xVec k₀) (fun _ ↦ δ / 3) (fun _ ↦ by positivity)
  let outerBox : EuclideanBox 4 :=
    EuclideanBox.axisBox 0 (fun i ↦ 18470 * lam ⟨i.val, by omega⟩)
      (fun i ↦ mul_pos (by norm_num) (hlam_pos _))
  have hbox_sub (p : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) (hp : p ∈ X_K) :
      L '' (box p).toSet ⊆ outerBox.toSet := by
    rintro _ ⟨y, hy, rfl⟩; rw [EuclideanBox.mem_toSet_axisBox_iff] at hy ⊢; intro i
    simp only [PiLp.zero_apply, sub_zero]
    have hynorm : ‖y - (xVec p - xVec k₀)‖ ≤ δ := by
      have hsq : ‖y - (xVec p - xVec k₀)‖ ^ 2 ≤ δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hcj (j : Fin 4) : |(y - (xVec p - xVec k₀)) j| ^ 2 ≤ (δ / 3) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hy j) 2
        have c0 := hcj 0; have c1 := hcj 1; have c2 := hcj 2; have c3 := hcj 3
        simp only [Real.norm_eq_abs, PiLp.sub_apply] at c0 c1 c2 c3 ⊢; nlinarith
      nlinarith [norm_nonneg (y - (xVec p - xVec k₀))]
    have hstep : |L (y - (xVec p - xVec k₀)) i| ≤ δ := by
      rw [show L (y - (xVec p - xVec k₀)) i = ⟪heisenbergCoeffMap (k i) (y - (xVec p - xVec k₀)),
          U (EuclideanSpace.basisFun (Fin 4) ℝ i)⟫_ℝ from heisenbergRowMap_apply k U _ i]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [U.norm_map, (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 i, mul_one]
      exact (heisenbergCoeffMap_norm_le _ _).trans hynorm
    have hadd : L y i = L (xVec p - xVec k₀) i + L (y - (xVec p - xVec k₀)) i := by
      conv_lhs => rw [show y = (xVec p - xVec k₀) + (y - (xVec p - xVec k₀)) by abel,
        map_add, PiLp.add_apply]
    rw [hadd]
    calc |L (xVec p - xVec k₀) i + L (y - (xVec p - xVec k₀)) i|
        ≤ |L (xVec p - xVec k₀) i| + |L (y - (xVec p - xVec k₀)) i| := abs_add_le _ _
      _ ≤ 18464 * lam ⟨i.val, by omega⟩ + δ := add_le_add (hL_bd p hp i) hstep
      _ ≤ 18464 * lam ⟨i.val, by omega⟩ + 6 * lam ⟨i.val, by omega⟩ := by
          gcongr; linarith [hlam_ge_δ ⟨i.val, by omega⟩]
      _ = 18470 * lam ⟨i.val, by omega⟩ := by ring
  have hL_inj : Function.Injective L :=
    (LinearMap.equivOfDetNeZero L fun h0 ↦ by rw [h0, abs_zero] at hk_det; linarith [hc]).injective
  have hbox_disj : (X_K : Set (Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1))).PairwiseDisjoint
      (fun p ↦ L '' (box p).toSet) := by
    intro p _ p' _ hne; change Disjoint (L '' (box p).toSet) (L '' (box p').toSet)
    rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy'⟩
    have hy_eq : y = y' := hL_inj hyy'.symm; subst hy_eq
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, p j ≠ p' j := by
      by_contra h0; push Not at h0; exact hne (funext h0)
    rw [EuclideanBox.mem_toSet_axisBox_iff] at hy hy'
    have hdiff1 : |(p j : ℝ) - (p' j : ℝ)| ≥ 1 := by
      have : (p j : ℤ) ≠ (p' j : ℤ) := by exact_mod_cast fun h ↦ hj (Fin.ext h)
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr this)
    have hcx : |(xVec p - xVec k₀) j - (xVec p' - xVec k₀) j| =
        |(p j : ℝ) - (p' j : ℝ)| * δ := by
      rw [show (xVec p - xVec k₀) j - (xVec p' - xVec k₀) j = ((p j : ℝ) - (p' j : ℝ)) * δ by
        fin_cases j <;> dsimp [xVec] <;> ring, abs_mul, abs_of_pos hδ]
    have htri := abs_sub_le ((xVec p - xVec k₀) j) (y j) ((xVec p' - xVec k₀) j)
    rw [abs_sub_comm ((xVec p - xVec k₀) j) (y j)] at htri
    nlinarith [hy j, hy' j]
  have hsum_meas : ∑ p ∈ X_K, volume (L '' (box p).toSet) ≤ volume outerBox.toSet := by
    rw [← measure_biUnion_finset hbox_disj fun p _ ↦
      ((box p).isCompact_toSet.image L.continuous_of_finiteDimensional).isClosed.measurableSet]
    exact measure_mono (Set.iUnion₂_subset hbox_sub)
  have hreal := ENNReal.toReal_mono outerBox.volume_toSet_lt_top.ne hsum_meas
  rw [ENNReal.toReal_sum (fun p _ ↦ ne_top_of_le_ne_top outerBox.volume_toSet_lt_top.ne
    (measure_mono (hbox_sub p ‹_›)))] at hreal
  have hbox_term (p : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) :
      c_det * (16 / 81) * δ ^ 4 ≤ (volume (L '' (box p).toSet)).toReal := by
    rw [Measure.addHaar_image_linearMap volume L (box p).toSet, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    change |LinearMap.det L| * volume.real (box p).toSet ≥ _
    rw [(box p).volume_real_toSet]; dsimp [box]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (2 * (δ / 3)) ^ 4 = (16 / 81 : ℝ) * δ ^ 4 by ring]
    exact (mul_le_mul_of_nonneg_right hk_det (by positivity)).trans_eq' (by ring)
  have houter : (volume outerBox.toSet).toReal = 36940 ^ 4 * (lam 0 * lam 1 * lam 2 * lam 3) := by
    change volume.real outerBox.toSet = _; rw [outerBox.volume_real_toSet, Fin.prod_univ_four]
    change (2 * (18470 * lam 0)) * (2 * (18470 * lam 1)) * (2 * (18470 * lam 2)) *
      (2 * (18470 * lam 3)) = _; ring
  calc (X_K.card : ℝ) * (c_det * (16 / 81) * δ ^ 4)
      = ∑ _p ∈ X_K, (c_det * (16 / 81) * δ ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ X_K, (volume (L '' (box p).toSet)).toReal := Finset.sum_le_sum fun p _ ↦ hbox_term p
    _ ≤ (volume outerBox.toSet).toReal := hreal
    _ = 36940 ^ 4 * (lam 0 * lam 1 * lam 2 * lam 3) := houter

/-- Uniform convex packing density bound `maxConvexDensity ≤ C₀` for the `δ⁻⁴`-parameter
Heisenberg tube family `MeasureTheory.heisenbergTubeFamily δ hδ` (`0 < δ ≤ 1 / 16`). -/
theorem heisenberg_maxConvexDensity_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) (1 / 16), ∀ hδ : 0 < δ,
      maxConvexDensity (heisenbergTubeFamily δ hδ) ComplexTube.toSet ≤ C₀ := by
  classical
  obtain ⟨c_det, hc_det_pos, hc_det⟩ := exists_uniform_det_heisenbergCoeffMap
  let v₄ : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
  let v₆ : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1)
  have hv₄_pos : 0 < v₄ :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).measure_lt_top.ne
  have hv₆_pos : 0 < v₆ :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 6)) 1).measure_lt_top.ne
  let C₀ : ℝ := (Real.pi / 4 * v₄) * (36940 ^ 4 * 81 * 900 / (16 * c_det * v₆))
  refine ⟨C₀, by positivity, fun δ hδ_mem hδ ↦ ?_⟩
  have hδ16 : δ ≤ 1 / 16 := hδ_mem.2
  let 𝕋 := heisenbergTubeFamily δ hδ
  rw [maxConvexDensity_def]; refine csSup_le (nonempty_convexPackDensity 𝕋 ComplexTube.toSet) ?_
  rintro _ ⟨K, hK_conv, hK_vol, rfl⟩
  let S_K := 𝕋.filter fun T ↦ T.toSet ⊆ K
  by_cases hSK_empty : S_K = ∅
  · rw [convexPackDensity_def]
    have hsum0 : ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ K} (fun T ↦ volume.real T.toSet) T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hnot : ¬ T.toSet ⊆ K := fun hsub ↦ by
        have hm : T ∈ S_K := Finset.mem_filter.mpr ⟨hT, hsub⟩
        rw [hSK_empty] at hm; exact Finset.notMem_empty T hm
      rw [Set.indicator_of_notMem hnot]
    rw [hsum0, zero_div]; positivity
  · obtain ⟨T₀, hT₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hSK_empty
    have hT₀_𝕋 : T₀ ∈ 𝕋 := (Finset.mem_filter.mp hT₀_mem).1
    have hT₀_sub : T₀.toSet ⊆ K := (Finset.mem_filter.mp hT₀_mem).2
    obtain ⟨k₀, hk₀_eq⟩ := mem_heisenbergTubeFamily_iff.mp hT₀_𝕋
    have hK_int : (interior K).Nonempty :=
      hK_conv.addHaar_pos_iff_interior_nonempty.mp (ENNReal.toReal_pos_iff.mp hK_vol).1
    have hK_bdd : Bornology.IsBounded K :=
      (Measure.isBounded_iff_measure_ne_top_of_convex volume hK_conv hK_int).mpr
        (ENNReal.toReal_pos_iff.mp hK_vol).2.ne
    let K' := closure K; let Φ := complexEuclideanEquivReal 3; let K₆ := Φ '' K'
    have hK₆_conv : Convex ℝ K₆ := hK_conv.closure.linear_image Φ.toLinearMap
    have hK₆_comp : IsCompact K₆ :=
      (isCompact_of_isClosed_isBounded isClosed_closure hK_bdd.closure).image Φ.continuous
    have hK₆_int : (interior K₆).Nonempty := by
      dsimp only [K₆]; rw [← Φ.coe_toHomeomorph, ← Φ.toHomeomorph.image_interior]
      exact (hK_int.mono (interior_mono subset_closure)).image _
    have hK₆_vol : volume.real K₆ = volume.real K := by
      rw [volume_real_image_complexEuclideanEquivReal 3 K', Measure.real, Measure.real,
        measure_congr (closure_ae_eq_of_null_frontier (hK_conv.addHaar_frontier volume))]
    have hball_T₀ : Metric.closedBall T₀.center δ ⊆ T₀.toSet := by
      intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [ComplexTube.mem_toSet_iff]
      obtain ⟨hr, hl⟩ := heisenbergTubeFamily_radius_length hT₀_𝕋; rw [hr, hl]
      set w := z - T₀.center; set c := ⟪T₀.dir, w⟫_ℂ
      have hinner : ‖c‖ ≤ δ :=
        (norm_inner_le_norm _ _).trans (by rw [T₀.norm_dir, one_mul]; exact hz)
      have hpyth : ‖w - c • T₀.dir‖ ^ 2 + ‖c‖ ^ 2 = ‖w‖ ^ 2 := by
        have hor : ⟪w - c • T₀.dir, c • T₀.dir⟫_ℝ = 0 := by
          have hc : ⟪w - c • T₀.dir, c • T₀.dir⟫_ℂ = 0 := by
            rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
              inner_self_eq_norm_sq_to_K, T₀.norm_dir]; simp [c, inner_conj_symm]; ring
          change RCLike.re (inner ℂ (w - c • T₀.dir) (c • T₀.dir)) = 0; rw [hc]; simp
        conv_rhs => rw [show w = (w - c • T₀.dir) + c • T₀.dir from (sub_add_cancel w _).symm]
        rw [norm_add_sq_real, hor, mul_zero, add_zero, norm_smul, T₀.norm_dir, mul_one]
      have hw_sq : ‖w‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hz 2
      exact ⟨by nlinarith [norm_nonneg (w - c • T₀.dir), sq_nonneg ‖c‖], hinner.trans (by linarith)⟩
    have hball_K₆ : Metric.closedBall (Φ T₀.center) δ ⊆ K₆ := by
      rintro y hy; refine ⟨Φ.symm y, subset_closure (hT₀_sub (hball_T₀ ?_)), Φ.apply_symm_apply y⟩
      rw [Metric.mem_closedBall, dist_eq_norm,
        show Φ.symm y - T₀.center = Φ.symm (y - Φ T₀.center) by rw [map_sub, Φ.symm_apply_apply],
        Φ.symm.norm_map]
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    let u₁ : EuclideanSpace ℝ (Fin 6) := Φ T₀.dir
    let u₂ : EuclideanSpace ℝ (Fin 6) := Φ (Complex.I • T₀.dir)
    have hu₁ : ‖u₁‖ = 1 := by simp [u₁, Φ.norm_map, T₀.norm_dir]
    have hu₂ : ‖u₂‖ = 1 := by simp [u₂, Φ.norm_map, norm_smul, Complex.norm_I, T₀.norm_dir]
    have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
      rw [Φ.inner_map_map]; change RCLike.re (inner ℂ T₀.dir (Complex.I • T₀.dir)) = 0
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, T₀.norm_dir]; simp
    have hdisk : ∀ t₁ t₂ : ℝ, t₁ ^ 2 + t₂ ^ 2 = 1 →
        Φ T₀.center + (1 / 2 : ℝ) • (t₁ • u₁ + t₂ • u₂) ∈ K₆ := by
      intro t₁ t₂ ht
      let α : ℂ := ((1 / 2 : ℝ) : ℂ) * ((t₁ : ℂ) + Complex.I * (t₂ : ℂ))
      have hα_norm : ‖α‖ = 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have hsq : ‖(t₁ : ℂ) + Complex.I * (t₂ : ℂ)‖ ^ 2 = 1 := by
          rw [complex_norm_sq_eq]; simp [ht]
        have hn : ‖(t₁ : ℂ) + Complex.I * (t₂ : ℂ)‖ = 1 := by
          nlinarith [norm_nonneg ((t₁ : ℂ) + Complex.I * (t₂ : ℂ))]
        rw [hn, mul_one]
      have hmem_T₀ : T₀.center + α • T₀.dir ∈ T₀.toSet := by
        rw [ComplexTube.mem_toSet_iff]
        obtain ⟨hr, hl⟩ := heisenbergTubeFamily_radius_length hT₀_𝕋; rw [hr, hl]
        have hinner : ⟪T₀.dir, α • T₀.dir⟫_ℂ = α := by
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, T₀.norm_dir]; simp
        simp [hinner, hα_norm, hδ.le]
      have heq_vec : Φ (T₀.center + α • T₀.dir) =
          Φ T₀.center + (1 / 2 : ℝ) • (t₁ • u₁ + t₂ • u₂) := by
        have hc : α • T₀.dir = (1 / 2 : ℝ) • (t₁ • T₀.dir + t₂ • (Complex.I • T₀.dir)) := by
          ext j; simp [α, smul_eq_mul, Complex.real_smul]; ring
        rw [hc, map_add, map_smul, map_add, map_smul, map_smul]
      exact ⟨T₀.center + α • T₀.dir, subset_closure (hT₀_sub hmem_T₀), heq_vec⟩
    obtain ⟨lam, f, hlam_mono, hlam_pos, hlam_ge_δ, hlam4, hlam5, hwidth, hvol_K₆⟩ :=
      exists_ordered_john_ellipsoid_six hK₆_conv hK₆_comp hK₆_int hδ hball_K₆ hu₁ hu₂ hu₁₂ hdisk
    set r₀ := (k₀ 0 : ℝ) * δ; set β₁₀ := (k₀ 1 : ℝ) * δ
    set β₂₀ := (k₀ 2 : ℝ) * δ; set s₀ := (k₀ 3 : ℝ) * δ
    have hr₀ := grid_coord_mem_Icc hδ (k₀ 0); have hβ₁₀ := grid_coord_mem_Icc hδ (k₀ 1)
    have hβ₂₀ := grid_coord_mem_Icc hδ (k₀ 2)
    let raw₀ : EuclideanSpace ℂ (Fin 3) :=
      WithLp.toLp 2 ![(1 : ℂ), (r₀ : ℂ), (β₁₀ : ℂ) - Complex.I * (β₂₀ : ℂ)]
    let v₀ : EuclideanSpace ℝ (Fin 6) := Φ raw₀
    let iv₀ : EuclideanSpace ℝ (Fin 6) := Φ (Complex.I • raw₀)
    have hraw₀_sq : ‖raw₀‖ ^ 2 = 1 + r₀ ^ 2 + β₁₀ ^ 2 + β₂₀ ^ 2 := rawDir_norm_sq r₀ β₁₀ β₂₀
    have hsum_q : r₀ ^ 2 + β₁₀ ^ 2 + β₂₀ ^ 2 ≤ 3 / 16 := by
      have h1 : r₀ ^ 2 ≤ 1 / 16 := by nlinarith [hr₀.1, hr₀.2]
      have h2 : β₁₀ ^ 2 ≤ 1 / 16 := by nlinarith [hβ₁₀.1, hβ₁₀.2]
      have h3 : β₂₀ ^ 2 ≤ 1 / 16 := by nlinarith [hβ₂₀.1, hβ₂₀.2]
      linarith
    have hraw₀_le : ‖raw₀‖ ≤ 5 / 4 := by
      have hsq : ‖raw₀‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by linarith
      nlinarith [norm_nonneg raw₀]
    have hdir_eq : T₀.dir = (‖raw₀‖⁻¹ : ℝ) • raw₀ := by
      rw [← hk₀_eq]; exact heisenbergTube_dir_eq δ r₀ β₁₀ β₂₀ s₀ hδ
    have hpos : 0 < ‖raw₀‖ := lt_of_lt_of_le one_pos (one_le_norm_rawDir r₀ β₁₀ β₂₀)
    have hv₀_eq : v₀ = ‖raw₀‖ • u₁ := by
      change Φ raw₀ = ‖raw₀‖ • Φ T₀.dir
      conv_lhs => rw [show raw₀ = ‖raw₀‖ • T₀.dir by
        rw [hdir_eq, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul], map_smul]
    have hiv₀_eq : iv₀ = ‖raw₀‖ • u₂ := by
      change Φ (Complex.I • raw₀) = ‖raw₀‖ • Φ (Complex.I • T₀.dir)
      conv_lhs => rw [show Complex.I • raw₀ = ‖raw₀‖ • (Complex.I • T₀.dir) by
        ext j; simp [hdir_eq, Complex.real_smul, smul_eq_mul]
        field_simp [Complex.ofReal_ne_zero.mpr hpos.ne'], map_smul]
    have hv_bd (i : Fin 6) : |⟪v₀, f i⟫_ℝ| ≤ 15 * lam i := by
      have hu := hwidth _ (hdisk 1 0 (by norm_num)) _ (hdisk (-1) 0 (by norm_num)) i
      rw [show (Φ T₀.center + (1 / 2 : ℝ) • ((1 : ℝ) • u₁ + (0 : ℝ) • u₂)) -
          (Φ T₀.center + (1 / 2 : ℝ) • ((-1 : ℝ) • u₁ + (0 : ℝ) • u₂)) = u₁ by module] at hu
      rw [hv₀_eq, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg raw₀)]
      nlinarith [norm_nonneg raw₀, hlam_pos i]
    have hiv_bd (i : Fin 6) : |⟪iv₀, f i⟫_ℝ| ≤ 15 * lam i := by
      have hu := hwidth _ (hdisk 0 1 (by norm_num)) _ (hdisk 0 (-1) (by norm_num)) i
      rw [show (Φ T₀.center + (1 / 2 : ℝ) • ((0 : ℝ) • u₁ + (1 : ℝ) • u₂)) -
          (Φ T₀.center + (1 / 2 : ℝ) • ((0 : ℝ) • u₁ + (-1 : ℝ) • u₂)) = u₂ by module] at hu
      rw [hiv₀_eq, inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_nonneg (norm_nonneg raw₀)]
      nlinarith [norm_nonneg raw₀, hlam_pos i]
    have hraw_comp := complexEuclideanEquivReal_three_apply raw₀
    have hiraw_comp := complexEuclideanEquivReal_three_apply (Complex.I • raw₀)
    have hv0 : v₀ 0 = 1 := by rw [show v₀ 0 = (raw₀ 0).re from hraw_comp.1]; simp [raw₀]
    have hv1 : v₀ 1 = 0 := by rw [show v₀ 1 = (raw₀ 0).im from hraw_comp.2.1]; simp [raw₀]
    have hiv0 : iv₀ 0 = 0 := by
      rw [show iv₀ 0 = ((Complex.I • raw₀) 0).re from hiraw_comp.1]; simp [raw₀]
    have hiv1 : iv₀ 1 = 1 := by
      rw [show iv₀ 1 = ((Complex.I • raw₀) 0).im from hiraw_comp.2.1]; simp [raw₀]
    have hq1 : ‖proj4 v₀‖ ≤ 1 / 2 := by
      have hsq : ‖proj4 v₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have h1 := norm_sq_eq_add_norm_sq_proj4 v₀
        have h2 : ‖v₀‖ ^ 2 = ‖raw₀‖ ^ 2 := by change ‖Φ raw₀‖ ^ 2 = _; rw [Φ.norm_map]
        rw [hv0, hv1, one_pow, zero_pow two_ne_zero, add_zero, h2, hraw₀_sq] at h1
        have h3 : ‖proj4 v₀‖ ^ 2 = r₀ ^ 2 + β₁₀ ^ 2 + β₂₀ ^ 2 := by linarith only [h1]
        rw [h3]; exact hsum_q.trans (by norm_num)
      nlinarith only [norm_nonneg (proj4 v₀), hsq]
    have hq2 : ‖proj4 iv₀‖ ≤ 1 / 2 := by
      have hsq : ‖proj4 iv₀‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have h1 := norm_sq_eq_add_norm_sq_proj4 iv₀
        have h2 : ‖iv₀‖ ^ 2 = ‖raw₀‖ ^ 2 := by
          change ‖Φ (Complex.I • raw₀)‖ ^ 2 = _
          rw [Φ.norm_map, norm_smul, Complex.norm_I, one_mul]
        rw [hiv0, hiv1, zero_pow two_ne_zero, one_pow, zero_add, h2, hraw₀_sq] at h1
        have h3 : ‖proj4 iv₀‖ ^ 2 = r₀ ^ 2 + β₁₀ ^ 2 + β₂₀ ^ 2 := by linarith only [h1]
        rw [h3]; exact hsum_q.trans (by norm_num)
      nlinarith only [norm_nonneg (proj4 iv₀), hsq]
    obtain ⟨U, hGS⟩ := heisenberg_gramSchmidt_bound hlam_mono hlam_pos f hv0 hv1 hiv0 hiv1
      hq1 hq2 hv_bd hiv_bd
    obtain ⟨k, hk_det⟩ := hc_det U
    let gridFun : (Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) → ComplexTube 3 := fun p ↦
      heisenbergTube δ ((p 0 : ℝ) * δ) ((p 1 : ℝ) * δ) ((p 2 : ℝ) * δ) ((p 3 : ℝ) * δ) hδ
    let X_K := Finset.univ.filter fun p ↦ gridFun p ∈ S_K
    have hcard_SK : S_K.card = X_K.card := by
      have himg : S_K = X_K.image gridFun := by
        ext T; simp only [S_K, X_K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hT, hTK⟩ ↦ by
            obtain ⟨p, rfl⟩ := mem_heisenbergTubeFamily_iff.mp hT; exact ⟨p, ⟨hT, hTK⟩, rfl⟩,
          fun ⟨_, hp, hT⟩ ↦ hT ▸ hp⟩
      rw [himg, Finset.card_image_of_injective X_K (heisenbergTube_grid_injective δ hδ)]
    have hL_bd (p : Fin 4 → Fin (⌊1 / (4 * δ)⌋₊ + 1)) (hp : p ∈ X_K) (i : Fin 4) :
        |heisenbergRowMap k U (WithLp.toLp 2 ![(p 0 : ℝ) * δ, (p 1 : ℝ) * δ,
          (p 2 : ℝ) * δ, (p 3 : ℝ) * δ] -
          WithLp.toLp 2 ![(k₀ 0 : ℝ) * δ, (k₀ 1 : ℝ) * δ, (k₀ 2 : ℝ) * δ, (k₀ 3 : ℝ) * δ]) i| ≤
          18464 * lam ⟨i.val, by omega⟩ := by
      have hp_sub : (gridFun p).toSet ⊆ K := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
      refine heisenberg_tube_diff_bound hlam_pos f hwidth hGS hδ p k₀ ?_ ?_ k i
      · exact fun w hw ↦ ⟨_, subset_closure (hp_sub (heisenbergComplexLine_mem_heisenbergTube hδ
          (grid_coord_mem_Icc hδ (p 0)) (grid_coord_mem_Icc hδ (p 1))
          (grid_coord_mem_Icc hδ (p 2)) hw)), rfl⟩
      · exact fun w hw ↦ ⟨_, subset_closure (hT₀_sub (hk₀_eq ▸
          heisenbergComplexLine_mem_heisenbergTube hδ hr₀ hβ₁₀ hβ₂₀ hw)), rfl⟩
    have hvol_pack :=
      heisenberg_box_pack_bound hδ hc_det_pos hk_det hlam_pos hlam_ge_δ X_K k₀ hL_bd
    have hvol_lower : (lam 0 * lam 1 * lam 2 * lam 3) * (v₆ / 900) ≤ volume.real K := by
      rw [← hK₆_vol]
      have hprod45 : (1 / 30 * (1 / 30) : ℝ) ≤ lam 4 * lam 5 :=
        mul_le_mul hlam4 hlam5 (by norm_num) (hlam_pos 4).le
      have hpos03 : 0 ≤ lam 0 * lam 1 * lam 2 * lam 3 :=
        mul_nonneg (mul_nonneg (mul_nonneg (hlam_pos 0).le (hlam_pos 1).le) (hlam_pos 2).le)
          (hlam_pos 3).le
      calc (lam 0 * lam 1 * lam 2 * lam 3) * (v₆ / 900)
          = (lam 0 * lam 1 * lam 2 * lam 3 * (1 / 30 * (1 / 30))) * v₆ := by ring
        _ ≤ (lam 0 * lam 1 * lam 2 * lam 3 * (lam 4 * lam 5)) * v₆ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod45 hpos03) hv₆_pos.le
        _ = (∏ i : Fin 6, lam i) * v₆ := by rw [Fin.prod_univ_six]; ring
        _ ≤ volume.real K₆ := hvol_K₆
    have hnum_bound :
        ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ K} (fun T ↦ volume.real T.toSet) T =
          (S_K.card : ℝ) * (Real.pi / 4 * δ ^ 4 * v₄) := by
      have h1 : ∑ T ∈ 𝕋, Set.indicator {T | T.toSet ⊆ K} (fun T ↦ volume.real T.toSet) T =
          ∑ T ∈ S_K, volume.real T.toSet := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hTK : T.toSet ⊆ K <;> simp [hTK]
      have hterm : ∀ T ∈ S_K, volume.real T.toSet = Real.pi / 4 * δ ^ 4 * v₄ := fun T hT ↦ by
        obtain ⟨hr, hl⟩ := heisenbergTubeFamily_radius_length (Finset.mem_filter.mp hT).1
        rw [T.volume_real_toSet, hr, hl]; dsimp only [v₄]; ring
      rw [h1, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [convexPackDensity_def, hnum_bound, hcard_SK, div_le_iff₀ hK_vol]
    have hmul_prod : (X_K.card : ℝ) * δ ^ 4 * (16 * c_det / 81) ≤
        36940 ^ 4 * (900 / v₆) * volume.real K := by
      have h1 : lam 0 * lam 1 * lam 2 * lam 3 ≤ 900 / v₆ * volume.real K := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hv₆_pos]; linarith
      calc (X_K.card : ℝ) * δ ^ 4 * (16 * c_det / 81)
          = (X_K.card : ℝ) * (c_det * (16 / 81) * δ ^ 4) := by ring
        _ ≤ 36940 ^ 4 * (lam 0 * lam 1 * lam 2 * lam 3) := hvol_pack
        _ ≤ 36940 ^ 4 * (900 / v₆ * volume.real K) := by gcongr
        _ = 36940 ^ 4 * (900 / v₆) * volume.real K := by ring
    have hscale : (X_K.card : ℝ) * (Real.pi / 4 * δ ^ 4 * v₄) =
        ((Real.pi / 4 * v₄) * (81 / (16 * c_det))) *
          ((X_K.card : ℝ) * δ ^ 4 * (16 * c_det / 81)) := by field_simp [hc_det_pos.ne']
    rw [hscale]
    calc ((Real.pi / 4 * v₄) * (81 / (16 * c_det))) *
          ((X_K.card : ℝ) * δ ^ 4 * (16 * c_det / 81))
        ≤ ((Real.pi / 4 * v₄) * (81 / (16 * c_det))) *
            (36940 ^ 4 * (900 / v₆) * volume.real K) := by gcongr
      _ = C₀ * volume.real K := by dsimp [C₀]; ring

/-- Refutation of the `ℂ³` complex convex-Wolff bound: for every exponent `ε < 1` and every
constant `C > 0`, the bound `typicalMultiplicity 𝕋 ComplexTube.toSet ≤ C * δ ^ (-ε) *
maxConvexDensity 𝕋 ComplexTube.toSet` fails on `MeasureTheory.heisenbergTubeFamily δ hδ`. -/
theorem not_complex_convexWolff_three {ε : ℝ} (hε : ε < 1) {C : ℝ} (hC : 0 < C) :
    ¬ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ 𝕋 : Finset (ComplexTube 3),
        (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
        typicalMultiplicity 𝕋 ComplexTube.toSet ≤
          C * δ ^ (-ε) * maxConvexDensity 𝕋 ComplexTube.toSet := by
  intro hCW
  obtain ⟨c₀, hc₀, hmult⟩ := heisenberg_typicalMultiplicity_ge
  obtain ⟨C₀, hC₀, hdens⟩ := heisenberg_maxConvexDensity_le
  set η : ℝ := 1 - ε; have hη : 0 < η := sub_pos.mpr hε
  set M : ℝ := 2 * C * C₀ / c₀; have hM : 0 < M := by positivity
  set K : ℝ := max 16 (M ^ (1 / η)); have hK16 : 16 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  set δ : ℝ := K⁻¹; have hδ : 0 < δ := inv_pos.mpr hK_pos
  have hδ16 : δ ≤ 1 / 16 := (inv_le_iff_one_le_mul₀ hK_pos).mpr (by linarith)
  have h4 : c₀ * K ≤ C * K ^ ε * C₀ := by
    have hrpow : δ ^ (-ε) = K ^ ε := by
      rw [show δ = K⁻¹ from rfl, Real.inv_rpow hK_pos.le, ← Real.rpow_neg hK_pos.le, neg_neg]
    calc c₀ * K = c₀ * δ⁻¹ := by rw [inv_inv]
      _ ≤ typicalMultiplicity (heisenbergTubeFamily δ hδ) ComplexTube.toSet :=
          hmult δ hδ hδ16
      _ ≤ C * δ ^ (-ε) * maxConvexDensity (heisenbergTubeFamily δ hδ) ComplexTube.toSet :=
          hCW δ hδ (hδ16.trans (by norm_num)) _ (fun _ hT ↦ heisenbergTubeFamily_radius_length hT)
      _ ≤ C * δ ^ (-ε) * C₀ := mul_le_mul_of_nonneg_left
          (hdens δ ⟨hδ, hδ16⟩ hδ) (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _))
      _ = C * K ^ ε * C₀ := by rw [hrpow]
  have hK_pow_pos : 0 < K ^ ε := Real.rpow_pos_of_pos hK_pos ε
  have h5 : c₀ * K ^ η ≤ C * C₀ := by
    conv_lhs at h4 => rw [show K = K ^ η * K ^ ε by rw [← Real.rpow_add hK_pos]; simp [η]]
    nlinarith [show (c₀ * K ^ η) * K ^ ε ≤ (C * C₀) * K ^ ε by linarith]
  have hK_eta : M ≤ K ^ η := by
    calc M = (M ^ (1 / η)) ^ η := by
          rw [← Real.rpow_mul hM.le, one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ K ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hM.le _) (le_max_right _ _) hη.le
  have h6 : 2 * C * C₀ ≤ c₀ * K ^ η := by
    have h7 : c₀ * M = 2 * C * C₀ := by dsimp [M]; field_simp [hc₀.ne']
    nlinarith [mul_le_mul_of_nonneg_left hK_eta hc₀.le]
  linarith [mul_pos hC hC₀]

end BoundedConvexDensity

end MeasureTheory

