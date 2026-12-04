/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Gram–Schmidt Determinant Identities, Successive Cancellation, and PSD Rank Compression

Gram–Schmidt orthogonal-projection identities, parallel compute–forward (PCS) to SIMO
successive-cancellation matrix reductions, and rank-preserving column-space compression of
positive-semidefinite covariance matrices:

1. **Gram–Schmidt determinant identity & orthogonal projection**:
   exact identity `((∏ i, ‖gramSchmidt 𝕜 v i‖ ^ 2 : ℝ) : 𝕜) = (Matrix.gram 𝕜 v).det`
   for arbitrary finite families in any inner product space
   (`PaperLib.Matrix.det_gram_eq_prod_norm_sq_gramSchmidt`,
   `PaperLib.Matrix.re_det_gram_eq_prod_norm_sq_gramSchmidt`),
   Gram–Schmidt as orthogonal-complement projection
   (`PaperLib.InnerProductSpace.gramSchmidt_eq_starProjection_orthogonal`), and quadratic distance
   optimality (`PaperLib.InnerProductSpace.norm_gramSchmidt_sq_le_norm_sub_sum`,
   `PaperLib.InnerProductSpace.exists_sub_sum_eq_gramSchmidt`).
2. **PCS-to-SIMO successive cancellation & sum-rate reduction**:
   closed-form matrix projection
   (`PaperLib.InformationTheory.gramSchmidt_euclidean_eq_proj_mulVec`),
   single-stage residual noise minimization
   (`PaperLib.InformationTheory.pcs_stage_noiseVar_ge_gramSchmidt`),
   unconditional PCS determinant product
   (`PaperLib.InformationTheory.pcs_prod_norm_sq_gramSchmidt_mul_det`),
   and unimodular logarithmic sum-rate identity
   (`PaperLib.InformationTheory.pcs_sum_log_rate_eq`).
3. **Rank-preserving PSD column-space compression & MAC sum capacity**:
   thin full-column-rank spectral factorizations `B₀ : Matrix t (Fin K.rank) 𝕜` with
   `B₀ * B₀ᴴ = K` and `(B₀ᴴ * B₀).PosDef`
   (`PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_rank`), padded square
   factorizations with trailing zero columns
   (`PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fromCols_zero`,
   `PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_compressed`), and MIMO MAC
   sum-capacity equivalence (`PaperLib.InformationTheory.pcs_sum_log_rate_eq_sum_capacity`).
4. **Non-vacuity & sharpness checks**:
   private witnesses verify singular rank-1 PCS behavior and the unpivoted-Cholesky
   leading-zero-column obstruction.

## Main declarations

* `PaperLib.Matrix.det_gram_eq_prod_norm_sq_gramSchmidt`,
  `PaperLib.Matrix.re_det_gram_eq_prod_norm_sq_gramSchmidt`
* `PaperLib.InnerProductSpace.gramSchmidt_eq_starProjection_orthogonal`,
  `PaperLib.InnerProductSpace.norm_gramSchmidt_sq_le_norm_sub_sum`,
  `PaperLib.InnerProductSpace.exists_sub_sum_eq_gramSchmidt`
* `PaperLib.InformationTheory.gramSchmidt_euclidean_eq_proj_mulVec`,
  `PaperLib.InformationTheory.pcs_stage_noiseVar_ge_gramSchmidt`,
  `PaperLib.InformationTheory.pcs_prod_norm_sq_gramSchmidt_mul_det`,
  `PaperLib.InformationTheory.pcs_sum_log_rate_eq`
* `PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_rank`,
  `PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fromCols_zero`,
  `PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_compressed`
* `PaperLib.InformationTheory.pcs_sum_log_rate_eq_sum_capacity`
-/

public section

open scoped ComplexOrder MatrixOrder RealInnerProductSpace

/-! ### 1. Gram–Schmidt Determinant Identity and Orthogonal Projection -/

namespace PaperLib.Matrix

open _root_.Matrix

section GramSchmidtDet

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- **Gram–Schmidt determinant product identity**: in any inner product space `E`, for any finite
linearly ordered family `v : ι → E` (even linearly dependent), the product of the squared
Gram–Schmidt residual norms equals the Gram determinant:
`((∏ i, ‖InnerProductSpace.gramSchmidt 𝕜 v i‖ ^ 2 : ℝ) : 𝕜) = (gram 𝕜 v).det`. -/
theorem det_gram_eq_prod_norm_sq_gramSchmidt (v : ι → E) :
    ((∏ i, ‖InnerProductSpace.gramSchmidt 𝕜 v i‖ ^ 2 : ℝ) : 𝕜) = (gram 𝕜 v).det := by
  by_cases hv : LinearIndependent 𝕜 v
  · let W := Submodule.span 𝕜 (Set.range v)
    have hfinW : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range v)
    let w : ι → W := fun i ↦ ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
    have hw_li : LinearIndependent 𝕜 w := LinearIndependent.of_comp W.subtype hv
    have hcard : Module.finrank 𝕜 W = Fintype.card ι := by
      rw [finrank_span_eq_card hv]
    let e := InnerProductSpace.gramSchmidtOrthonormalBasis hcard w
    let b : OrthonormalBasis ι 𝕜 W := (stdOrthonormalBasis 𝕜 W).reindex
      ((finCongr hcard).trans (Fintype.equivFin ι).symm)
    have hgram : gram 𝕜 w = gram 𝕜 v := by
      ext i j
      simp [w]
    have hdet_sq : (gram 𝕜 w).det = (‖b.toBasis.det w‖ : 𝕜) ^ 2 :=
      b.det_gram_eq_norm_det_sq w
    have hdet_factor : b.toBasis.det w = b.toBasis.det e * e.toBasis.det w := by
      have h := congrArg (fun φ ↦ φ w) (b.toBasis.det.eq_smul_basis_det e.toBasis)
      simpa [smul_eq_mul] using h
    have hnorm_e : ‖b.toBasis.det e‖ = 1 := b.det_to_matrix_orthonormalBasis e
    have he_det : e.toBasis.det w =
        ∏ i, inner 𝕜 (e i) (w i) := InnerProductSpace.gramSchmidtOrthonormalBasis_det hcard w
    have hgs_sub : ∀ i : ι, ((InnerProductSpace.gramSchmidt 𝕜 (E := W) w i : W) : E) =
        InnerProductSpace.gramSchmidt 𝕜 v i := by
      intro i
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have hw := congrArg Subtype.val (InnerProductSpace.gramSchmidt_def'' 𝕜 w i)
        have hv' := InnerProductSpace.gramSchmidt_def'' 𝕜 v i
        simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul] at hw
        have hsum : ∑ j ∈ Finset.Iio i,
            (inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 (E := W) w j) (w i) /
              (‖InnerProductSpace.gramSchmidt 𝕜 (E := W) w j‖ : 𝕜) ^ 2) •
              ((InnerProductSpace.gramSchmidt 𝕜 (E := W) w j : W) : E) =
            ∑ j ∈ Finset.Iio i,
              (inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v j) (v i) /
                (‖InnerProductSpace.gramSchmidt 𝕜 v j‖ : 𝕜) ^ 2) •
                InnerProductSpace.gramSchmidt 𝕜 v j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_lt : j < i := Finset.mem_Iio.mp hj
          have hinner : inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 (E := W) w j) (w i) =
              inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v j) (v i) := by
            simp [w, ← ih j hj_lt]
          have hnorm : ‖InnerProductSpace.gramSchmidt 𝕜 (E := W) w j‖ =
              ‖InnerProductSpace.gramSchmidt 𝕜 v j‖ := by
            simp [← ih j hj_lt]
          rw [hinner, hnorm, ih j hj_lt]
        rw [hsum] at hw
        have hw' : ((InnerProductSpace.gramSchmidt 𝕜 (E := W) w i : W) : E) +
            ∑ j ∈ Finset.Iio i,
              (inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v j) (v i) /
                (‖InnerProductSpace.gramSchmidt 𝕜 v j‖ : 𝕜) ^ 2) •
                InnerProductSpace.gramSchmidt 𝕜 v j =
            InnerProductSpace.gramSchmidt 𝕜 v i +
            ∑ j ∈ Finset.Iio i,
              (inner 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v j) (v i) /
                (‖InnerProductSpace.gramSchmidt 𝕜 v j‖ : 𝕜) ^ 2) •
                InnerProductSpace.gramSchmidt 𝕜 v j := by
          have hvw : (w i : E) = v i := rfl
          exact hw.symm.trans (hvw.trans hv')
        exact add_right_cancel hw'
    have hgs_eq : ∀ i, ‖InnerProductSpace.gramSchmidt 𝕜 w i‖ =
        ‖InnerProductSpace.gramSchmidt 𝕜 v i‖ := fun i ↦ by
      rw [← hgs_sub i]
      rfl
    have he_inner : ∀ i, inner 𝕜 (e i) (w i) =
        (‖InnerProductSpace.gramSchmidt 𝕜 w i‖ : 𝕜) := fun i ↦ by
      have hne : InnerProductSpace.gramSchmidtNormed 𝕜 w i ≠ 0 := by
        simpa [InnerProductSpace.gramSchmidtNormed] using
          InnerProductSpace.gramSchmidt_ne_zero i hw_li
      rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hcard hne,
        InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    rw [← hgram, hdet_sq, hdet_factor, norm_mul, hnorm_e, one_mul, he_det]
    simp_rw [he_inner, norm_prod, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      Finset.prod_pow, ← RCLike.ofReal_pow, hgs_eq]
  · have hdet0 : (gram 𝕜 v).det = 0 := by
      rwa [← det_gram_ne_zero_iff_linearIndependent (𝕜 := 𝕜), not_not] at hv
    have hex0 : ∃ i, InnerProductSpace.gramSchmidt 𝕜 v i = 0 := by
      by_contra hne
      push Not at hne
      have hgs_li : LinearIndependent 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v) :=
        linearIndependent_of_ne_zero_of_inner_eq_zero hne fun _ _ hne' ↦
          InnerProductSpace.gramSchmidt_orthogonal 𝕜 v hne'
      have hrank : Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v)) = Fintype.card ι := by
        rw [← InnerProductSpace.span_gramSchmidt 𝕜 v, finrank_span_eq_card hgs_li]
      exact hv (linearIndependent_iff_card_eq_finrank_span.2 hrank.symm)
    obtain ⟨i₀, hi₀⟩ := hex0
    have hprod0 : (∏ i, ‖InnerProductSpace.gramSchmidt 𝕜 v i‖ ^ 2 : ℝ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0, hdet0, RCLike.ofReal_zero]

/-- Real-part form of `PaperLib.Matrix.det_gram_eq_prod_norm_sq_gramSchmidt`. -/
theorem re_det_gram_eq_prod_norm_sq_gramSchmidt (v : ι → E) :
    ∏ i, ‖InnerProductSpace.gramSchmidt 𝕜 v i‖ ^ 2 = RCLike.re (gram 𝕜 v).det := by
  have h := congrArg RCLike.re (det_gram_eq_prod_norm_sq_gramSchmidt (𝕜 := 𝕜) v)
  simpa only [RCLike.ofReal_re] using h

end GramSchmidtDet

end PaperLib.Matrix

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section OrthogonalProjection

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι]

private lemma gramSchmidt_prefix_sum_mem (v : ι → E) (j : ι) :
    (∑ i ∈ Finset.Iio j,
      (⟪gramSchmidt 𝕜 v i, v j⟫_𝕜 / (‖gramSchmidt 𝕜 v i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 v i) ∈
      Submodule.span 𝕜 (v '' Set.Iio j) := by
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iio.2 (Finset.mem_Iio.mp hi)))
    (gramSchmidt_mem_span 𝕜 v le_rfl)

private lemma gramSchmidt_mem_orthogonal_span (v : ι → E) (j : ι) :
    gramSchmidt 𝕜 v j ∈ (Submodule.span 𝕜 (v '' Set.Iio j))ᗮ := by
  rw [← span_gramSchmidt_Iio 𝕜 v j, Submodule.mem_orthogonal']
  intro u hu
  refine Submodule.span_induction ?_ (inner_zero_right _)
    (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
  rintro _ ⟨i, hi, rfl⟩
  exact gramSchmidt_orthogonal 𝕜 v (ne_of_gt hi)

/-- **Gram–Schmidt as orthogonal-complement projection**: whenever the span of strictly earlier
vectors has an orthogonal projection, `gramSchmidt 𝕜 v j` equals the projection of `v j` onto
`(Submodule.span 𝕜 (v '' Set.Iio j))ᗮ`. -/
theorem gramSchmidt_eq_starProjection_orthogonal (v : ι → E) (j : ι)
    [(Submodule.span 𝕜 (v '' Set.Iio j)).HasOrthogonalProjection] :
    gramSchmidt 𝕜 v j = (Submodule.span 𝕜 (v '' Set.Iio j))ᗮ.starProjection (v j) := by
  let U := Submodule.span 𝕜 (v '' Set.Iio j)
  let s : E := ∑ i ∈ Finset.Iio j,
    (⟪gramSchmidt 𝕜 v i, v j⟫_𝕜 / (‖gramSchmidt 𝕜 v i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 v i
  have hv_eq : v j = s + gramSchmidt 𝕜 v j := by
    rw [gramSchmidt_def'' 𝕜 v j, add_comm]
  have hproj : U.starProjection (v j) = s :=
    Submodule.eq_starProjection_of_mem_orthogonal'
      (gramSchmidt_prefix_sum_mem v j) (gramSchmidt_mem_orthogonal_span v j) hv_eq
  rw [Submodule.starProjection_orthogonal_val, hproj]
  exact eq_sub_of_add_eq' hv_eq.symm

/-- **Quadratic distance optimality of Gram–Schmidt**: for any family `v : ι → E` and index `j`,
`‖gramSchmidt 𝕜 v j‖ ^ 2 ≤ ‖v j - ∑ i : Finset.Iio j, q i • v i.1‖ ^ 2` for every coefficient
family `q`. -/
theorem norm_gramSchmidt_sq_le_norm_sub_sum (v : ι → E) (j : ι) (q : Finset.Iio j → 𝕜) :
    ‖gramSchmidt 𝕜 v j‖ ^ 2 ≤ ‖v j - ∑ i : Finset.Iio j, q i • v i.1‖ ^ 2 := by
  let U := Submodule.span 𝕜 (v '' Set.Iio j)
  let s : E := ∑ i ∈ Finset.Iio j,
    (⟪gramSchmidt 𝕜 v i, v j⟫_𝕜 / (‖gramSchmidt 𝕜 v i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 v i
  have hw_mem : (∑ i : Finset.Iio j, q i • v i.1) ∈ U :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1,
      Finset.mem_Iio.mp i.2, rfl⟩)
  have hdecomp : v j - ∑ i : Finset.Iio j, q i • v i.1 =
      gramSchmidt 𝕜 v j + (s - ∑ i : Finset.Iio j, q i • v i.1) := by
    have hv_eq : v j = s + gramSchmidt 𝕜 v j := by
      rw [gramSchmidt_def'' 𝕜 v j, add_comm]
    rw [hv_eq]
    abel
  have hinner0 : ⟪gramSchmidt 𝕜 v j, s - ∑ i : Finset.Iio j, q i • v i.1⟫_𝕜 = 0 :=
    (Submodule.mem_orthogonal' _ _).1 (gramSchmidt_mem_orthogonal_span v j) _
      (U.sub_mem (gramSchmidt_prefix_sum_mem v j) hw_mem)
  rw [hdecomp, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner0]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- Existence of linear-combination coefficients achieving the exact Gram–Schmidt residual
`v j - ∑ i : Finset.Iio j, q i • v i.1 = gramSchmidt 𝕜 v j`. -/
theorem exists_sub_sum_eq_gramSchmidt (v : ι → E) (j : ι) :
    ∃ q : Finset.Iio j → 𝕜, v j - ∑ i : Finset.Iio j, q i • v i.1 = gramSchmidt 𝕜 v j := by
  have hs_mem := gramSchmidt_prefix_sum_mem (𝕜 := 𝕜) v j
  have hspan_eq : Submodule.span 𝕜 (v '' Set.Iio j) =
      Submodule.span 𝕜 (Set.range fun i : Finset.Iio j ↦ v i.1) := by
    congr 1
    ext x
    simp
  rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hs_mem
  obtain ⟨q, hq⟩ := hs_mem
  refine ⟨q, ?_⟩
  have hsum : ∑ i : Finset.Iio j, q i • v i.1 =
      ∑ i ∈ Finset.Iio j,
        (⟪gramSchmidt 𝕜 v i, v j⟫_𝕜 / (‖gramSchmidt 𝕜 v i‖ : 𝕜) ^ 2) • gramSchmidt 𝕜 v i :=
    hq
  rw [hsum]
  exact sub_eq_of_eq_add (gramSchmidt_def'' 𝕜 v j)

end OrthogonalProjection

end PaperLib.InnerProductSpace

/-! ### 2. PCS-to-SIMO Successive Cancellation & Sum-Rate Reduction -/

namespace PaperLib.InformationTheory

open _root_.Matrix _root_.InnerProductSpace
open PaperLib.Matrix PaperLib.InnerProductSpace

section PCSReduction

variable {𝕜 m r : Type*}

/-- **Closed-form matrix projection formula for Gram–Schmidt**: in `EuclideanSpace 𝕜 m`, for
`v : Fin k → EuclideanSpace 𝕜 m` and stage `j : Fin k`, let `V_j : Matrix m (Fin j) 𝕜` be the
matrix whose columns are `v 0, ..., v (j - 1)`. When those `j` columns are linearly independent,
`(V_jᴴ * V_j).PosDef`, and
`(1 - V_j * (V_jᴴ * V_j)⁻¹ * V_jᴴ) *ᵥ (v j).ofLp = (gramSchmidt 𝕜 v j).ofLp`,
with optimal cancellation coefficients `q* = (V_jᴴ * V_j)⁻¹ *ᵥ (V_jᴴ *ᵥ (v j).ofLp)`. -/
theorem gramSchmidt_euclidean_eq_proj_mulVec [RCLike 𝕜] [Fintype m] [DecidableEq m] {k : ℕ}
    (v : Fin k → EuclideanSpace 𝕜 m) (j : Fin k)
    (hli : LinearIndependent 𝕜 (fun i : Fin j ↦ v (Fin.castLE j.isLt.le i))) :
    let V_j : Matrix m (Fin j) 𝕜 := Matrix.of fun a i ↦ (v (Fin.castLE j.isLt.le i)).ofLp a
    let q_opt : Fin j → 𝕜 := (V_jᴴ * V_j)⁻¹ *ᵥ (V_jᴴ *ᵥ (v j).ofLp)
    (V_jᴴ * V_j).PosDef ∧
      v j - ∑ i : Fin j, q_opt i • v (Fin.castLE j.isLt.le i) = gramSchmidt 𝕜 v j ∧
      (1 - V_j * (V_jᴴ * V_j)⁻¹ * V_jᴴ) *ᵥ (v j).ofLp = (gramSchmidt 𝕜 v j).ofLp := by
  intro V_j q_opt
  have hgram_eq : V_jᴴ * V_j = Matrix.gram 𝕜 (fun i : Fin j ↦ v (Fin.castLE j.isLt.le i)) := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.gram_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm, V_j]
    rfl
  have hGram_pd : (V_jᴴ * V_j).PosDef := by
    rw [hgram_eq]
    exact Matrix.posDef_gram_of_linearIndependent hli
  have hdet : IsUnit (V_jᴴ * V_j).det := (isUnit_iff_isUnit_det _).mp hGram_pd.isUnit
  let U := Submodule.span 𝕜 (v '' Set.Iio j)
  have hsum_V : ∀ q : Fin j → 𝕜,
      (∑ i : Fin j, q i • v (Fin.castLE j.isLt.le i)).ofLp = V_j *ᵥ q := fun q ↦ by
    ext a
    simp [V_j, mulVec, dotProduct, mul_comm]
  let w : EuclideanSpace 𝕜 m := v j - ∑ i : Fin j, q_opt i • v (Fin.castLE j.isLt.le i)
  have hw_ofLp : w.ofLp = (1 - V_j * (V_jᴴ * V_j)⁻¹ * V_jᴴ) *ᵥ (v j).ofLp := by
    have hsub : w.ofLp = (v j).ofLp - V_j *ᵥ q_opt := by
      rw [← hsum_V q_opt]
      rfl
    dsimp only [q_opt] at hsub
    rw [hsub, sub_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hw_ortho_V : V_jᴴ *ᵥ w.ofLp = 0 := by
    rw [hw_ofLp, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec,
      ← Matrix.mul_assoc V_jᴴ (V_j * (V_jᴴ * V_j)⁻¹) V_jᴴ,
      ← Matrix.mul_assoc V_jᴴ V_j (V_jᴴ * V_j)⁻¹,
      mul_nonsing_inv _ hdet, Matrix.one_mul, sub_self]
  have hmem_U : (∑ i : Fin j, q_opt i • v (Fin.castLE j.isLt.le i)) ∈ U :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨Fin.castLE j.isLt.le i, Fin.lt_def.mpr i.isLt, rfl⟩)
  have hw_ortho_U : w ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨i, hi, rfl⟩
    let i' : Fin j := ⟨i.1, hi⟩
    have hi'_eq : Fin.castLE j.isLt.le i' = i := by ext; rfl
    have hinner : ⟪v i, w⟫_𝕜 = (V_jᴴ *ᵥ w.ofLp) i' := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, ← hi'_eq]
      simp [V_j, mulVec, dotProduct, mul_comm]
    rw [hinner, hw_ortho_V, Pi.zero_apply]
  have hproj : U.starProjection (v j) = ∑ i : Fin j, q_opt i • v (Fin.castLE j.isLt.le i) :=
    Submodule.eq_starProjection_of_mem_orthogonal' hmem_U hw_ortho_U
      ((sub_add_cancel (v j) _).symm.trans (add_comm _ _))
  have hw_gs : w = gramSchmidt 𝕜 v j := by
    rw [gramSchmidt_eq_starProjection_orthogonal v j, Submodule.starProjection_orthogonal_val,
      hproj]
  exact ⟨hGram_pd, hw_gs, by rw [← hw_gs, hw_ofLp]⟩

private lemma norm_sq_euclid {𝕜 p : Type*} [RCLike 𝕜] [Fintype p] (z : EuclideanSpace 𝕜 p) :
    ‖z‖ ^ 2 = RCLike.re (star z.ofLp ⬝ᵥ z.ofLp) := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma star_mulVec_dotProduct {𝕜 p q : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype p] [Fintype q] (M : Matrix p q 𝕜) (x : q → 𝕜) (y : p → 𝕜) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, dotProduct_mulVec]

private lemma dotProduct_mulVec_star {𝕜 p q : Type*} [CommRing 𝕜] [StarRing 𝕜]
    [Fintype p] [Fintype q] (M : Matrix p q 𝕜) (y : p → 𝕜) (x : q → 𝕜) :
    star y ⬝ᵥ (M *ᵥ x) = star (Mᴴ *ᵥ y) ⬝ᵥ x := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- **Single-stage PCS noise variance minimization**: given channel `Htilde : Matrix r (Fin k) 𝕜`,
diagonal scale `d : Fin k → 𝕜`, coefficient matrix `A : Matrix (Fin k) (Fin k) 𝕜`, and factor
`L : Matrix m (Fin k) 𝕜` satisfying `Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹`, let
`v l := WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col l))`.
Then for every stage `j : Fin k`, equalizer `b : EuclideanSpace 𝕜 r`, and
`q : Fin j → 𝕜`,
`‖gramSchmidt 𝕜 v j‖ ^ 2 ≤ ‖b‖ ^ 2 + ‖WithLp.toLp 2 (diagonal d *ᵥ A.col j - Htildeᴴ *ᵥ b.ofLp -
∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)))‖ ^ 2`,
and equality is achieved by a concrete pair `(b*, q*)`. -/
theorem pcs_stage_noiseVar_ge_gramSchmidt [RCLike 𝕜] [Fintype m]
    [Fintype r] {k : ℕ} (Htilde : Matrix r (Fin k) 𝕜) (d : Fin k → 𝕜)
    (A : Matrix (Fin k) (Fin k) 𝕜) (L : Matrix m (Fin k) 𝕜)
    (hL : Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹) (j : Fin k) :
    let v : Fin k → EuclideanSpace 𝕜 m := fun l ↦ WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col l))
    (∀ (b : EuclideanSpace 𝕜 r) (q : Fin j → 𝕜),
      ‖gramSchmidt 𝕜 v j‖ ^ 2 ≤
        ‖b‖ ^ 2 + ‖WithLp.toLp 2 (diagonal d *ᵥ A.col j - Htildeᴴ *ᵥ b.ofLp -
          ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)))‖ ^ 2) ∧
      (∃ (b : EuclideanSpace 𝕜 r) (q : Fin j → 𝕜),
        ‖b‖ ^ 2 + ‖WithLp.toLp 2 (diagonal d *ᵥ A.col j - Htildeᴴ *ᵥ b.ofLp -
          ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)))‖ ^ 2 =
          ‖gramSchmidt 𝕜 v j‖ ^ 2) := by
  classical
  intro v
  have hS_pd : (1 + Htilde * Htildeᴴ).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose Htilde)
  have hS_det : IsUnit (1 + Htilde * Htildeᴴ).det := (isUnit_iff_isUnit_det _).mp hS_pd.isUnit
  have hW_id : (1 + Htildeᴴ * Htilde)⁻¹ = 1 - Htildeᴴ * (1 + Htilde * Htildeᴴ)⁻¹ * Htilde := by
    have h := (PosDef.one (n := Fin k) (R := 𝕜)).woodbury_inv_eq_sub
      (PosDef.one (n := r) (R := 𝕜)) Htilde
    simpa [inv_one] using h
  have hquad_step : ∀ (u : Fin k → 𝕜) (b : EuclideanSpace 𝕜 r),
      RCLike.re (star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u)) ≤
        ‖b‖ ^ 2 + ‖WithLp.toLp 2 (u - Htildeᴴ *ᵥ b.ofLp)‖ ^ 2 ∧
        (b = WithLp.toLp 2 ((1 + Htilde * Htildeᴴ)⁻¹ *ᵥ (Htilde *ᵥ u)) →
          ‖b‖ ^ 2 + ‖WithLp.toLp 2 (u - Htildeᴴ *ᵥ b.ofLp)‖ ^ 2 =
            RCLike.re (star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u))) := by
    intro u b
    let b_opt : r → 𝕜 := (1 + Htilde * Htildeᴴ)⁻¹ *ᵥ (Htilde *ᵥ u)
    let δ : r → 𝕜 := b.ofLp - b_opt
    have hb_opt_eq : (1 + Htilde * Htildeᴴ) *ᵥ b_opt = Htilde *ᵥ u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hS_det, one_mulVec]
    have hquad_b : star b.ofLp ⬝ᵥ b.ofLp +
          star (u - Htildeᴴ *ᵥ b.ofLp) ⬝ᵥ (u - Htildeᴴ *ᵥ b.ofLp) =
        star b.ofLp ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b.ofLp) - star u ⬝ᵥ (Htildeᴴ *ᵥ b.ofLp) -
          star (Htildeᴴ *ᵥ b.ofLp) ⬝ᵥ u + star u ⬝ᵥ u := by
      simp only [star_sub, sub_dotProduct, dotProduct_sub, add_mulVec, one_mulVec, dotProduct_add]
      rw [star_mulVec_dotProduct Htildeᴴ b.ofLp (Htildeᴴ *ᵥ b.ofLp), conjTranspose_conjTranspose,
        ← mulVec_mulVec]
      abel
    have hopt_quad :
        star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt) =
          star u ⬝ᵥ ((Htildeᴴ * (1 + Htilde * Htildeᴴ)⁻¹ * Htilde) *ᵥ u) := by
      have hSinv_herm : ((1 + Htilde * Htildeᴴ)⁻¹).IsHermitian := hS_pd.inv.isHermitian
      rw [hb_opt_eq]
      dsimp only [b_opt]
      rw [star_mulVec_dotProduct (1 + Htilde * Htildeᴴ)⁻¹ (Htilde *ᵥ u) (Htilde *ᵥ u),
        hSinv_herm.eq, star_mulVec_dotProduct Htilde u
          ((1 + Htilde * Htildeᴴ)⁻¹ *ᵥ (Htilde *ᵥ u)),
        mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hcross_opt : star u ⬝ᵥ (Htildeᴴ *ᵥ b_opt) =
        star u ⬝ᵥ ((Htildeᴴ * (1 + Htilde * Htildeᴴ)⁻¹ * Htilde) *ᵥ u) := by
      simp only [b_opt, mulVec_mulVec, Matrix.mul_assoc]
    have hcross_opt' : star (Htildeᴴ *ᵥ b_opt) ⬝ᵥ u =
        star u ⬝ᵥ ((Htildeᴴ * (1 + Htilde * Htildeᴴ)⁻¹ * Htilde) *ᵥ u) := by
      rw [star_mulVec_dotProduct Htildeᴴ b_opt u, conjTranspose_conjTranspose, ← hb_opt_eq,
        hopt_quad]
    have hδ_quad :
        star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ) + star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u) =
          star b.ofLp ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b.ofLp) - star u ⬝ᵥ (Htildeᴴ *ᵥ b.ofLp) -
            star (Htildeᴴ *ᵥ b.ofLp) ⬝ᵥ u + star u ⬝ᵥ u := by
      have hb_eq : b.ofLp = δ + b_opt := by simp [δ]
      have hW_mul : star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u) =
          star u ⬝ᵥ u - star u ⬝ᵥ ((Htildeᴴ * (1 + Htilde * Htildeᴴ)⁻¹ * Htilde) *ᵥ u) := by
        rw [hW_id, sub_mulVec, one_mulVec, dotProduct_sub]
      have hsymm : star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt) =
          star (Htildeᴴ *ᵥ δ) ⬝ᵥ u := by
        rw [hb_opt_eq, star_mulVec_dotProduct Htildeᴴ δ u, conjTranspose_conjTranspose]
      have hsymm' : star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ) =
          star u ⬝ᵥ (Htildeᴴ *ᵥ δ) := by
        rw [dotProduct_mulVec_star (1 + Htilde * Htildeᴴ) b_opt δ, hS_pd.isHermitian.eq,
          hb_opt_eq, star_mulVec_dotProduct Htilde u δ]
      calc
        star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ) + star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u)
            = star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ) + star u ⬝ᵥ u -
                star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt) := by
              rw [hW_mul, hopt_quad]; abel
        _ = (star (δ + b_opt) ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ (δ + b_opt)) -
              star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt) -
              star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ) -
              star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt)) +
              star u ⬝ᵥ u - star b_opt ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b_opt) := by
              simp only [star_add, add_dotProduct, mulVec_add, dotProduct_add]; abel
        _ = star b.ofLp ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b.ofLp) -
              (star (Htildeᴴ *ᵥ δ) ⬝ᵥ u + star (Htildeᴴ *ᵥ b_opt) ⬝ᵥ u) -
              (star u ⬝ᵥ (Htildeᴴ *ᵥ δ) + star u ⬝ᵥ (Htildeᴴ *ᵥ b_opt)) + star u ⬝ᵥ u := by
              rw [← hb_eq, hsymm, hsymm', hcross_opt, hcross_opt', hopt_quad]; abel
        _ = star b.ofLp ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ b.ofLp) - star u ⬝ᵥ (Htildeᴴ *ᵥ b.ofLp) -
              star (Htildeᴴ *ᵥ b.ofLp) ⬝ᵥ u + star u ⬝ᵥ u := by
              rw [← add_dotProduct, ← dotProduct_add, ← star_add, ← mulVec_add, ← hb_eq]
              abel
    have hnorm_sum : ‖b‖ ^ 2 + ‖WithLp.toLp 2 (u - Htildeᴴ *ᵥ b.ofLp)‖ ^ 2 =
        RCLike.re (star δ ⬝ᵥ ((1 + Htilde * Htildeᴴ) *ᵥ δ)) +
          RCLike.re (star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u)) := by
      rw [norm_sq_euclid b, norm_sq_euclid (WithLp.toLp 2 (u - Htildeᴴ *ᵥ b.ofLp))]
      dsimp only
      rw [← map_add, hquad_b, ← hδ_quad, map_add]
    refine ⟨?_, fun hb_eq ↦ ?_⟩
    · rw [hnorm_sum]
      exact le_add_of_nonneg_left (hS_pd.posSemidef.re_dotProduct_nonneg δ)
    · have hδ0 : δ = 0 := by simp [δ, hb_eq, b_opt]
      rw [hnorm_sum, hδ0, mulVec_zero, dotProduct_zero, map_zero, zero_add]
  have hL_norm : ∀ u : Fin k → 𝕜,
      ‖WithLp.toLp 2 (L *ᵥ u)‖ ^ 2 =
        RCLike.re (star u ⬝ᵥ ((1 + Htildeᴴ * Htilde)⁻¹ *ᵥ u)) := fun u ↦ by
    rw [norm_sq_euclid (WithLp.toLp 2 (L *ᵥ u))]
    dsimp only
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hL]
  let e_fin : Fin j ≃ Finset.Iio j :=
    { toFun := fun i ↦ ⟨Fin.castLE j.isLt.le i, Finset.mem_Iio.mpr (Fin.lt_def.mpr i.isLt)⟩
      invFun := fun i ↦ ⟨i.1.1, Fin.lt_def.mp (Finset.mem_Iio.mp i.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hv_lin : ∀ (q : Fin j → 𝕜),
      WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col j -
          ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)))) =
        v j - ∑ i : Finset.Iio j, q (e_fin.symm i) • v i.1 := by
    intro q
    ext a
    simp only [v, PiLp.sub_apply, mulVec_sub, mulVec_sum, mulVec_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_apply : ∀ (f : Finset.Iio j → EuclideanSpace 𝕜 m),
        (∑ i : Finset.Iio j, f i).ofLp a = ∑ i : Finset.Iio j, (f i).ofLp a := fun f ↦ by
      simp [Finset.sum_apply]
    rw [hsum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_equiv e_fin (fun _ ↦ by simp) fun i _ ↦ by simp [e_fin]
  refine ⟨fun b q ↦ ?_, ?_⟩
  · let u := diagonal d *ᵥ A.col j -
      ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i))
    have hq1 := (hquad_step u b).1
    have hre_sub : u - Htildeᴴ *ᵥ b.ofLp = diagonal d *ᵥ A.col j - Htildeᴴ *ᵥ b.ofLp -
        ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)) := by
      dsimp only [u]; abel
    rw [← hre_sub]
    rw [← hL_norm u, hv_lin q] at hq1
    exact (norm_gramSchmidt_sq_le_norm_sub_sum v j fun i ↦ q (e_fin.symm i)).trans hq1
  · obtain ⟨q₀, hq₀⟩ := exists_sub_sum_eq_gramSchmidt (𝕜 := 𝕜) v j
    let q : Fin j → 𝕜 := fun i ↦ q₀ (e_fin i)
    let u := diagonal d *ᵥ A.col j -
      ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i))
    let b : EuclideanSpace 𝕜 r := WithLp.toLp 2 ((1 + Htilde * Htildeᴴ)⁻¹ *ᵥ (Htilde *ᵥ u))
    refine ⟨b, q, ?_⟩
    have hre_sub : u - Htildeᴴ *ᵥ b.ofLp = diagonal d *ᵥ A.col j - Htildeᴴ *ᵥ b.ofLp -
        ∑ i : Fin j, q i • (diagonal d *ᵥ A.col (Fin.castLE j.isLt.le i)) := by
      dsimp only [u]; abel
    rw [← hre_sub, (hquad_step u b).2 rfl, ← hL_norm u]
    have hsum_q : (∑ i : Finset.Iio j, q (e_fin.symm i) • v i.1) =
        ∑ i : Finset.Iio j, q₀ i • v i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [q]
    have hv_eq : WithLp.toLp 2 (L *ᵥ u) = gramSchmidt 𝕜 v j := by
      dsimp only [u]
      rw [hv_lin q, hsum_q, hq₀]
    rw [hv_eq]

/-- **PCS determinant-product identity**: for any channel `Htilde : Matrix r (Fin k) 𝕜`,
diagonal scale `d : Fin k → 𝕜`, square coefficient matrix `A : Matrix (Fin k) (Fin k) 𝕜`, and
factor `L : Matrix m (Fin k) 𝕜` with `Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹`, letting
`v j := WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col j))`, we have unconditionally:
`(∏ j, ‖gramSchmidt 𝕜 v j‖ ^ 2) * RCLike.re (1 + Htilde * Htildeᴴ).det =
‖A.det‖ ^ 2 * ∏ i, ‖d i‖ ^ 2`. -/
theorem pcs_prod_norm_sq_gramSchmidt_mul_det [RCLike 𝕜] [Fintype m]
    [Fintype r] [DecidableEq r] {k : ℕ} (Htilde : Matrix r (Fin k) 𝕜) (d : Fin k → 𝕜)
    (A : Matrix (Fin k) (Fin k) 𝕜) (L : Matrix m (Fin k) 𝕜)
    (hL : Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹) :
    let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col j))
    (∏ j : Fin k, ‖gramSchmidt 𝕜 v j‖ ^ 2) * RCLike.re (1 + Htilde * Htildeᴴ).det =
      ‖A.det‖ ^ 2 * ∏ i : Fin k, ‖d i‖ ^ 2 := by
  classical
  intro v
  let V : Matrix m (Fin k) 𝕜 := L * diagonal d * A
  have hV_col : ∀ j, V.col j = L *ᵥ (diagonal d *ᵥ A.col j) := fun j ↦ by
    ext a
    simp only [V, Matrix.mul_assoc, col_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hgram_eq : Matrix.gram 𝕜 v = Vᴴ * V := by
    ext i j
    simp only [Matrix.gram_apply, v, EuclideanSpace.inner_toLp_toLp]
    rw [← hV_col i, ← hV_col j]
    simp only [Matrix.mul_apply, conjTranspose_apply, Pi.star_apply, col_apply, dotProduct,
      mul_comm]
  have hV_gram : (Vᴴ * V).det = (star A.det * A.det) * (∏ i : Fin k, star (d i) * d i) *
      ((1 + Htilde * Htildeᴴ).det)⁻¹ := by
    have hV_mul : Vᴴ * V = Aᴴ * (diagonal d)ᴴ * (Lᴴ * L) * diagonal d * A := by
      simp only [V, conjTranspose_mul, Matrix.mul_assoc]
    have hSyl : (1 + Htildeᴴ * Htilde).det = (1 + Htilde * Htildeᴴ).det :=
      det_one_add_mul_comm Htildeᴴ Htilde
    rw [hV_mul, hL, det_mul, det_mul, det_mul, det_mul, det_conjTranspose, det_conjTranspose,
      det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', hSyl]
    rw [star_prod]
    have hprod_mul : (∏ i : Fin k, star (d i)) * (∏ i : Fin k, d i) =
        ∏ i : Fin k, star (d i) * d i := Finset.prod_mul_distrib.symm
    calc
      (star A.det * (∏ i, star (d i)) * (1 + Htilde * Htildeᴴ).det⁻¹ * ∏ i, d i) * A.det
          = (star A.det * A.det) * ((∏ i, star (d i)) * (∏ i, d i)) *
              (1 + Htilde * Htildeᴴ).det⁻¹ := by ring
      _ = (star A.det * A.det) * (∏ i, star (d i) * d i) * (1 + Htilde * Htildeᴴ).det⁻¹ := by
            rw [hprod_mul]
  have hS_pd : (1 + Htilde * Htildeᴴ).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose Htilde)
  have hS_det_real : ((RCLike.re (1 + Htilde * Htildeᴴ).det : ℝ) : 𝕜) =
      (1 + Htilde * Htildeᴴ).det :=
    hS_pd.isHermitian.ofReal_re_det
  have hS_det_pos : 0 < RCLike.re (1 + Htilde * Htildeᴴ).det := (RCLike.pos_iff.1 hS_pd.det_pos).1
  have hre_V : RCLike.re (Matrix.gram 𝕜 v).det =
      (‖A.det‖ ^ 2 * ∏ i : Fin k, ‖d i‖ ^ 2) / RCLike.re (1 + Htilde * Htildeᴴ).det := by
    have hcast : (star A.det * A.det) * (∏ i : Fin k, star (d i) * d i) *
        ((1 + Htilde * Htildeᴴ).det)⁻¹ =
        (((‖A.det‖ ^ 2 * ∏ i : Fin k, ‖d i‖ ^ 2) /
          RCLike.re (1 + Htilde * Htildeᴴ).det : ℝ) : 𝕜) := by
      have h1 : star A.det * A.det = ((‖A.det‖ ^ 2 : ℝ) : 𝕜) := by
        rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      have h2 : (∏ i : Fin k, star (d i) * d i) = ((∏ i : Fin k, ‖d i‖ ^ 2 : ℝ) : 𝕜) := by
        have hterm : ∀ i, star (d i) * d i = ((‖d i‖ ^ 2 : ℝ) : 𝕜) := fun i ↦ by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
        simp_rw [hterm, ← RCLike.ofReal_prod]
      rw [h1, h2]
      nth_rw 1 [← hS_det_real]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, div_eq_mul_inv]
    rw [hgram_eq, hV_gram, hcast, RCLike.ofReal_re]
  rw [re_det_gram_eq_prod_norm_sq_gramSchmidt, hre_V, div_mul_cancel₀ _ hS_det_pos.ne']

/-- **PCS sum-rate logarithmic identity**: when `‖A.det‖ = 1` (e.g. a unimodular integer matrix
cast to `𝕜`) and `∀ i, d i ≠ 0`, then for any permutation `π : Equiv.Perm (Fin k)`,
`∑ i, (1 / 2) * Real.log (‖d i‖ ^ 2 / ‖gramSchmidt 𝕜 v (π i)‖ ^ 2) =
(1 / 2) * Real.log (RCLike.re (1 + Htilde * Htildeᴴ).det)`. -/
theorem pcs_sum_log_rate_eq [RCLike 𝕜] [Fintype m]
    [Fintype r] [DecidableEq r] {k : ℕ} (Htilde : Matrix r (Fin k) 𝕜) (d : Fin k → 𝕜)
    (A : Matrix (Fin k) (Fin k) 𝕜) (L : Matrix m (Fin k) 𝕜)
    (hL : Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹) (hA : ‖A.det‖ = 1) (hd : ∀ i, d i ≠ 0)
    (π : Equiv.Perm (Fin k)) :
    let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col j))
    (∀ j, 0 < ‖gramSchmidt 𝕜 v j‖ ^ 2) ∧
      ∑ i : Fin k, (1 / 2 : ℝ) * Real.log (‖d i‖ ^ 2 / ‖gramSchmidt 𝕜 v (π i)‖ ^ 2) =
        (1 / 2 : ℝ) * Real.log (RCLike.re (1 + Htilde * Htildeᴴ).det) := by
  classical
  intro v
  have hprod := pcs_prod_norm_sq_gramSchmidt_mul_det Htilde d A L hL
  dsimp only at hprod
  have hS_pd : (1 + Htilde * Htildeᴴ).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose Htilde)
  have hd_pos : ∀ i, 0 < ‖d i‖ ^ 2 := fun i ↦ sq_pos_of_pos (norm_pos_iff.2 (hd i))
  have hRHS_pos : 0 < ‖A.det‖ ^ 2 * ∏ i : Fin k, ‖d i‖ ^ 2 := by
    rw [hA, one_pow, one_mul]
    exact Finset.prod_pos fun i _ ↦ hd_pos i
  have hgs_pos : ∀ j, 0 < ‖gramSchmidt 𝕜 v j‖ ^ 2 := by
    intro j
    by_contra hle
    have h0 : ‖gramSchmidt 𝕜 v j‖ ^ 2 = 0 := le_antisymm (not_lt.1 hle) (sq_nonneg _)
    have hprod0 : (∏ j' : Fin k, ‖gramSchmidt 𝕜 v j'‖ ^ 2) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    rw [hprod0, zero_mul] at hprod
    exact hRHS_pos.ne' hprod.symm
  refine ⟨hgs_pos, ?_⟩
  have hprod_d : (∏ i : Fin k, ‖d i‖ ^ 2 / ‖gramSchmidt 𝕜 v (π i)‖ ^ 2) =
      RCLike.re (1 + Htilde * Htildeᴴ).det := by
    rw [Finset.prod_div_distrib, Equiv.prod_comp π (fun j ↦ ‖gramSchmidt 𝕜 v j‖ ^ 2)]
    have hgs_prod_ne : (∏ j : Fin k, ‖gramSchmidt 𝕜 v j‖ ^ 2) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ hgs_pos j).ne'
    rw [div_eq_iff hgs_prod_ne, hA, one_pow, one_mul] at *
    exact hprod.symm.trans (mul_comm _ _)
  rw [← Finset.mul_sum,
    ← Real.log_prod (fun i _ ↦ (div_pos (hd_pos i) (hgs_pos (π i))).ne'),
    hprod_d]

end PCSReduction

end PaperLib.InformationTheory

/-! ### 3. Rank-Preserving PSD Column-Space Compression & MAC Sum Capacity -/

namespace PaperLib.Matrix

open _root_.Matrix

section PSDRankCompression

variable {𝕜 r t : Type*} [RCLike 𝕜] [Fintype t]

/-- **Thin full-column-rank spectral factorization**: every positive-semidefinite matrix
`K : Matrix t t 𝕜` factors as `K = B₀ * B₀ᴴ` with `B₀ : Matrix t (Fin K.rank) 𝕜`,
`(B₀ᴴ * B₀).PosDef`, `B₀.rank = K.rank`, and `Function.Injective B₀.mulVec`. -/
theorem PosSemidef.exists_mul_conjTranspose_self_fin_rank {K : Matrix t t 𝕜}
    (hK : K.PosSemidef) :
    ∃ B₀ : Matrix t (Fin K.rank) 𝕜,
      B₀ * B₀ᴴ = K ∧ (B₀ᴴ * B₀).PosDef ∧ B₀.rank = K.rank ∧ Function.Injective B₀.mulVec := by
  classical
  let hH := hK.isHermitian
  let μ := hH.eigenvalues
  let U : Matrix t t 𝕜 := hH.eigenvectorUnitary
  have hcard : Fintype.card {i // μ i ≠ 0} = K.rank := hH.rank_eq_card_non_zero_eigs.symm
  let e : Fin K.rank ≃ {i // μ i ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  let B₀ : Matrix t (Fin K.rank) 𝕜 :=
    Matrix.of fun i j ↦ U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜)
  have hμ_nonneg : ∀ i, 0 ≤ μ i := hK.eigenvalues_nonneg
  have hBBH : B₀ * B₀ᴴ = K := by
    have hspec : U * diagonal (fun k ↦ (μ k : 𝕜)) * Uᴴ = K := by
      have h := hH.spectral_theorem.symm
      simpa only [U, μ, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        Matrix.star_eq_conjTranspose, Function.comp_def] using h
    conv_rhs => rw [← hspec]
    ext i i'
    dsimp only [B₀]
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, diagonal_apply]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hterm : ∀ j : Fin K.rank,
        U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) *
          star (U i' (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜)) =
          U i (e j).1 * (μ (e j).1 : 𝕜) * star (U i' (e j).1) := fun j ↦ by
      rw [star_mul, RCLike.star_def, RCLike.conj_ofReal]
      have hsq : ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) * ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) =
          (μ (e j).1 : 𝕜) := by
        rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hμ_nonneg _)]
      calc
        U i (e j).1 * ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) *
            (((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) * star (U i' (e j).1))
            = U i (e j).1 * (((Real.sqrt (μ (e j).1) : ℝ) : 𝕜) *
                ((Real.sqrt (μ (e j).1) : ℝ) : 𝕜)) * star (U i' (e j).1) := by ring
        _ = U i (e j).1 * (μ (e j).1 : 𝕜) * star (U i' (e j).1) := by rw [hsq]
    simp_rw [hterm]
    rw [Equiv.sum_comp e fun s ↦ U i s.1 * (μ s.1 : 𝕜) * star (U i' s.1)]
    have hsub : (∑ s : {i // μ i ≠ 0}, U i s.1 * (μ s.1 : 𝕜) * star (U i' s.1)) =
        ∑ k ∈ Finset.univ.filter (fun k ↦ μ k ≠ 0), U i k * (μ k : 𝕜) * star (U i' k) := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun k ↦ μ k ≠ 0)]
      exact Finset.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun _ _ ↦ rfl)
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
    have hk0 : μ k = 0 := by simpa using hk
    simp [hk0]
  have hBHB : B₀ᴴ * B₀ = diagonal fun j ↦ (μ (e j).1 : 𝕜) := by
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    ext j₁ j₂
    have hU_entry : ∑ a : t, star (U a (e j₁).1) * U a (e j₂).1 =
        if j₁ = j₂ then 1 else 0 := by
      have h := congrFun₂ hU (e j₁).1 (e j₂).1
      have hinj : (e j₁).1 = (e j₂).1 ↔ j₁ = j₂ :=
        (Subtype.coe_injective.comp e.injective).eq_iff
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hinj] using h
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply]
    have hfactor : ∀ a : t,
        star (B₀ a j₁) * B₀ a j₂ =
          ((Real.sqrt (μ (e j₁).1) : ℝ) : 𝕜) * ((Real.sqrt (μ (e j₂).1) : ℝ) : 𝕜) *
            (star (U a (e j₁).1) * U a (e j₂).1) := fun a ↦ by
      simp only [B₀, Matrix.of_apply, star_mul, RCLike.star_def, RCLike.conj_ofReal]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, hU_entry]
    by_cases hj : j₁ = j₂
    · subst hj
      simp [← RCLike.ofReal_mul, Real.mul_self_sqrt (hμ_nonneg _)]
    · simp [hj]
  have hBHB_pd : (B₀ᴴ * B₀).PosDef := by
    rw [hBHB, posDef_diagonal_iff]
    intro j
    exact RCLike.ofReal_pos.2 (lt_of_le_of_ne (hμ_nonneg _) (Ne.symm (e j).2))
  have hInj : Function.Injective B₀.mulVec := by
    intro x y hxy
    have hBHB_inj := mulVec_injective_of_isUnit hBHB_pd.isUnit
    apply hBHB_inj
    rw [← mulVec_mulVec, hxy, mulVec_mulVec]
  have hrank : B₀.rank = K.rank := by
    simpa [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective B₀).mpr hInj
  exact ⟨B₀, hBBH, hBHB_pd, hrank, hInj⟩

/-- **Padded square PSD factorization with active columns first**: given `hK : K.PosSemidef` and
any channel matrix `H : Matrix r t 𝕜`, there exist a square factor `B : Matrix t t 𝕜`, an active
channel block `H_tilde : Matrix r (Fin K.rank) 𝕜`, and an equivalence
`e : Fin K.rank ⊕ Fin (Fintype.card t - K.rank) ≃ t` such that `B * Bᴴ = K`,
`(H * B).submatrix id e = fromCols H_tilde 0`, and `H_tilde * H_tildeᴴ = H * K * Hᴴ`. -/
theorem PosSemidef.exists_mul_conjTranspose_self_fromCols_zero
    {K : Matrix t t 𝕜} (hK : K.PosSemidef) (H : Matrix r t 𝕜) :
    ∃ (B : Matrix t t 𝕜) (H_tilde : Matrix r (Fin K.rank) 𝕜)
      (e : Fin K.rank ⊕ Fin (Fintype.card t - K.rank) ≃ t),
      B * Bᴴ = K ∧
        (H * B).submatrix id e = fromCols H_tilde 0 ∧
        H_tilde * H_tildeᴴ = H * K * Hᴴ := by
  classical
  obtain ⟨B₀, hBBH, -, -, -⟩ := PosSemidef.exists_mul_conjTranspose_self_fin_rank hK
  have hle : K.rank ≤ Fintype.card t := K.rank_le_card_height
  let e : Fin K.rank ⊕ Fin (Fintype.card t - K.rank) ≃ t :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))).trans (Fintype.equivFin t).symm
  let B : Matrix t t 𝕜 := (fromCols B₀ (0 : Matrix t (Fin (Fintype.card t - K.rank)) 𝕜)).submatrix
    id e.symm
  have hB_sub : B.submatrix id e = fromCols B₀ 0 := by
    ext i j
    simp [B]
  have hB_BBH : B * Bᴴ = K := by
    have h1 : B * Bᴴ = (B.submatrix id e) * (B.submatrix id e)ᴴ := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq]
      exact (Equiv.sum_comp e fun k ↦ B i k * star (B j k)).symm
    rw [h1, hB_sub, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, add_zero, hBBH]
  have hHB : (H * B).submatrix id e = fromCols (H * B₀) 0 := by
    calc
      (H * B).submatrix id e = H * B.submatrix id e := by
        ext i j
        simp [Matrix.mul_apply]
      _ = H * fromCols B₀ 0 := by rw [hB_sub]
      _ = fromCols (H * B₀) 0 := by rw [mul_fromCols, Matrix.mul_zero]
  have hH_tilde : (H * B₀) * (H * B₀)ᴴ = H * K * Hᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B₀, hBBH, Matrix.mul_assoc]
  exact ⟨B, H * B₀, e, hB_BBH, hHB, hH_tilde⟩

/-- **Trailing-zero compressed square factorization on `Fin m`**: for any
`K : Matrix (Fin m) (Fin m) 𝕜` with `K.PosSemidef` and `H : Matrix r (Fin m) 𝕜`, there exists a
`B : Matrix (Fin m) (Fin m) 𝕜` with `B * Bᴴ = K` whose active columns `j < K.rank` give
`H_tilde : Matrix r (Fin K.rank) 𝕜` with `H_tilde * H_tildeᴴ = H * K * Hᴴ` and whose trailing
columns `K.rank ≤ j.val` vanish identically in both `B` and `H * B`. -/
theorem PosSemidef.exists_mul_conjTranspose_self_fin_compressed {m : ℕ}
    {K : Matrix (Fin m) (Fin m) 𝕜} (hK : K.PosSemidef) (H : Matrix r (Fin m) 𝕜) :
    ∃ (B : Matrix (Fin m) (Fin m) 𝕜) (H_tilde : Matrix r (Fin K.rank) 𝕜),
      B * Bᴴ = K ∧
        (∀ i (j : Fin m), K.rank ≤ j.val → B i j = 0) ∧
        (∀ i (j : Fin m), K.rank ≤ j.val → (H * B) i j = 0) ∧
        (∀ i (j : Fin K.rank),
          H_tilde i j = (H * B) i (Fin.castLE (by simpa using K.rank_le_card_height) j)) ∧
        H_tilde * H_tildeᴴ = H * K * Hᴴ := by
  classical
  obtain ⟨B₀, hBBH, -, -, -⟩ := PosSemidef.exists_mul_conjTranspose_self_fin_rank hK
  have hle : K.rank ≤ m := by simpa using K.rank_le_card_height
  let e : Fin K.rank ⊕ Fin (m - K.rank) ≃ Fin m :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hle))
  let B : Matrix (Fin m) (Fin m) 𝕜 :=
    (fromCols B₀ (0 : Matrix (Fin m) (Fin (m - K.rank)) 𝕜)).submatrix id e.symm
  have hB_sub : B.submatrix id e = fromCols B₀ 0 := by
    ext i j
    simp [B]
  have hB_BBH : B * Bᴴ = K := by
    have hid : (B.submatrix id e) * (B.submatrix id e)ᴴ = B * Bᴴ := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
      ext i j
      simp
    rw [← hid, hB_sub, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows,
      conjTranspose_zero, Matrix.zero_mul, add_zero, hBBH]
  have hB_zero : ∀ i (j : Fin m), K.rank ≤ j.val → B i j = 0 := by
    intro i j hj
    have hlt : j.val - K.rank < m - K.rank := by omega
    have he_j : e.symm j = Sum.inr ⟨j.val - K.rank, hlt⟩ := by
      apply e.injective
      ext
      simp only [e, Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    simp [B, he_j]
  have hHB_zero : ∀ i (j : Fin m), K.rank ≤ j.val → (H * B) i j = 0 := by
    intro i j hj
    simp only [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hB_zero a j hj, mul_zero]
  have hH_tilde_eq : ∀ i (j : Fin K.rank),
      (H * B₀) i j = (H * B) i (Fin.castLE hle j) := by
    intro i j
    have he_j : e (Sum.inl j) = Fin.castLE hle j := by
      ext
      simp [e]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    have hj_sym : e.symm (Fin.castLE hle j) = Sum.inl j := by
      rw [← he_j, e.symm_apply_apply]
    simp [B, hj_sym]
  have hH_tilde_sq : (H * B₀) * (H * B₀)ᴴ = H * K * Hᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B₀, hBBH, Matrix.mul_assoc]
  exact ⟨B, H * B₀, hB_BBH, hB_zero, hHB_zero, hH_tilde_eq, hH_tilde_sq⟩

end PSDRankCompression

end PaperLib.Matrix

namespace PaperLib.InformationTheory

open _root_.Matrix _root_.InnerProductSpace
open PaperLib.Matrix PaperLib.InnerProductSpace

section CompressedPCSCapacity

variable {𝕜 m r t : Type*}

/-- **MIMO MAC sum-capacity equivalence for compressed active-antenna PCS**: given channel
matrices `H₁ H₂ : Matrix r t 𝕜`, PSD covariances `K₁ K₂ : Matrix t t 𝕜`, and active-stream
matrices `H_tilde₁ : Matrix r (Fin t₁) 𝕜`, `H_tilde₂ : Matrix r (Fin t₂) 𝕜` with
`H_tilde₁ * H_tilde₁ᴴ = H₁ * K₁ * H₁ᴴ` and `H_tilde₂ * H_tilde₂ᴴ = H₂ * K₂ * H₂ᴴ`,
let `Htilde := fromCols H_tilde₁ H_tilde₂` (reindexed to `Fin (t₁ + t₂)`). Then for any unimodular
`A : Matrix (Fin (t₁ + t₂)) (Fin (t₁ + t₂)) 𝕜` (`‖A.det‖ = 1`), positive stream scales
`d : Fin (t₁ + t₂) → 𝕜` (`∀ i, d i ≠ 0`), factor `L` with `Lᴴ * L = (1 + Htildeᴴ * Htilde)⁻¹`, and
permutation `π`, the PCS sum rate equals the Gaussian MIMO MAC sum capacity
`(1 / 2) * Real.log (RCLike.re (1 + H₁ * K₁ * H₁ᴴ + H₂ * K₂ * H₂ᴴ).det)`. -/
theorem pcs_sum_log_rate_eq_sum_capacity [RCLike 𝕜] [Fintype m]
    [Fintype r] [DecidableEq r] [Fintype t] {t₁ t₂ : ℕ}
    (H₁ H₂ : Matrix r t 𝕜) {K₁ K₂ : Matrix t t 𝕜}
    (H_tilde₁ : Matrix r (Fin t₁) 𝕜) (H_tilde₂ : Matrix r (Fin t₂) 𝕜)
    (hH₁ : H_tilde₁ * H_tilde₁ᴴ = H₁ * K₁ * H₁ᴴ)
    (hH₂ : H_tilde₂ * H_tilde₂ᴴ = H₂ * K₂ * H₂ᴴ)
    (d : Fin (t₁ + t₂) → 𝕜) (A : Matrix (Fin (t₁ + t₂)) (Fin (t₁ + t₂)) 𝕜)
    (L : Matrix m (Fin (t₁ + t₂)) 𝕜)
    (hL : Lᴴ * L = (1 + ((fromCols H_tilde₁ H_tilde₂).submatrix id finSumFinEquiv.symm)ᴴ *
      ((fromCols H_tilde₁ H_tilde₂).submatrix id finSumFinEquiv.symm))⁻¹)
    (hA : ‖A.det‖ = 1) (hd : ∀ i, d i ≠ 0) (π : Equiv.Perm (Fin (t₁ + t₂))) :
    let Htilde : Matrix r (Fin (t₁ + t₂)) 𝕜 :=
      (fromCols H_tilde₁ H_tilde₂).submatrix id finSumFinEquiv.symm
    let v : Fin (t₁ + t₂) → EuclideanSpace 𝕜 m :=
      fun j ↦ WithLp.toLp 2 (L *ᵥ (diagonal d *ᵥ A.col j))
    1 + Htilde * Htildeᴴ = 1 + H₁ * K₁ * H₁ᴴ + H₂ * K₂ * H₂ᴴ ∧
      ∑ i : Fin (t₁ + t₂), (1 / 2 : ℝ) * Real.log (‖d i‖ ^ 2 / ‖gramSchmidt 𝕜 v (π i)‖ ^ 2) =
        (1 / 2 : ℝ) * Real.log (RCLike.re (1 + H₁ * K₁ * H₁ᴴ + H₂ * K₂ * H₂ᴴ).det) := by
  intro Htilde v
  have hHtilde_sq : Htilde * Htildeᴴ = H₁ * K₁ * H₁ᴴ + H₂ * K₂ * H₂ᴴ := by
    have hid : (fromCols H_tilde₁ H_tilde₂) * (fromCols H_tilde₁ H_tilde₂)ᴴ = Htilde * Htildeᴴ := by
      simp only [Htilde, conjTranspose_submatrix, submatrix_mul_equiv]
      ext i j; rfl
    rw [← hid, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, hH₁, hH₂]
  have h1 : 1 + Htilde * Htildeᴴ = 1 + H₁ * K₁ * H₁ᴴ + H₂ * K₂ * H₂ᴴ := by
    rw [hHtilde_sq, add_assoc]
  refine ⟨h1, ?_⟩
  have hrate := (pcs_sum_log_rate_eq Htilde d A L hL hA hd π).2
  simpa only [h1] using hrate

end CompressedPCSCapacity

/-! ### 4. Singular PCS & Unpivoted-Cholesky Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuous singular rank-1 PCS and unimodular sharpness witness**: constructs a singular
rank-1 PSD covariance matrix `K` compressed via
`PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_compressed`, a non-diagonal unimodular
`2 × 2` integer matrix `A` satisfying `pcs_prod_norm_sq_gramSchmidt_mul_det` with positive residual
variances, and a rank-1 singular `A₀` showing zero residual product when unimodularity fails. -/
private theorem exists_cfma_pcs_singular_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ)
      (H_tilde : Matrix (Fin 2) (Fin 1) ℝ) (A A₀ : Matrix (Fin 2) (Fin 2) ℝ),
      K.PosSemidef ∧ K.rank = 1 ∧ B * Bᴴ = K ∧ H_tilde * H_tildeᴴ = K ∧
        A.det = 1 ∧ A₀.det = 0 ∧
        (let L := CFC.sqrt (1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * 1)⁻¹
         let v := fun j : Fin 2 ↦ WithLp.toLp 2 (L *ᵥ (diagonal ![2, 3] *ᵥ A.col j))
         let v₀ := fun j : Fin 2 ↦ WithLp.toLp 2 (L *ᵥ (diagonal ![2, 3] *ᵥ A₀.col j))
         (∏ j : Fin 2, ‖gramSchmidt ℝ v j‖ ^ 2) * (1 + (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᴴ).det =
             36 ∧
           (∏ j : Fin 2, ‖gramSchmidt ℝ v₀ j‖ ^ 2) = 0) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hK_eq : K = (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)) *
      (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ))ᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply]
  have hK_psd : K.PosSemidef := by
    rw [hK_eq]
    exact posSemidef_self_mul_conjTranspose _
  have hK_rank : K.rank = 1 := by
    have hle : K.rank ≤ 1 := by
      rw [hK_eq]
      exact (rank_mul_le_left _ _).trans (by simpa using
        (Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).rank_le_card_width)
    have hge : 1 ≤ K.rank := by
      by_contra hlt
      have hr0 : K.rank = 0 := by omega
      have hker : LinearMap.range K.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      have hmem : K *ᵥ ![1, 0] ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) := by
        rw [← hker]
        exact ⟨![1, 0], rfl⟩
      have h0 : (K *ᵥ ![1, 0]) 0 = 0 := by
        rw [Submodule.mem_bot] at hmem
        rw [hmem]
        rfl
      simp [K, mulVec, dotProduct] at h0
    omega
  obtain ⟨B, H_tilde, hBBH, -, -, -, hH_sq⟩ :=
    PaperLib.Matrix.PosSemidef.exists_mul_conjTranspose_self_fin_compressed hK_psd
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at hH_sq
  let H_t' : Matrix (Fin 2) (Fin 1) ℝ := H_tilde.submatrix id (finCongr hK_rank.symm)
  have hH_t'_sq : H_t' * H_t'ᴴ = K := by
    have heq : H_t' * H_t'ᴴ = H_tilde * H_tildeᴴ := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
      ext i j
      simp
    rw [heq, hH_sq]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hAdet : A.det = 1 := by
    rw [det_fin_two]
    norm_num [A]
  have hA₀det : A₀.det = 0 := by
    rw [det_fin_two]
    norm_num [A₀]
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * 1
  have hS_pd : S.PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)
  have hSinv_nonneg : 0 ≤ S⁻¹ := hS_pd.inv.posSemidef.nonneg
  let L : Matrix (Fin 2) (Fin 2) ℝ := CFC.sqrt S⁻¹
  have hL : Lᴴ * L = S⁻¹ := by
    have hL_herm : L.IsHermitian := (CFC.sqrt_nonneg S⁻¹).posSemidef.isHermitian
    rw [hL_herm.eq, ← sq, CFC.sq_sqrt S⁻¹ hSinv_nonneg]
  have hprod := pcs_prod_norm_sq_gramSchmidt_mul_det (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 3] A L hL
  have hprod₀ :=
    pcs_prod_norm_sq_gramSchmidt_mul_det (1 : Matrix (Fin 2) (Fin 2) ℝ) ![2, 3] A₀ L hL
  have hd_prod : ∏ i : Fin 2, ‖(![2, 3] : Fin 2 → ℝ) i‖ ^ 2 = 36 := by
    simp [Fin.prod_univ_two]
    norm_num
  have hS_det_pos : 0 < (1 + (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1ᴴ).det :=
    (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose _)).det_pos
  refine ⟨K, B, H_t', A, A₀, hK_psd, hK_rank, hBBH, hH_t'_sq, hAdet, hA₀det, ?_, ?_⟩
  · dsimp only [L, S] at hprod
    rw [hAdet, hd_prod] at hprod
    norm_num at hprod ⊢
    exact hprod
  · dsimp only [L, S] at hprod₀
    simp only [hA₀det, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, mul_eq_zero] at hprod₀
    exact hprod₀.resolve_right hS_det_pos.ne'

/-- **Sharpness witness for unpivoted Cholesky column ordering**: for `K = diag(0, 1)`, the
canonical diagonal Cholesky factor `B = diag(0, 1)` satisfies `B * Bᴴ = K` and has rank `1`, yet
its zero column is column `0` (before its nonzero column `1`), refuting any trailing-zero
column structure without column permutation. -/
private theorem exists_unpivoted_cholesky_zero_first_col_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    K.PosSemidef ∧ K.rank = 1 ∧ K * Kᴴ = K ∧ (∀ i : Fin 2, K i 0 = 0) ∧ K 1 1 ≠ 0 := by
  intro K
  have hK_psd : K.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hK_rank : K.rank = 1 := by
    rw [rank_diagonal]
    have heq : { i : Fin 2 // (![0, 1] : Fin 2 → ℝ) i ≠ 0 } ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ ⟨1, by simp⟩
        left_inv := fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · simp at hi
          · rfl
        right_inv := fun _ ↦ rfl }
    simpa using Fintype.card_congr heq
  have hKK : K * Kᴴ = K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply]
  refine ⟨hK_psd, hK_rank, hKK, fun i ↦ ?_, by simp [K]⟩
  fin_cases i <;> simp [K]

end Witnesses

end PaperLib.InformationTheory
