module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.MalleableDeformation
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.DiffuseUnitary

/-!
# Rectangular Tensor Amplification, Ultrafilter State Limits, and Malleable Deformation Tails

This module provides the functional-analytic and deformation-tail bridges used to combine
Ozawa–Popa's weak-compactness approximation (`FreeCMAP`) with the free-product malleable
deformation (`MalleableDeformation`) and coarse-bimodule decomposition (`CoarseBimodule`):

- `tensorLeftCLM`: rectangular left tensor amplification $R \otimes 1_B : \ell^2(A \times B) \to
  \ell^2(C \times B)$ for any bounded operator $R : \ell^2(A) \to \ell^2(C)$, together with
  composition, adjoint, norm, column-sum, and right-tensor commutation laws;
- `embLIso` and `coarseIso` bridges: right-$L(\mathbb{F}_2)$ equivariance
  $R_{\iota_L(x)} \circ \iota = \iota \circ R_x$, compression identity
  $\iota^* y \iota = E_M(y)$, and unitarity / commutation laws for `coarseRightOp`;
- `exists_ultrafilter_limit_state`: general ultrafilter compactness extraction for uniformly
  bounded families of positive linear functionals on $\mathcal{B}(H)$;
- `row_norm_sq_le_of_bimodular` and `exists_deform_tail_params`: Bessel-inequality diffuseness
  bound on horizontal slices of $Q$-bimodular vectors and uniform smallness of the $M$-component
  $((e_M \circ U_t \circ \iota) \otimes 1) \eta$ under the malleable deformation.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal

namespace VonNeumannAlgebra

open PaperLib.VonNeumannAlgebra

section WeakCompactness

/-! ### Rectangular Left Tensor Amplification `tensorLeftCLM` -/

lemma memℓp_diagLpCLM {ι K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] (R : K →L[ℂ] L) (f : lp (fun _ : ι ↦ K) 2) :
    Memℓp (fun i ↦ R (f i)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hf := (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hf
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun i ↦ ?_)
    (hf.mul_left (‖R‖ ^ (2 : ℝ)))
  calc ‖R (f i)‖ ^ (2 : ℝ)
      ≤ (‖R‖ * ‖f i‖) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (R.le_opNorm (f i)) (by norm_num)
    _ = ‖R‖ ^ (2 : ℝ) * ‖f i‖ ^ (2 : ℝ) :=
        Real.mul_rpow (norm_nonneg R) (norm_nonneg (f i))

/-- Diagonal amplification $\bigoplus_{i \in \iota} R : \ell^2(\iota, K) \to \ell^2(\iota, L)$
for a rectangular bounded linear map $R : K \to L$. -/
noncomputable def diagLpCLM {ι K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] (R : K →L[ℂ] L) :
    lp (fun _ : ι ↦ K) 2 →L[ℂ] lp (fun _ : ι ↦ L) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ R (f i), memℓp_diagLpCLM R f⟩
      map_add' := fun f g ↦ Subtype.ext (funext fun i ↦ by
        change R (f i + g i) = R (f i) + R (g i); exact map_add R _ _)
      map_smul' := fun c f ↦ Subtype.ext (funext fun i ↦ by
        change R (c • f i) = c • R (f i); exact map_smul R _ _) }
    ‖R‖ fun f ↦ by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      let g : lp (fun _ : ι ↦ L) 2 := ⟨fun i ↦ R (f i), memℓp_diagLpCLM R f⟩
      change ‖g‖ ≤ ‖R‖ * ‖f‖
      have hg_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) g
      have hf_sum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
      rw [h2] at hg_sum hf_sum
      have hg_s : Summable (fun i : ι ↦ ‖g i‖ ^ (2 : ℝ)) := by
        simpa [h2] using (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hf_s : Summable (fun i : ι ↦ ‖f i‖ ^ (2 : ℝ)) := by
        simpa [h2] using (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      have hsq : ‖g‖ ^ (2 : ℕ) ≤ (‖R‖ * ‖f‖) ^ (2 : ℕ) := by
        rw [← Real.rpow_two, hg_sum, mul_pow, ← Real.rpow_two ‖f‖, hf_sum, ← tsum_mul_left]
        refine hg_s.tsum_le_tsum (fun i ↦ ?_) (hf_s.mul_left _)
        rw [Real.rpow_two, Real.rpow_two, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm (f i)) 2
      have hnn : 0 ≤ ‖R‖ * ‖f‖ := mul_nonneg (norm_nonneg R) (norm_nonneg f)
      nlinarith [norm_nonneg g]

@[simp] theorem diagLpCLM_apply {ι K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] (R : K →L[ℂ] L)
    (f : lp (fun _ : ι ↦ K) 2) (i : ι) :
    diagLpCLM R f i = R (f i) := rfl

theorem norm_diagLpCLM_le {ι K L : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [NormedAddCommGroup L] [NormedSpace ℂ L] (R : K →L[ℂ] L) :
    ‖diagLpCLM (ι := ι) R‖ ≤ ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg R) _

/-- Rectangular left tensor amplification $R \otimes 1_B : \ell^2(A \times B) \to
\ell^2(C \times B)$ for any bounded linear operator $R : \ell^2(A) \to \ell^2(C)$. -/
noncomputable def tensorLeftCLM {A C : Type*} (B : Type*)
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    lp (fun _ : A × B ↦ ℂ) 2 →L[ℂ] lp (fun _ : C × B ↦ ℂ) 2 :=
  ((lpProdEquivLeft C B).toLinearIsometry.toContinuousLinearMap.comp
    (diagLpCLM (ι := B) R)).comp
    (lpProdEquivLeft A B).symm.toLinearIsometry.toContinuousLinearMap

theorem tensorLeftCLM_col {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2)
    (ξ : lp (fun _ : A × B ↦ ℂ) 2) (b : B) :
    (lpProdEquivLeft C B).symm (tensorLeftCLM B R ξ) b =
      R ((lpProdEquivLeft A B).symm ξ b) := by
  simp only [tensorLeftCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply, diagLpCLM_apply]

theorem tensorLeftCLM_eq_tensorLeftOp {A B : Type*}
    (S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) :
    tensorLeftCLM B S = tensorLeftOp B S := by
  ext1 ξ; ext ⟨a, b⟩
  rfl

theorem tensorLeftCLM_comp {A C D B : Type*}
    (R₂ : lp (fun _ : C ↦ ℂ) 2 →L[ℂ] lp (fun _ : D ↦ ℂ) 2)
    (R₁ : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    (tensorLeftCLM B R₂).comp (tensorLeftCLM B R₁) = tensorLeftCLM B (R₂.comp R₁) := by
  ext1 ξ
  apply (lpProdEquivLeft D B).symm.injective
  ext b d
  rw [ContinuousLinearMap.comp_apply, tensorLeftCLM_col, tensorLeftCLM_col, tensorLeftCLM_col,
    ContinuousLinearMap.comp_apply]

theorem tensorLeftCLM_add {A C B : Type*}
    (R₁ R₂ : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    tensorLeftCLM B (R₁ + R₂) = tensorLeftCLM B R₁ + tensorLeftCLM B R₂ := by
  ext1 ξ
  apply (lpProdEquivLeft C B).symm.injective
  ext b c
  simp only [tensorLeftCLM_col, map_add, lp.coeFn_add, Pi.add_apply, add_apply]

theorem tensorLeftCLM_sub {A C B : Type*}
    (R₁ R₂ : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    tensorLeftCLM B (R₁ - R₂) = tensorLeftCLM B R₁ - tensorLeftCLM B R₂ := by
  ext1 ξ
  apply (lpProdEquivLeft C B).symm.injective
  ext b c
  simp only [tensorLeftCLM_col, map_sub, lp.coeFn_sub, Pi.sub_apply, sub_apply]

theorem norm_tensorLeftCLM_le {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    ‖tensorLeftCLM B R‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun ξ ↦ ?_
  rw [tensorLeftCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.coe_toLinearIsometry,
    (lpProdEquivLeft C B).norm_map]
  calc ‖diagLpCLM (ι := B) R ((lpProdEquivLeft A B).symm ξ)‖
      ≤ ‖diagLpCLM (ι := B) R‖ * ‖(lpProdEquivLeft A B).symm ξ‖ :=
        (diagLpCLM (ι := B) R).le_opNorm _
    _ ≤ ‖R‖ * ‖ξ‖ := by
        rw [(lpProdEquivLeft A B).symm.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_diagLpCLM_le R) (norm_nonneg ξ)

theorem norm_sq_tensorLeftCLM_eq_tsum {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2)
    (ξ : lp (fun _ : A × B ↦ ℂ) 2) :
    ‖tensorLeftCLM B R ξ‖ ^ 2 = ∑' b : B, ‖R ((lpProdEquivLeft A B).symm ξ b)‖ ^ 2 := by
  have h1 : ‖tensorLeftCLM B R ξ‖ = ‖(lpProdEquivLeft C B).symm (tensorLeftCLM B R ξ)‖ :=
    ((lpProdEquivLeft C B).symm.norm_map _).symm
  rw [h1]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsum := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((lpProdEquivLeft C B).symm (tensorLeftCLM B R ξ))
  rw [h2] at hsum
  rw [← Real.rpow_two, hsum]
  refine tsum_congr fun b ↦ ?_
  rw [tensorLeftCLM_col, Real.rpow_two]

theorem tensorLeftCLM_adjoint {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2) :
    (tensorLeftCLM B R).adjoint = tensorLeftCLM B R.adjoint := by
  ext1 η
  apply ext_inner_left ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right,
    ← (lpProdEquivLeft C B).symm.inner_map_map (tensorLeftCLM B R ξ) η,
    ← (lpProdEquivLeft A B).symm.inner_map_map ξ (tensorLeftCLM B R.adjoint η),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun b ↦ ?_
  rw [tensorLeftCLM_col, tensorLeftCLM_col, ContinuousLinearMap.adjoint_inner_right]

theorem norm_tensorLeftCLM_of_isometry {A C B : Type*}
    {R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2}
    (hR : ∀ v, ‖R v‖ = ‖v‖) (ξ : lp (fun _ : A × B ↦ ℂ) 2) :
    ‖tensorLeftCLM B R ξ‖ = ‖ξ‖ := by
  have hsq : ‖tensorLeftCLM B R ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [norm_sq_tensorLeftCLM_eq_tsum]
    have h1 := norm_sq_tensorLeftCLM_eq_tsum (B := B)
      (1 : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2) ξ
    rw [tensorLeftCLM_eq_tensorLeftOp, tensorLeftOp_one, one_apply_eq_self] at h1
    rw [h1]
    refine tsum_congr fun b ↦ ?_
    rw [hR, one_apply_eq_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem inner_tensorLeftCLM_of_adjoint_comp {A C B : Type*}
    {R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2}
    (hR : R.adjoint.comp R = 1) (ξ η : lp (fun _ : A × B ↦ ℂ) 2) :
    ⟪tensorLeftCLM B R ξ, tensorLeftCLM B R η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, tensorLeftCLM_adjoint,
    ← ContinuousLinearMap.comp_apply, tensorLeftCLM_comp, hR,
    tensorLeftCLM_eq_tensorLeftOp, tensorLeftOp_one, one_apply_eq_self]

theorem tensorLeftCLM_lpTensorVec {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2)
    (u : lp (fun _ : A ↦ ℂ) 2) (v : lp (fun _ : B ↦ ℂ) 2) :
    tensorLeftCLM B R (lpTensorVec u v) = lpTensorVec (R u) v := by
  apply (lpProdEquivLeft C B).symm.injective
  ext b c
  rw [tensorLeftCLM_col]
  have hcol : (lpProdEquivLeft A B).symm (lpTensorVec u v) b = v b • u := by
    ext a
    change u a * v b = v b * u a
    ring
  rw [hcol, map_smul]
  change v b * R u c = R u c * v b
  ring

theorem tensorLeftCLM_comm_tensorRightOp {A C B : Type*}
    (R : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : C ↦ ℂ) 2)
    (T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2) :
    (tensorLeftCLM B R).comp (tensorRightOp A T) =
      (tensorRightOp C T).comp (tensorLeftCLM B R) := by
  classical
  refine clm_ext_lp_single fun ⟨a, b⟩ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← lpTensorVec_single, tensorRightOp_lpTensorVec, tensorLeftCLM_lpTensorVec,
    tensorLeftCLM_lpTensorVec, tensorRightOp_lpTensorVec]

/-! ### `embLIso`, `coarseIso`, and `coarseRightOp` Bridges -/

theorem norm_embLIso_apply (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    ‖embLIso Bool Bool ξ‖ = ‖ξ‖ := by
  have h : ⟪embLIso Bool Bool ξ, embLIso Bool Bool ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      embLIso_adjoint_comp_self, one_apply_eq_self]
  have hsq : ‖embLIso Bool Bool ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem embLIso_apply_embL (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) (g : FreeGroup Bool) :
    embLIso Bool Bool ξ (embL Bool Bool g) = ξ g := by
  rw [← inner_groupDelta_left, ← embLIso_groupDelta,
    ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
    embLIso_adjoint_comp_self, one_apply_eq_self, inner_groupDelta_left]

theorem embLIso_apply_not_mem (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) {w : Gtilde Bool Bool}
    (hw : w ∉ Set.range (embL Bool Bool)) :
    embLIso Bool Bool ξ w = 0 := by
  have hproj_self : embLProj Bool Bool (embLIso Bool Bool ξ) = embLIso Bool Bool ξ := by
    rw [embLProj_def, ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_assoc,
      embLIso_adjoint_comp_self, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  have hproj_sa : (embLProj Bool Bool).adjoint = embLProj Bool Bool := by
    rw [embLProj_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  rw [← inner_groupDelta_left, ← hproj_self, ← ContinuousLinearMap.adjoint_inner_left,
    hproj_sa, embLProj_groupDelta_not_mem hw, inner_zero_left]

theorem groupTomitaJ_embLIso (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    groupTomitaJ (embLIso Bool Bool ξ) = embLIso Bool Bool (groupTomitaJ ξ) := by
  ext w
  rw [groupTomitaJ_apply]
  by_cases hw : w ∈ Set.range (embL Bool Bool)
  · rcases hw with ⟨g, rfl⟩
    rw [← map_inv, embLIso_apply_embL, embLIso_apply_embL, groupTomitaJ_apply]
  · have hwinv : w⁻¹ ∉ Set.range (embL Bool Bool) := by
      rintro ⟨g, hg⟩
      exact hw ⟨g⁻¹, by rw [map_inv, hg, inv_inv]⟩
    rw [embLIso_apply_not_mem _ hwinv, embLIso_apply_not_mem _ hw, star_zero]

theorem rightMulOp_embLM_comp_embLIso (x : groupVonNeumannAlgebra (FreeGroup Bool)) :
    (rightMulOp (embLM Bool x)).comp (embLIso Bool Bool) =
      (embLIso Bool Bool).comp (rightMulOp x) := by
  ext1 ξ
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    rightMulOp_apply, rightMulOp_apply, groupTomitaJ_embLIso]
  have h1 := DFunLike.congr_fun (embLOp_comp_embLIso (β := Bool) (star x.1)) (groupTomitaJ ξ)
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [embLM_coe, ← embLOp_star, h1, groupTomitaJ_embLIso]

theorem embLIso_adjoint_comp_mul_embLIso (y : groupVonNeumannAlgebra (Gtilde Bool Bool)) :
    (embLIso Bool Bool).adjoint.comp (y.1.comp (embLIso Bool Bool)) = (condExpToM y).1 := by
  have hsub := subL2Proj_mul_subL2Proj (Msub_le (α := Bool) (β := Bool)) y
  rw [← embLProj_eq_subL2Proj] at hsub
  have hce : (groupCondExp (Msub_le (α := Bool) (β := Bool)) y).1 =
      embLOp Bool (condExpToM y).1 := by
    have h := congrArg Subtype.val (embLM_condExpToM y)
    rw [embLM_coe] at h
    exact h.symm
  rw [hce] at hsub
  have hL :
      (embLIso Bool Bool).adjoint.comp (embLProj Bool Bool) = (embLIso Bool Bool).adjoint := by
    rw [embLProj_def, ← ContinuousLinearMap.comp_assoc, embLIso_adjoint_comp_self]
    ext1 ξ; simp
  have hR : (embLProj Bool Bool).comp (embLIso Bool Bool) = embLIso Bool Bool := by
    rw [embLProj_def, ContinuousLinearMap.comp_assoc, embLIso_adjoint_comp_self]
    ext1 ξ; simp
  calc (embLIso Bool Bool).adjoint.comp (y.1.comp (embLIso Bool Bool))
      = ((embLIso Bool Bool).adjoint.comp (embLProj Bool Bool)).comp
          (y.1.comp ((embLProj Bool Bool).comp (embLIso Bool Bool))) := by
          rw [hL, hR]
    _ = (embLIso Bool Bool).adjoint.comp
          ((embLProj Bool Bool * y.1 * embLProj Bool Bool).comp (embLIso Bool Bool)) := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = (embLIso Bool Bool).adjoint.comp
          ((embLOp Bool (condExpToM y).1 * embLProj Bool Bool).comp (embLIso Bool Bool)) := by
          rw [hsub]
    _ = (embLIso Bool Bool).adjoint.comp
          ((embLOp Bool (condExpToM y).1).comp
            ((embLProj Bool Bool).comp (embLIso Bool Bool))) := by
          simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    _ = (embLIso Bool Bool).adjoint.comp
          ((embLOp Bool (condExpToM y).1).comp (embLIso Bool Bool)) := by rw [hR]
    _ = (condExpToM y).1 := embLIso_adjoint_comp_embLOp_comp_embLIso (β := Bool) (condExpToM y).1

theorem coarseIso_adjoint_comp_self :
    (coarseIso Bool Bool).adjoint.comp (coarseIso Bool Bool) = 1 := by
  refine clm_eq_of_inner_groupDelta_het fun ⟨gL₁, m₁, gR₁⟩ ⟨gL₂, m₂, gR₂⟩ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    coarseIso_groupDelta, coarseIso_groupDelta, one_apply_eq_self,
    inner_groupDelta_left, inner_groupDelta_left, groupDelta_eq_single, groupDelta_eq_single,
    lp.single_apply, lp.single_apply]
  by_cases h : (gL₁, (m₁, gR₁)) = (gL₂, (m₂, gR₂))
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have hne : embL Bool Bool gL₁ * m₁.1 * embL Bool Bool gR₁ ≠
        embL Bool Bool gL₂ * m₂.1 * embL Bool Bool gR₂ :=
      fun heq ↦ h ((eMid Bool Bool).injective (Subtype.ext (by simpa only [eMid_val] using heq)))
    simp [h, hne]

theorem coarseIso_comp_coarseProj :
    (coarseIso Bool Bool).comp (coarseProj Bool Bool) = 1 - embLProj Bool Bool := by
  simpa [coarseProj_def] using coarseProj_adjoint_comp_self (α := Bool) (β := Bool)

theorem norm_coarseProj_le : ‖coarseProj Bool Bool‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul]
  have hsq : ‖coarseProj Bool Bool ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have h := norm_sq_coarseProj_add_embLProj (α := Bool) (β := Bool) ξ
    nlinarith [sq_nonneg ‖embLProj Bool Bool ξ‖]
  nlinarith [norm_nonneg (coarseProj Bool Bool ξ), norm_nonneg ξ]

theorem coarseRightOp_comm_tensorLeftOp
    (S T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    coarseRightOp Bool S * tensorLeftOp (CoarseAnc Bool Bool) T =
      tensorLeftOp (CoarseAnc Bool Bool) T * coarseRightOp Bool S := by
  rw [coarseRightOp_def]
  exact (tensorLeftOp_comm_tensorRightOp T (tensorRightOp (MidWord Bool Bool) S)).symm

theorem rightMulOp_sub {G : Type*} [Group G] (x y : groupVonNeumannAlgebra G) :
    rightMulOp (x - y) = rightMulOp x - rightMulOp y := by
  ext1 ξ
  rw [sub_apply, rightMulOp_apply, rightMulOp_apply, rightMulOp_apply,
    show (x - y).1 = x.1 - y.1 from rfl, star_sub, sub_apply, map_sub]

theorem rightMulOp_unitary {G : Type*} [Group G] {u : groupVonNeumannAlgebra G}
    (hu : u.1 ∈ unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :
    rightMulOp u ∈ unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) := by
  rw [Unitary.mem_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · rw [rightMulOp_star, ← rightMulOp_mul]
    have h1 : u * star u = 1 := Subtype.ext hu.2
    rw [h1, rightMulOp_one]
  · rw [rightMulOp_star, ← rightMulOp_mul]
    have h1 : star u * u = 1 := Subtype.ext hu.1
    rw [h1, rightMulOp_one]

theorem coarseRightOp_unitary
    {S : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2}
    (hS : S ∈ unitary
      (lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)) :
    coarseRightOp Bool S ∈ unitary (Hcoarse Bool Bool →L[ℂ] Hcoarse Bool Bool) := by
  rw [Unitary.mem_iff] at hS ⊢
  rw [coarseRightOp_def, tensorRightOp_star, tensorRightOp_star]
  refine ⟨?_, ?_⟩
  · rw [← tensorRightOp_mul, ← tensorRightOp_mul, hS.1, tensorRightOp_one, tensorRightOp_one]
  · rw [← tensorRightOp_mul, ← tensorRightOp_mul, hS.2, tensorRightOp_one, tensorRightOp_one]

theorem tensorLeftOp_unitary {A B : Type*}
    {S : lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2}
    (hS : S ∈ unitary (lp (fun _ : A ↦ ℂ) 2 →L[ℂ] lp (fun _ : A ↦ ℂ) 2)) :
    tensorLeftOp B S ∈ unitary (lp (fun _ : A × B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A × B ↦ ℂ) 2) := by
  rw [Unitary.mem_iff] at hS ⊢
  rw [tensorLeftOp_star]
  exact ⟨by rw [← tensorLeftOp_mul, hS.1, tensorLeftOp_one],
    by rw [← tensorLeftOp_mul, hS.2, tensorLeftOp_one]⟩

theorem tensorRightOp_unitary (A : Type*) {B : Type*}
    {T : lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2}
    (hT : T ∈ unitary (lp (fun _ : B ↦ ℂ) 2 →L[ℂ] lp (fun _ : B ↦ ℂ) 2)) :
    tensorRightOp A T ∈ unitary (lp (fun _ : A × B ↦ ℂ) 2 →L[ℂ] lp (fun _ : A × B ↦ ℂ) 2) := by
  rw [Unitary.mem_iff] at hT ⊢
  rw [tensorRightOp_star]
  exact ⟨by rw [← tensorRightOp_mul, hT.1, tensorRightOp_one],
    by rw [← tensorRightOp_mul, hT.2, tensorRightOp_one]⟩

theorem norm_unitary_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    ‖U ξ‖ = ‖ξ‖ := by
  have h : ⟪U ξ, U ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, (Unitary.mem_iff.mp hU).1, one_apply_eq_self]
  have hsq : ‖U ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Ultrafilter Limit of Bounded Positive Linear Functionals -/

/-- Given a proper filter `F` on `ι` and a uniformly bounded family of positive linear functionals
$\varphi_i : \mathcal{B}(H) \to \mathbb{C}$, there exist an ultrafilter $U \le F$ and a positive
linear functional $\Phi : \mathcal{B}(H) \to \mathbb{C}$ such that $\varphi_i(T) \to \Phi(T)$
along $U$ for every $T \in \mathcal{B}(H)$. -/
theorem exists_ultrafilter_limit_state {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H]
    (F : Filter ι) [F.NeBot]
    (φ : ι → (H →L[ℂ] H) →ₗ[ℂ] ℂ) {C : ℝ} (_hC : 0 ≤ C)
    (hpos : ∀ i T, 0 ≤ T → 0 ≤ φ i T)
    (hbound : ∀ i T, ‖φ i T‖ ≤ C * ‖T‖) :
    ∃ (U : Ultrafilter ι) (Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ),
      (U : Filter ι) ≤ F ∧
      (∀ T, Filter.Tendsto (fun i ↦ φ i T) U (nhds (Φ T))) ∧
      (∀ T, 0 ≤ T → 0 ≤ Φ T) ∧
      (∀ T, ‖Φ T‖ ≤ C * ‖T‖) := by
  let U : Ultrafilter ι := Ultrafilter.of F
  have hUF : (U : Filter ι) ≤ F := Ultrafilter.of_le F
  have hex : ∀ T : H →L[ℂ] H, ∃ z ∈ Metric.closedBall (0 : ℂ) (C * ‖T‖),
      Filter.Tendsto (fun i ↦ φ i T) U (nhds z) := by
    intro T
    have hmem : Metric.closedBall (0 : ℂ) (C * ‖T‖) ∈ U.map (fun i ↦ φ i T) := by
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset Filter.univ_mem fun i _ ↦ ?_
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      exact hbound i T
    obtain ⟨z, hz_mem, hz_le⟩ :=
      (isCompact_closedBall (0 : ℂ) (C * ‖T‖)).ultrafilter_le_nhds' (U.map (fun i ↦ φ i T)) hmem
    exact ⟨z, hz_mem, hz_le⟩
  choose Φfun hΦ_ball hΦ_tend using hex
  have hΦ_add : ∀ T₁ T₂, Φfun (T₁ + T₂) = Φfun T₁ + Φfun T₂ := fun T₁ T₂ ↦ by
    have h1 := (hΦ_tend T₁).add (hΦ_tend T₂)
    have h2 : (fun i ↦ φ i (T₁ + T₂)) = fun i ↦ φ i T₁ + φ i T₂ :=
      funext fun i ↦ map_add (φ i) T₁ T₂
    have h3 := hΦ_tend (T₁ + T₂)
    rw [h2] at h3
    exact tendsto_nhds_unique h3 h1
  have hΦ_smul : ∀ (c : ℂ) T, Φfun (c • T) = c • Φfun T := fun c T ↦ by
    have h1 := (hΦ_tend T).const_mul c
    have h2 : (fun i ↦ φ i (c • T)) = fun i ↦ c * φ i T :=
      funext fun i ↦ by rw [map_smul, smul_eq_mul]
    have h3 := hΦ_tend (c • T)
    rw [h2] at h3
    exact tendsto_nhds_unique h3 h1
  let Φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := Φfun
      map_add' := hΦ_add
      map_smul' := hΦ_smul }
  refine ⟨U, Φ, hUF, hΦ_tend, fun T hT ↦ ?_, fun T ↦ ?_⟩
  · have hre : Filter.Tendsto (fun i ↦ (φ i T).re) U (nhds (Φ T).re) :=
      (Complex.continuous_re.tendsto (Φ T)).comp (hΦ_tend T)
    have him : Filter.Tendsto (fun i ↦ (φ i T).im) U (nhds (Φ T).im) :=
      (Complex.continuous_im.tendsto (Φ T)).comp (hΦ_tend T)
    have hre_nn : 0 ≤ (Φ T).re :=
      ge_of_tendsto' hre fun i ↦ (Complex.nonneg_iff.mp (hpos i T hT)).1
    have him_eq : (fun i ↦ (φ i T).im) = fun _ ↦ (0 : ℝ) :=
      funext fun i ↦ (Complex.nonneg_iff.mp (hpos i T hT)).2.symm
    rw [him_eq] at him
    have him_zero : (Φ T).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
    exact Complex.nonneg_iff.mpr ⟨hre_nn, him_zero.symm⟩
  · have hb := hΦ_ball T
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact hb

/-! ### Step A: Diffuse Compactness and Malleable Deformation Tail Bound -/

theorem orthonormal_apply_groupDelta_of_apply_one {G : Type*} [Group G]
    {u : ℕ → groupVonNeumannAlgebra G}
    (horth : Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta (1 : G)))) (g : G) :
    Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta g)) := by
  have hR_iso : ∀ ξ η : lp (fun _ : G ↦ ℂ) 2,
      ⟪rightRegularCLM G g⁻¹ ξ, rightRegularCLM G g⁻¹ η⟫_ℂ = ⟪ξ, η⟫_ℂ := fun ξ η ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_rightRegularCLM, inv_inv, ← mul_apply_eq_comp, ← rightRegularCLM_mul,
      mul_inv_cancel, rightRegularCLM_one, one_apply_eq_self]
  have hshift : ∀ k, (u k).1 (groupDelta g) =
      rightRegularCLM G g⁻¹ ((u k).1 (groupDelta (1 : G))) := fun k ↦ by
    have hcomm : (u k).1 * rightRegularCLM G g⁻¹ = rightRegularCLM G g⁻¹ * (u k).1 :=
      mem_commutant_iff.mp (rightRegularCLM_mem_commutant_groupVonNeumannAlgebra g⁻¹)
        (u k).1 (u k).2
    have hdg : groupDelta g = rightRegularCLM G g⁻¹ (groupDelta (1 : G)) := by
      rw [rightRegularCLM_groupDelta, inv_inv, one_mul]
    rw [hdg, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp]
  rw [orthonormal_iff_ite] at horth ⊢
  intro i j
  rw [hshift i, hshift j, hR_iso]
  exact horth i j

/-- **Diffuse compactness on horizontal slices:** if $\{u_k\}$ is a sequence of self-adjoint
unitaries in $Q \le L(\mathbb{F}_2)$ whose vectors $u_k \delta_1$ are orthonormal, and
$\eta \in \ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$ is $\varepsilon$-bimodular for
$u_0, \dots, u_{m-1}$, then every horizontal row $\eta(g, \cdot)$ has squared $\ell^2$-norm at
most $\frac{2}{m} \|\eta\|^2 + 2\varepsilon^2$. -/
theorem row_norm_sq_le_of_bimodular
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool))
    {u : ℕ → Q}
    (hu_sa : ∀ k, star (u k) = u k)
    (hu_sq : ∀ k, u k * u k = 1)
    (horth : Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta (1 : FreeGroup Bool))))
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε)
    (η : lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2)
    (hbimod : ∀ k < m,
      ‖tensorLeftOp (FreeGroup Bool) (u k).1 η -
        tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(u k).1, hQM (u k).2⟩) η‖ ≤ ε)
    (g : FreeGroup Bool) :
    ∑' h : FreeGroup Bool, ‖η (g, h)‖ ^ 2 ≤
      (2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε ^ 2 := by
  let row_g : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
    (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm η g
  have hrow_sq : ‖row_g‖ ^ 2 = ∑' h : FreeGroup Bool, ‖η (g, h)‖ ^ 2 := by
    rw [lp_norm_sq_eq_tsum]; rfl
  let a : ℕ → lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2 :=
    fun k ↦ tensorLeftOp (FreeGroup Bool) (u k).1 η
  let b : ℕ → lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2 :=
    fun k ↦ tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(u k).1, hQM (u k).2⟩) η
  have hu_unit : ∀ k, (u k).1 ∈ unitary
      (lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) := fun k ↦ by
    rw [Unitary.mem_iff]
    have h1 : (u k).1 * (u k).1 = 1 := congrArg Subtype.val (hu_sq k)
    have h2 : star (u k).1 = (u k).1 := congrArg Subtype.val (hu_sa k)
    exact ⟨by rw [h2, h1], by rw [h2, h1]⟩
  have hb_row : ∀ k, ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (b k) g‖ ^ 2 =
      ‖row_g‖ ^ 2 := fun k ↦ by
    have hrow_eq : (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (b k) g =
        rightMulOp ⟨(u k).1, hQM (u k).2⟩ row_g := by
      ext h
      change (tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(u k).1, hQM (u k).2⟩) η) (g, h) = _
      simp only [tensorRightOp_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        lpProdEquivRight_apply, diagLpOp_apply]
      rfl
    rw [hrow_eq, norm_unitary_apply (rightMulOp_unitary (hu_unit k))]
  have hstep : ∀ k < m, ‖row_g‖ ^ 2 ≤
      2 * ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2 + 2 * ε ^ 2 := by
    intro k hk
    let ra := (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g
    let rb := (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (b k) g
    have hdiff_le : ‖ra - rb‖ ≤ ε := by
      have hsub : ra - rb =
          (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k - b k) g := by
        rw [map_sub]; rfl
      rw [hsub]
      calc ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k - b k) g‖
          ≤ ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k - b k)‖ :=
            lp.norm_apply_le_norm (by norm_num) _ g
        _ = ‖a k - b k‖ := (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm.norm_map _
        _ ≤ ε := hbimod k hk
    have htri : ‖rb‖ ≤ ‖ra‖ + ‖ra - rb‖ := by
      calc ‖rb‖ = ‖ra - (ra - rb)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖ra‖ + ‖ra - rb‖ := norm_sub_le _ _
    have hsq1 : ‖rb‖ ^ 2 ≤ 2 * ‖ra‖ ^ 2 + 2 * ‖ra - rb‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ra‖ - ‖ra - rb‖), norm_nonneg rb, norm_nonneg ra,
        norm_nonneg (ra - rb)]
    have hsq2 : ‖ra - rb‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (ra - rb)]
    rw [← hb_row k]
    linarith
  have horth_g : Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta g)) :=
    orthonormal_apply_groupDelta_of_apply_one (u := fun k ↦ ⟨(u k).1, hQM (u k).2⟩) horth g
  have hbessel :
      ∑ k ∈ Finset.range m,
        ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2 ≤
      ‖η‖ ^ 2 := by
    have hcoord : ∀ k h, (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g h =
        ⟪(u k).1 (groupDelta g),
          (lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h⟫_ℂ := fun k h ↦ by
      have hsa : star (u k).1 = (u k).1 := congrArg Subtype.val (hu_sa k)
      change (tensorLeftOp (FreeGroup Bool) (u k).1 η) (g, h) = _
      have hcol : (tensorLeftOp (FreeGroup Bool) (u k).1 η) (g, h) =
          ((u k).1 ((lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h)) g := rfl
      rw [hcol, ← inner_groupDelta_left, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hsa]
    have hterm : ∀ k,
        ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2 =
          ∑' h : FreeGroup Bool,
            ‖⟪(u k).1 (groupDelta g),
              (lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h⟫_ℂ‖ ^ 2 := fun k ↦ by
      rw [lp_norm_sq_eq_tsum]
      refine tsum_congr fun h ↦ ?_
      rw [hcoord k h]
    simp_rw [hterm]
    have hsumm : ∀ k ∈ Finset.range m,
        Summable (fun h : FreeGroup Bool ↦
          ‖⟪(u k).1 (groupDelta g),
            (lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h⟫_ℂ‖ ^ 2) := fun k _ ↦ by
      have h1 := lp.memℓp ((lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hs := h1.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hs
      refine hs.congr fun h ↦ ?_
      rw [Real.rpow_two, hcoord k h]
    rw [← Summable.tsum_finsetSum hsumm]
    have hη_sq : ‖η‖ ^ 2 =
        ∑' h : FreeGroup Bool,
          ‖(lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h‖ ^ 2 := by
      have h1 := norm_sq_tensorLeftCLM_eq_tsum (B := FreeGroup Bool)
        (1 : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) η
      rw [tensorLeftCLM_eq_tensorLeftOp, tensorLeftOp_one, one_apply_eq_self] at h1
      simpa using h1
    have hη_summ : Summable (fun h : FreeGroup Bool ↦
        ‖(lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h‖ ^ 2) := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hs := (lp.memℓp ((lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η)).summable
        (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      rw [h2] at hs
      exact hs.congr fun h ↦ Real.rpow_two _
    rw [hη_sq]
    refine (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun h ↦ horth_g.sum_inner_products_le _) hη_summ).tsum_le_tsum
      (fun h ↦ horth_g.sum_inner_products_le _) hη_summ
  have hsum_le :
      (m : ℝ) * ‖row_g‖ ^ 2 ≤
        2 * (∑ k ∈ Finset.range m,
          ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2) +
          (m : ℝ) * (2 * ε ^ 2) := by
    calc (m : ℝ) * ‖row_g‖ ^ 2
        = ∑ _k ∈ Finset.range m, ‖row_g‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range m,
            (2 * ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2 +
              2 * ε ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.mp hk)
      _ = 2 * (∑ k ∈ Finset.range m,
            ‖(lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm (a k) g‖ ^ 2) +
            (m : ℝ) * (2 * ε ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [← hrow_sq]
  have h1 : (m : ℝ) * ‖row_g‖ ^ 2 ≤ 2 * ‖η‖ ^ 2 + (m : ℝ) * (2 * ε ^ 2) := by linarith
  have h2 : ‖row_g‖ ^ 2 ≤ (2 * ‖η‖ ^ 2 + (m : ℝ) * (2 * ε ^ 2)) / (m : ℝ) :=
    (le_div_iff₀ hm_pos).mpr (by linarith)
  have h3 : (2 * ‖η‖ ^ 2 + (m : ℝ) * (2 * ε ^ 2)) / (m : ℝ) =
      (2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε ^ 2 := by
    field_simp [ne_of_gt hm_pos]
  linarith

/-- Columnwise deformation tail estimate combining `norm_sq_embLProj_deformU_embLIso_le` with
`row_norm_sq_le_of_bimodular`. -/
theorem norm_sq_embLProj_deformU_tensorLeft_le
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool))
    {u : ℕ → Q}
    (hu_sa : ∀ k, star (u k) = u k)
    (hu_sq : ∀ k, u k * u k = 1)
    (horth : Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta (1 : FreeGroup Bool))))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (N : ℕ)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε)
    (η : lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2)
    (hbimod : ∀ k < m,
      ‖tensorLeftOp (FreeGroup Bool) (u k).1 η -
        tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(u k).1, hQM (u k).2⟩) η‖ ≤ ε) :
    ‖tensorLeftCLM (FreeGroup Bool)
        ((embLProj Bool Bool).comp
          ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool)))
        η‖ ^ 2 ≤
      (((FreeTree.finite_wordLen_le N).toFinset.card : ℝ) *
        ((2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε ^ 2)) +
      ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖η‖ ^ 2 := by
  let S_N : Finset (FreeGroup Bool) := (FreeTree.finite_wordLen_le N).toFinset
  let col : FreeGroup Bool → lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
    fun h ↦ (lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η h
  rw [norm_sq_tensorLeftCLM_eq_tsum]
  have hcol_summ : Summable (fun h : FreeGroup Bool ↦ ‖col h‖ ^ 2) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hs := (lp.memℓp ((lpProdEquivLeft (FreeGroup Bool) (FreeGroup Bool)).symm η)).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at hs
    exact hs.congr fun h ↦ Real.rpow_two _
  have hcol_tsum : ∑' h : FreeGroup Bool, ‖col h‖ ^ 2 = ‖η‖ ^ 2 := by
    have h1 := norm_sq_tensorLeftCLM_eq_tsum (B := FreeGroup Bool)
      (1 : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) η
    rw [tensorLeftCLM_eq_tensorLeftOp, tensorLeftOp_one, one_apply_eq_self] at h1
    simpa [col] using h1.symm
  have hrow_summ : ∀ g : FreeGroup Bool, Summable (fun h : FreeGroup Bool ↦ ‖η (g, h)‖ ^ 2) := by
    intro g
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hs := (lp.memℓp ((lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).symm η g)).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    rw [h2] at hs
    exact hs.congr fun h ↦ Real.rpow_two _
  have hrhs_summ : Summable (fun h : FreeGroup Bool ↦
      (∑ g ∈ S_N, ‖col h g‖ ^ 2) + ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖col h‖ ^ 2) :=
    (summable_sum fun g _ ↦ hrow_summ g).add (hcol_summ.mul_left _)
  have hlhs_le : ∀ h : FreeGroup Bool,
      ‖((embLProj Bool Bool).comp
          ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool)))
          (col h)‖ ^ 2 ≤
        (∑ g ∈ S_N, ‖col h g‖ ^ 2) + ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖col h‖ ^ 2 := fun h ↦ by
    simpa [S_N] using norm_sq_embLProj_deformU_embLIso_le ht0 ht1 N (col h)
  have hlhs_summ : Summable (fun h : FreeGroup Bool ↦
      ‖((embLProj Bool Bool).comp
          ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool)))
        (col h)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hlhs_le hrhs_summ
  calc ∑' h : FreeGroup Bool,
        ‖((embLProj Bool Bool).comp
            ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool)))
          (col h)‖ ^ 2
      ≤ ∑' h : FreeGroup Bool,
          ((∑ g ∈ S_N, ‖col h g‖ ^ 2) + ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖col h‖ ^ 2) :=
        hlhs_summ.tsum_le_tsum hlhs_le hrhs_summ
    _ = (∑' h : FreeGroup Bool, ∑ g ∈ S_N, ‖η (g, h)‖ ^ 2) +
          ∑' h : FreeGroup Bool, ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖col h‖ ^ 2 :=
        Summable.tsum_add (summable_sum fun g _ ↦ hrow_summ g) (hcol_summ.mul_left _)
    _ = (∑ g ∈ S_N, ∑' h : FreeGroup Bool, ‖η (g, h)‖ ^ 2) +
          ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖η‖ ^ 2 := by
        rw [Summable.tsum_finsetSum (fun g _ ↦ hrow_summ g), tsum_mul_left, hcol_tsum]
    _ ≤ (∑ _g ∈ S_N, ((2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε ^ 2)) +
          ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖η‖ ^ 2 := by
        gcongr with g _
        exact row_norm_sq_le_of_bimodular hQM hu_sa hu_sq horth hm hε η hbimod g
    _ = ((S_N.card : ℝ) * ((2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε ^ 2)) +
          ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖η‖ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Parameter selection for Step A: given $0 < t \le 1/4$ and $\delta > 0$, there exist $m \ge 1$
and $\varepsilon_0 > 0$ such that any vector $\eta$ with $\|\eta\|^2 \le 2$ that is
$\varepsilon_0$-bimodular for $u_0, \dots, u_{m-1}$ has
$\|((e_M \circ U_t \circ \iota) \otimes 1)\eta\|^2 < \delta$. -/
theorem exists_deform_tail_params
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool))
    {u : ℕ → Q}
    (hu_sa : ∀ k, star (u k) = u k)
    (hu_sq : ∀ k, u k * u k = 1)
    (horth : Orthonormal ℂ (fun k ↦ (u k).1 (groupDelta (1 : FreeGroup Bool))))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (ε₀ : ℝ), 0 < m ∧ 0 < ε₀ ∧
      ∀ (η : lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2),
        ‖η‖ ^ 2 ≤ 2 →
        (∀ k < m,
          ‖tensorLeftOp (FreeGroup Bool) (u k).1 η -
            tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(u k).1, hQM (u k).2⟩) η‖ ≤ ε₀) →
        ‖tensorLeftCLM (FreeGroup Bool)
          ((embLProj Bool Bool).comp
            ((deformU t).toLinearIsometry.toContinuousLinearMap.comp (embLIso Bool Bool)))
          η‖ ^ 2 < δ := by
  let r : ℝ := (1 - t ^ 2 / 8) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have h1 : 0 < 1 - t ^ 2 / 8 := by nlinarith
    have h2 : 1 - t ^ 2 / 8 < 1 := by nlinarith [sq_pos_of_pos ht0]
    dsimp only [r]
    nlinarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ r ^ (n + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, r ^ (n + 1) < δ / 4 :=
    htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hN_lt : r ^ (N + 1) < δ / 4 := hN N le_rfl
  let cN : ℝ := ((FreeTree.finite_wordLen_le N).toFinset.card : ℝ) + 1
  have hcN_pos : 0 < cN := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (16 * cN / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, Nat.cast_zero] at hm_gt
    have hpos : 0 < 16 * cN / δ := by positivity
    linarith
  let ε₀ : ℝ := Real.sqrt (δ / (8 * cN))
  have hε₀_pos : 0 < ε₀ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨m, ε₀, hm_pos, hε₀_pos, fun η hη2 hbimod ↦ ?_⟩
  have hmain := norm_sq_embLProj_deformU_tensorLeft_le hQM hu_sa hu_sq horth
    (le_of_lt ht0) ht1 N hm_pos (le_of_lt hε₀_pos) η hbimod
  have hcard_le : ((FreeTree.finite_wordLen_le N).toFinset.card : ℝ) ≤ cN := by
    dsimp only [cN]; linarith
  have hterm_m : cN * ((2 / (m : ℝ)) * 2) < δ / 4 := by
    have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have h1 : 16 * cN < (m : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp hm_gt
      linarith
    have h2 : cN * ((2 / (m : ℝ)) * 2) = 4 * cN / (m : ℝ) := by ring
    rw [h2, div_lt_iff₀ hm_real]
    linarith
  have hterm_eps : cN * (2 * ε₀ ^ 2) = δ / 4 := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ δ / (8 * cN))]
    field_simp [ne_of_gt hcN_pos]
    ring
  have hterm_r : ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 = r ^ (N + 1) := by
    dsimp only [r]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hterm_tail : ((1 - t ^ 2 / 8) ^ (N + 1)) ^ 2 * ‖η‖ ^ 2 < δ / 2 := by
    rw [hterm_r]
    have h1 : r ^ (N + 1) * ‖η‖ ^ 2 ≤ r ^ (N + 1) * 2 :=
      mul_le_mul_of_nonneg_left hη2 (pow_nonneg hr0 _)
    linarith
  have hterm_head :
      ((FreeTree.finite_wordLen_le N).toFinset.card : ℝ) *
          ((2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε₀ ^ 2) < δ / 2 := by
    have hinner : (2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε₀ ^ 2 ≤ (2 / (m : ℝ)) * 2 + 2 * ε₀ ^ 2 := by
      have hm_nn : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
      nlinarith
    have h1 : ((FreeTree.finite_wordLen_le N).toFinset.card : ℝ) *
        ((2 / (m : ℝ)) * ‖η‖ ^ 2 + 2 * ε₀ ^ 2) ≤
        cN * ((2 / (m : ℝ)) * 2 + 2 * ε₀ ^ 2) := by
      refine mul_le_mul hcard_le hinner (by positivity) (le_of_lt hcN_pos)
    linarith
  linarith

end WeakCompactness

end VonNeumannAlgebra
