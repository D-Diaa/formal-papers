module

public import PaperLib.Geometry.Convex.Quermassintegral
public import PaperLib.MeasureTheory.Geometric.GrassmannianJacobian

/-!
# Affine Quermassintegral Invariance and Grinberg's Projection Identity

This module establishes the exact projection-volume distortion identity under $\mathrm{GL}(n)$,
Grinberg's $\mathrm{SL}(n)$-invariance for $(-n)$-th Grassmannian moments, the resulting affine
quermassintegral invariance for both convex bodies and nonnegative functions (under fiber-supremum
projection), and planar sharpness counterexamples showing that the positive-exponent $+n$ moment is
not $\mathrm{SL}(n)$-invariant.

## Main declarations

- `MeasureTheory.mapProj_adjointEquiv_eq_orthCompl`, `MeasureTheory.projMapEquiv`,
  `MeasureTheory.projMapEquiv_def`, `MeasureTheory.projMapEquiv_apply`,
  `MeasureTheory.abs_det_projMapEquiv_eq_mul_subspaceDistortion`,
  `MeasureTheory.euclideanHausdorffMeasure_proj_image_map`: for $T \in \mathrm{GL}(\mathbb{R}^n)$
  and $P \in \mathrm{Gr}_{n,k}$ with $H = \mathrm{ran}\, P$ and
  $H' = T^*(H) = (T^{-1}(H^\perp))^\perp$, the restricted projection $L = P \circ T|_{H'} \colon
  H' \xrightarrow{\sim} H$ is a linear equivalence with
  $|\det L| = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, H^\perp)$, and every set
  $S \subseteq \mathbb{R}^n$ satisfies
  $\mathcal{H}^k_{\mathrm{E}}(P(T(S))) = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, H^\perp)
  \cdot \mathcal{H}^k_{\mathrm{E}}(Q_T(P)(S))$ where
  $Q_T(P) = \mathrm{mapProj}\, T^*\, P =
  \mathrm{orthComplProjEquiv}^{-1}(\mathrm{mapProj}\, T^{-1}\, (\mathrm{orthComplProjEquiv}\, P))$.
- `MeasureTheory.lintegral_rpow_neg_eq_of_subspaceDistortion`,
  `MeasureTheory.integral_rpow_neg_eq_of_subspaceDistortion`: general Grinberg $\mathrm{SL}(n)$
  invariance of $\int_{\mathrm{Gr}_{n,k}} F(P)^{-n}\, d\nu_{n,k}(P)$ for any measurable functional
  transforming with factor
  $|\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, (\mathrm{ran}\, P)^\perp)$.
- `ConvexBody.projVolumeReal_mapCLM`, `ConvexBody.projVolumeReal_mapCLM_orthCompl`,
  `ConvexBody.integrable_projVolumeReal_rpow_neg`,
  `ConvexBody.integral_projVolumeReal_rpow_neg_mapCLM`: $\mathrm{GL}(n)$ covariance of
  `PaperLib.ConvexBody.projVolumeReal` and $\mathrm{SL}(n)$-invariance of the $(-n)$-th
  Grassmannian moment of $\lambda_k(P(A))$.
- `MeasureTheory.projSup`, `MeasureTheory.eProjSupL1Norm`, `MeasureTheory.projSupL1Norm`,
  `MeasureTheory.eProjSupL1Norm_comp_symm`, `MeasureTheory.projSupL1Norm_comp_symm`,
  `MeasureTheory.lintegral_eProjSupL1Norm_rpow_neg_comp_symm`,
  `MeasureTheory.integral_projSupL1Norm_rpow_neg_comp_symm`: functional fiber-supremum projection
  $y \mapsto \sup_{z \in (\mathrm{ran}\, P)^\perp} f(y + z)$, its $L^1$ norm on $\mathrm{ran}\, P$,
  exact $\mathrm{GL}(n)$ covariance under $f \circ T^{-1}$, and $\mathrm{SL}(n)$-invariance of its
  $(-n)$-th Grassmannian moment.
- `ConvexBody.integral_projVolumeReal_sq_mapCLM_ne_planar`,
  `MeasureTheory.integral_projSupL1Norm_sq_comp_symm_exp_neg_norm_ne_planar`: sharpness
  counterexamples in $\mathbb{R}^2$ ($k = 1$) with $T = \mathrm{diag}(2, 1/2) \in \mathrm{SL}(2)$
  showing that the positive-exponent $+n$ Grassmannian moment changes from $4$ to $17/2$ on both
  the unit disk and $x \mapsto e^{-\|x\|}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Projection-Map Linear Equivalence and Subspace Distortion Identity -/

section ProjMapDistortion

private lemma range_orthComplProjEquiv_eq {n k : ℕ} (hk : k ≤ n)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    LinearMap.range (orthComplProjEquiv n k hk P).1.toLinearMap =
      (LinearMap.range P.1.toLinearMap)ᗮ := by
  set W := LinearMap.range P.1.toLinearMap
  have hstar : W.starProjection = P.1 :=
    starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
  rw [coe_orthComplProjEquiv, ← hstar, ContinuousLinearMap.starProjection_orthCompl,
    Submodule.range_starProjection]

private lemma range_mapProj_adjointEquiv_eq_orth {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap =
      ((LinearMap.range P.1.toLinearMap)ᗮ.map T.symm.toLinearMap)ᗮ := by
  rw [range_mapProj]; ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_map, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_right]
    change ⟪T (T.symm w), u⟫_ℝ = 0
    rw [T.apply_symm_apply, real_inner_comm]; exact hw u hu
  · intro hx
    have hmem : T.adjointEquiv.symm x ∈ LinearMap.range P.1.toLinearMap := by
      have horth :
          T.adjointEquiv.symm x ∈ (LinearMap.range P.1.toLinearMap)ᗮᗮ := fun w hw ↦ by
        have hxw := hx (T.symm w) ⟨w, hw, rfl⟩
        calc ⟪w, T.adjointEquiv.symm x⟫_ℝ
            = ⟪T (T.symm w), T.adjointEquiv.symm x⟫_ℝ := by rw [T.apply_symm_apply]
          _ = ⟪T.symm w, T.toContinuousLinearMap.adjoint (T.adjointEquiv.symm x)⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap _ _).symm
          _ = ⟪T.symm w, x⟫_ℝ := by
              rw [← ContinuousLinearEquiv.adjointEquiv_apply, T.adjointEquiv.apply_symm_apply]
          _ = 0 := hxw
      rwa [Submodule.orthogonal_orthogonal] at horth
    exact ⟨T.adjointEquiv.symm x, hmem, T.adjointEquiv.apply_symm_apply x⟩

private lemma orthogonal_range_mapProj_adjointEquiv {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ =
      (LinearMap.range P.1.toLinearMap)ᗮ.map T.symm.toLinearMap := by
  rw [range_mapProj_adjointEquiv_eq_orth, Submodule.orthogonal_orthogonal]

/-- Orthogonal complementation duality written with `orthComplProjEquiv` on the outside. -/
theorem mapProj_adjointEquiv_eq_orthCompl {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    mapProj T.adjointEquiv P =
      (orthComplProjEquiv n k hk).symm (mapProj T.symm (orthComplProjEquiv n k hk P)) := by
  rw [← orthComplProjEquiv_mapProj_adjointEquiv hk T P, Homeomorph.symm_apply_apply]

private lemma proj_apply_eq_zero_iff {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.1 x = 0 ↔ x ∈ (LinearMap.range P.1.toLinearMap)ᗮ := by
  set W := LinearMap.range P.1.toLinearMap
  have hstar : W.starProjection = P.1 :=
    starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
  rw [← hstar]; exact W.starProjection_apply_eq_zero_iff

private lemma proj_apply_eq_self_of_mem {n k : ℕ}
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ LinearMap.range P.1.toLinearMap) :
    P.1 x = x := by
  set W := LinearMap.range P.1.toLinearMap
  have hstar : W.starProjection = P.1 :=
    starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
  rw [← hstar]; exact W.starProjection_eq_self_iff.mpr hx

private lemma proj_comp_map_eq_proj_comp_map_dual {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.1 (T x) = P.1 (T ((mapProj T.adjointEquiv P).1 x)) := by
  set Q := mapProj T.adjointEquiv P
  set W := LinearMap.range Q.1.toLinearMap
  have hdiff : x - Q.1 x ∈ Wᗮ := by
    rw [← starProjection_range_eq_self_of_mem_projectionGrassmannian Q.2]
    exact Submodule.sub_starProjection_mem_orthogonal x
  rw [orthogonal_range_mapProj_adjointEquiv] at hdiff
  obtain ⟨w, hw, hw_eq⟩ := hdiff
  have hTdiff : T (x - Q.1 x) ∈ (LinearMap.range P.1.toLinearMap)ᗮ := by
    rw [← hw_eq]; change T (T.symm w) ∈ _; rwa [T.apply_symm_apply]
  have hzero : P.1 (T (x - Q.1 x)) = 0 := (proj_apply_eq_zero_iff P _).mpr hTdiff
  rwa [map_sub, map_sub, sub_eq_zero] at hzero

/-- The canonical linear equivalence
`L : range (mapProj T.adjointEquiv P) ≃ₗ[ℝ] range P`, sending `y ↦ P (T y)`. -/
def projMapEquiv {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap ≃ₗ[ℝ]
      LinearMap.range P.1.toLinearMap :=
  let f : LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap →ₗ[ℝ]
      LinearMap.range P.1.toLinearMap :=
    { toFun := fun y ↦ ⟨P.1 (T y.1), ⟨T y.1, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hinj : Function.Injective f := fun y₁ y₂ hEq ↦ by
    have hsub : P.1 (T (y₁.1 - y₂.1)) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
    have horth :
        y₁.1 - y₂.1 ∈ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ := by
      rw [orthogonal_range_mapProj_adjointEquiv]
      exact ⟨T (y₁.1 - y₂.1), (proj_apply_eq_zero_iff P _).mp hsub, T.symm_apply_apply _⟩
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp
      (horth _ (Submodule.sub_mem _ y₁.2 y₂.2))))
  have hfin : Module.finrank ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) =
      Module.finrank ℝ (LinearMap.range P.1.toLinearMap) := by
    rw [finrank_range_of_mem_projectionGrassmannian (mapProj T.adjointEquiv P).2,
      finrank_range_of_mem_projectionGrassmannian P.2]
  LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Definitional evaluation formula for `MeasureTheory.projMapEquiv`. -/
@[simp, grind =]
theorem projMapEquiv_apply {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (y : LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) :
    (projMapEquiv T P y : EuclideanSpace ℝ (Fin n)) = P.1 (T y.1) := rfl

/-- Definitional unfolding of `MeasureTheory.projMapEquiv` on subtype vectors. -/
theorem projMapEquiv_def {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (y : LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) :
    projMapEquiv T P y = ⟨P.1 (T y.1), ⟨T y.1, rfl⟩⟩ := rfl

private lemma abs_det_linearIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) :
    |LinearMap.det U.toLinearMap| = 1 := by
  let B := stdOrthonormalBasis ℝ E
  have hAtA : (LinearMap.toMatrix B.toBasis B.toBasis U.toLinearMap)ᵀ *
      (LinearMap.toMatrix B.toBasis B.toBasis U.toLinearMap) = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hcol : ∀ a b, (LinearMap.toMatrix B.toBasis B.toBasis U.toLinearMap) a b =
        ⟪B a, U (B b)⟫_ℝ := fun a b ↦ by
      rw [LinearMap.toMatrix_apply, B.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      rfl
    simp_rw [Matrix.transpose_apply, hcol]
    have hsum :
        ∑ c, ⟪B c, U (B i)⟫_ℝ * ⟪B c, U (B j)⟫_ℝ = ⟪U (B i), U (B j)⟫_ℝ := by
      rw [← B.sum_inner_mul_inner (U (B i)) (U (B j))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [real_inner_comm (U (B i)) (B c), mul_comm]
    rw [hsum, U.inner_map_map]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, B.orthonormal.1 i, one_pow]
    · rw [ite_eq_right hij]; exact B.orthonormal.2 hij
  have hdet_sq : (LinearMap.det U.toLinearMap) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix B.toBasis U.toLinearMap]
    have hmul := congrArg Matrix.det hAtA
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hmul
  have habs := congrArg Real.sqrt hdet_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at habs

private lemma mk_split_orthonormalBasis {n k : ℕ} (hk : k ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (b₁ : OrthonormalBasis (Fin k) ℝ W) (b₂ : OrthonormalBasis (Fin (n - k)) ℝ Wᗮ) :
    Orthonormal ℝ (Sum.elim (fun i : Fin k ↦ (b₁ i : EuclideanSpace ℝ (Fin n)))
        (fun j : Fin (n - k) ↦ (b₂ j : EuclideanSpace ℝ (Fin n)))) ∧
    ⊤ ≤ Submodule.span ℝ (Set.range (Sum.elim
        (fun i : Fin k ↦ (b₁ i : EuclideanSpace ℝ (Fin n)))
        (fun j : Fin (n - k) ↦ (b₂ j : EuclideanSpace ℝ (Fin n))))) := by
  have horth : Orthonormal ℝ (Sum.elim (fun i : Fin k ↦ (b₁ i : EuclideanSpace ℝ (Fin n)))
      (fun j : Fin (n - k) ↦ (b₂ j : EuclideanSpace ℝ (Fin n)))) := by
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · rcases x with i | j; exacts [b₁.orthonormal.1 i, b₂.orthonormal.1 j]
    · rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact b₁.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact (Submodule.mem_orthogonal W _).mp (b₂ j₂).2 (b₁ i₁) (b₁ i₁).2
      · rw [real_inner_comm]
        exact (Submodule.mem_orthogonal W _).mp (b₂ j₁).2 (b₁ i₂) (b₁ i₂).2
      · exact b₂.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  refine ⟨horth, (Submodule.eq_top_of_finrank_eq ?_).ge⟩
  rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, finrank_euclideanSpace_fin]
  omega

/-- **Projection-map determinant distortion identity**: for `T ∈ GL(ℝ^n)` and `P ∈ Gr_{n,k}`,
the absolute determinant of the linear equivalence `projMapEquiv T P : H' ≃ₗ[ℝ] H` in any
orthonormal bases of `H' = range (mapProj T.adjointEquiv P)` and `H = range P` equals
`|det T| * subspaceDistortion T.symm Hᗮ`. -/
theorem abs_det_projMapEquiv_eq_mul_subspaceDistortion {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (bH' : OrthonormalBasis (Fin k) ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap))
    (bH : OrthonormalBasis (Fin k) ℝ (LinearMap.range P.1.toLinearMap)) :
    |(LinearMap.toMatrix bH'.toBasis bH.toBasis (projMapEquiv T P).toLinearMap).det| =
      |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ := by
  have hk : k ≤ n := by
    simpa [finrank_euclideanSpace_fin] using le_finrank_of_mem_projectionGrassmannian P.2
  have hH_dim : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = k :=
    finrank_range_of_mem_projectionGrassmannian P.2
  have hH'_dim :
      Module.finrank ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) = k :=
    finrank_range_of_mem_projectionGrassmannian (mapProj T.adjointEquiv P).2
  have hH_orth_dim : Module.finrank ℝ (LinearMap.range P.1.toLinearMap)ᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range P.1.toLinearMap)
    rw [finrank_euclideanSpace_fin, hH_dim] at hsum; omega
  have hH'_orth_dim :
      Module.finrank ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ = n - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)
    rw [finrank_euclideanSpace_fin, hH'_dim] at hsum; omega
  let bHO : OrthonormalBasis (Fin (n - k)) ℝ (LinearMap.range P.1.toLinearMap)ᗮ :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr hH_orth_dim)
  let bH'O : OrthonormalBasis (Fin (n - k)) ℝ
      (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr hH'_orth_dim)
  have hsp' := mk_split_orthonormalBasis hk _ bH' bH'O
  have hsp := mk_split_orthonormalBasis hk _ bH bHO
  let B' : OrthonormalBasis (Fin k ⊕ Fin (n - k)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hsp'.1 hsp'.2
  let B : OrthonormalBasis (Fin k ⊕ Fin (n - k)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hsp.1 hsp.2
  let M₁₁ : Matrix (Fin k) (Fin k) ℝ :=
    LinearMap.toMatrix bH'.toBasis bH.toBasis (projMapEquiv T P).toLinearMap
  let M₂₁ : Matrix (Fin (n - k)) (Fin k) ℝ :=
    Matrix.of fun i j ↦ ⟪(bHO i : EuclideanSpace ℝ (Fin n)), T (bH' j)⟫_ℝ
  let M₂₂ : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
    Matrix.of fun i j ↦ ⟪(bHO i : EuclideanSpace ℝ (Fin n)), T (bH'O j)⟫_ℝ
  have hM_blocks : LinearMap.toMatrix B'.toBasis B.toBasis T.toLinearMap =
      Matrix.fromBlocks M₁₁ 0 M₂₁ M₂₂ := by
    ext x y
    rw [LinearMap.toMatrix_apply, B.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪B x, T (B' y)⟫_ℝ = _
    rcases x with i | i <;> rcases y with j | j
    · simp only [B, B', OrthonormalBasis.coe_mk, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, M₁₁, LinearMap.toMatrix_apply,
        bH.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      change ⟪(bH i : EuclideanSpace ℝ (Fin n)), T (bH' j)⟫_ℝ =
        ⟪(bH i : EuclideanSpace ℝ (Fin n)), P.1 (T (bH' j))⟫_ℝ
      have hsymP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_of_mem_projectionGrassmannian P.2)
      calc ⟪(bH i : EuclideanSpace ℝ (Fin n)), T (bH' j)⟫_ℝ
          = ⟪P.1 (bH i), T (bH' j)⟫_ℝ := by rw [proj_apply_eq_self_of_mem P (bH i).2]
        _ = ⟪(bH i : EuclideanSpace ℝ (Fin n)), P.1 (T (bH' j))⟫_ℝ :=
            hsymP (bH i) (T (bH' j))
    · simp only [B, B', OrthonormalBasis.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      have hmem : (bH'O j : EuclideanSpace ℝ (Fin n)) ∈
          (LinearMap.range P.1.toLinearMap)ᗮ.map T.symm.toLinearMap := by
        rw [← orthogonal_range_mapProj_adjointEquiv T P]; exact (bH'O j).2
      obtain ⟨w, hw, hw_eq⟩ := hmem
      have hTw : T (bH'O j) = w := by
        rw [← hw_eq]; change T (T.symm w) = w; exact T.apply_symm_apply w
      rw [hTw]; exact (Submodule.mem_orthogonal _ w).mp hw (bH i) (bH i).2
    · simp only [B, B', OrthonormalBasis.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, M₂₁, Matrix.of_apply]
    · simp only [B, B', OrthonormalBasis.coe_mk, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        M₂₂, Matrix.of_apply]
  have hdet_M : |(LinearMap.toMatrix B'.toBasis B.toBasis T.toLinearMap).det| =
      |LinearMap.det T.toLinearMap| := by
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      B.equiv B' (Equiv.refl _)
    have hcomp : LinearMap.toMatrix B'.toBasis B'.toBasis (U.toLinearMap.comp T.toLinearMap) =
        LinearMap.toMatrix B'.toBasis B.toBasis T.toLinearMap := by
      ext x y
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, B'.coe_toBasis_repr_apply,
        B.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
        OrthonormalBasis.repr_apply_apply]
      change ⟪B' x, U (T (B' y))⟫_ℝ = ⟪B x, T (B' y)⟫_ℝ
      have hU : B' x = U (B x) := by simp [U]
      rw [hU, U.inner_map_map]
    rw [← hcomp, LinearMap.det_toMatrix B'.toBasis, LinearMap.det_comp, abs_mul,
      abs_det_linearIsometryEquiv U, one_mul]
  let N : Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
    Matrix.of fun i j ↦ ⟪(bH'O i : EuclideanSpace ℝ (Fin n)), T.symm (bHO j)⟫_ℝ
  have hMN : M₂₂ * N = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]; simp only [M₂₂, N, Matrix.of_apply]
    have hTsymm_mem : T.symm (bHO j) ∈
        (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ := by
      rw [orthogonal_range_mapProj_adjointEquiv T P]; exact ⟨bHO j, (bHO j).2, rfl⟩
    have hexpand : T.symm (bHO j) =
        ∑ l : Fin (n - k), ⟪(bH'O l : EuclideanSpace ℝ (Fin n)), T.symm (bHO j)⟫_ℝ •
          (bH'O l : EuclideanSpace ℝ (Fin n)) := by
      have hr := congrArg Subtype.val (bH'O.sum_repr' ⟨T.symm (bHO j), hTsymm_mem⟩).symm
      rw [Submodule.coe_sum] at hr
      exact hr.trans (Finset.sum_congr rfl fun l _ ↦ by
        rw [Submodule.coe_smul_of_tower, Submodule.coe_inner])
    have hinner_eq : ∑ l : Fin (n - k),
        ⟪(bHO i : EuclideanSpace ℝ (Fin n)), T (bH'O l)⟫_ℝ *
          ⟪(bH'O l : EuclideanSpace ℝ (Fin n)), T.symm (bHO j)⟫_ℝ =
        ⟪(bHO i : EuclideanSpace ℝ (Fin n)), T (T.symm (bHO j))⟫_ℝ := by
      conv_rhs => rw [hexpand]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, real_inner_smul_right, mul_comm]
    rw [hinner_eq, T.apply_symm_apply]
    by_cases hij : i = j
    · subst hij
      have hnorm : ‖(bHO i : EuclideanSpace ℝ (Fin n))‖ = 1 := bHO.orthonormal.1 i
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hnorm, one_pow]
    · rw [ite_eq_right hij]; exact bHO.orthonormal.2 hij
  have hNtN : Nᵀ * N = Matrix.of fun i j ↦ ⟪T.symm (bHO i), T.symm (bHO j)⟫_ℝ := by
    ext i j; rw [Matrix.mul_apply]; simp only [N, Matrix.transpose_apply, Matrix.of_apply]
    have hi_mem : T.symm (bHO i) ∈
        (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ := by
      rw [orthogonal_range_mapProj_adjointEquiv T P]; exact ⟨bHO i, (bHO i).2, rfl⟩
    have hj_mem : T.symm (bHO j) ∈
        (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ := by
      rw [orthogonal_range_mapProj_adjointEquiv T P]; exact ⟨bHO j, (bHO j).2, rfl⟩
    have hparseval : ∑ l : Fin (n - k),
        ⟪T.symm (bHO i), (bH'O l : EuclideanSpace ℝ (Fin n))⟫_ℝ *
          ⟪(bH'O l : EuclideanSpace ℝ (Fin n)), T.symm (bHO j)⟫_ℝ =
        ⟪T.symm (bHO i), T.symm (bHO j)⟫_ℝ :=
      bH'O.sum_inner_mul_inner ⟨T.symm (bHO i), hi_mem⟩ ⟨T.symm (bHO j), hj_mem⟩
    rw [← hparseval]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm (bH'O l : EuclideanSpace ℝ (Fin n)) (T.symm (bHO i))]
  have hdist :
      subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ =
        |N.det| := by
    rw [subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis T.symm.toContinuousLinearMap _ bHO]
    change Real.sqrt (Matrix.of fun i j ↦ ⟪T.symm (bHO i), T.symm (bHO j)⟫_ℝ).det = |N.det|
    rw [← hNtN, Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self_eq_abs]
  have hdet_mul_one : |M₂₂.det| * |N.det| = 1 := by
    rw [← abs_mul, ← Matrix.det_mul, hMN, Matrix.det_one, abs_one]
  have hM_abs : |M₁₁.det| * |M₂₂.det| = |LinearMap.det T.toLinearMap| := by
    rw [← abs_mul, ← Matrix.det_fromBlocks_zero₁₂ M₁₁ M₂₁ M₂₂,
      ← hM_blocks, hdet_M]
  calc |M₁₁.det| = |M₁₁.det| * (|M₂₂.det| * |N.det|) := by rw [hdet_mul_one, mul_one]
    _ = (|M₁₁.det| * |M₂₂.det|) * |N.det| := by ring
    _ = |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ := by
        rw [hM_abs, hdist]

private lemma det_continuousLinearEquiv_ne_zero {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    LinearMap.det T.toLinearMap ≠ 0 := fun h0 ↦ zero_ne_one <| by
  have hid : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext x; simp
  have h1 := congrArg LinearMap.det hid
  rwa [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at h1

private lemma abs_det_projMap_repr {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (bH' : OrthonormalBasis (Fin k) ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap))
    (bH : OrthonormalBasis (Fin k) ℝ (LinearMap.range P.1.toLinearMap)) :
    |LinearMap.det ((bH.repr.toLinearEquiv.toLinearMap.comp (projMapEquiv T P).toLinearMap).comp
      bH'.repr.symm.toLinearEquiv.toLinearMap)| =
      |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ := by
  let L := (bH.repr.toLinearEquiv.toLinearMap.comp (projMapEquiv T P).toLinearMap).comp
    bH'.repr.symm.toLinearEquiv.toLinearMap
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis L =
      LinearMap.toMatrix bH'.toBasis bH.toBasis (projMapEquiv T P).toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    simp [L, EuclideanSpace.basisFun_repr]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis L, hmat]
  exact abs_det_projMapEquiv_eq_mul_subspaceDistortion T P bH' bH

private lemma map_projMapEquiv_volume {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    Measure.map (projMapEquiv T P)
        (volume : Measure (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)) =
      ENNReal.ofReal (|LinearMap.det T.toLinearMap| *
          subspaceDistortion T.symm.toContinuousLinearMap
            (LinearMap.range P.1.toLinearMap)ᗮ)⁻¹ •
        (volume : Measure (LinearMap.range P.1.toLinearMap)) := by
  let bH : OrthonormalBasis (Fin k) ℝ (LinearMap.range P.1.toLinearMap) :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr (finrank_range_of_mem_projectionGrassmannian P.2))
  let bH' :
      OrthonormalBasis (Fin k) ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) :=
    (stdOrthonormalBasis ℝ _).reindex
      (finCongr (finrank_range_of_mem_projectionGrassmannian (mapProj T.adjointEquiv P).2))
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (bH.repr.toLinearEquiv.toLinearMap.comp (projMapEquiv T P).toLinearMap).comp
      bH'.repr.symm.toLinearEquiv.toLinearMap
  have hdetL := abs_det_projMap_repr T P bH' bH
  have hL_ne : LinearMap.det L ≠ 0 := by
    rw [← abs_ne_zero, hdetL]
    exact (mul_pos (abs_pos.mpr (det_continuousLinearEquiv_ne_zero T))
      (subspaceDistortion_pos T.symm _)).ne'
  have hmapL : Measure.map L (volume : Measure (EuclideanSpace ℝ (Fin k))) =
      ENNReal.ofReal |LinearMap.det L|⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    simpa only [abs_inv] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL_ne
  have hcomm :
      (projMapEquiv T P : _ → _) = bH.repr.symm ∘ (L ∘ bH'.repr) := funext fun y ↦ by
    simp [L]
  have hmeasL : Measurable L := (LinearMap.continuous_of_finiteDimensional L).measurable
  have hmp1 := bH'.measurePreserving_repr
  have hmp2 := bH.measurePreserving_repr_symm
  rw [hcomm, ← Measure.map_map hmp2.measurable (hmeasL.comp hmp1.measurable),
    ← Measure.map_map hmeasL hmp1.measurable, hmp1.map_eq, hmapL,
    Measure.map_smul _ hmp2.measurable.aemeasurable, hmp2.map_eq, hdetL]

/-- **Exact Hausdorff-measure distortion formula for linear images of projections**: for any
`T ∈ GL(ℝ^n)`, `P ∈ Gr_{n,k}`, and arbitrary subset `S ⊆ ℝ^n`,
$$\mathcal{H}^k_{\mathrm{E}}(P(T(S))) = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, H^\perp)
\cdot \mathcal{H}^k_{\mathrm{E}}(Q_T(P)(S)),$$
where $H = \mathrm{ran}\, P$ and $Q_T(P) = \mathrm{mapProj}\, T^*\, P$. -/
theorem euclideanHausdorffMeasure_proj_image_map {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.euclideanHausdorffMeasure k (P.1 '' (T '' S)) =
      ENNReal.ofReal (|LinearMap.det T.toLinearMap| *
          subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ) *
        Measure.euclideanHausdorffMeasure k ((mapProj T.adjointEquiv P).1 '' S) := by
  let bH : OrthonormalBasis (Fin k) ℝ (LinearMap.range P.1.toLinearMap) :=
    (stdOrthonormalBasis ℝ _).reindex (finCongr (finrank_range_of_mem_projectionGrassmannian P.2))
  let bH' :
      OrthonormalBasis (Fin k) ℝ (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) :=
    (stdOrthonormalBasis ℝ _).reindex
      (finCongr (finrank_range_of_mem_projectionGrassmannian (mapProj T.adjointEquiv P).2))
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (bH.repr.toLinearEquiv.toLinearMap.comp (projMapEquiv T P).toLinearMap).comp
      bH'.repr.symm.toLinearEquiv.toLinearMap
  set A' : Set (EuclideanSpace ℝ (Fin k)) :=
    ((LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap).subtype ∘ bH'.repr.symm) ⁻¹'
      ((mapProj T.adjointEquiv P).1 '' S)
  have hisoH : Isometry ((LinearMap.range P.1.toLinearMap).subtype ∘ bH.repr.symm) :=
    isometry_subtype_coe.comp bH.repr.symm.isometry
  have hisoH' : Isometry
      ((LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap).subtype ∘ bH'.repr.symm) :=
    isometry_subtype_coe.comp bH'.repr.symm.isometry
  have himgA' :
      ((LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap).subtype ∘ bH'.repr.symm) '' A' =
        (mapProj T.adjointEquiv P).1 '' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Function.comp_apply, Submodule.coe_subtype, A']
    exact ⟨fun ⟨_, hz, hEq⟩ ↦ hEq ▸ hz, fun ⟨s, hs, hEq⟩ ↦
      ⟨bH'.repr ⟨(mapProj T.adjointEquiv P).1 s, ⟨s, rfl⟩⟩,
        by simpa using ⟨s, hs, rfl⟩, by simpa using hEq⟩⟩
  have himgLA' :
      ((LinearMap.range P.1.toLinearMap).subtype ∘ bH.repr.symm) '' (L '' A') =
        P.1 '' (T '' S) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Function.comp_apply, Submodule.coe_subtype, A']
    constructor
    · rintro ⟨_, ⟨z, ⟨s, hs, hsEq⟩, rfl⟩, rfl⟩
      refine ⟨T s, ⟨s, hs, rfl⟩, ?_⟩
      have hLz : (bH.repr.symm (L z) : EuclideanSpace ℝ (Fin n)) = P.1 (T (bH'.repr.symm z)) := by
        simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
        exact projMapEquiv_apply T P (bH'.repr.symm z)
      rw [hLz, ← hsEq, ← proj_comp_map_eq_proj_comp_map_dual T P s]
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      let y' : LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap :=
        ⟨(mapProj T.adjointEquiv P).1 s, ⟨s, rfl⟩⟩
      refine ⟨L (bH'.repr y'), ⟨bH'.repr y', ⟨s, hs, by simp [y']⟩, rfl⟩, ?_⟩
      have hLy : (bH.repr.symm (L (bH'.repr y')) : EuclideanSpace ℝ (Fin n)) = P.1 (T y'.1) := by
        simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
        exact projMapEquiv_apply T P y'
      rw [hLy]; exact (proj_comp_map_eq_proj_comp_map_dual T P s).symm
  rw [← himgLA', ← himgA', hisoH.euclideanHausdorffMeasure_image,
    hisoH'.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    Measure.addHaar_image_linearMap volume L A', abs_det_projMap_repr T P bH' bH]

end ProjMapDistortion

/-! ### 2. General Grinberg `(-n)`-Moment `SL(n)`-Invariance -/

section GrinbergGeneral

private lemma ennreal_mul_rpow_of_pos_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ∞)
    (b : ℝ≥0∞) (r : ℝ) : (a * b) ^ r = a ^ r * b ^ r := by
  by_cases hb0 : b = 0
  · subst hb0; rw [mul_zero]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [ENNReal.zero_rpow_of_neg hr, ENNReal.mul_top
        ((ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) haT).ne')]
    · simp
    · rw [ENNReal.zero_rpow_of_pos hr, mul_zero]
  · exact ENNReal.mul_rpow_of_ne_zero ha0 hb0 r

private lemma lintegral_grassmannian_dual_cancel {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {G : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ P, G (mapProj T.adjointEquiv P) *
        ENNReal.ofReal (subspaceDistortion T.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ ^ (-(n : ℝ))) ∂(grassmannianMeasure n k hk) =
      ∫⁻ P, G P ∂(grassmannianMeasure n k hk) := by
  let e := orthComplProjEquiv n k hk
  have hmp := measurePreserving_orthComplProj n k hk
  let φ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - k) → ℝ≥0∞ :=
    fun Q ↦ G (e.symm Q)
  have hφ : Measurable φ := hG.comp e.symm.continuous.measurable
  have hmeas_g : Measurable fun Q : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) (n - k) ↦
      φ (mapProj T.symm Q) * ENNReal.ofReal
        (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range Q.1.toLinearMap) ^
          (-(n : ℝ))) :=
    (hφ.comp (measurable_mapProj T.symm)).mul
      (((measurable_subspaceDistortion_range T.symm.toContinuousLinearMap).pow_const
        (-(n : ℝ))).ennreal_ofReal)
  have hψ := lintegral_grassmannianMeasure_mapProj_of_abs_det_eq_one (Nat.sub_le n k) T hdet
    (hφ.comp (measurable_mapProj T.symm))
  calc ∫⁻ P, G (mapProj T.adjointEquiv P) *
        ENNReal.ofReal (subspaceDistortion T.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ ^ (-(n : ℝ))) ∂(grassmannianMeasure n k hk)
      = ∫⁻ P, (fun Q ↦ φ (mapProj T.symm Q) * ENNReal.ofReal
          (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range Q.1.toLinearMap) ^
            (-(n : ℝ)))) (e P) ∂(grassmannianMeasure n k hk) :=
          lintegral_congr fun P ↦ by
            dsimp only [φ]
            rw [← orthComplProjEquiv_mapProj_adjointEquiv hk T P, e.symm_apply_apply,
              range_orthComplProjEquiv_eq hk P]
    _ = ∫⁻ Q, φ (mapProj T.symm Q) * ENNReal.ofReal
          (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range Q.1.toLinearMap) ^
            (-(n : ℝ))) ∂(grassmannianMeasure n (n - k) (Nat.sub_le n k)) := by
          rw [← hmp.map_eq, lintegral_map hmeas_g hmp.measurable]
    _ = ∫⁻ Q, φ (mapProj T.symm (mapProj T Q))
          ∂(grassmannianMeasure n (n - k) (Nat.sub_le n k)) := hψ.symm
    _ = ∫⁻ Q, φ Q ∂(grassmannianMeasure n (n - k) (Nat.sub_le n k)) :=
          lintegral_congr fun Q ↦ by rw [mapProj_symm_mapProj]
    _ = ∫⁻ P, G P ∂(grassmannianMeasure n k hk) := by
          rw [← hmp.map_eq, lintegral_map hφ hmp.measurable]
          exact lintegral_congr fun P ↦ by dsimp only [φ]; rw [e.symm_apply_apply]

/-- **General Grinberg `(-n)`-moment `SL(n)`-invariance (`ℝ≥0∞` form)**: if
`F, F_T : Gr_{n,k} → ℝ≥0∞` with `F` measurable satisfy
$$F_T(P) = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, (\mathrm{ran}\, P)^\perp) \cdot
F(\mathrm{mapProj}\, T^*\, P)$$
for `T ∈ SL(n)` (`|det T| = 1`), then
$$\int_{\mathrm{Gr}_{n,k}} F_T(P)^{-n}\, d\nu_{n,k}(P) =
\int_{\mathrm{Gr}_{n,k}} F(P)^{-n}\, d\nu_{n,k}(P).$$ -/
theorem lintegral_rpow_neg_eq_of_subspaceDistortion {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {F F_T : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k → ℝ≥0∞}
    (hF : Measurable F)
    (hcov : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
      F_T P = ENNReal.ofReal (|LinearMap.det T.toLinearMap| *
          subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ) *
        F (mapProj T.adjointEquiv P)) :
    ∫⁻ P, (F_T P) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) =
      ∫⁻ P, (F P) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) := by
  have hstep : ∫⁻ P, (F_T P) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) =
      ∫⁻ P, (F (mapProj T.adjointEquiv P)) ^ (-(n : ℝ)) *
        ENNReal.ofReal (subspaceDistortion T.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ ^ (-(n : ℝ))) ∂(grassmannianMeasure n k hk) :=
    lintegral_congr fun P ↦ by
      have hd_pos : 0 < subspaceDistortion T.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ := subspaceDistortion_pos T.symm _
      rw [hcov P, hdet, one_mul,
        ennreal_mul_rpow_of_pos_ne_top (ENNReal.ofReal_pos.mpr hd_pos).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_rpow_of_pos hd_pos, mul_comm]
  rw [hstep]
  exact lintegral_grassmannian_dual_cancel hk T hdet (hF.pow_const (-(n : ℝ)))

/-- **General Grinberg `(-n)`-moment `SL(n)`-invariance (Bochner integral form)**: for measurable
nonnegative `F, F_T : Gr_{n,k} → ℝ` satisfying
$$F_T(P) = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, (\mathrm{ran}\, P)^\perp) \cdot
F(\mathrm{mapProj}\, T^*\, P)$$
for `T ∈ SL(n)` (`|det T| = 1`),
$$\int_{\mathrm{Gr}_{n,k}} F_T(P)^{-n}\, d\nu_{n,k}(P) =
\int_{\mathrm{Gr}_{n,k}} F(P)^{-n}\, d\nu_{n,k}(P).$$ -/
theorem integral_rpow_neg_eq_of_subspaceDistortion {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {F F_T : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k → ℝ}
    (hF_meas : Measurable F) (hF_nn : ∀ P, 0 ≤ F P)
    (hcov : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
      F_T P = |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ *
        F (mapProj T.adjointEquiv P)) :
    ∫ P, (F_T P) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) =
      ∫ P, (F P) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) := by
  have hFT_nn : ∀ P, 0 ≤ F_T P := fun P ↦ by
    rw [hcov P]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (subspaceDistortion_nonneg _ _)) (hF_nn _)
  have hFT_meas : Measurable F_T := by
    have heq : F_T = fun P ↦
        |LinearMap.det T.toLinearMap| *
          subspaceDistortion T.symm.toContinuousLinearMap
            (LinearMap.range (orthComplProjEquiv n k hk P).1.toLinearMap) *
          F (mapProj T.adjointEquiv P) := funext fun P ↦ by
      rw [hcov P, range_orthComplProjEquiv_eq hk P]
    rw [heq]
    exact (measurable_const.mul
      ((measurable_subspaceDistortion_range T.symm.toContinuousLinearMap).comp
        (orthComplProjEquiv n k hk).continuous.measurable)).mul
      (hF_meas.comp (measurable_mapProj T.adjointEquiv))
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun P ↦ Real.rpow_nonneg (hFT_nn P) _)
      (hFT_meas.pow_const _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun P ↦ Real.rpow_nonneg (hF_nn P) _)
      (hF_meas.pow_const _).aestronglyMeasurable]
  congr 1
  have hstep : ∫⁻ P, ENNReal.ofReal ((F_T P) ^ (-(n : ℝ))) ∂(grassmannianMeasure n k hk) =
      ∫⁻ P, ENNReal.ofReal ((F (mapProj T.adjointEquiv P)) ^ (-(n : ℝ))) *
        ENNReal.ofReal (subspaceDistortion T.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ ^ (-(n : ℝ))) ∂(grassmannianMeasure n k hk) :=
    lintegral_congr fun P ↦ by
      rw [hcov P, hdet, one_mul,
        Real.mul_rpow (subspaceDistortion_nonneg _ _) (hF_nn _), mul_comm,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hF_nn _) _)]
  rw [hstep]
  exact lintegral_grassmannian_dual_cancel hk T hdet ((hF_meas.pow_const _).ennreal_ofReal)

end GrinbergGeneral

end MeasureTheory

/-! ### 3. Convex-Body Affine Quermassintegral Invariance -/

namespace ConvexBody

section AffineQuermassInvariance

open PaperLib.ConvexBody

/-- **$\mathrm{GL}(n)$ covariance of convex-body projection volumes**: for any
`T ∈ GL(ℝ^n)`, `P ∈ Gr_{n,k}`, and convex body `A`,
$$\lambda_k(P(T(A))) = |\det T| \cdot \mathrm{subspaceDistortion}(T^{-1}, (\mathrm{ran}\, P)^\perp)
\cdot \lambda_k((\mathrm{mapProj}\, T^*\, P)(A)).$$ -/
theorem projVolumeReal_mapCLM {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k P.1 (mapCLM T.toContinuousLinearMap A) =
      |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ *
        projVolumeReal k (mapProj T.adjointEquiv P).1 A := by
  rw [projVolumeReal_def, projVolumeReal_def, coe_mapCLM]
  change (Measure.euclideanHausdorffMeasure k (P.1 '' (T '' (A : Set _)))).toReal = _
  rw [euclideanHausdorffMeasure_proj_image_map T P (A : Set _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (subspaceDistortion_nonneg _ _))]

/-- Orthogonal-complement duality form of `ConvexBody.projVolumeReal_mapCLM`. -/
theorem projVolumeReal_mapCLM_orthCompl {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    projVolumeReal k P.1 (mapCLM T.toContinuousLinearMap A) =
      |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ *
        projVolumeReal k ((orthComplProjEquiv n k hk).symm
          (mapProj T.symm (orthComplProjEquiv n k hk P))).1 A := by
  rw [projVolumeReal_mapCLM, mapProj_adjointEquiv_eq_orthCompl hk T P]

/-- For any convex body `A` in `ℝ^n` of strictly positive Lebesgue volume,
`P ↦ (projVolumeReal k P.1 A) ^ (-(n : ℝ))` is integrable on `Gr_{n,k}`. -/
theorem integrable_projVolumeReal_rpow_neg {n k : ℕ} (hk : k ≤ n)
    {A : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hA : 0 < volume.real (A : Set (EuclideanSpace ℝ (Fin n)))) :
    Integrable
      (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
        (projVolumeReal k P.1 A) ^ (-(n : ℝ)))
      (grassmannianMeasure n k hk) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_projVolumeReal_of_volume_pos (k := k) hA
  refine Integrable.of_bound
    ((measurable_projVolumeReal A).pow_const (-(n : ℝ))).aestronglyMeasurable
    (c ^ (-(n : ℝ))) (Eventually.of_forall fun P ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (projVolumeReal_nonneg k P.1 A) _)]
  exact Real.rpow_le_rpow_of_nonpos hc_pos (hc_le P) (neg_nonpos.mpr (Nat.cast_nonneg n))

/-- **Grinberg's $\mathrm{SL}(n)$-invariance of affine quermassintegrals for convex bodies**:
for `T ∈ SL(ℝ^n)` (`|det T| = 1`), `k ≤ n`, and any convex body `A` in `ℝ^n`,
$$\int_{\mathrm{Gr}_{n,k}} \lambda_k(P(T(A)))^{-n} \, d\nu_{n,k}(P) =
\int_{\mathrm{Gr}_{n,k}} \lambda_k(P(A))^{-n} \, d\nu_{n,k}(P).$$ -/
theorem integral_projVolumeReal_rpow_neg_mapCLM {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∫ P, (projVolumeReal k P.1 (mapCLM T.toContinuousLinearMap A)) ^ (-(n : ℝ))
        ∂(grassmannianMeasure n k hk) =
      ∫ P, (projVolumeReal k P.1 A) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) :=
  integral_rpow_neg_eq_of_subspaceDistortion hk T hdet
    (measurable_projVolumeReal A)
    (fun P ↦ projVolumeReal_nonneg k P.1 A)
    (fun P ↦ projVolumeReal_mapCLM T P A)

end AffineQuermassInvariance

end ConvexBody

/-! ### 4. Functional Fiber-Supremum `L¹` Projection and Grinberg Invariance -/

namespace MeasureTheory

section FunctionalProjSup

/-- Functional orthogonal fiber-supremum projection onto `H = LinearMap.range P.toLinearMap`:
for `y ∈ H`, `projSup P f y := ⨆ z : Hᗮ, f (y + z)`. -/
def projSup {n : ℕ} (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : LinearMap.range P.toLinearMap) : ℝ :=
  ⨆ z : (LinearMap.range P.toLinearMap)ᗮ, f (y.1 + z.1)

/-- Definitional unfolding of `MeasureTheory.projSup`. -/
theorem projSup_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : LinearMap.range P.toLinearMap) :
    projSup P f y = ⨆ z : (LinearMap.range P.toLinearMap)ᗮ, f (y.1 + z.1) := rfl

theorem projSup_nonneg {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (y : LinearMap.range P.toLinearMap) :
    0 ≤ projSup P f y :=
  Real.iSup_nonneg fun z ↦ hf (y.1 + z.1)

/-- Extended $L^1$ norm of the fiber-supremum projection `projSup P f` on `range P`,
defined via Lebesgue integration of `ENNReal.ofReal (projSup P f y)`. -/
def eProjSupL1Norm {n : ℕ} (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ∫⁻ y : LinearMap.range P.toLinearMap, ENNReal.ofReal (projSup P f y)

/-- Definitional unfolding of `MeasureTheory.eProjSupL1Norm`. -/
theorem eProjSupL1Norm_def {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    eProjSupL1Norm P f = ∫⁻ y : LinearMap.range P.toLinearMap, ENNReal.ofReal (projSup P f y) :=
  rfl

/-- Real-valued $L^1$ norm of the fiber-supremum projection `projSup P f` on `range P`,
defined via Bochner integration `∫ y : range P, projSup P f y`. -/
def projSupL1Norm {n : ℕ} (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ y : LinearMap.range P.toLinearMap, projSup P f y

/-- Definitional unfolding of `MeasureTheory.projSupL1Norm`. -/
theorem projSupL1Norm_def {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    projSupL1Norm P f = ∫ y : LinearMap.range P.toLinearMap, projSup P f y := rfl

theorem projSupL1Norm_nonneg {n : ℕ}
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ projSupL1Norm P f :=
  integral_nonneg fun y ↦ projSup_nonneg P hf y

/-- Pointwise change-of-variables identity for `projSup` under `f ∘ T.symm`:
`projSup P.1 (f ∘ T.symm) (projMapEquiv T P y) = projSup (mapProj T.adjointEquiv P).1 f y`. -/
theorem projSup_comp_symm_projMapEquiv {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap) :
    projSup P.1 (f ∘ T.symm) (projMapEquiv T P y) =
      projSup (mapProj T.adjointEquiv P).1 f y := by
  rw [projSup_def, projSup_def]
  have hdiff_H : T y.1 - P.1 (T y.1) ∈ (LinearMap.range P.1.toLinearMap)ᗮ := by
    set W := LinearMap.range P.1.toLinearMap
    have hstar : W.starProjection = P.1 :=
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
    rw [← hstar]
    exact Submodule.sub_starProjection_mem_orthogonal (T y.1)
  have hmem_H'O : ∀ w : (LinearMap.range P.1.toLinearMap)ᗮ,
      T.symm (w.1 - (T y.1 - P.1 (T y.1))) ∈
        (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ := fun w ↦ by
    rw [orthogonal_range_mapProj_adjointEquiv T P]
    exact ⟨w.1 - (T y.1 - P.1 (T y.1)), Submodule.sub_mem _ w.2 hdiff_H, rfl⟩
  have hmem_HO : ∀ z : (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ,
      T z.1 + (T y.1 - P.1 (T y.1)) ∈ (LinearMap.range P.1.toLinearMap)ᗮ := fun z ↦ by
    have hz : z.1 ∈ (LinearMap.range P.1.toLinearMap)ᗮ.map T.symm.toLinearMap := by
      rw [← orthogonal_range_mapProj_adjointEquiv T P]; exact z.2
    obtain ⟨u, hu, hu_eq⟩ := hz
    have hTz : T z.1 = u := by
      rw [← hu_eq]; change T (T.symm u) = u; exact T.apply_symm_apply u
    rw [hTz]; exact Submodule.add_mem _ hu hdiff_H
  let e : (LinearMap.range P.1.toLinearMap)ᗮ ≃
      (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ :=
    { toFun := fun w ↦ ⟨T.symm (w.1 - (T y.1 - P.1 (T y.1))), hmem_H'O w⟩
      invFun := fun z ↦ ⟨T z.1 + (T y.1 - P.1 (T y.1)), hmem_HO z⟩
      left_inv := fun w ↦ Subtype.ext <| by
        change T (T.symm (w.1 - (T y.1 - P.1 (T y.1)))) + (T y.1 - P.1 (T y.1)) = w.1
        rw [T.apply_symm_apply, sub_add_cancel]
      right_inv := fun z ↦ Subtype.ext <| by
        change T.symm ((T z.1 + (T y.1 - P.1 (T y.1))) - (T y.1 - P.1 (T y.1))) = z.1
        rw [add_sub_cancel_right, T.symm_apply_apply] }
  refine Equiv.iSup_congr e fun w ↦ ?_
  simp only [Function.comp_apply, projMapEquiv_apply, e, Equiv.coe_fn_mk]
  congr 1
  have h1 : P.1 (T y.1) + w.1 = T y.1 + (w.1 - (T y.1 - P.1 (T y.1))) := by abel
  rw [h1, map_add, T.symm_apply_apply]

/-- **$\mathrm{GL}(n)$ covariance of `eProjSupL1Norm`** under `f ∘ T.symm`:
$$\|P(f \circ T^{-1})\|_1 = |\det T| \cdot
\mathrm{subspaceDistortion}(T^{-1}, (\mathrm{ran}\, P)^\perp)
\cdot \|(\mathrm{mapProj}\, T^*\, P) f\|_1.$$ -/
theorem eProjSupL1Norm_comp_symm {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : Measurable (projSup P.1 (f ∘ T.symm))) :
    eProjSupL1Norm P.1 (f ∘ T.symm) =
      ENNReal.ofReal (|LinearMap.det T.toLinearMap| *
          subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ) *
        eProjSupL1Norm (mapProj T.adjointEquiv P).1 f := by
  set c : ℝ := |LinearMap.det T.toLinearMap| *
    subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ
  have hc_pos : 0 < c :=
    mul_pos (abs_pos.mpr (det_continuousLinearEquiv_ne_zero T)) (subspaceDistortion_pos T.symm _)
  have hmeas_L : Measurable (projMapEquiv T P) :=
    (LinearMap.continuous_of_finiteDimensional (projMapEquiv T P).toLinearMap).measurable
  have hchg := lintegral_map (μ := volume)
    (f := fun x ↦ ENNReal.ofReal (projSup P.1 (f ∘ T.symm) x))
    hmeas.ennreal_ofReal hmeas_L
  rw [map_projMapEquiv_volume T P, lintegral_smul_measure, smul_eq_mul] at hchg
  have hinv_mul : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
  rw [eProjSupL1Norm_def, eProjSupL1Norm_def]
  calc ∫⁻ x, ENNReal.ofReal (projSup P.1 (f ∘ T.symm) x)
      = ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
          ∫⁻ x, ENNReal.ofReal (projSup P.1 (f ∘ T.symm) x)) := by
        rw [← mul_assoc, hinv_mul, one_mul]
    _ = ENNReal.ofReal c *
          ∫⁻ y, ENNReal.ofReal (projSup P.1 (f ∘ T.symm) (projMapEquiv T P y)) := by rw [hchg]
    _ = ENNReal.ofReal c * ∫⁻ y, ENNReal.ofReal (projSup (mapProj T.adjointEquiv P).1 f y) := by
        congr 1; exact lintegral_congr fun y ↦ by rw [projSup_comp_symm_projMapEquiv]

/-- **$\mathrm{GL}(n)$ covariance of `projSupL1Norm`** under `f ∘ T.symm` for nonnegative `f`. -/
theorem projSupL1Norm_comp_symm {n k : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hmeas : Measurable (projSup P.1 (f ∘ T.symm))) :
    projSupL1Norm P.1 (f ∘ T.symm) =
      |LinearMap.det T.toLinearMap| *
        subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap)ᗮ *
        projSupL1Norm (mapProj T.adjointEquiv P).1 f := by
  have hmeas_L : Measurable (projMapEquiv T P) :=
    (LinearMap.continuous_of_finiteDimensional (projMapEquiv T P).toLinearMap).measurable
  have hmeas' : Measurable (projSup (mapProj T.adjointEquiv P).1 f) := by
    have heq : projSup (mapProj T.adjointEquiv P).1 f =
        fun y ↦ projSup P.1 (f ∘ T.symm) (projMapEquiv T P y) :=
      funext fun y ↦ (projSup_comp_symm_projMapEquiv T P f y).symm
    rw [heq]; exact hmeas.comp hmeas_L
  have hLHS : projSupL1Norm P.1 (f ∘ T.symm) = (eProjSupL1Norm P.1 (f ∘ T.symm)).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ projSup_nonneg P.1 (fun z ↦ hf_nn (T.symm z)) x)
      hmeas.aestronglyMeasurable
  have hRHS : projSupL1Norm (mapProj T.adjointEquiv P).1 f =
      (eProjSupL1Norm (mapProj T.adjointEquiv P).1 f).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ projSup_nonneg _ hf_nn y)
      hmeas'.aestronglyMeasurable
  rw [hLHS, hRHS, eProjSupL1Norm_comp_symm T P hmeas, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (subspaceDistortion_nonneg _ _))]

/-- **Grinberg $\mathrm{SL}(n)$-invariance for `eProjSupL1Norm`** (`ℝ≥0∞` form). -/
theorem lintegral_eProjSupL1Norm_rpow_neg_comp_symm {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas_proj : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
      Measurable (projSup P.1 (f ∘ T.symm)))
    (hmeas_norm : Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
      eProjSupL1Norm P.1 f) :
    ∫⁻ P, (eProjSupL1Norm P.1 (f ∘ T.symm)) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) =
      ∫⁻ P, (eProjSupL1Norm P.1 f) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) :=
  lintegral_rpow_neg_eq_of_subspaceDistortion hk T hdet hmeas_norm
    fun P ↦ eProjSupL1Norm_comp_symm T P (hmeas_proj P)

/-- **Grinberg $\mathrm{SL}(n)$-invariance for `projSupL1Norm`** (Bochner integral form). -/
theorem integral_projSupL1Norm_rpow_neg_comp_symm {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hmeas_proj : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k,
      Measurable (projSup P.1 (f ∘ T.symm)))
    (hmeas_norm : Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k ↦
      projSupL1Norm P.1 f) :
    ∫ P, (projSupL1Norm P.1 (f ∘ T.symm)) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) =
      ∫ P, (projSupL1Norm P.1 f) ^ (-(n : ℝ)) ∂(grassmannianMeasure n k hk) :=
  integral_rpow_neg_eq_of_subspaceDistortion hk T hdet hmeas_norm
    (fun P ↦ projSupL1Norm_nonneg P.1 hf_nn)
    (fun P ↦ projSupL1Norm_comp_symm T P hf_nn (hmeas_proj P))

end FunctionalProjSup

/-! ### 5. Planar Sharpness Counterexamples for Positive Exponent `+n` -/

section PlanarCounterexamples

private def planarDiagTwo : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![2 * x.ofLp 0, (1 / 2 : ℝ) * x.ofLp 1]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  let Linv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![(1 / 2 : ℝ) * x.ofLp 0, 2 * x.ofLp 1]
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by
        ext i; fin_cases i <;> simp [mul_left_comm] }
  (LinearEquiv.ofLinearMap L Linv
    (by ext x i; fin_cases i <;> simp [L, Linv])
    (by ext x i; fin_cases i <;> simp [L, Linv])).toContinuousLinearEquiv

private lemma planarDiagTwo_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiagTwo x = WithLp.toLp 2 ![2 * x.ofLp 0, (1 / 2 : ℝ) * x.ofLp 1] := rfl

private lemma planarDiagTwo_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarDiagTwo.symm x = WithLp.toLp 2 ![(1 / 2 : ℝ) * x.ofLp 0, 2 * x.ofLp 1] := rfl

private lemma abs_det_planarDiagTwo : |LinearMap.det planarDiagTwo.toLinearMap| = 1 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b planarDiagTwo.toLinearMap =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 1 ∧ j = 1 then (1 / 2 : ℝ) else 0 := by
    ext i j; rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [b, planarDiagTwo_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [hmat, Matrix.det_fin_two]; norm_num

private lemma planarDiagTwo_adjoint_eq_self :
    planarDiagTwo.toContinuousLinearMap.adjoint = planarDiagTwo.toContinuousLinearMap := by
  rw [← ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; change ⟪planarDiagTwo x, y⟫_ℝ = ⟪x, planarDiagTwo y⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    planarDiagTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private def rankOneProjTwo (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨(Submodule.span ℝ {θ.1}).starProjection,
    starProjection_mem_projectionGrassmannian_iff.mpr <| by
      have hne : θ.1 ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp θ.2; simp [h0] at this
      exact finrank_span_singleton hne⟩

private lemma rankOneProjTwo_apply (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (rankOneProjTwo θ).1 x = ⟪θ.1, x⟫_ℝ • θ.1 := by
  have hθ_norm : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hinner_self : ⟪θ.1, θ.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hθ_norm, one_pow]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton θ.1))) fun y hy ↦ ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  change ⟪x - ⟪θ.1, x⟫_ℝ • θ.1, c • θ.1⟫_ℝ = 0
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    hinner_self, real_inner_comm]; ring

private lemma continuous_rankOneProjTwo : Continuous rankOneProjTwo := by
  refine continuous_induced_rng.2 ?_
  have heq : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (rankOneProjTwo θ).1) =
      fun θ ↦ ContinuousLinearMap.smulRight (innerSL ℝ θ.1) θ.1 := by
    funext θ; ext x; simp [rankOneProjTwo_apply]
  change Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (rankOneProjTwo θ).1
  rw [heq]
  exact ((isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2))).continuous).comp
    (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk continuous_subtype_val)

private lemma map_rankOneProjTwo_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).map rankOneProjTwo =
      grassmannianMeasure 2 1 (by omega) := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have : IsProbabilityMeasure (σ.map rankOneProjTwo) :=
    (Measure.isProbabilityMeasure_map_iff continuous_rankOneProjTwo.measurable.aemeasurable).mpr
      inferInstance
  refine eq_grassmannianMeasure_of_orthInvariant 2 1 (by omega) (σ.map rankOneProjTwo) fun Q ↦ ?_
  set U := orthToLinearIsometryEquiv Q
  let fU :
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hcomm : orthConjProj Q ∘ rankOneProjTwo = rankOneProjTwo ∘ fU := by
    funext θ; apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, orthConjProj_apply]
    change U ((rankOneProjTwo θ).1 (U.symm x)) = (rankOneProjTwo (fU θ)).1 x
    rw [rankOneProjTwo_apply, rankOneProjTwo_apply, map_smul]
    change ⟪θ.1, U.symm x⟫_ℝ • U θ.1 = ⟪U θ.1, x⟫_ℝ • U θ.1
    rw [U.inner_map_eq_flip]
  rw [Measure.map_map (continuous_orthConjProj_right Q).measurable
      continuous_rankOneProjTwo.measurable,
    hcomm, ← Measure.map_map continuous_rankOneProjTwo.measurable
      (U.continuous.measurable.subtype_map _)]
  congr 1; exact U.map_uniformSphereMeasure

private lemma integral_sq_planarDiagTwo_sphere :
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (2 * ‖planarDiagTwo θ.1‖) ^ (2 : ℝ)
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) = 17 / 2 := by
  set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  let swapLin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
      invFun := fun x ↦ WithLp.toLp 2 ![x.ofLp 1, x.ofLp 0]
      left_inv := fun x ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp
      right_inv := fun x ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 <| by ext i; fin_cases i <;> simp }
  let swap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { swapLin with
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        simp only [swapLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, add_comm] }
  let gSwap :
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map swap fun x hx ↦ by simpa using hx
  have hgSwap_cont : Continuous gSwap :=
    Continuous.subtype_mk (swap.continuous.comp continuous_subtype_val) _
  have hcont0 :
      Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (θ.1.ofLp 0) ^ 2 :=
    ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2
  have hcont1 :
      Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (θ.1.ofLp 1) ^ 2 :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val).pow 2
  have hint0 :
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (θ.1.ofLp 0) ^ 2) σ :=
    hcont0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 :
      Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (θ.1.ofLp 1) ^ 2) σ :=
    hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ θ, (θ.1.ofLp 0) ^ 2 ∂σ = ∫ θ, (θ.1.ofLp 1) ^ 2 ∂σ := by
    have h1 :=
      integral_map (μ := σ) hgSwap_cont.measurable.aemeasurable hcont0.aestronglyMeasurable
    rw [swap.map_uniformSphereMeasure] at h1
    simpa [gSwap, swap, swapLin] using h1
  have hsum : ∫ θ, (θ.1.ofLp 0) ^ 2 ∂σ + ∫ θ, (θ.1.ofLp 1) ^ 2 ∂σ = 1 := by
    rw [← integral_add hint0 hint1]
    have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (θ.1.ofLp 0) ^ 2 + (θ.1.ofLp 1) ^ 2 = 1 := fun θ ↦ by
      have hnorm : ‖θ.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp θ.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
      simpa [Real.norm_eq_abs, sq_abs] using hnorm
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  have hhalf :
      ∫ θ, (θ.1.ofLp 0) ^ 2 ∂σ = 1 / 2 ∧ ∫ θ, (θ.1.ofLp 1) ^ 2 ∂σ = 1 / 2 := by
    constructor <;> linarith
  have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (2 * ‖planarDiagTwo θ.1‖) ^ (2 : ℝ) =
        16 * (θ.1.ofLp 0) ^ 2 + (θ.1.ofLp 1) ^ 2 := fun θ ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [planarDiagTwo_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    ring
  simp_rw [hpt]
  rw [integral_add (hint0.const_mul 16) hint1, integral_const_mul, hhalf.1, hhalf.2]
  norm_num

private lemma projVolumeReal_planarDiagTwo_closedBall
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    PaperLib.ConvexBody.projVolumeReal 1 (rankOneProjTwo θ).1
      (PaperLib.ConvexBody.mapCLM planarDiagTwo.toContinuousLinearMap
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)) =
      2 * ‖planarDiagTwo θ.1‖ := by
  rw [PaperLib.ConvexBody.projVolumeReal_rank_one_eq_width (rankOneProjTwo θ)
    (mem_sphere_zero_iff_norm.mp θ.2) (rankOneProjTwo_apply θ)]
  have hsup : ∀ u : EuclideanSpace ℝ (Fin 2),
      (PaperLib.ConvexBody.mapCLM planarDiagTwo.toContinuousLinearMap
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)).innerSupportFun u =
        ‖planarDiagTwo u‖ := fun u ↦ by
    rw [ConvexBody.innerSupportFun_def, PaperLib.ConvexBody.coe_mapCLM, ConvexBody.coe_closedBall]
    have hadj : ∀ x : EuclideanSpace ℝ (Fin 2),
        ⟪planarDiagTwo x, u⟫_ℝ = ⟪x, planarDiagTwo u⟫_ℝ :=
      fun x ↦ by
        calc ⟪planarDiagTwo x, u⟫_ℝ
            = ⟪x, planarDiagTwo.toContinuousLinearMap.adjoint u⟫_ℝ :=
              (ContinuousLinearMap.adjoint_inner_right planarDiagTwo.toContinuousLinearMap x u).symm
          _ = ⟪x, planarDiagTwo u⟫_ℝ := by rw [planarDiagTwo_adjoint_eq_self]; rfl
    have himg : (fun y ↦ ⟪y, u⟫_ℝ) '' (planarDiagTwo.toContinuousLinearMap ''
        Metric.closedBall 0 1) =
        (fun x ↦ ⟪x, planarDiagTwo u⟫_ℝ) '' Metric.closedBall 0 1 := by
      ext r; simp only [Set.mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hEq⟩ ↦ ⟨x, hx, (hadj x).symm.trans hEq⟩,
        fun ⟨x, hx, hEq⟩ ↦ ⟨planarDiagTwo x, ⟨x, hx, rfl⟩, (hadj x).trans hEq⟩⟩
    rw [himg]
    have hub : ∀ b ∈ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, planarDiagTwo u⟫_ℝ) ''
        Metric.closedBall 0 1, b ≤ ‖planarDiagTwo u‖ := by
      rintro _ ⟨x, hx, rfl⟩
      calc ⟪x, planarDiagTwo u⟫_ℝ
          ≤ ‖x‖ * ‖planarDiagTwo u‖ := real_inner_le_norm _ _
        _ ≤ 1 * ‖planarDiagTwo u‖ :=
            mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (norm_nonneg _)
        _ = ‖planarDiagTwo u‖ := one_mul _
    have hbdd : BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, planarDiagTwo u⟫_ℝ) ''
        Metric.closedBall 0 1) := ⟨‖planarDiagTwo u‖, hub⟩
    refine le_antisymm (csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) hub) ?_
    by_cases h0 : planarDiagTwo u = 0
    · refine le_csSup hbdd ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
      simp [h0]
    · have hpos : 0 < ‖planarDiagTwo u‖ := norm_pos_iff.mpr h0
      refine le_csSup hbdd ⟨‖planarDiagTwo u‖⁻¹ • planarDiagTwo u, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      · dsimp only
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hpos.ne', one_mul]
  rw [hsup θ.1, hsup (-θ.1), map_neg, norm_neg, two_mul]

end PlanarCounterexamples

end MeasureTheory

namespace ConvexBody

open PaperLib.ConvexBody

/-- **Sharpness counterexample for positive exponent `+n` (convex bodies)**: in `ℝ²` (`k = 1`),
for the unit disk `A = closedBall 0 1` and the `SL(2)` operator `T = diag(2, 1/2)`,
$$\int_{\mathrm{Gr}_{2,1}} \lambda_1(P(T(A)))^2 \, d\nu_{2,1}(P) = \frac{17}{2} \ne 4 =
\int_{\mathrm{Gr}_{2,1}} \lambda_1(P(A))^2 \, d\nu_{2,1}(P).$$ -/
theorem integral_projVolumeReal_sq_mapCLM_ne_planar :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (A : ConvexBody (EuclideanSpace ℝ (Fin 2))),
      |LinearMap.det T.toLinearMap| = 1 ∧
      0 < volume.real (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∫ P, (projVolumeReal 1 P.1 (mapCLM T.toContinuousLinearMap A)) ^ (2 : ℝ)
          ∂(grassmannianMeasure 2 1 (by omega)) ≠
        ∫ P, (projVolumeReal 1 P.1 A) ^ (2 : ℝ) ∂(grassmannianMeasure 2 1 (by omega)) := by
  refine ⟨planarDiagTwo, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one,
    abs_det_planarDiagTwo, ?_, ?_⟩
  · rw [coe_closedBall, Measure.real, EuclideanSpace.volume_closedBall_toReal_eq 2 zero_le_one,
      one_pow, mul_one]
    exact EuclideanSpace.unitBallVolume_pos 2
  · set A := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    have hRHS : ∫ P, (projVolumeReal 1 P.1 A) ^ (2 : ℝ)
        ∂(grassmannianMeasure 2 1 (by omega)) = 4 := by
      have hconst : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
          (projVolumeReal 1 P.1 A) ^ (2 : ℝ) = 4 := fun P ↦ by
        rw [projVolumeReal_closedBall P zero_le_one, EuclideanSpace.unitBallVolume_one, pow_one,
          mul_one]; norm_num
      simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    have hLHS :
        ∫ P, (projVolumeReal 1 P.1 (mapCLM planarDiagTwo.toContinuousLinearMap A)) ^ (2 : ℝ)
          ∂(grassmannianMeasure 2 1 (by omega)) = 17 / 2 := by
      rw [← map_rankOneProjTwo_uniformSphereMeasure,
        integral_map continuous_rankOneProjTwo.measurable.aemeasurable
          ((measurable_projVolumeReal _).pow_const (2 : ℝ)).aestronglyMeasurable]
      have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (projVolumeReal 1 (rankOneProjTwo θ).1
            (mapCLM planarDiagTwo.toContinuousLinearMap A)) ^ (2 : ℝ) =
          (2 * ‖planarDiagTwo θ.1‖) ^ (2 : ℝ) := fun θ ↦ by
        rw [projVolumeReal_planarDiagTwo_closedBall θ]
      simp_rw [hpt]
      exact integral_sq_planarDiagTwo_sphere
    rw [hLHS, hRHS]; norm_num

end ConvexBody

namespace MeasureTheory

section FunctionalCounterexample

private lemma projSup_exp_neg_norm_rankOne (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (y : LinearMap.range (rankOneProjTwo θ).1.toLinearMap) :
    projSup (rankOneProjTwo θ).1 (fun x ↦ Real.exp (-‖x‖)) y = Real.exp (-‖y.1‖) := by
  rw [projSup_def]
  have hbdd : BddAbove (Set.range fun z : (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ ↦
      Real.exp (-‖y.1 + z.1‖)) :=
    ⟨1, by rintro _ ⟨z, rfl⟩
           exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _))⟩
  refine le_antisymm (ciSup_le fun z ↦ Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by simpa using le_ciSup hbdd 0)
  have horth : ⟪y.1, z.1⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp z.2 y.1 y.2
  have hsq : ‖y.1‖ ^ 2 ≤ ‖y.1 + z.1‖ ^ 2 := by
    rw [norm_add_sq_real, horth]; nlinarith [sq_nonneg ‖z.1‖]
  nlinarith [norm_nonneg y.1, norm_nonneg (y.1 + z.1)]

private lemma projSupL1Norm_exp_neg_norm_rankOne (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    projSupL1Norm (rankOneProjTwo θ).1 (fun x ↦ Real.exp (-‖x‖)) = 2 := by
  rw [projSupL1Norm_def]; simp_rw [projSup_exp_neg_norm_rankOne θ]
  set H := LinearMap.range (rankOneProjTwo θ).1.toLinearMap
  have hθ_norm : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hθ_mem : θ.1 ∈ H := ⟨θ.1, by
    change (rankOneProjTwo θ).1 θ.1 = θ.1
    rw [rankOneProjTwo_apply, real_inner_self_eq_norm_sq, hθ_norm, one_pow, one_smul]⟩
  let eLin : ℝ ≃ₗ[ℝ] H :=
    { toFun := fun t ↦ ⟨t • θ.1, Submodule.smul_mem H t hθ_mem⟩
      invFun := fun y ↦ ⟪θ.1, y.1⟫_ℝ
      left_inv := fun t ↦ by
        change ⟪θ.1, t • θ.1⟫_ℝ = t
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hθ_norm, one_pow, mul_one]
      right_inv := fun y ↦ Subtype.ext <| by
        change ⟪θ.1, y.1⟫_ℝ • θ.1 = y.1
        rw [← rankOneProjTwo_apply θ y.1, proj_apply_eq_self_of_mem (rankOneProjTwo θ) y.2]
      map_add' := fun s t ↦ Subtype.ext (add_smul s t θ.1)
      map_smul' := fun c t ↦ Subtype.ext (mul_smul c t θ.1) }
  let e : ℝ ≃ₗᵢ[ℝ] H :=
    { eLin with
      norm_map' := fun t ↦ by
        change ‖t • θ.1‖ = ‖t‖; rw [norm_smul, hθ_norm, mul_one] }
  have hmp : MeasurePreserving e volume volume := e.measurePreserving
  have hcont_g : Continuous fun y : H ↦ Real.exp (-‖y.1‖) :=
    Real.continuous_exp.comp continuous_subtype_val.norm.neg
  have hchg : ∫ y : H, Real.exp (-‖y.1‖) = ∫ t : ℝ, Real.exp (-‖(e t).1‖) := by
    rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hcont_g.aestronglyMeasurable
  rw [hchg]
  have hpt : ∀ t : ℝ, Real.exp (-‖(e t).1‖) = Real.exp (-|t|) := fun t ↦ by
    change Real.exp (-‖t • θ.1‖) = Real.exp (-|t|)
    rw [norm_smul, hθ_norm, mul_one, Real.norm_eq_abs]
  simp_rw [hpt]
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Set.Iic 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|t|)) (Set.Ici 0) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext t; simp
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-|-t|)) (Set.Iic 0) := by
      rw [← hpre]; exact h1.comp_neg
    simpa only [abs_neg] using h2
  have hsplit : ∫ t : ℝ, Real.exp (-|t|) =
      (∫ t in Set.Iic (0 : ℝ), Real.exp (-|t|)) +
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-|t|) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos,
      Set.Iic_union_Ioi, setIntegral_univ]
  have hpos : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-|t|) = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by rw [abs_of_pos ht]),
      integral_exp_neg_Ioi_zero]
  have hneg : ∫ t in Set.Iic (0 : ℝ), Real.exp (-|t|) = 1 := by
    have heven : ∫ t in Set.Iic (0 : ℝ), Real.exp (-|t|) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-|t|) := by
      simpa [abs_neg] using integral_comp_neg_Iic (0 : ℝ) (fun t : ℝ ↦ Real.exp (-|t|))
    rw [heven, hpos]
  rw [hsplit, hneg, hpos]; norm_num

private lemma subspaceDistortion_planarDiagTwo_symm_orth
    (θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    subspaceDistortion planarDiagTwo.symm.toContinuousLinearMap
      (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ = ‖planarDiagTwo θ.1‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ.1.ofLp 1, θ.1.ofLp 0]
  have hθ_sq : (θ.1.ofLp 0) ^ 2 + (θ.1.ofLp 1) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp θ.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [add_comm, hθ_sq, Real.sqrt_one]
  have hv_mem : v ∈ (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨x, rfl⟩
    change ⟪(rankOneProjTwo θ).1 x, v⟫_ℝ = 0
    rw [rankOneProjTwo_apply, real_inner_smul_left]
    have hinner : ⟪θ.1, v⟫_ℝ = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, v, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hinner, mul_zero]
  have hdim : Module.finrank ℝ (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)
    rw [finrank_range_of_mem_projectionGrassmannian (rankOneProjTwo θ).2,
      finrank_euclideanSpace_fin] at hsum
    omega
  have hv_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ (⟨v, hv_mem⟩ :
      (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ)) :=
    ⟨fun _ ↦ by change ‖v‖ = 1; exact hv_norm,
      fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ (⟨v, hv_mem⟩ :
      (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ)) := by
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin, hdim]
  let bv : OrthonormalBasis (Fin 1) ℝ (LinearMap.range (rankOneProjTwo θ).1.toLinearMap)ᗮ :=
    OrthonormalBasis.mk hv_orth hv_span
  rw [subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis
    planarDiagTwo.symm.toContinuousLinearMap _ bv]
  have hbv0 : (bv 0 : EuclideanSpace ℝ (Fin 2)) = v :=
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk hv_orth hv_span) 0)
  have hdet : (Matrix.of fun i j : Fin 1 ↦
      ⟪planarDiagTwo.symm.toContinuousLinearMap (bv i),
        planarDiagTwo.symm.toContinuousLinearMap (bv j)⟫_ℝ).det =
      ‖planarDiagTwo.symm v‖ ^ 2 := by
    rw [Matrix.det_unique]
    change ⟪planarDiagTwo.symm (bv 0), planarDiagTwo.symm (bv 0)⟫_ℝ =
      ‖planarDiagTwo.symm v‖ ^ 2
    rw [hbv0, real_inner_self_eq_norm_sq]
  rw [hdet, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_eq : ‖planarDiagTwo.symm v‖ ^ 2 = ‖planarDiagTwo θ.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [planarDiagTwo_symm_apply, planarDiagTwo_apply, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (planarDiagTwo.symm v), norm_nonneg (planarDiagTwo θ.1)]

/-- **Sharpness counterexample for positive exponent `+n` (functional projection)**:
in `ℝ²` (`k = 1`), for `f(x) = Real.exp (-‖x‖)` and the `SL(2)` operator `T = diag(2, 1/2)`,
$$\int_{\mathrm{Gr}_{2,1}} \|P(f \circ T^{-1})\|_1^2 \, d\nu_{2,1}(P) = \frac{17}{2} \ne 4 =
\int_{\mathrm{Gr}_{2,1}} \|P f\|_1^2 \, d\nu_{2,1}(P).$$ -/
theorem integral_projSupL1Norm_sq_comp_symm_exp_neg_norm_ne_planar :
    ∃ (T : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
      |LinearMap.det T.toLinearMap| = 1 ∧
      ∫ P, (projSupL1Norm P.1
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖)) ∘ T.symm)) ^ (2 : ℝ)
          ∂(grassmannianMeasure 2 1 (by omega)) ≠
        ∫ P, (projSupL1Norm P.1
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x‖))) ^ (2 : ℝ)
          ∂(grassmannianMeasure 2 1 (by omega)) := by
  refine ⟨planarDiagTwo, abs_det_planarDiagTwo, ?_⟩
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-‖x‖)
  have hP_is_rankOne : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
      ∃ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, rankOneProjTwo θ = P := fun P ↦ by
    have hdim : Module.finrank ℝ (LinearMap.range P.1.toLinearMap) = 1 :=
      finrank_range_of_mem_projectionGrassmannian P.2
    let b := (stdOrthonormalBasis ℝ (LinearMap.range P.1.toLinearMap)).reindex (finCongr hdim)
    let θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨b 0, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
    refine ⟨θ, Subtype.ext ?_⟩
    have hrange : Submodule.span ℝ ({θ.1} : Set (EuclideanSpace ℝ (Fin 2))) =
        LinearMap.range P.1.toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (b 0).2)) ?_
      have hne : θ.1 ≠ 0 := fun h0 ↦ by
        have := mem_sphere_zero_iff_norm.mp θ.2; simp [h0] at this
      rw [finrank_span_singleton hne, hdim]
    have hstar_congr : ∀ {W₁ W₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))},
        W₁ = W₂ → W₁.starProjection = W₂.starProjection := by rintro _ _ rfl; rfl
    exact (hstar_congr hrange).trans
      (starProjection_range_eq_self_of_mem_projectionGrassmannian P.2)
  have hRHS_pt : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
      projSupL1Norm P.1 f = 2 := fun P ↦ by
    obtain ⟨θ, rfl⟩ := hP_is_rankOne P
    exact projSupL1Norm_exp_neg_norm_rankOne θ
  have hRHS :
      ∫ P, (projSupL1Norm P.1 f) ^ (2 : ℝ) ∂(grassmannianMeasure 2 1 (by omega)) = 4 := by
    have h4 : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
        (projSupL1Norm P.1 f) ^ (2 : ℝ) = 4 := fun P ↦ by rw [hRHS_pt P]; norm_num
    simp_rw [h4]; rw [integral_const, probReal_univ, one_smul]
  have hcov : ∀ P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1,
      projSupL1Norm P.1 (f ∘ planarDiagTwo.symm) =
        2 * subspaceDistortion planarDiagTwo.symm.toContinuousLinearMap
          (LinearMap.range P.1.toLinearMap)ᗮ := fun P ↦ by
    have hmeas_P : Measurable (projSup P.1 (f ∘ planarDiagTwo.symm)) := by
      have heq : projSup P.1 (f ∘ planarDiagTwo.symm) =
          fun x ↦ projSup (mapProj planarDiagTwo.adjointEquiv P).1 f
            ((projMapEquiv planarDiagTwo P).symm x) := funext fun x ↦ by
        have h := projSup_comp_symm_projMapEquiv planarDiagTwo P f
          ((projMapEquiv planarDiagTwo P).symm x)
        simpa using h
      rw [heq]
      obtain ⟨θ', hθ'⟩ := hP_is_rankOne (mapProj planarDiagTwo.adjointEquiv P)
      have hcont_inner : Continuous (projSup (mapProj planarDiagTwo.adjointEquiv P).1 f) := by
        rw [← hθ', show projSup (rankOneProjTwo θ').1 f = fun y ↦ Real.exp (-‖y.1‖) from
          funext (projSup_exp_neg_norm_rankOne θ')]
        exact Real.continuous_exp.comp continuous_subtype_val.norm.neg
      exact (hcont_inner.comp (LinearMap.continuous_of_finiteDimensional
        (projMapEquiv planarDiagTwo P).symm.toLinearMap)).measurable
    have h1 := projSupL1Norm_comp_symm planarDiagTwo P (fun _ ↦ (Real.exp_pos _).le) hmeas_P
    rw [abs_det_planarDiagTwo, one_mul, hRHS_pt (mapProj planarDiagTwo.adjointEquiv P)] at h1
    linarith
  have hmeas_LHS : Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ↦
      (projSupL1Norm P.1 (f ∘ planarDiagTwo.symm)) ^ (2 : ℝ) := by
    have heq : (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin 2)) 1 ↦
          (projSupL1Norm P.1 (f ∘ planarDiagTwo.symm)) ^ (2 : ℝ)) =
        fun P ↦ (2 * subspaceDistortion planarDiagTwo.symm.toContinuousLinearMap
          (LinearMap.range (orthComplProjEquiv 2 1 (by omega) P).1.toLinearMap)) ^ (2 : ℝ) :=
      funext fun P ↦ by rw [hcov P, range_orthComplProjEquiv_eq (by omega) P]
    rw [heq]
    exact (measurable_const.mul ((measurable_subspaceDistortion_range _).comp
      (orthComplProjEquiv 2 1 (by omega)).continuous.measurable)).pow_const (2 : ℝ)
  have hLHS : ∫ P, (projSupL1Norm P.1 (f ∘ planarDiagTwo.symm)) ^ (2 : ℝ)
      ∂(grassmannianMeasure 2 1 (by omega)) = 17 / 2 := by
    rw [← map_rankOneProjTwo_uniformSphereMeasure,
      integral_map continuous_rankOneProjTwo.measurable.aemeasurable hmeas_LHS.aestronglyMeasurable]
    have hpt : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (projSupL1Norm (rankOneProjTwo θ).1 (f ∘ planarDiagTwo.symm)) ^ (2 : ℝ) =
        (2 * ‖planarDiagTwo θ.1‖) ^ (2 : ℝ) := fun θ ↦ by
      rw [hcov (rankOneProjTwo θ), subspaceDistortion_planarDiagTwo_symm_orth θ]
    simp_rw [hpt]
    exact integral_sq_planarDiagTwo_sphere
  rw [hLHS, hRHS]; norm_num

end FunctionalCounterexample

end MeasureTheory

end
