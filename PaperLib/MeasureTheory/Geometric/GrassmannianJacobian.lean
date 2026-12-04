module

public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# General Linear Change of Variables on the Projection Grassmannian

This module develops the canonical $\mathrm{GL}(n)$-action `MeasureTheory.mapProj` on
`MeasureTheory.projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m`, the subspace volume
distortion factor `MeasureTheory.subspaceDistortion`, and the exact $\mathrm{GL}(n)$ and
$\mathrm{SL}(n)$ change-of-variables formulas for the canonical $O(n)$-invariant Haar probability
measure `MeasureTheory.grassmannianMeasure`.

## Main declarations

- `MeasureTheory.mapProj`: $\mathrm{GL}(n)$-action on `projectionGrassmannian` sending `P` to the
  orthogonal projection onto `T(range P)`, with definitional unfolding (`mapProj_def`), range
  formula (`range_mapProj`), functoriality (`mapProj_refl`, `mapProj_trans`,
  `mapProj_symm_mapProj`, `mapProj_mapProj_symm`), orthogonal compatibility
  (`mapProj_orthToLinearIsometryEquiv`), orthogonal-complement duality
  (`orthComplProjEquiv_mapProj_adjointEquiv`), continuity (`continuous_mapProj`), and Borel
  measurability (`measurable_mapProj`).
- `MeasureTheory.subspaceDistortion`: $m$-dimensional volume distortion factor
  `√(det (P_W ∘ L† ∘ L ∘ P_W + P_W.orthCompl))` of a linear map `L` on a subspace `W`, with
  definitional unfolding (`subspaceDistortion_def`), nonnegativity (`subspaceDistortion_nonneg`),
  projection-operator formula (`subspaceDistortion_eq_sqrt_det_proj_gram`), continuity and Borel
  measurability on the Grassmannian (`continuous_subspaceDistortion_range`,
  `measurable_subspaceDistortion_range`), special values (`subspaceDistortion_bot`,
  `subspaceDistortion_id`, `subspaceDistortion_top`), orthonormal-basis Gram formula
  (`subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis`), basis-independent Gram-ratio
  formula (`subspaceDistortion_eq_sqrt_det_div_gram`), and strict positivity for invertible
  operators (`subspaceDistortion_pos`).
- `MeasureTheory.lintegral_grassmannianMeasure_mapProj`,
  `MeasureTheory.lintegral_grassmannianMeasure_mapProj_of_abs_det_eq_one`: exact
  $\mathrm{GL}(n)$ and $\mathrm{SL}(n)$ change-of-variables formulas for `grassmannianMeasure`,
  proved via affine-chart block-triangular disintegration on $M_{n \times m}(\mathbb{R})$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. `GL(n)` Action on the Projection Grassmannian and Subspace Distortion -/

section GLActionAndDistortion

private lemma starProjection_congr_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W₁ W₂ : Submodule ℝ E} (h : W₁ = W₂) :
    W₁.starProjection = W₂.starProjection := by subst h; rfl

/-- The canonical $\mathrm{GL}(n)$-action on
`projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m`, sending an orthogonal projection `P` to the
orthogonal projection onto the image subspace `T(range P)`. -/
def mapProj {n m : ℕ} (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m :=
  ⟨(Submodule.map T.toLinearMap (LinearMap.range P.1.toLinearMap)).starProjection,
    starProjection_mem_projectionGrassmannian_iff.mpr <| by
      rw [LinearEquiv.finrank_map_eq T.toLinearEquiv,
        finrank_range_of_mem_projectionGrassmannian P.2]⟩

/-- Definitional unfolding of `MeasureTheory.mapProj`. -/
theorem mapProj_def {n m : ℕ} (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (mapProj T P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      (Submodule.map T.toLinearMap (LinearMap.range P.1.toLinearMap)).starProjection := rfl

@[simp, grind =]
theorem range_mapProj {n m : ℕ} (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    LinearMap.range (mapProj T P).1.toLinearMap =
      (LinearMap.range P.1.toLinearMap).map T.toLinearMap :=
  Submodule.range_starProjection _

@[simp, grind =]
theorem mapProj_refl {n m : ℕ} (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    mapProj (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) P = P := by
  apply Subtype.ext; rw [mapProj_def]
  have hid : Submodule.map
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap
      (LinearMap.range P.1.toLinearMap) = LinearMap.range P.1.toLinearMap := Submodule.map_id _
  rw [starProjection_congr_eq hid, starProjection_range_eq_self_of_mem_projectionGrassmannian P.2]

@[simp, grind =]
theorem mapProj_trans {n m : ℕ}
    (T₁ T₂ : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    mapProj (T₁.trans T₂) P = mapProj T₂ (mapProj T₁ P) := by
  apply Subtype.ext; rw [mapProj_def, mapProj_def]; refine starProjection_congr_eq ?_
  rw [range_mapProj]; ext x
  simp only [Submodule.mem_map, ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨T₁ y, ⟨y, hy, rfl⟩, h⟩, fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨y, hy, h⟩⟩

@[simp, grind =]
theorem mapProj_symm_mapProj {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    mapProj T.symm (mapProj T P) = P := by
  rw [← mapProj_trans, ContinuousLinearEquiv.self_trans_symm, mapProj_refl]

@[simp, grind =]
theorem mapProj_mapProj_symm {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    mapProj T (mapProj T.symm P) = P := by
  rw [← mapProj_trans, ContinuousLinearEquiv.symm_trans_self, mapProj_refl]

/-- On orthogonal transformations, `mapProj` coincides with conjugation `orthConjProj`. -/
theorem mapProj_orthToLinearIsometryEquiv {n m : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    mapProj (orthToLinearIsometryEquiv Q).toContinuousLinearEquiv P = orthConjProj Q P := by
  apply Subtype.ext
  rw [mapProj_def,
    ← starProjection_range_eq_self_of_mem_projectionGrassmannian (orthConjProj Q P).2]
  exact starProjection_congr_eq (range_orthConjProj Q P).symm

/-- Orthogonal complementation intertwines `mapProj T.adjointEquiv` with `mapProj T.symm`. -/
theorem orthComplProjEquiv_mapProj_adjointEquiv {n k : ℕ} (hk : k ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) k) :
    orthComplProjEquiv n k hk (mapProj T.adjointEquiv P) =
      mapProj T.symm (orthComplProjEquiv n k hk P) := by
  apply Subtype.ext
  have h1 : (orthComplProjEquiv n k hk (mapProj T.adjointEquiv P)).1 =
      (LinearMap.range (mapProj T.adjointEquiv P).1.toLinearMap)ᗮ.starProjection := by
    rw [coe_orthComplProjEquiv, mapProj_def, ContinuousLinearMap.starProjection_orthCompl]
    exact starProjection_congr_eq
      (congrArg Submodule.orthogonal (Submodule.range_starProjection _).symm)
  have hP_orth : LinearMap.range (orthComplProjEquiv n k hk P).1.toLinearMap =
      (LinearMap.range P.1.toLinearMap)ᗮ := by
    set W := LinearMap.range P.1.toLinearMap
    have hstar : W.starProjection = P.1 :=
      starProjection_range_eq_self_of_mem_projectionGrassmannian P.2
    rw [coe_orthComplProjEquiv, ← hstar, ContinuousLinearMap.starProjection_orthCompl,
      Submodule.range_starProjection]
  have h2 : (mapProj T.symm (orthComplProjEquiv n k hk P)).1 =
      ((LinearMap.range P.1.toLinearMap)ᗮ.map T.symm.toLinearMap).starProjection := by
    rw [mapProj_def]
    exact starProjection_congr_eq (congrArg (Submodule.map T.symm.toLinearMap) hP_orth)
  rw [h1, h2]; refine starProjection_congr_eq ?_; rw [range_mapProj]; ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_map, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearEquiv.coe_coe]
  constructor
  · intro hx
    refine ⟨T x, fun u hu ↦ ?_, T.symm_apply_apply x⟩
    have hinner := hx (T.adjointEquiv u) ⟨u, hu, rfl⟩
    rwa [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_left] at hinner
  · rintro ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [ContinuousLinearEquiv.adjointEquiv_apply, ContinuousLinearMap.adjoint_inner_left]
    change ⟪u, T (T.symm w)⟫_ℝ = 0; rw [T.apply_symm_apply]; exact hw u hu

private lemma projGram_isUnit {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    IsUnit (P.1.comp (T.toContinuousLinearMap.adjoint.comp (T.toContinuousLinearMap.comp P.1)) +
      P.1.orthCompl) := by
  set S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    P.1.comp (T.toContinuousLinearMap.adjoint.comp (T.toContinuousLinearMap.comp P.1)) +
      P.1.orthCompl
  have hinj : Function.Injective S.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hSx : S x = 0 := LinearMap.mem_ker.mp hx
    have h0 : ⟪x, S x⟫_ℝ = 0 := by rw [hSx, inner_zero_right]
    have hsymP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_of_mem_projectionGrassmannian P.2)
    have hOmem := orthCompl_mem_projectionGrassmannian P.2
    have hsymO := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_of_mem_projectionGrassmannian hOmem)
    have hOid := isIdempotentElem_of_mem_projectionGrassmannian hOmem
    have h1 : ⟪x, P.1 (T.toContinuousLinearMap.adjoint (T (P.1 x)))⟫_ℝ = ‖T (P.1 x)‖ ^ 2 := by
      calc ⟪x, P.1 (T.toContinuousLinearMap.adjoint (T (P.1 x)))⟫_ℝ
          = ⟪P.1 x, T.toContinuousLinearMap.adjoint (T (P.1 x))⟫_ℝ := (hsymP x _).symm
        _ = ⟪T (P.1 x), T (P.1 x)⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
        _ = ‖T (P.1 x)‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : ⟪x, P.1.orthCompl x⟫_ℝ = ‖P.1.orthCompl x‖ ^ 2 := by
      have hOO : P.1.orthCompl (P.1.orthCompl x) = P.1.orthCompl x := congr($(hOid.eq) x)
      calc ⟪x, P.1.orthCompl x⟫_ℝ = ⟪x, P.1.orthCompl (P.1.orthCompl x)⟫_ℝ := by rw [hOO]
        _ = ⟪P.1.orthCompl x, P.1.orthCompl x⟫_ℝ := (hsymO x _).symm
        _ = ‖P.1.orthCompl x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have hsum : ‖T (P.1 x)‖ ^ 2 + ‖P.1.orthCompl x‖ ^ 2 = 0 := by
      rw [← h1, ← h2, ← inner_add_right]; exact h0
    have hTP : T (P.1 x) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖T (P.1 x)‖, sq_nonneg ‖P.1.orthCompl x‖]))
    have hOx : P.1.orthCompl x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg ‖T (P.1 x)‖, sq_nonneg ‖P.1.orthCompl x‖]))
    have hPx : P.1 x = 0 := T.injective (by simpa using hTP)
    have hadd : P.1 x + P.1.orthCompl x = x := by simp
    rw [← hadd, hPx, hOx, add_zero]
  exact (ContinuousLinearMap.isUnit_iff_bijective (f := S)).mpr
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩

private lemma coe_mapProj_eq_explicit {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    (mapProj T P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      T.toContinuousLinearMap.comp (P.1.comp
        ((Ring.inverse (P.1.comp (T.toContinuousLinearMap.adjoint.comp
            (T.toContinuousLinearMap.comp P.1)) + P.1.orthCompl)).comp
          (P.1.comp T.toContinuousLinearMap.adjoint))) := by
  set S : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    P.1.comp (T.toContinuousLinearMap.adjoint.comp (T.toContinuousLinearMap.comp P.1)) +
      P.1.orthCompl
  have hS : IsUnit S := projGram_isUnit T P
  have hPsa := isSelfAdjoint_of_mem_projectionGrassmannian P.2
  have hPid := isIdempotentElem_of_mem_projectionGrassmannian P.2
  have hOP := ContinuousLinearMap.orthCompl_comp_of_isIdempotentElem hPid
  have hinv_S : (Ring.inverse S).comp S = ContinuousLinearMap.id ℝ _ :=
    Ring.inverse_mul_cancel S hS
  have hsymP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hPsa
  have hS_sym : IsSelfAdjoint S := by
    refine IsSelfAdjoint.add ?_
      (isSelfAdjoint_of_mem_projectionGrassmannian (orthCompl_mem_projectionGrassmannian P.2))
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro a b
    change ⟪P.1 (T.toContinuousLinearMap.adjoint (T (P.1 a))), b⟫_ℝ =
      ⟪a, P.1 (T.toContinuousLinearMap.adjoint (T (P.1 b)))⟫_ℝ
    calc ⟪P.1 (T.toContinuousLinearMap.adjoint (T (P.1 a))), b⟫_ℝ
        = ⟪T.toContinuousLinearMap.adjoint (T (P.1 a)), P.1 b⟫_ℝ := hsymP _ _
      _ = ⟪T (P.1 a), T (P.1 b)⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪P.1 a, T.toContinuousLinearMap.adjoint (T (P.1 b))⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap (P.1 a) (T (P.1 b))).symm
      _ = ⟪a, P.1 (T.toContinuousLinearMap.adjoint (T (P.1 b)))⟫_ℝ := hsymP _ _
  have hinv_sa : IsSelfAdjoint (Ring.inverse S) := by
    rw [IsSelfAdjoint, ← Ring.inverse_star S, hS_sym.star_eq]
  have hsymInv := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hinv_sa
  rw [mapProj_def]; refine ContinuousLinearMap.ext fun x ↦ ?_
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (K := Submodule.map T.toLinearMap (LinearMap.range P.1.toLinearMap)) ?_ ?_
  · exact ⟨P.1 (Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x))), ⟨_, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    set u := P.1 w
    have hPu : P.1 u = u := congr($(hPid.eq) w)
    have hSu : S u = P.1 (T.toContinuousLinearMap.adjoint (T u)) := by
      have hOPu : P.1.orthCompl u = 0 := congr($hOP w)
      change P.1 (T.toContinuousLinearMap.adjoint (T (P.1 u))) + P.1.orthCompl u = _
      rw [hPu, hOPu, add_zero]
    have hQ : ⟪T (P.1 (Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x)))), T u⟫_ℝ =
        ⟪x, T u⟫_ℝ := by
      calc ⟪T (P.1 (Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x)))), T u⟫_ℝ
          = ⟪P.1 (Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x))),
              T.toContinuousLinearMap.adjoint (T u)⟫_ℝ :=
            (ContinuousLinearMap.adjoint_inner_right T.toContinuousLinearMap _ _).symm
        _ = ⟪Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x)),
              P.1 (T.toContinuousLinearMap.adjoint (T u))⟫_ℝ := hsymP _ _
        _ = ⟪Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x)), S u⟫_ℝ := by rw [← hSu]
        _ = ⟪P.1 (T.toContinuousLinearMap.adjoint x), Ring.inverse S (S u)⟫_ℝ := hsymInv _ _
        _ = ⟪P.1 (T.toContinuousLinearMap.adjoint x), u⟫_ℝ := by
            rw [← ContinuousLinearMap.comp_apply (Ring.inverse S) S u, hinv_S,
              ContinuousLinearMap.id_apply]
        _ = ⟪T.toContinuousLinearMap.adjoint x, P.1 u⟫_ℝ := hsymP _ _
        _ = ⟪T.toContinuousLinearMap.adjoint x, u⟫_ℝ := by rw [hPu]
        _ = ⟪x, T u⟫_ℝ := ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [inner_sub_left]; change ⟪x, T u⟫_ℝ -
      ⟪T (P.1 (Ring.inverse S (P.1 (T.toContinuousLinearMap.adjoint x)))), T u⟫_ℝ = 0
    rw [hQ, sub_self]

/-- Continuity of `P ↦ mapProj T P` on `projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m`. -/
@[continuity, fun_prop]
theorem continuous_mapProj {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (mapProj (m := m) T) := by
  refine continuous_induced_rng.2 ?_
  have hP : Continuous (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦ P.1) :=
    continuous_subtype_val
  have hS_cont : Continuous (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      P.1.comp (T.toContinuousLinearMap.adjoint.comp (T.toContinuousLinearMap.comp P.1)) +
        P.1.orthCompl) :=
    (hP.mul (continuous_const.mul (continuous_const.mul hP))).add (continuous_const.sub hP)
  let uS : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))ˣ :=
    fun P ↦ (projGram_isUnit T P).unit
  have hinv_cont : Continuous (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      Ring.inverse (P.1.comp (T.toContinuousLinearMap.adjoint.comp
        (T.toContinuousLinearMap.comp P.1)) + P.1.orthCompl)) :=
    (Units.continuous_coe_inv.comp (Units.isOpenEmbedding_val.continuous_iff.2 hS_cont)).congr
      fun P ↦ (Ring.inverse_unit (uS P)).symm
  exact (continuous_const.mul (hP.mul (hinv_cont.mul (hP.mul continuous_const)))).congr
    fun P ↦ (coe_mapProj_eq_explicit T P).symm

/-- Borel measurability of `P ↦ mapProj T P`. -/
@[fun_prop]
theorem measurable_mapProj {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Measurable (mapProj (m := m) T) :=
  (continuous_mapProj T).measurable

/-- The volume distortion factor of a continuous linear operator `L` restricted to a subspace
`W ≤ EuclideanSpace ℝ (Fin n)`, defined globally as
`√(det (P_W ∘ L† ∘ L ∘ P_W + P_W.orthCompl))`. -/
def subspaceDistortion {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Real.sqrt (LinearMap.det
    (W.starProjection.comp (L.adjoint.comp (L.comp W.starProjection)) +
      W.starProjection.orthCompl).toLinearMap)

/-- Definitional unfolding of `MeasureTheory.subspaceDistortion`. -/
theorem subspaceDistortion_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceDistortion L W =
      Real.sqrt (LinearMap.det
        (W.starProjection.comp (L.adjoint.comp (L.comp W.starProjection)) +
          W.starProjection.orthCompl).toLinearMap) := rfl

theorem subspaceDistortion_nonneg {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 ≤ subspaceDistortion L W :=
  Real.sqrt_nonneg _

/-- Operator-determinant representation of `subspaceDistortion` on the range of an orthogonal
projection `P ∈ projectionGrassmannian`. -/
theorem subspaceDistortion_eq_sqrt_det_proj_gram {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m) :
    subspaceDistortion L (LinearMap.range P.1.toLinearMap) =
      Real.sqrt (LinearMap.det
        (P.1.comp (L.adjoint.comp (L.comp P.1)) + P.1.orthCompl).toLinearMap) := by
  rw [subspaceDistortion_def, starProjection_range_eq_self_of_mem_projectionGrassmannian P.2]

/-- Continuity of `P ↦ subspaceDistortion L (LinearMap.range P.1.toLinearMap)` on the
Grassmannian. -/
@[continuity, fun_prop]
theorem continuous_subspaceDistortion_range {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      subspaceDistortion L (LinearMap.range P.1.toLinearMap) := by
  have heq : (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
        subspaceDistortion L (LinearMap.range P.1.toLinearMap)) =
      fun P ↦ Real.sqrt (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
        (P.1.comp (L.adjoint.comp (L.comp P.1)) + P.1.orthCompl)).det) := by
    funext P
    rw [subspaceDistortion_eq_sqrt_det_proj_gram, ← Matrix.det_toEuclideanCLM,
      ContinuousLinearMap.det, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
  rw [heq]
  have hP : Continuous (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦ P.1) :=
    continuous_subtype_val
  have hM : Continuous (fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      P.1.comp (L.adjoint.comp (L.comp P.1)) + P.1.orthCompl) :=
    (hP.mul (continuous_const.mul (continuous_const.mul hP))).add (continuous_const.sub hP)
  exact Real.continuous_sqrt.comp (Matrix.continuous_toEuclideanCLM_symm.comp hM).matrix_det

/-- Borel measurability of `P ↦ subspaceDistortion L (LinearMap.range P.1.toLinearMap)`. -/
@[fun_prop]
theorem measurable_subspaceDistortion_range {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Measurable fun P : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m ↦
      subspaceDistortion L (LinearMap.range P.1.toLinearMap) :=
  (continuous_subspaceDistortion_range L).measurable

/-- On the trivial subspace `⊥`, `subspaceDistortion` equals `1`. -/
@[simp]
theorem subspaceDistortion_bot {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    subspaceDistortion L ⊥ = 1 := by
  rw [subspaceDistortion_def, Submodule.starProjection_bot]; simp

/-- The identity operator has `subspaceDistortion = 1` on every subspace. -/
@[simp]
theorem subspaceDistortion_id {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceDistortion (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) W = 1 := by
  rw [subspaceDistortion_def]
  have hcomp : W.starProjection.comp
      ((ContinuousLinearMap.id ℝ _).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp W.starProjection)) + W.starProjection.orthCompl =
      ContinuousLinearMap.id ℝ _ := by
    have hid := (isIdempotentElem_of_mem_projectionGrassmannian
      (starProjection_mem_projectionGrassmannian_iff (W := W)
        (k := Module.finrank ℝ W) |>.mpr rfl)).eq
    ext x
    have hWW : W.starProjection (W.starProjection x) = W.starProjection x := congr($hid x)
    change (W.starProjection ((ContinuousLinearMap.id ℝ _).adjoint (W.starProjection x)) +
      (x - W.starProjection x)).ofLp _ = x.ofLp _
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, hWW, add_sub_cancel]
  rw [hcomp]; simp

/-- On the whole space `⊤`, `subspaceDistortion L ⊤ = |LinearMap.det L.toLinearMap|`. -/
@[simp]
theorem subspaceDistortion_top {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    subspaceDistortion L ⊤ = |LinearMap.det L.toLinearMap| := by
  rw [subspaceDistortion_def, Submodule.starProjection_top]
  have hcomp : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp
      (L.adjoint.comp (L.comp (ContinuousLinearMap.id ℝ _))) +
      (ContinuousLinearMap.id ℝ _).orthCompl = L.adjoint.comp L := by ext x; simp
  rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hadj : LinearMap.det L.adjoint.toLinearMap = LinearMap.det L.toLinearMap := by
    set A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
    have hL : L = Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply L).symm
    rw [hL, Matrix.adjoint_toEuclideanCLM]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Aᴴ).det = (Matrix.toEuclideanCLM (𝕜 := ℝ) A).det
    rw [Matrix.det_toEuclideanCLM, Matrix.det_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
  rw [hadj, Real.sqrt_mul_self_eq_abs]

private lemma orthonormal_inner_eq_ite {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Submodule ℝ E}
    (v : OrthonormalBasis ι ℝ W) (i j : ι) :
    ⟪(v i : E), (v j : E)⟫_ℝ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq]
    have hnorm : ‖(v i : E)‖ = 1 := v.orthonormal.1 i; rw [hnorm, one_pow]
  · rw [ite_eq_right hij]; exact v.orthonormal.2 hij

/-- Gram-determinant formula for `subspaceDistortion L W` with respect to any orthonormal basis `v`
of `W`. -/
theorem subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (v : OrthonormalBasis ι ℝ W) :
    subspaceDistortion L W = Real.sqrt (Matrix.of fun i j ↦ ⟪L (v i), L (v j)⟫_ℝ).det := by
  let bO := stdOrthonormalBasis ℝ Wᗮ
  let f : ι ⊕ Fin (Module.finrank ℝ Wᗮ) → EuclideanSpace ℝ (Fin n) :=
    Sum.elim (fun i ↦ (v i : EuclideanSpace ℝ (Fin n)))
      (fun j ↦ (bO j : EuclideanSpace ℝ (Fin n)))
  have hf : Orthonormal ℝ f := by
    refine ⟨fun x ↦ ?_, fun x y hne ↦ ?_⟩
    · rcases x with i | j; exacts [v.orthonormal.1 i, bO.orthonormal.1 j]
    · rcases x with i₁ | j₁ <;> rcases y with i₂ | j₂
      · exact v.orthonormal.2 fun h ↦ hne (congrArg Sum.inl h)
      · exact (Submodule.mem_orthogonal W _).mp (bO j₂).2 (v i₁) (v i₁).2
      · rw [real_inner_comm]; exact (Submodule.mem_orthogonal W _).mp (bO j₁).2 (v i₂) (v i₂).2
      · exact bO.orthonormal.2 fun h ↦ hne (congrArg Sum.inr h)
  have hcard : Fintype.card (ι ⊕ Fin (Module.finrank ℝ Wᗮ)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, ← Module.finrank_eq_card_basis v.toBasis]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  let B : OrthonormalBasis (ι ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hf <| (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hf.linearIndependent, hcard, finrank_euclideanSpace_fin]).ge
  set M_op := W.starProjection.comp (L.adjoint.comp (L.comp W.starProjection)) +
    W.starProjection.orthCompl
  have hPW : ∀ i : ι, W.starProjection (v i : EuclideanSpace ℝ (Fin n)) = v i := fun i ↦
    Submodule.starProjection_eq_self_iff.mpr (v i).2
  have hPO : ∀ j, W.starProjection (bO j : EuclideanSpace ℝ (Fin n)) = 0 := fun j ↦
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := W) (Submodule.zero_mem W)
      fun u hu ↦ by
        rw [sub_zero, real_inner_comm]; exact (Submodule.mem_orthogonal W _).mp (bO j).2 u hu
  have hmat : LinearMap.toMatrix B.toBasis B.toBasis M_op.toLinearMap =
      Matrix.fromBlocks (Matrix.of fun i j ↦ ⟪L (v i), L (v j)⟫_ℝ) 0 0 1 := by
    ext x y
    rw [LinearMap.toMatrix_apply, B.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪B x, M_op (B y)⟫_ℝ = _
    rcases x with i | i <;> rcases y with j | j
    · simp only [B, OrthonormalBasis.coe_mk, f, Sum.elim_inl, Matrix.fromBlocks_apply₁₁,
        Matrix.of_apply, M_op, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.orthCompl_apply, hPW, sub_self, add_zero]
      have hsymP := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_of_mem_projectionGrassmannian
          (starProjection_mem_projectionGrassmannian_iff (W := W)
            (k := Module.finrank ℝ W) |>.mpr rfl))
      calc ⟪(v i : EuclideanSpace ℝ (Fin n)), W.starProjection (L.adjoint (L (v j)))⟫_ℝ
          = ⟪W.starProjection (v i), L.adjoint (L (v j))⟫_ℝ := (hsymP _ _).symm
        _ = ⟪(v i : EuclideanSpace ℝ (Fin n)), L.adjoint (L (v j))⟫_ℝ := by rw [hPW]
        _ = ⟪L (v i), L (v j)⟫_ℝ := ContinuousLinearMap.adjoint_inner_right _ _ _
    · simp only [B, OrthonormalBasis.coe_mk, f, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, M_op, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.orthCompl_apply, hPO, map_zero,
        sub_zero, zero_add]
      exact (Submodule.mem_orthogonal W _).mp (bO j).2 (v i) (v i).2
    · simp only [B, OrthonormalBasis.coe_mk, f, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M_op, FunLike.coe_add, Pi.add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.orthCompl_apply, hPW, sub_self,
        add_zero]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp (bO i).2 _ (Submodule.starProjection_apply_mem W _)
    · simp only [B, OrthonormalBasis.coe_mk, f, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply, M_op, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.orthCompl_apply, hPO, map_zero, sub_zero, zero_add]
      exact orthonormal_inner_eq_ite (E := EuclideanSpace ℝ (Fin n)) bO i j
  rw [subspaceDistortion_def]; congr 1
  rw [← LinearMap.det_toMatrix B.toBasis M_op.toLinearMap, hmat, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

/-- Basis-independent Gram-ratio formula for `subspaceDistortion`: if a full-column-rank matrix
`M : Matrix (Fin n) (Fin m) ℝ` has column span `W` and
`A = (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L`, then
`subspaceDistortion L W = Real.sqrt (((A * M)ᵀ * (A * M)).det / (Mᵀ * M).det)`. -/
theorem subspaceDistortion_eq_sqrt_det_div_gram {n m : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (M : Matrix (Fin n) (Fin m) ℝ)
    (hdet : (Mᵀ * M).det ≠ 0)
    (hspan : LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ M.mulVecLin) =
      W) :
    subspaceDistortion L W =
      Real.sqrt (((((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L) * M)ᵀ *
        (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L) * M)).det / (Mᵀ * M).det) := by
  set A : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm L
  have hAL : ∀ x : EuclideanSpace ℝ (Fin n), L x = WithLp.toLp 2 (A *ᵥ x.ofLp) := fun x ↦ by
    calc L x = Matrix.toEuclideanCLM (𝕜 := ℝ) A x :=
          congrArg (fun f ↦ f x) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply L).symm
      _ = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  have hrank : M.rank = m :=
    le_antisymm (by simpa [Fintype.card_fin] using M.rank_le_card_width) <|
      (by simpa [Fintype.card_fin] using
        Matrix.rank_of_det_ne_zero hdet : (Mᵀ * M).rank = m).symm.trans_le
        (Matrix.rank_mul_le_right Mᵀ M)
  have hfinW : Module.finrank ℝ W = m := by
    rw [← hspan, LinearMap.range_comp, LinearEquiv.finrank_map_eq]; exact hrank
  let v : OrthonormalBasis (Fin m) ℝ W := (stdOrthonormalBasis ℝ W).reindex (finCongr hfinW)
  let U : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (v j : EuclideanSpace ℝ (Fin n)).ofLp i
  have hUtU : Uᵀ * U = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin n, Uᵀ i k * U k j =
        ⟪(v i : EuclideanSpace ℝ (Fin n)), (v j : EuclideanSpace ℝ (Fin n))⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [U, mul_comm]
    rw [hdot, orthonormal_inner_eq_ite (E := EuclideanSpace ℝ (Fin n)) v i j]
  let B : Matrix (Fin m) (Fin m) ℝ := Uᵀ * M
  have hM_eq : M = U * B := by
    ext i j
    have hcol_mem : WithLp.toLp 2 (M.col j) ∈ W := by
      rw [← hspan]; refine ⟨Pi.single j 1, WithLp.ofLp_injective 2 ?_⟩; ext r; simp [Matrix.col]
    have hrepr : WithLp.toLp 2 (M.col j) =
        ∑ l : Fin m, ⟪(v l : EuclideanSpace ℝ (Fin n)), WithLp.toLp 2 (M.col j)⟫_ℝ •
          (v l : EuclideanSpace ℝ (Fin n)) := by
      have hr := congrArg Subtype.val (v.sum_repr' ⟨WithLp.toLp 2 (M.col j), hcol_mem⟩).symm
      rw [Submodule.coe_sum] at hr
      exact hr.trans (Finset.sum_congr rfl fun l _ ↦ by
        rw [Submodule.coe_smul_of_tower, Submodule.coe_inner])
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hrepr
    simp only [Matrix.col_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul] at hi
    rw [hi]; simp only [Matrix.mul_apply, B, Matrix.transpose_apply, U, Matrix.of_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by simp [mul_comm]
  have hMtM : Mᵀ * M = Bᵀ * B := by
    conv_lhs => rw [hM_eq]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U B, hUtU, Matrix.one_mul]
  have hBdet : B.det ≠ 0 := fun h0 ↦
    hdet (by rw [hMtM, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hAM : (A * M)ᵀ * (A * M) = Bᵀ * ((A * U)ᵀ * (A * U)) * B := by
    conv_lhs => rw [hM_eq]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hratio : ((A * M)ᵀ * (A * M)).det / (Mᵀ * M).det = ((A * U)ᵀ * (A * U)).det := by
    rw [hAM, hMtM, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    field_simp [hBdet]
  rw [subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis L W v, hratio]; congr 1; congr 1
  ext i j; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hAL, hAL, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_trivial, Matrix.mulVec, dotProduct, U, Matrix.of_apply]; ring

/-- Any invertible linear operator `T` has strictly positive `subspaceDistortion` on every
subspace. -/
theorem subspaceDistortion_pos {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    0 < subspaceDistortion T.toContinuousLinearMap W := by
  let b := stdOrthonormalBasis ℝ W
  rw [subspaceDistortion_eq_sqrt_det_gram_of_orthonormalBasis T.toContinuousLinearMap W b]
  refine Real.sqrt_pos.mpr ?_
  let G : Matrix (Fin (Module.finrank ℝ W)) (Fin (Module.finrank ℝ W)) ℝ :=
    Matrix.of fun i j ↦ ⟪T (b i), T (b j)⟫_ℝ
  have hG : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [G, real_inner_comm], fun x hx ↦ ?_⟩
    have hsum : star x ⬝ᵥ G *ᵥ x = ‖T (∑ j, x j • (b j : EuclideanSpace ℝ (Fin n)))‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, map_sum, inner_sum]
      simp only [dotProduct, Matrix.mulVec, star_trivial, G, Matrix.of_apply, map_smul,
        sum_inner, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (T (b j)) (T (b i))]; ring
    rw [hsum]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx ?_)
    have hlinW : ∑ j, x j • b j = 0 := Subtype.ext (by
      simpa using T.injective (by simpa using h0))
    ext j; exact Fintype.linearIndependent_iff.mp b.toBasis.linearIndependent x hlinW j
  exact hG.det_pos

end GLActionAndDistortion

/-! ### 2. Affine-Chart Block-Triangular Disintegration and `GL(n)` Change of Variables -/

section GrassmannianGLChangeOfVariables

private lemma map_mul_right_volume_matrix {r m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : B.det ≠ 0) :
    Measure.map (fun X : Matrix (Fin r) (Fin m) ℝ ↦ X * B) volume =
      ENNReal.ofReal (|B.det|⁻¹ ^ r) • (volume : Measure (Matrix (Fin r) (Fin m) ℝ)) := by
  have hrow : Measure.map Bᵀ.mulVecLin (volume : Measure (Fin m → ℝ)) =
      ENNReal.ofReal |B.det|⁻¹ • (volume : Measure (Fin m → ℝ)) := by
    have hdet : LinearMap.det Bᵀ.mulVecLin = B.det := by
      change LinearMap.det (Matrix.toLin' Bᵀ) = B.det
      rw [LinearMap.det_toLin', Matrix.det_transpose]
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rwa [hdet]), hdet, abs_inv]
  have hsf : SigmaFinite (Measure.map Bᵀ.mulVecLin (volume : Measure (Fin m → ℝ))) := by
    rw [hrow, ← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, Measure.coe_nnreal_smul]
    infer_instance
  have hpi : Measure.map (fun f : Fin r → Fin m → ℝ ↦ fun i ↦ Bᵀ.mulVecLin (f i))
      (Measure.pi fun _ : Fin r ↦ (volume : Measure (Fin m → ℝ))) =
      ENNReal.ofReal (|B.det|⁻¹ ^ r) •
        (Measure.pi fun _ : Fin r ↦ (volume : Measure (Fin m → ℝ))) := by
    have hmeas : ∀ _ : Fin r,
        AEMeasurable (Bᵀ.mulVecLin : (Fin m → ℝ) → (Fin m → ℝ)) volume := fun _ ↦
      (LinearMap.continuous_of_finiteDimensional _).measurable.aemeasurable
    rw [Measure.pi_map_pi hmeas]
    refine Measure.pi_eq fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi, hrow, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg _))]
  have hof := Matrix.volume_preserving_ofMeasurableEquiv (Fin r) (Fin m) ℝ
  have hcomm : (fun X : Matrix (Fin r) (Fin m) ℝ ↦ X * B) ∘
      Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ =
      Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ ∘
        (fun f : Fin r → Fin m → ℝ ↦ fun i ↦ Bᵀ.mulVecLin (f i)) := by
    funext f; ext i j
    simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hmul_meas : Measurable (fun X : Matrix (Fin r) (Fin m) ℝ ↦ X * B) :=
    (continuous_id.matrix_mul continuous_const).measurable
  have hrow_pi_meas : Measurable (fun f : Fin r → Fin m → ℝ ↦ fun i ↦ Bᵀ.mulVecLin (f i)) :=
    Measurable.of_eval fun i ↦
      (LinearMap.continuous_of_finiteDimensional _).measurable.comp (measurable_pi_apply i)
  rw [← hof.map_eq,
    Measure.map_map hmul_meas (Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ).measurable, hcomm,
    ← Measure.map_map (Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ).measurable hrow_pi_meas]
  simp only [volume_pi] at hpi ⊢
  rw [hpi, Measure.map_smul _ (Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ).measurable.aemeasurable]

private def transposeMeasurableEquiv (r m : ℕ) :
    Matrix (Fin r) (Fin m) ℝ ≃ᵐ Matrix (Fin m) (Fin r) ℝ where
  toFun X := Xᵀ
  invFun Y := Yᵀ
  left_inv X := Matrix.transpose_transpose X
  right_inv Y := Matrix.transpose_transpose Y
  measurable_toFun := continuous_id.matrix_transpose.measurable
  measurable_invFun := continuous_id.matrix_transpose.measurable

private lemma volume_preserving_transpose (r m : ℕ) :
    MeasurePreserving (transposeMeasurableEquiv r m) volume volume := by
  let e : (Σ _ : Fin r, Fin m) ≃ (Σ _ : Fin m, Fin r) :=
    (Equiv.sigmaEquivProd (Fin r) (Fin m)).trans
      ((Equiv.prodComm (Fin r) (Fin m)).trans (Equiv.sigmaEquivProd (Fin m) (Fin r)).symm)
  have h1 := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin r ↦ fun _ : Fin m ↦ (volume : Measure ℝ))).symm (MeasurableEquiv.piCurry _)
  have h2 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin m, Fin r) ↦ (volume : Measure ℝ)) e
  have h3 := TauCeti.measurePreserving_piCurry
    (fun _ : Fin m ↦ fun _ : Fin r ↦ (volume : Measure ℝ))
  have hof1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin r) (Fin m) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin r) (Fin m) ℝ)
  have hof2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin r) ℝ
  simp only [volume_pi] at hof1 hof2
  refine ((((hof2.comp h3).comp h2).comp h1).comp hof1).congr
    (transposeMeasurableEquiv r m).measurable (Eventually.of_forall fun X ↦ ?_)
  ext i j
  simp only [Function.comp_apply, transposeMeasurableEquiv, MeasurableEquiv.coe_mk,
    Matrix.ofMeasurableEquiv_apply, Matrix.ofMeasurableEquiv_symm_apply, Matrix.of_apply,
    MeasurableEquiv.coe_piCurry, Sigma.curry]
  have hpi : (MeasurableEquiv.piCurry (fun _ : Fin r ↦ fun _ : Fin m ↦ ℝ)).symm (Matrix.of.symm X) =
      fun p : (Σ _ : Fin r, Fin m) ↦ X p.1 p.2 := rfl
  rw [hpi]
  have hswap := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin m, Fin r) ↦ ℝ) e (fun p : (Σ _ : Fin r, Fin m) ↦ X p.1 p.2) ⟨j, i⟩
  simpa [e] using hswap

private lemma map_mul_left_volume_matrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) :
    Measure.map (fun G : Matrix (Fin n) (Fin m) ℝ ↦ A * G) volume =
      ENNReal.ofReal (|A.det|⁻¹ ^ m) • (volume : Measure (Matrix (Fin n) (Fin m) ℝ)) := by
  have hright := map_mul_right_volume_matrix (r := m) Aᵀ (by rwa [Matrix.det_transpose])
  rw [Matrix.det_transpose] at hright
  have ht1 := volume_preserving_transpose n m
  have ht2 := volume_preserving_transpose m n
  have hcomm : (fun G : Matrix (Fin n) (Fin m) ℝ ↦ A * G) =
      (transposeMeasurableEquiv m n) ∘ ((fun X : Matrix (Fin m) (Fin n) ℝ ↦ X * Aᵀ) ∘
        (transposeMeasurableEquiv n m)) := by
    funext G; change A * G = (Gᵀ * Aᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hm1 : Measurable (fun X : Matrix (Fin m) (Fin n) ℝ ↦ X * Aᵀ) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [hcomm, ← Measure.map_map (transposeMeasurableEquiv m n).measurable
      (hm1.comp (transposeMeasurableEquiv n m).measurable),
    ← Measure.map_map hm1 (transposeMeasurableEquiv n m).measurable, ht1.map_eq, hright,
    Measure.map_smul _ (transposeMeasurableEquiv m n).measurable.aemeasurable, ht2.map_eq]

private lemma ae_det_ne_zero_volume_matrix (m : ℕ) :
    ∀ᵐ B : Matrix (Fin m) (Fin m) ℝ ∂volume, B.det ≠ 0 := by
  let e0 : (Fin m × Fin m) ≃ (Σ _ : Fin m, Fin m) := (Equiv.sigmaEquivProd (Fin m) (Fin m)).symm
  let e : (Fin m × Fin m → ℝ) ≃ᵐ Matrix (Fin m) (Fin m) ℝ :=
    (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin m, Fin m) ↦ ℝ) e0).trans
      ((MeasurableEquiv.piCurry (fun _ : Fin m ↦ fun _ : Fin m ↦ ℝ)).trans
        (Matrix.ofMeasurableEquiv (Fin m) (Fin m) ℝ))
  have he : MeasurePreserving e volume volume := by
    have h0 := measurePreserving_piCongrLeft
      (fun _ : (Σ _ : Fin m, Fin m) ↦ (volume : Measure ℝ)) e0
    have h1 := TauCeti.measurePreserving_piCurry
      (fun _ : Fin m ↦ fun _ : Fin m ↦ (volume : Measure ℝ))
    have h2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin m) ℝ
    simp only [volume_pi] at h2 ⊢; exact (h2.comp h1).comp h0
  let P : MvPolynomial (Fin m × Fin m) ℝ := (Matrix.mvPolynomialX (Fin m) (Fin m) ℝ).det
  have hae : ∀ᵐ x : Fin m × Fin m → ℝ ∂volume, MvPolynomial.eval x P ≠ 0 :=
    compl_mem_ae_iff.mpr (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P
      (Matrix.det_mvPolynomialX_ne_zero (Fin m) ℝ))
  have hmeas_set : MeasurableSet {B : Matrix (Fin m) (Fin m) ℝ | B.det ≠ 0} :=
    (isClosed_singleton.preimage continuous_id.matrix_det).measurableSet.compl
  rw [← he.map_eq, ae_map_iff he.measurable.aemeasurable hmeas_set]
  filter_upwards [hae] with x hx
  have heval : MvPolynomial.eval x P = (e x).det := by
    change MvPolynomial.eval x (Matrix.mvPolynomialX (Fin m) (Fin m) ℝ).det = (e x).det
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX, Matrix.of_apply,
      MvPolynomial.eval_X, e, MeasurableEquiv.trans_apply, Matrix.ofMeasurableEquiv_apply,
      MeasurableEquiv.coe_piCurry, Sigma.curry]
    exact (MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : (Σ _ : Fin m, Fin m) ↦ ℝ) e0 x ⟨i, j⟩).symm
  exact fun h0 ↦ hx (heval.trans h0)

private def rowSplitEquiv (n m : ℕ) (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))

private def splitRowsEquiv (n m : ℕ) (hm : m ≤ n) :
    Matrix (Fin n) (Fin m) ℝ ≃ᵐ
      Matrix (Fin m) (Fin m) ℝ × Matrix (Fin (n - m)) (Fin m) ℝ where
  toFun G :=
    (G.submatrix (rowSplitEquiv n m hm ∘ Sum.inl) id,
      G.submatrix (rowSplitEquiv n m hm ∘ Sum.inr) id)
  invFun p := Matrix.of fun i j ↦
    match (rowSplitEquiv n m hm).symm i with
    | Sum.inl r => p.1 r j
    | Sum.inr r => p.2 r j
  left_inv G := by
    ext i j; simp only [Matrix.of_apply]
    cases h : (rowSplitEquiv n m hm).symm i with
    | inl r =>
      have hi : rowSplitEquiv n m hm (Sum.inl r) = i :=
        (congrArg (rowSplitEquiv n m hm) h).symm.trans (Equiv.apply_symm_apply _ i)
      simp [Matrix.submatrix_apply, hi]
    | inr r =>
      have hi : rowSplitEquiv n m hm (Sum.inr r) = i :=
        (congrArg (rowSplitEquiv n m hm) h).symm.trans (Equiv.apply_symm_apply _ i)
      simp [Matrix.submatrix_apply, hi]
  right_inv p := by ext i j <;> simp [Matrix.submatrix_apply, Matrix.of_apply]
  measurable_toFun :=
    (continuous_id.matrix_submatrix _ _).measurable.prodMk
      (continuous_id.matrix_submatrix _ _).measurable
  measurable_invFun := by
    rw [Matrix.measurable_iff]; intro i j
    change Measurable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin (n - m)) (Fin m) ℝ ↦
      match (rowSplitEquiv n m hm).symm i with
      | Sum.inl r => p.1 r j
      | Sum.inr r => p.2 r j)
    cases (rowSplitEquiv n m hm).symm i with
    | inl r => exact (Matrix.measurable_apply (i := r) (j := j)).comp measurable_fst
    | inr r => exact (Matrix.measurable_apply (i := r) (j := j)).comp measurable_snd

private lemma volume_preserving_splitRowsEquiv (n m : ℕ) (hm : m ≤ n) :
    MeasurePreserving (splitRowsEquiv n m hm) volume volume := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin m) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin n) (Fin m) ℝ)
  have h2 := measurePreserving_piCongrLeft
    (fun _ : Fin m ⊕ Fin (n - m) ↦ (volume : Measure (Fin m → ℝ))) (rowSplitEquiv n m hm).symm
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (n - m) ↦ Fin m → ℝ)
  have h4 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin m) ℝ).prod
    (Matrix.volume_preserving_ofMeasurableEquiv (Fin (n - m)) (Fin m) ℝ)
  simp only [volume_pi] at h1 h2 h3 h4
  refine (((h4.comp h3).comp h2).comp h1).congr (splitRowsEquiv n m hm).measurable
    (Eventually.of_forall fun G ↦ ?_)
  have hcoord : ∀ (s : Fin m ⊕ Fin (n - m)) (j : Fin m),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin (n - m) ↦ Fin m → ℝ)
        (rowSplitEquiv n m hm).symm) (Matrix.of.symm G) s j = G (rowSplitEquiv n m hm s) j := by
    intro s j
    have hpi := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin m ⊕ Fin (n - m) ↦ Fin m → ℝ) (rowSplitEquiv n m hm).symm
      (Matrix.of.symm G) (rowSplitEquiv n m hm s)
    rw [Equiv.symm_apply_apply] at hpi; exact congrFun hpi j
  ext i j
  · exact hcoord (Sum.inl i) j
  · exact hcoord (Sum.inr i) j

private def stackOne {n m : ℕ} (hm : m ≤ n) (X : Matrix (Fin (n - m)) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (splitRowsEquiv n m hm).symm (1, X)

private lemma stackOne_mul_eq_symm {n m : ℕ} (hm : m ≤ n)
    (X : Matrix (Fin (n - m)) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    stackOne hm X * B = (splitRowsEquiv n m hm).symm (B, X * B) := by
  ext i j
  simp only [stackOne, splitRowsEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk,
    Matrix.mul_apply]
  cases h : (rowSplitEquiv n m hm).symm i with
  | inl r => simp [h, Matrix.one_apply]
  | inr r => simp [h, Matrix.mul_apply]

private lemma posDef_transpose_mul_self_of_mulVec_ne_zero {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (hinj : ∀ v : Fin m → ℝ, v ≠ 0 → M *ᵥ v ≠ 0) :
    (Mᵀ * M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.mul_apply, mul_comm], fun v hv ↦ ?_⟩
  have hsum : star v ⬝ᵥ (Mᵀ * M) *ᵥ v = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hsum]
  obtain ⟨k, hk⟩ : ∃ k, (M *ᵥ v) k ≠ 0 := Function.ne_iff.mp (hinj v hv)
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩

private lemma stackOne_det_gram_pos {n m : ℕ} (hm : m ≤ n)
    (X : Matrix (Fin (n - m)) (Fin m) ℝ) :
    ((stackOne hm X)ᵀ * stackOne hm X).PosDef := by
  refine posDef_transpose_mul_self_of_mulVec_ne_zero (stackOne hm X) fun v hv h0 ↦ hv ?_
  ext i; have hi := congrFun h0 (rowSplitEquiv n m hm (Sum.inl i))
  have h1 : (stackOne hm X *ᵥ v) (rowSplitEquiv n m hm (Sum.inl i)) = v i := by
    simp [Matrix.mulVec, dotProduct, stackOne, splitRowsEquiv, Matrix.one_apply]
  rw [h1] at hi; exact hi

private lemma finrank_range_stackOne {n m : ℕ} (hm : m ≤ n)
    (X : Matrix (Fin (n - m)) (Fin m) ℝ) :
    Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        (stackOne hm X).mulVecLin)) = m := by
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]; change (stackOne hm X).rank = m
  refine le_antisymm (by simpa [Fintype.card_fin] using (stackOne hm X).rank_le_card_width) ?_
  have hr : ((stackOne hm X)ᵀ * stackOne hm X).rank = m := by
    simpa [Fintype.card_fin] using
      Matrix.rank_of_det_ne_zero (stackOne_det_gram_pos hm X).det_pos.ne'
  exact hr.symm.trans_le (Matrix.rank_mul_le_right _ _)

private lemma rangeProjOrStd_mul_right {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hM : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ M.mulVecLin)) = m)
    (hB : B.det ≠ 0) :
    rangeProjOrStd n m hm (M * B) = rangeProjOrStd n m hm M := by
  have hrange : LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
      (M * B).mulVecLin) =
      LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ M.mulVecLin) := by
    ext v; simp only [LinearMap.mem_range, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨B *ᵥ u, by rw [← hu, Matrix.mulVec_mulVec]⟩,
      fun ⟨u, hu⟩ ↦ ⟨B⁻¹ *ᵥ u, ?_⟩⟩
    rw [← hu, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), Matrix.mul_one]
  apply Subtype.ext
  rw [coe_rangeProjOrStd_of_finrank_eq hm (by rw [hrange, hM]),
    coe_rangeProjOrStd_of_finrank_eq hm hM]
  exact starProjection_congr_eq hrange

private lemma lintegral_matrix_eq_affineChart {n m : ℕ} (hm : m ≤ n)
    {f : Matrix (Fin n) (Fin m) ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G : Matrix (Fin n) (Fin m) ℝ, f G ∂volume =
      ∫⁻ X : Matrix (Fin (n - m)) (Fin m) ℝ,
        ∫⁻ B : Matrix (Fin m) (Fin m) ℝ,
          f (stackOne hm X * B) * ENNReal.ofReal (|B.det| ^ (n - m)) ∂volume ∂volume := by
  have hmp := (volume_preserving_splitRowsEquiv n m hm).symm
  rw [← hmp.map_eq, lintegral_map hf hmp.measurable]
  change ∫⁻ a : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin (n - m)) (Fin m) ℝ,
      f ((splitRowsEquiv n m hm).symm a) ∂(volume.prod volume) = _
  rw [lintegral_prod (f := fun a ↦ f ((splitRowsEquiv n m hm).symm a))
    (hf.comp hmp.measurable).aemeasurable]
  have hinner : ∀ᵐ B : Matrix (Fin m) (Fin m) ℝ ∂volume,
      ∫⁻ Y : Matrix (Fin (n - m)) (Fin m) ℝ, f ((splitRowsEquiv n m hm).symm (B, Y)) ∂volume =
        ∫⁻ X : Matrix (Fin (n - m)) (Fin m) ℝ,
          f (stackOne hm X * B) * ENNReal.ofReal (|B.det| ^ (n - m)) ∂volume := by
    filter_upwards [ae_det_ne_zero_volume_matrix m] with B hB
    have hmap := map_mul_right_volume_matrix (r := n - m) B hB
    have hmeasY : Measurable (fun Y : Matrix (Fin (n - m)) (Fin m) ℝ ↦
        f ((splitRowsEquiv n m hm).symm (B, Y))) :=
      hf.comp (hmp.measurable.comp (measurable_const.prodMk measurable_id))
    have hmul : Measurable (fun X : Matrix (Fin (n - m)) (Fin m) ℝ ↦ X * B) :=
      (continuous_id.matrix_mul continuous_const).measurable
    have h1 := lintegral_map (μ := (volume : Measure (Matrix (Fin (n - m)) (Fin m) ℝ))) hmeasY hmul
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    have hinv_mul : ENNReal.ofReal (|B.det| ^ (n - m)) *
        ENNReal.ofReal (|B.det|⁻¹ ^ (n - m)) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _), ← mul_pow,
        mul_inv_cancel₀ (abs_ne_zero.mpr hB), one_pow, ENNReal.ofReal_one]
    calc ∫⁻ Y : Matrix (Fin (n - m)) (Fin m) ℝ, f ((splitRowsEquiv n m hm).symm (B, Y)) ∂volume
        = ENNReal.ofReal (|B.det| ^ (n - m)) *
            (ENNReal.ofReal (|B.det|⁻¹ ^ (n - m)) *
              ∫⁻ Y, f ((splitRowsEquiv n m hm).symm (B, Y)) ∂volume) := by
          rw [← mul_assoc, hinv_mul, one_mul]
      _ = ENNReal.ofReal (|B.det| ^ (n - m)) *
            ∫⁻ X, f ((splitRowsEquiv n m hm).symm (B, X * B)) ∂volume := by rw [h1]
      _ = ∫⁻ X, f (stackOne hm X * B) * ENNReal.ofReal (|B.det| ^ (n - m)) ∂volume := by
          rw [← lintegral_const_mul _ (f := fun X ↦ f ((splitRowsEquiv n m hm).symm (B, X * B)))
            (hmeasY.comp hmul)]
          exact lintegral_congr fun X ↦ by rw [stackOne_mul_eq_symm, mul_comm]
  rw [lintegral_congr_ae hinner]
  have hstack : Measurable (fun X : Matrix (Fin (n - m)) (Fin m) ℝ ↦ stackOne hm X) :=
    hmp.measurable.comp (measurable_const.prodMk measurable_id)
  have hjoint : Measurable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin (n - m)) (Fin m) ℝ ↦
      f (stackOne hm p.2 * p.1) * ENNReal.ofReal (|p.1.det| ^ (n - m))) :=
    (hf.comp (TauCeti.measurable_matrix_mul.comp
      ((hstack.comp measurable_snd).prodMk measurable_fst))).mul
      (((continuous_fst.matrix_det.abs).pow (n - m)).measurable).ennreal_ofReal
  exact lintegral_lintegral_swap hjoint.aemeasurable

private lemma continuous_matrix_trace {m : ℕ} :
    Continuous (Matrix.trace (n := Fin m) (R := ℝ)) := by
  change Continuous fun M : Matrix (Fin m) (Fin m) ℝ ↦ ∑ i : Fin m, M i i; fun_prop

private lemma lintegral_exp_trace_posDef_mul_abs_det {n m : ℕ} (hm : m ≤ n)
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) :
    ∫⁻ B : Matrix (Fin m) (Fin m) ℝ,
        ENNReal.ofReal (Real.exp (-(Bᵀ * S * B).trace / 2)) *
          ENNReal.ofReal (|B.det| ^ (n - m)) ∂volume =
      ENNReal.ofReal ((Real.sqrt S.det) ^ (-(n : ℝ))) *
        ∫⁻ C : Matrix (Fin m) (Fin m) ℝ,
          ENNReal.ofReal (Real.exp (-(Cᵀ * C).trace / 2)) *
            ENNReal.ofReal (|C.det| ^ (n - m)) ∂volume := by
  obtain ⟨R, hR⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  let L : Matrix (Fin m) (Fin m) ℝ := (R : Matrix (Fin m) (Fin m) ℝ)ᵀ
  have hLtL : Lᵀ * L = S := by simpa only [L, Matrix.transpose_transpose] using hR
  have hLdet_sq : L.det * L.det = S.det := by
    have h1 := congrArg Matrix.det hLtL
    rw [Matrix.det_mul, Matrix.det_transpose] at h1
    exact h1
  have hLdet : L.det ≠ 0 := fun h0 ↦ hS.det_pos.ne' (by rw [← hLdet_sq, h0, mul_zero])
  have habsL : |L.det| = Real.sqrt S.det := by rw [← hLdet_sq, Real.sqrt_mul_self_eq_abs]
  have hmap := map_mul_left_volume_matrix (n := m) (m := m) L hLdet
  let g : Matrix (Fin m) (Fin m) ℝ → ℝ≥0∞ := fun C ↦
    ENNReal.ofReal (Real.exp (-(Cᵀ * C).trace / 2)) * ENNReal.ofReal (|C.det| ^ (n - m))
  have hg : Measurable g :=
    (Real.continuous_exp.comp
      ((continuous_matrix_trace.comp
        ((continuous_id.matrix_transpose).matrix_mul continuous_id)).neg.div_const 2)).measurable
      |>.ennreal_ofReal.mul
      (((continuous_id.matrix_det.abs).pow (n - m)).measurable.ennreal_ofReal)
  have hmul : Measurable (fun B : Matrix (Fin m) (Fin m) ℝ ↦ L * B) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hchg := lintegral_map (μ := (volume : Measure (Matrix (Fin m) (Fin m) ℝ))) hg hmul
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hchg
  have hpt : ∀ B : Matrix (Fin m) (Fin m) ℝ,
      ENNReal.ofReal (Real.exp (-(Bᵀ * S * B).trace / 2)) * ENNReal.ofReal (|B.det| ^ (n - m)) =
        ENNReal.ofReal (|L.det|⁻¹ ^ (n - m)) * g (L * B) := fun B ↦ by
    have htr_eq : (Bᵀ * S * B).trace = ((L * B)ᵀ * (L * B)).trace := by
      rw [← hLtL]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hdet_eq : |B.det| ^ (n - m) = |L.det|⁻¹ ^ (n - m) * |(L * B).det| ^ (n - m) := by
      rw [Matrix.det_mul, abs_mul, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ (abs_ne_zero.mpr hLdet), one_pow, one_mul]
    simp only [g, htr_eq, hdet_eq,
      ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _)]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (f := fun B ↦ g (L * B)) (hg.comp hmul), ← hchg, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (abs_nonneg _)) _), ← pow_add,
    Nat.sub_add_cancel hm, habsL]
  congr 2; rw [Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast, inv_pow]

private lemma sum_sq_eq_trace_transpose_mul {n m : ℕ} (G : Matrix (Fin n) (Fin m) ℝ) :
    (∑ i : Fin n, ∑ j : Fin m, (G i j) ^ 2) = (Gᵀ * G).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

private lemma measurable_gaussian_twist_density {n m : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Measurable fun G : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-((n * m : ℕ) : ℝ) / 2) *
        Real.exp (-((D * G)ᵀ * (D * G)).trace / 2)) := by
  have hmul : Continuous fun G : Matrix (Fin n) (Fin m) ℝ ↦ D * G :=
    continuous_const.matrix_mul continuous_id
  have htr : Continuous fun G : Matrix (Fin n) (Fin m) ℝ ↦ ((D * G)ᵀ * (D * G)).trace :=
    continuous_matrix_trace.comp ((hmul.matrix_transpose).matrix_mul hmul)
  exact (continuous_const.mul
    (Real.continuous_exp.comp ((htr.neg).div_const 2))).measurable.ennreal_ofReal

private lemma lintegral_matrix_gaussian_twist {n m : ℕ} (hm : m ≤ n)
    (D : Matrix (Fin n) (Fin n) ℝ) (hD : D.det ≠ 0)
    {φ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ G : Matrix (Fin n) (Fin m) ℝ,
        ENNReal.ofReal ((2 * Real.pi) ^ (-((n * m : ℕ) : ℝ) / 2) *
          Real.exp (-((D * G)ᵀ * (D * G)).trace / 2)) *
        φ (rangeProjOrStd n m hm G) ∂volume =
      (ENNReal.ofReal ((2 * Real.pi) ^ (-((n * m : ℕ) : ℝ) / 2)) *
        ∫⁻ C : Matrix (Fin m) (Fin m) ℝ,
          ENNReal.ofReal (Real.exp (-(Cᵀ * C).trace / 2)) *
            ENNReal.ofReal (|C.det| ^ (n - m)) ∂volume) *
      ∫⁻ X : Matrix (Fin (n - m)) (Fin m) ℝ,
        φ (rangeProjOrStd n m hm (stackOne hm X)) *
          ENNReal.ofReal ((Real.sqrt ((D * stackOne hm X)ᵀ * (D * stackOne hm X)).det) ^
            (-(n : ℝ))) ∂volume := by
  set c := (2 * Real.pi) ^ (-((n * m : ℕ) : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hmeas_f : Measurable (fun G : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal (c * Real.exp (-((D * G)ᵀ * (D * G)).trace / 2)) *
        φ (rangeProjOrStd n m hm G)) :=
    (measurable_gaussian_twist_density D).mul (hφ.comp (measurable_rangeProjOrStd n m hm))
  rw [lintegral_matrix_eq_affineChart hm hmeas_f]
  have hinner : ∀ X : Matrix (Fin (n - m)) (Fin m) ℝ,
      ∫⁻ B : Matrix (Fin m) (Fin m) ℝ,
          ENNReal.ofReal (c * Real.exp (-((D * (stackOne hm X * B))ᵀ *
            (D * (stackOne hm X * B))).trace / 2)) *
            φ (rangeProjOrStd n m hm (stackOne hm X * B)) *
            ENNReal.ofReal (|B.det| ^ (n - m)) ∂volume =
        (ENNReal.ofReal c *
          ∫⁻ C : Matrix (Fin m) (Fin m) ℝ,
            ENNReal.ofReal (Real.exp (-(Cᵀ * C).trace / 2)) *
              ENNReal.ofReal (|C.det| ^ (n - m)) ∂volume) *
          (φ (rangeProjOrStd n m hm (stackOne hm X)) *
            ENNReal.ofReal ((Real.sqrt ((D * stackOne hm X)ᵀ * (D * stackOne hm X)).det) ^
              (-(n : ℝ)))) := by
    intro X
    have hS0 := stackOne_det_gram_pos hm X
    have hS1 : ((D * stackOne hm X)ᵀ * (D * stackOne hm X)).PosDef := by
      refine posDef_transpose_mul_self_of_mulVec_ne_zero (D * stackOne hm X) fun v hv h0 ↦ ?_
      have h1 : D⁻¹ *ᵥ ((D * stackOne hm X) *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hD), Matrix.one_mul] at h1
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS0).2 hv
      have hzero : star v ⬝ᵥ ((stackOne hm X)ᵀ * stackOne hm X) *ᵥ v = 0 := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, h1, dotProduct_zero]
      linarith
    have hae : ∀ᵐ B : Matrix (Fin m) (Fin m) ℝ ∂volume,
        ENNReal.ofReal (c * Real.exp (-((D * (stackOne hm X * B))ᵀ *
            (D * (stackOne hm X * B))).trace / 2)) *
            φ (rangeProjOrStd n m hm (stackOne hm X * B)) *
            ENNReal.ofReal (|B.det| ^ (n - m)) =
          (ENNReal.ofReal c * φ (rangeProjOrStd n m hm (stackOne hm X))) *
            (ENNReal.ofReal (Real.exp (-(Bᵀ * ((D * stackOne hm X)ᵀ *
              (D * stackOne hm X)) * B).trace / 2)) *
              ENNReal.ofReal (|B.det| ^ (n - m))) := by
      filter_upwards [ae_det_ne_zero_volume_matrix m] with B hB
      rw [rangeProjOrStd_mul_right hm (stackOne hm X) B (finrank_range_stackOne hm X) hB,
        ENNReal.ofReal_mul hc_pos.le]
      have htr : ((D * (stackOne hm X * B))ᵀ * (D * (stackOne hm X * B))).trace =
          (Bᵀ * ((D * stackOne hm X)ᵀ * (D * stackOne hm X)) * B).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htr]; ring
    rw [lintegral_congr_ae hae, lintegral_const_mul]
    swap
    · have htr : Continuous fun B : Matrix (Fin m) (Fin m) ℝ ↦
          (Bᵀ * ((D * stackOne hm X)ᵀ * (D * stackOne hm X)) * B).trace :=
        continuous_matrix_trace.comp
          (((continuous_id.matrix_transpose).matrix_mul continuous_const).matrix_mul continuous_id)
      exact ((Real.continuous_exp.comp ((htr.neg).div_const 2)).measurable.ennreal_ofReal).mul
        (((continuous_id.matrix_det.abs).pow (n - m)).measurable.ennreal_ofReal)
    rw [lintegral_exp_trace_posDef_mul_abs_det hm hS1]; ring
  simp_rw [hinner]
  have hstack : Measurable (fun X : Matrix (Fin (n - m)) (Fin m) ℝ ↦ stackOne hm X) :=
    (splitRowsEquiv n m hm).symm.measurable.comp (measurable_const.prodMk measurable_id)
  have hmulX : Measurable (fun X : Matrix (Fin (n - m)) (Fin m) ℝ ↦ D * stackOne hm X) :=
    (continuous_const.matrix_mul continuous_id).measurable.comp hstack
  have hdetX : Measurable (fun X : Matrix (Fin (n - m)) (Fin m) ℝ ↦
      ((D * stackOne hm X)ᵀ * (D * stackOne hm X)).det) :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det).measurable.comp hmulX
  exact lintegral_const_mul _ (f := fun X ↦
      φ (rangeProjOrStd n m hm (stackOne hm X)) *
        ENNReal.ofReal ((Real.sqrt ((D * stackOne hm X)ᵀ * (D * stackOne hm X)).det) ^
          (-(n : ℝ))))
    ((hφ.comp ((measurable_rangeProjOrStd n m hm).comp hstack)).mul
      (((Real.continuous_sqrt.measurable.comp hdetX).pow_const (-(n : ℝ))).ennreal_ofReal))

private lemma rangeProjOrStd_mul_left_of_finrank_eq {n m : ℕ} (hm : m ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {G : Matrix (Fin n) (Fin m) ℝ}
    (hG : Module.finrank ℝ
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)) = m) :
    rangeProjOrStd n m hm (((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T.toContinuousLinearMap) * G) =
      mapProj T (rangeProjOrStd n m hm G) := by
  set A : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T.toContinuousLinearMap
  have hAT : ∀ x : EuclideanSpace ℝ (Fin n), T x = WithLp.toLp 2 (A *ᵥ x.ofLp) := fun x ↦ by
    calc T x = Matrix.toEuclideanCLM (𝕜 := ℝ) A x :=
          congrArg (fun f ↦ f x)
            ((Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply T.toContinuousLinearMap).symm
      _ = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl
  have hrange : LinearMap.range
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ (A * G).mulVecLin) =
      (LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ G.mulVecLin)).map
        T.toLinearMap := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (G *ᵥ u), ⟨u, rfl⟩, ?_⟩,
      fun ⟨_, ⟨u, rfl⟩, hv⟩ ↦ ⟨u, ?_⟩⟩
    · rw [← hu]; change T (WithLp.toLp 2 (G *ᵥ u)) = WithLp.toLp 2 ((A * G) *ᵥ u)
      rw [hAT, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    · rw [← hv]; change WithLp.toLp 2 ((A * G) *ᵥ u) = T (WithLp.toLp 2 (G *ᵥ u))
      rw [hAT, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  apply Subtype.ext
  rw [coe_rangeProjOrStd_of_finrank_eq hm
      (by rw [hrange, LinearEquiv.finrank_map_eq T.toLinearEquiv, hG]), mapProj_def]
  refine starProjection_congr_eq ?_
  rw [coe_rangeProjOrStd_of_finrank_eq hm hG, Submodule.range_starProjection, hrange]

/-- **Exact $\mathrm{GL}(n)$ change-of-variables formula on the Grassmannian**:
for every `T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)` and every measurable
`φ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞`,
$$|\det T|^m \int_{\mathrm{Gr}_{n,m}} \varphi(T \cdot P) \, d\nu_{n,m}(P) =
\int_{\mathrm{Gr}_{n,m}} \varphi(P) \, \mathrm{subspaceDistortion}(T^{-1}, \mathrm{ran}\, P)^{-n}
\, d\nu_{n,m}(P).$$ -/
theorem lintegral_grassmannianMeasure_mapProj {n m : ℕ} (hm : m ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {φ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (|LinearMap.det T.toLinearMap| ^ m) *
        ∫⁻ P, φ (mapProj T P) ∂(grassmannianMeasure n m hm) =
      ∫⁻ P, φ P * ENNReal.ofReal
          (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap) ^
            (-(n : ℝ))) ∂(grassmannianMeasure n m hm) := by
  set A : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T.toContinuousLinearMap
  set Ainv : Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T.symm.toContinuousLinearMap
  have hA_det : A.det = LinearMap.det T.toLinearMap := by
    rw [← Matrix.det_toEuclideanCLM, ContinuousLinearMap.det,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]; rfl
  have hAinv_mul : Ainv * A = 1 := by
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective; rw [map_mul, map_one]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) Ainv) * (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = 1
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
    ext x; simp
  have hAAinv : A * Ainv = 1 := by
    apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective; rw [map_mul, map_one]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A) * (Matrix.toEuclideanCLM (𝕜 := ℝ) Ainv) = 1
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply]
    ext x; simp
  have hA_ne : A.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg Matrix.det hAinv_mul
    rwa [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
  have hAinv_ne : Ainv.det ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := congrArg Matrix.det hAinv_mul
    rwa [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  set I : Matrix (Fin n) (Fin n) ℝ := 1
  set c := (2 * Real.pi) ^ (-((n * m : ℕ) : ℝ) / 2)
  have hc_pos : 0 < c := by positivity
  have hdens_eq : (fun G : Matrix (Fin n) (Fin m) ℝ ↦
      ENNReal.ofReal (c * Real.exp (-(∑ i : Fin n, ∑ j : Fin m, (G i j) ^ 2) / 2))) =
      fun G ↦ ENNReal.ofReal (c * Real.exp (-((I * G)ᵀ * (I * G)).trace / 2)) :=
    funext fun G ↦ by simp only [I, Matrix.one_mul, sum_sq_eq_trace_transpose_mul]
  have hstd : ∀ {ψ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞}, Measurable ψ →
      ∫⁻ P, ψ P ∂(grassmannianMeasure n m hm) =
        ∫⁻ G : Matrix (Fin n) (Fin m) ℝ,
          ENNReal.ofReal (c * Real.exp (-((I * G)ᵀ * (I * G)).trace / 2)) *
            ψ (rangeProjOrStd n m hm G) ∂volume := fun {ψ} hψ ↦ by
    rw [← map_rangeProjOrStd_stdGaussianMatrixMeasure_eq_grassmannianMeasure n m hm,
      lintegral_map hψ (measurable_rangeProjOrStd n m hm), stdGaussianMatrixMeasure_eq_withDensity,
      hdens_eq]
    exact lintegral_withDensity_eq_lintegral_mul₀
      (measurable_gaussian_twist_density I).aemeasurable
      (hψ.comp (measurable_rangeProjOrStd n m hm)).aemeasurable
  let f : Matrix (Fin n) (Fin m) ℝ → ℝ≥0∞ := fun G ↦
    ENNReal.ofReal (c * Real.exp (-((Ainv * G)ᵀ * (Ainv * G)).trace / 2)) *
      φ (rangeProjOrStd n m hm G)
  have hf : Measurable f :=
    (measurable_gaussian_twist_density Ainv).mul (hφ.comp (measurable_rangeProjOrStd n m hm))
  have hLHS : ∫⁻ G : Matrix (Fin n) (Fin m) ℝ, f G ∂volume =
      ENNReal.ofReal (|LinearMap.det T.toLinearMap| ^ m) *
        ∫⁻ P, φ (mapProj T P) ∂(grassmannianMeasure n m hm) := by
    have hmap := map_mul_left_volume_matrix (n := n) (m := m) A hA_ne
    have hmul : Measurable (fun H : Matrix (Fin n) (Fin m) ℝ ↦ A * H) :=
      (continuous_const.matrix_mul continuous_id).measurable
    have hchg := lintegral_map (μ := (volume : Measure (Matrix (Fin n) (Fin m) ℝ))) hf hmul
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hchg
    have hinv_mul : ENNReal.ofReal (|A.det| ^ m) * ENNReal.ofReal (|A.det|⁻¹ ^ m) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg _) _), ← mul_pow,
        mul_inv_cancel₀ (abs_ne_zero.mpr hA_ne), one_pow, ENNReal.ofReal_one]
    calc ∫⁻ G, f G ∂volume
        = ENNReal.ofReal (|A.det| ^ m) * (ENNReal.ofReal (|A.det|⁻¹ ^ m) * ∫⁻ G, f G ∂volume) := by
          rw [← mul_assoc, hinv_mul, one_mul]
      _ = ENNReal.ofReal (|LinearMap.det T.toLinearMap| ^ m) * ∫⁻ H, f (A * H) ∂volume := by
          rw [hchg, hA_det]
      _ = ENNReal.ofReal (|LinearMap.det T.toLinearMap| ^ m) *
            ∫⁻ P, φ (mapProj T P) ∂(grassmannianMeasure n m hm) := by
          congr 1
          rw [hstd (ψ := fun P ↦ φ (mapProj T P)) (hφ.comp (measurable_mapProj T))]
          refine lintegral_congr_ae ?_
          have hgauss := ae_finrank_range_stdGaussianMatrixMeasure n m hm
          rw [stdGaussianMatrixMeasure_eq_withDensity, hdens_eq,
            ae_withDensity_iff (measurable_gaussian_twist_density I)] at hgauss
          filter_upwards [hgauss] with H hH
          have hH' := hH (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hc_pos (Real.exp_pos _)))
          have hproj : rangeProjOrStd n m hm (A * H) = mapProj T (rangeProjOrStd n m hm H) :=
            rangeProjOrStd_mul_left_of_finrank_eq hm T hH'
          have hmul_id : Ainv * (A * H) = I * H := by
            rw [← Matrix.mul_assoc, hAinv_mul]
          dsimp only [f]
          rw [hmul_id, hproj]
  have hRHS : ∫⁻ G : Matrix (Fin n) (Fin m) ℝ, f G ∂volume =
      ∫⁻ P, φ P * ENNReal.ofReal
          (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap) ^
            (-(n : ℝ))) ∂(grassmannianMeasure n m hm) := by
    let φ' : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞ := fun P ↦
      φ P * ENNReal.ofReal
        (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap) ^
          (-(n : ℝ)))
    have hφ' : Measurable φ' :=
      hφ.mul (((measurable_subspaceDistortion_range T.symm.toContinuousLinearMap).pow_const
        (-(n : ℝ))).ennreal_ofReal)
    rw [hstd hφ', lintegral_matrix_gaussian_twist hm I (by simp [I]) hφ',
      lintegral_matrix_gaussian_twist hm Ainv hAinv_ne hφ]
    congr 1; refine lintegral_congr fun X ↦ ?_
    have hS0 := stackOne_det_gram_pos hm X
    have hspan : LinearMap.range ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap ∘ₗ
        (stackOne hm X).mulVecLin) =
        LinearMap.range (rangeProjOrStd n m hm (stackOne hm X)).1.toLinearMap := by
      rw [coe_rangeProjOrStd_of_finrank_eq hm (finrank_range_stackOne hm X),
        Submodule.range_starProjection]
    have hdist := subspaceDistortion_eq_sqrt_det_div_gram T.symm.toContinuousLinearMap _
      (stackOne hm X) hS0.det_pos.ne' hspan
    have hS1_nonneg : 0 ≤ ((Ainv * stackOne hm X)ᵀ * (Ainv * stackOne hm X)).det := by
      have hS1 := posDef_transpose_mul_self_of_mulVec_ne_zero (Ainv * stackOne hm X)
        fun v hv h0 ↦ by
          have h1 : A *ᵥ ((Ainv * stackOne hm X) *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul] at h1
          have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS0).2 hv
          have hzero : star v ⬝ᵥ ((stackOne hm X)ᵀ * stackOne hm X) *ᵥ v = 0 := by
            rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
              Matrix.vecMul_transpose, h1, dotProduct_zero]
          linarith
      exact hS1.det_pos.le
    have hsqrt_mul : (Real.sqrt ((Ainv * stackOne hm X)ᵀ * (Ainv * stackOne hm X)).det) ^
          (-(n : ℝ)) =
        (subspaceDistortion T.symm.toContinuousLinearMap
            (LinearMap.range (rangeProjOrStd n m hm (stackOne hm X)).1.toLinearMap)) ^ (-(n : ℝ)) *
          (Real.sqrt ((stackOne hm X)ᵀ * stackOne hm X).det) ^ (-(n : ℝ)) := by
      rw [hdist, Real.sqrt_div hS1_nonneg,
        Real.div_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hS0.det_pos) _).ne']
    simp only [φ', I, Matrix.one_mul]
    rw [hsqrt_mul, ENNReal.ofReal_mul (Real.rpow_nonneg (subspaceDistortion_nonneg _ _) _),
      mul_assoc]
  exact hLHS.symm.trans hRHS

/-- **$\mathrm{SL}(n)$ change-of-variables formula on the Grassmannian**:
when `|LinearMap.det T.toLinearMap| = 1`,
$$\int_{\mathrm{Gr}_{n,m}} \varphi(T \cdot P) \, d\nu_{n,m}(P) =
\int_{\mathrm{Gr}_{n,m}} \varphi(P) \, \mathrm{subspaceDistortion}(T^{-1}, \mathrm{ran}\, P)^{-n}
\, d\nu_{n,m}(P).$$ -/
theorem lintegral_grassmannianMeasure_mapProj_of_abs_det_eq_one {n m : ℕ} (hm : m ≤ n)
    (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hdet : |LinearMap.det T.toLinearMap| = 1)
    {φ : projectionGrassmannian (EuclideanSpace ℝ (Fin n)) m → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ P, φ (mapProj T P) ∂(grassmannianMeasure n m hm) =
      ∫⁻ P, φ P * ENNReal.ofReal
          (subspaceDistortion T.symm.toContinuousLinearMap (LinearMap.range P.1.toLinearMap) ^
            (-(n : ℝ))) ∂(grassmannianMeasure n m hm) := by
  have h := lintegral_grassmannianMeasure_mapProj hm T hφ
  rwa [hdet, one_pow, ENNReal.ofReal_one, one_mul] at h

end GrassmannianGLChangeOfVariables

end MeasureTheory

end
