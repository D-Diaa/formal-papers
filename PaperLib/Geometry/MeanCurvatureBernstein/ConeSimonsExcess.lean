module

public import PaperLib.Geometry.MeanCurvatureBernstein.ConeSimonsCalculus
import PaperLib.Geometry.MeanCurvatureBernstein.SimonsBochner

/-!
# Pointwise Conical Simons Radial Excess in Smooth Minimal Charts

This module transfers the pointwise conical Simons radial excess inequality
(`conical_simons_radial_excess_at_grad_zero`) from a critical point of a locally 1-homogeneous
minimal graph to any chart on a smooth minimal cone:

1. **Horizontal isometry lifting (`liftInitLIE`)** and unit-scale rotated re-parametrization
   `SmoothMinimalChart.unscaleRotate`.
2. **Chart-independent conical Simons excess (`conical_simons_excess_in_chart`)**: for any
   `SmoothMinimalChart` on a smooth minimal cone `C ⊂ ℝ^{m+1}` (`m ≥ 1`), any `y₀ ∈ ball 0 c.radius`
   with `z₀ := c.map y₀ ≠ 0`, and any `ε > 0`, letting `f(y) = √(|A(c.map y)|² + ε²)`, we have
   `2 ‖z₀‖⁻² |A(z₀)|² ≤ f(y₀) Δ_Σ f(y₀) + |A(z₀)|² f(y₀)²`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section ConicalSimonsExcess

variable {m : ℕ}

/-- The graphical Laplacian on a minimal graph depends only on the germ of `f` at `x`. -/
lemma graphLaplacian_congr_of_eventuallyEq {n : ℕ} {u f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hH : graphMeanCurvature u x = 0)
    (heq : f₁ =ᶠ[𝓝 x] f₂) :
    graphLaplacian u f₁ x = graphLaplacian u f₂ x := by
  have hf₂ : ContDiffAt ℝ 2 f₂ x := hf₁.congr_of_eventuallyEq heq.symm
  rw [graphLaplacian_eq_sum_of_minimal hu hf₁ hH, graphLaplacian_eq_sum_of_minimal hu hf₂ hH]
  have hfd2 : fderiv ℝ (fderiv ℝ f₁) x = fderiv ℝ (fderiv ℝ f₂) x :=
    (Filter.EventuallyEq.fderiv heq).fderiv_eq
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [graphHessianMatrix_apply, graphHessianMatrix_apply, hfd2]

/-- Lift a linear isometry equivalence `O` on the first `m` coordinates `ℝ^m` to a linear isometry
equivalence on `ℝ^{m+1}` fixing the last coordinate `eLast m`. -/
noncomputable def liftInitLIE
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun w := graphSplitCLE m (O (projInit m w), w (Fin.last m))
  invFun w := graphSplitCLE m (O.symm (projInit m w), w (Fin.last m))
  left_inv w := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [graphSplitCLE_last]
    · simp [projInit_graphSplitCLE]
  right_inv w := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [graphSplitCLE_last]
    · simp [projInit_graphSplitCLE]
  map_add' w₁ w₂ := by
    simp only [map_add, PiLp.add_apply, ← Prod.mk_add_mk]
  map_smul' a w := by
    change graphSplitCLE m (O (projInit m (a • w)), (a • w) (Fin.last m)) =
      a • graphSplitCLE m (O (projInit m w), w (Fin.last m))
    rw [map_smul, map_smul, PiLp.smul_apply, ← Prod.smul_mk, map_smul]
  norm_map' w := by
    change ‖graphSplitCLE m (O (projInit m w), w (Fin.last m))‖ = ‖w‖
    have hsq : ‖graphSplitCLE m (O (projInit m w), w (Fin.last m))‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [graphSplitCLE_castSucc, graphSplitCLE_last]
      have hO : ∑ i : Fin m, (O (projInit m w) i) ^ 2 = ∑ i : Fin m, (w i.castSucc) ^ 2 := by
        have h1 := congrArg (· ^ 2) (O.norm_map (projInit m w))
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h1
        simpa [projInit_apply] using h1
      rw [hO]
    nlinarith [norm_nonneg (graphSplitCLE m (O (projInit m w), w (Fin.last m))), norm_nonneg w]

@[simp] lemma liftInitLIE_graphSplitCLE
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    liftInitLIE O (graphSplitCLE m (x, t)) = graphSplitCLE m (O x, t) := by
  change graphSplitCLE m (O (projInit m (graphSplitCLE m (x, t))),
    (graphSplitCLE m (x, t)) (Fin.last m)) = _
  rw [projInit_graphSplitCLE, graphSplitCLE_last]

@[simp] lemma liftInitLIE_castSucc
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    liftInitLIE O w i.castSucc = O (projInit m w) i := by
  change (graphSplitCLE m (O (projInit m w), w (Fin.last m))) i.castSucc = _
  rw [graphSplitCLE_castSucc]

@[simp] lemma liftInitLIE_last
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    liftInitLIE O w (Fin.last m) = w (Fin.last m) := by
  change (graphSplitCLE m (O (projInit m w), w (Fin.last m))) (Fin.last m) = _
  rw [graphSplitCLE_last]

@[simp] lemma projInit_liftInitLIE
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin (m + 1))) :
    projInit m (liftInitLIE O w) = O (projInit m w) := by
  ext i
  rw [projInit_apply, liftInitLIE_castSucc]

@[simp] lemma liftInitLIE_eLast
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    liftInitLIE O (eLast m) = eLast m := by
  change graphSplitCLE m (O (projInit m (eLast m)), (eLast m) (Fin.last m)) = eLast m
  rw [projInit_eLast, map_zero]
  conv_rhs => rw [← graphSplitCLE_projInit_last (eLast m), projInit_eLast]

/-- Re-parametrize a `SmoothMinimalChart` to unit scale `scale = 1` and horizontally rotated
domain coordinates by `O : ℝ^m ≃ₗᵢ[ℝ] ℝ^m`. -/
noncomputable def SmoothMinimalChart.unscaleRotate {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    SmoothMinimalChart C := by
  let fn₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun ξ ↦ c₀.scale * c₀.fn (c₀.scale⁻¹ • O ξ)
  let Q₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (liftInitLIE O).trans c₀.rot
  have hlin_mem : ∀ {ξ : EuclideanSpace ℝ (Fin m)},
      ξ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (c₀.scale * c₀.radius) →
      c₀.scale⁻¹ • O ξ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₀.radius := by
    intro ξ hξ
    rw [mem_ball_zero_iff] at hξ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr c₀.scale_pos), O.norm_map]
    exact (inv_mul_lt_iff₀ c₀.scale_pos).mpr hξ
  have hfn₁_cd : ContDiffOn ℝ 4 fn₁ (ball 0 (c₀.scale * c₀.radius)) := by
    have hL : ContDiff ℝ 4 (fun ξ : EuclideanSpace ℝ (Fin m) ↦ c₀.scale⁻¹ • O ξ) :=
      O.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.const_smul c₀.scale⁻¹
    exact contDiffOn_const.mul (c₀.contDiff.comp hL.contDiffOn fun _ hξ ↦ hlin_mem hξ)
  have hgrad_eq : ∀ {ξ : EuclideanSpace ℝ (Fin m)},
      ξ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (c₀.scale * c₀.radius) →
      ∇ fn₁ ξ = O.symm (∇ c₀.fn (c₀.scale⁻¹ • O ξ)) := by
    intro ξ hξ
    let y := c₀.scale⁻¹ • O ξ
    have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₀.radius := hlin_mem hξ
    have hfn0_d : DifferentiableAt ℝ c₀.fn y :=
      (c₀.contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      c₀.scale⁻¹ • O.toContinuousLinearEquiv.toContinuousLinearMap
    have hfd : HasFDerivAt fn₁ (c₀.scale • ((fderiv ℝ c₀.fn y).comp L)) ξ :=
      (hfn0_d.hasFDerivAt.comp ξ L.hasFDerivAt).const_mul c₀.scale
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, L,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ c₀.scale_pos.ne', one_mul, ← inner_gradient_left,
      ← O.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  have hnorm_eq : ∀ {ξ : EuclideanSpace ℝ (Fin m)},
      ξ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) (c₀.scale * c₀.radius) →
      Q₁ (graphUpwardNormal fn₁ ξ) = c₀.rot (graphUpwardNormal c₀.fn (c₀.scale⁻¹ • O ξ)) := by
    intro ξ hξ
    let y := c₀.scale⁻¹ • O ξ
    have hg : ∇ fn₁ ξ = O.symm (∇ c₀.fn y) := hgrad_eq hξ
    have harea : graphAreaElement fn₁ ξ = graphAreaElement c₀.fn y := by
      rw [graphAreaElement_apply, graphAreaElement_apply, hg, O.symm.norm_map]
    change c₀.rot (liftInitLIE O (graphUpwardNormal fn₁ ξ)) = c₀.rot (graphUpwardNormal c₀.fn y)
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [liftInitLIE_last, graphUpwardNormal_last, graphUpwardNormal_last, harea]
    · rw [liftInitLIE_castSucc]
      have hproj : projInit m (graphUpwardNormal fn₁ ξ) =
          -(graphAreaElement fn₁ ξ)⁻¹ • ∇ fn₁ ξ := by
        ext k
        simp [projInit_apply, graphUpwardNormal_castSucc]
      rw [hproj, map_smul, hg, LinearIsometryEquiv.apply_symm_apply, harea]
      simp [graphUpwardNormal_castSucc]
  have hmap_pt : ∀ ξ : EuclideanSpace ℝ (Fin m),
      c₀.base + (1 : ℝ) • Q₁ (graphImmersion fn₁ ξ) = c₀.map (c₀.scale⁻¹ • O ξ) := by
    intro ξ
    rw [one_smul, c₀.map_eq, ← map_smul c₀.rot]
    congr 1
    change c₀.rot (liftInitLIE O (graphImmersion fn₁ ξ)) = _
    congr 1
    rw [← graphSplitCLE_eq_graphImmersion, liftInitLIE_graphSplitCLE,
      ← graphSplitCLE_eq_graphImmersion, ← map_smul (graphSplitCLE m)]
    congr 1
    ext
    · simp only [Prod.smul_fst, smul_smul, mul_inv_cancel₀ c₀.scale_pos.ne', one_smul]
    · simp only [Prod.smul_snd, smul_eq_mul, fn₁]
  have hcyl_iff : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
      w ∈ openCylinder (c₀.scale * c₀.radius) (c₀.scale * c₀.height) ↔
      c₀.scale⁻¹ • liftInitLIE O w ∈ openCylinder c₀.radius c₀.height := by
    intro w
    have h1 := graphSplitCLE_mem_openCylinder_iff (n := m) (r := c₀.scale * c₀.radius)
      (h := c₀.scale * c₀.height) (x := projInit m w) (t := w (Fin.last m))
    rw [graphSplitCLE_projInit_last] at h1
    have h2 := graphSplitCLE_mem_openCylinder_iff (n := m) (r := c₀.radius) (h := c₀.height)
      (x := c₀.scale⁻¹ • O (projInit m w)) (t := c₀.scale⁻¹ * w (Fin.last m))
    have hsplit : graphSplitCLE m (c₀.scale⁻¹ • O (projInit m w), c₀.scale⁻¹ * w (Fin.last m)) =
        c₀.scale⁻¹ • liftInitLIE O w := by
      rw [← graphSplitCLE_projInit_last (c₀.scale⁻¹ • liftInitLIE O w)]
      simp [map_smul, PiLp.smul_apply]
    rw [hsplit] at h2
    rw [h1, h2, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr c₀.scale_pos), O.norm_map, inv_mul_lt_iff₀ c₀.scale_pos]
    refine and_congr_right fun _ ↦ ?_
    simp only [mem_Ioo, inv_mul_lt_iff₀ c₀.scale_pos, lt_inv_mul_iff₀ c₀.scale_pos, mul_neg]
  let S₀ := c₀.rot ⁻¹' ((c₀.scale • ·) ⁻¹' ((· + c₀.base) ⁻¹' C))
  let S₁ := Q₁ ⁻¹' (((1 : ℝ) • ·) ⁻¹' ((· + c₀.base) ⁻¹' C))
  have hS₁_eq : S₁ = (liftInitLIE O) ⁻¹' ((c₀.scale⁻¹ • ·) ⁻¹' S₀) := by
    ext w
    simp only [S₁, S₀, Q₁, mem_preimage, LinearIsometryEquiv.trans_apply, one_smul,
      map_smul, smul_smul, mul_inv_cancel₀ c₀.scale_pos.ne']
  exact
    { base := c₀.base
      scale := 1
      scale_pos := zero_lt_one
      rot := Q₁
      fn := fn₁
      radius := c₀.scale * c₀.radius
      radius_pos := mul_pos c₀.scale_pos c₀.radius_pos
      height := c₀.scale * c₀.height
      height_pos := mul_pos c₀.scale_pos c₀.height_pos
      contDiff := hfn₁_cd
      fn_bound := fun ξ hξ ↦ by
        rw [abs_mul, abs_of_pos c₀.scale_pos]
        linarith [mul_lt_mul_of_pos_left (c₀.fn_bound _ (hlin_mem hξ)) c₀.scale_pos]
      minimal := fun ξ hξ ↦ by
        let y := c₀.scale⁻¹ • O ξ
        have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₀.radius := hlin_mem hξ
        let V : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun z ↦ c₀.rot (graphUpwardNormal c₀.fn (c₀.coord z))
        have hN0_cd : ContDiffOn ℝ 3 (graphUpwardNormal c₀.fn) (ball 0 c₀.radius) :=
          contDiffOn_graphUpwardNormal isOpen_ball (by simpa using c₀.contDiff)
        have hV_diff : DifferentiableAt ℝ V (c₀.map y) := by
          have hN_at : ContDiffAt ℝ 3 (graphUpwardNormal c₀.fn) (c₀.coord (c₀.map y)) := by
            rw [c₀.coord_map]; exact hN0_cd.contDiffAt (isOpen_ball.mem_nhds hy)
          exact (c₀.rot.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _
            (hN_at.comp _ (c₀.contDiff_coord.of_le (by simp)).contDiffAt)).differentiableAt
            (by norm_num)
        have hV_eq0 : ∀ᶠ y' in 𝓝 y,
            V (c₀.base + c₀.scale • c₀.rot (graphImmersion c₀.fn y')) =
              (1 : ℝ) • ((1 : ℝ) • c₀.rot (graphUpwardNormal c₀.fn y')) :=
          Eventually.of_forall fun y' ↦ by simp only [V, ← c₀.map_eq, c₀.coord_map, one_smul]
        have hV_eq1 : ∀ᶠ ξ' in 𝓝 ξ,
            V (c₀.base + (1 : ℝ) • Q₁ (graphImmersion fn₁ ξ')) =
              (1 : ℝ) • ((1 : ℝ) • Q₁ (graphUpwardNormal fn₁ ξ')) := by
          filter_upwards [isOpen_ball.mem_nhds hξ] with ξ' hξ'
          rw [hmap_pt ξ', hnorm_eq hξ']
          simp only [V, c₀.coord_map, one_smul]
        have hV_diff0 : DifferentiableAt ℝ V
            (c₀.base + c₀.scale • c₀.rot (graphImmersion c₀.fn y)) := by
          rw [← c₀.map_eq]; exact hV_diff
        have hV_diff1 : DifferentiableAt ℝ V
            (c₀.base + (1 : ℝ) • Q₁ (graphImmersion fn₁ ξ)) := by
          rw [hmap_pt ξ]; exact hV_diff
        have htr0 := trace_tangential_and_sq_of_normal_variation
          ((c₀.contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))
          c₀.scale_pos (by norm_num : (1 : ℝ) ^ 2 = 1) c₀.base c₀.rot
          (differentiableAt_const (1 : ℝ)) hV_diff0 hV_eq0
        have htr1 := trace_tangential_and_sq_of_normal_variation
          ((hfn₁_cd.contDiffAt (isOpen_ball.mem_nhds hξ)).of_le (by norm_num))
          zero_lt_one (by norm_num : (1 : ℝ) ^ 2 = 1) c₀.base Q₁
          (differentiableAt_const (1 : ℝ)) hV_diff1 hV_eq1
        have h1 := htr1.2.1
        have h0 := htr0.2.1
        have hz_eq : c₀.base + (1 : ℝ) • Q₁ (graphImmersion fn₁ ξ) =
            c₀.base + c₀.scale • c₀.rot (graphImmersion c₀.fn y) := by
          rw [hmap_pt ξ, c₀.map_eq]
        have hν_eq : (1 : ℝ) • Q₁ (graphUpwardNormal fn₁ ξ) =
            (1 : ℝ) • c₀.rot (graphUpwardNormal c₀.fn y) := by
          rw [one_smul, one_smul, hnorm_eq hξ]
        rw [hz_eq, hν_eq] at h1
        have hzero : -(1 * 1 / (1 : ℝ)) * graphMeanCurvature fn₁ ξ =
            -(1 * 1 / c₀.scale) * graphMeanCurvature c₀.fn y := h1.symm.trans h0
        rw [c₀.minimal y hy] at hzero
        linarith
      support_eq := by
        ext w
        change w ∈ perimeterSupport (⊤ : Opens _) S₁ ∩
            openCylinder (c₀.scale * c₀.radius) (c₀.scale * c₀.height) ↔ _
        rw [hS₁_eq, mem_inter_iff, mem_perimeterSupport_preimage_lie (liftInitLIE O)
          (liftInitLIE O).measurePreserving,
          mem_perimeterSupport_preimage_smul (inv_pos.mpr c₀.scale_pos), hcyl_iff,
          ← mem_inter_iff, c₀.support_eq]
        constructor
        · rintro ⟨y, hy, hwy⟩
          refine ⟨c₀.scale • O.symm y, ?_, ?_⟩
          · rw [mem_ball_zero_iff] at hy ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos c₀.scale_pos, O.symm.norm_map]
            exact mul_lt_mul_of_pos_left hy c₀.scale_pos
          · have hinv : w = (liftInitLIE O).symm (c₀.scale • graphImmersion c₀.fn y) := by
              rw [hwy, smul_smul, mul_inv_cancel₀ c₀.scale_pos.ne', one_smul,
                LinearIsometryEquiv.symm_apply_apply]
            rw [hinv]
            apply (liftInitLIE O).injective
            rw [LinearIsometryEquiv.apply_symm_apply, ← graphSplitCLE_eq_graphImmersion,
              liftInitLIE_graphSplitCLE, ← graphSplitCLE_eq_graphImmersion,
              ← map_smul (graphSplitCLE m)]
            congr 1
            ext
            · simp [map_smul]
            · simp [fn₁, map_smul, smul_smul, inv_mul_cancel₀ c₀.scale_pos.ne']
        · rintro ⟨ξ, hξ, rfl⟩
          refine ⟨c₀.scale⁻¹ • O ξ, hlin_mem hξ, ?_⟩
          rw [← graphSplitCLE_eq_graphImmersion, ← graphSplitCLE_eq_graphImmersion,
            liftInitLIE_graphSplitCLE, ← map_smul (graphSplitCLE m)]
          congr 1
          ext
          · simp
          · simp [fn₁, smul_eq_mul, inv_mul_cancel_left₀ c₀.scale_pos.ne']
      ae_subgraph := by
        let T : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
          fun w ↦ c₀.scale⁻¹ • liftInitLIE O w
        have hsub : (S₁ ∆ graphSubgraph fn₁) ∩
              openCylinder (c₀.scale * c₀.radius) (c₀.scale * c₀.height) =
            T ⁻¹' ((S₀ ∆ graphSubgraph c₀.fn) ∩ openCylinder c₀.radius c₀.height) := by
          ext w
          have hgs : w ∈ graphSubgraph fn₁ ↔ T w ∈ graphSubgraph c₀.fn := by
            simp only [mem_graphSubgraph_iff, T, PiLp.smul_apply, smul_eq_mul, liftInitLIE_last,
              map_smul, projInit_liftInitLIE, fn₁, inv_mul_lt_iff₀ c₀.scale_pos]
          simp only [mem_inter_iff, mem_preimage, mem_symmDiff, hcyl_iff, hgs]
          have hmemS : w ∈ S₁ ↔ T w ∈ S₀ := by
            rw [hS₁_eq]; rfl
          tauto
        change volume ((S₁ ∆ graphSubgraph fn₁) ∩
          openCylinder (c₀.scale * c₀.radius) (c₀.scale * c₀.height)) = 0
        rw [hsub]
        have hpre : T ⁻¹' ((S₀ ∆ graphSubgraph c₀.fn) ∩ openCylinder c₀.radius c₀.height) =
            (liftInitLIE O) ⁻¹' ((c₀.scale⁻¹ • ·) ⁻¹'
              ((S₀ ∆ graphSubgraph c₀.fn) ∩ openCylinder c₀.radius c₀.height)) := rfl
        rw [hpre]
        have h1 : volume ((c₀.scale⁻¹ • ·) ⁻¹'
            ((S₀ ∆ graphSubgraph c₀.fn) ∩ openCylinder c₀.radius c₀.height)) = 0 := by
          rw [Measure.addHaar_preimage_smul volume (inv_ne_zero c₀.scale_pos.ne'),
            c₀.ae_subgraph, mul_zero]
        exact (liftInitLIE O).measurePreserving.quasiMeasurePreserving.preimage_null h1 }

@[simp] lemma SmoothMinimalChart.unscaleRotate_scale {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (c₀.unscaleRotate O).scale = 1 := by
  rfl

@[simp] lemma SmoothMinimalChart.unscaleRotate_base {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (c₀.unscaleRotate O).base = c₀.base := by
  rfl

@[simp] lemma SmoothMinimalChart.unscaleRotate_rot {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (c₀.unscaleRotate O).rot = (liftInitLIE O).trans c₀.rot := by
  rfl

@[simp] lemma SmoothMinimalChart.unscaleRotate_fn {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    (c₀.unscaleRotate O).fn ξ = c₀.scale * c₀.fn (c₀.scale⁻¹ • O ξ) := by
  rfl

@[simp] lemma SmoothMinimalChart.unscaleRotate_map {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c₀ : SmoothMinimalChart C) (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    (c₀.unscaleRotate O).map ξ = c₀.map (c₀.scale⁻¹ • O ξ) := by
  rw [map_eq, unscaleRotate_base, unscaleRotate_scale, unscaleRotate_rot, one_smul, c₀.map_eq,
    ← map_smul c₀.rot]
  congr 1
  change c₀.rot (liftInitLIE O (graphImmersion (c₀.unscaleRotate O).fn ξ)) = _
  congr 1
  rw [← graphSplitCLE_eq_graphImmersion, liftInitLIE_graphSplitCLE,
    ← graphSplitCLE_eq_graphImmersion, ← map_smul (graphSplitCLE m)]
  congr 1
  ext
  · simp [smul_smul, mul_inv_cancel₀ c₀.scale_pos.ne']
  · simp [unscaleRotate_fn]

/-- **Pointwise conical Simons radial excess inequality in any `SmoothMinimalChart`**:
for a smooth minimal cone `C ⊂ ℝ^{m+1}` (`m ≥ 1`), any chart `c : SmoothMinimalChart C`, any
`y₀ ∈ ball 0 c.radius` with `z₀ := c.map y₀ ≠ 0`, and any `ε > 0`, letting
`f(y) = √(|A(c.map y)|² + ε²)`, we have
`2 ‖z₀‖⁻² |A(z₀)|² ≤ f(y₀) Δ_Σ f(y₀) + |A(z₀)|² f(y₀)²`. -/
theorem conical_simons_excess_in_chart (hm : 1 ≤ m)
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    (c : SmoothMinimalChart C) {y₀ : EuclideanSpace ℝ (Fin m)}
    (hy₀ : y₀ ∈ ball 0 c.radius) (hz₀ : c.map y₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    let z₀ := c.map y₀
    let f : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ √(smoothSecondFFNormSq C (c.map y) + ε ^ 2)
    2 * ‖z₀‖⁻¹ ^ 2 * smoothSecondFFNormSq C z₀ ≤
      f y₀ * (c.scale⁻¹ ^ 2 * graphLaplacian c.fn f y₀) +
        smoothSecondFFNormSq C z₀ * f y₀ ^ 2 := by
  intro z₀ f
  have hz₀_supp : z₀ ∈ perimeterSupport (⊤ : Opens _) C := by
    have h : z₀ ∈ perimeterSupport (⊤ : Opens _) C ∩ c.openDom := by
      rw [c.support_inter_openDom]; exact ⟨y₀, hy₀, rfl⟩
    exact h.1
  have hz₀_rb : z₀ ∈ reducedBoundary volume (⊤ : Opens _) C :=
    hC.mem_reducedBoundary_of_mem_perimeterSupport hz₀_supp hz₀
  obtain ⟨c₀, hc₀_base, hc₀_rot, hc₀_fn0, hc₀_grad0⟩ :=
    exists_smoothMinimalChart_centered_at_reducedBoundary hm hC.isMinimizer hz₀_rb
  have hlast_zero : (c₀.rot.symm z₀) (Fin.last m) = 0 := by
    have horth := hC.inner_self_outerNormal_eq_zero hz₀_supp hz₀
    rw [← hc₀_rot, ← c₀.rot.symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply,
      inner_eLast_right] at horth
    exact horth
  let w₀ : EuclideanSpace ℝ (Fin m) := projInit m (c₀.rot.symm z₀)
  have hw₀_split : graphSplitCLE m (w₀, 0) = c₀.rot.symm z₀ := by
    rw [← hlast_zero]; exact graphSplitCLE_projInit_last (c₀.rot.symm z₀)
  have hR₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hw₀_norm : ‖w₀‖ = ‖z₀‖ := by
    have h1 : ‖graphSplitCLE m (w₀, 0)‖ = ‖z₀‖ := by rw [hw₀_split, c₀.rot.symm.norm_map]
    have h2 : ‖graphSplitCLE m (w₀, 0)‖ ^ 2 = ‖w₀‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      simp [graphSplitCLE_castSucc, graphSplitCLE_last]
    nlinarith [norm_nonneg w₀, hR₀_pos]
  let i₀ : Fin m := ⟨0, hm⟩
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hw₀_unit : ‖‖z₀‖⁻¹ • w₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR₀_pos), hw₀_norm,
      inv_mul_cancel₀ hR₀_pos.ne']
  obtain ⟨O, hO⟩ := exists_linearIsometryEquiv_map_unit he₀_norm hw₀_unit
  let x₀ : EuclideanSpace ℝ (Fin m) := ‖z₀‖ • e₀
  have hOx₀ : O x₀ = w₀ := by
    rw [map_smul, hO, smul_smul, mul_inv_cancel₀ hR₀_pos.ne', one_smul]
  let c₁ := c₀.unscaleRotate O
  let Q₁ := c₁.rot
  have hQ₁_x₀ : Q₁ (graphSplitCLE m (x₀, 0)) = z₀ := by
    simp only [Q₁, c₁, SmoothMinimalChart.unscaleRotate_rot, LinearIsometryEquiv.trans_apply,
      liftInitLIE_graphSplitCLE, hOx₀, hw₀_split, LinearIsometryEquiv.apply_symm_apply]
  have hc₁_map0 : c₁.map 0 = z₀ := by
    rw [SmoothMinimalChart.unscaleRotate_map, map_zero, smul_zero, c₀.map_eq, hc₀_base]
    have hgi0 : graphImmersion c₀.fn 0 = 0 := by
      rw [← graphSplitCLE_eq_graphImmersion, hc₀_fn0]
      exact map_zero (graphSplitCLE m)
    rw [hgi0, map_zero, smul_zero, add_zero]
  have hc₁_grad0 : ∇ c₁.fn 0 = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin m)) ∈ ball 0 c₀.radius := by
      simp [c₀.radius_pos]
    have hfn0_d : DifferentiableAt ℝ c₀.fn 0 :=
      (c₀.contDiff.contDiffAt (isOpen_ball.mem_nhds h0_mem)).differentiableAt (by norm_num)
    let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
      c₀.scale⁻¹ • O.toContinuousLinearEquiv.toContinuousLinearMap
    have hfd : HasFDerivAt c₁.fn (c₀.scale • ((fderiv ℝ c₀.fn 0).comp L)) 0 := by
      have heq : c₁.fn = fun ξ ↦ c₀.scale * c₀.fn (L ξ) := funext fun ξ ↦ by
        simp [c₁, L]
      rw [heq]
      have hfn0_fd : HasFDerivAt c₀.fn (fderiv ℝ c₀.fn 0) (L 0) := by
        simpa [L] using hfn0_d.hasFDerivAt
      exact (hfn0_fd.comp (0 : EuclideanSpace ℝ (Fin m)) L.hasFDerivAt).const_mul c₀.scale
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ← inner_gradient_left, hc₀_grad0, inner_zero_left, smul_zero, inner_zero_left]
  -- Define the translated 1-homogeneous graph `v y := c₁.fn (y - x₀)` near `x₀`.
  let v : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ c₁.fn (y - x₀)
  have hQ₁_v : ∀ y : EuclideanSpace ℝ (Fin m), Q₁ (graphImmersion v y) = c₁.map (y - x₀) := by
    intro y
    rw [c₁.map_eq, SmoothMinimalChart.unscaleRotate_base, hc₀_base,
      SmoothMinimalChart.unscaleRotate_scale, one_smul, ← hQ₁_x₀, ← map_add]
    congr 1
    rw [← graphSplitCLE_eq_graphImmersion, ← graphSplitCLE_eq_graphImmersion,
      ← map_add (graphSplitCLE m)]
    congr 1
    ext <;> simp [v]
  have h0_ball1 : (0 : EuclideanSpace ℝ (Fin m)) ∈ ball 0 c₁.radius := by simp [c₁.radius_pos]
  have hv_cd : ContDiffAt ℝ 4 v x₀ := by
    have hsub : ContDiffAt ℝ 4 (fun y : EuclideanSpace ℝ (Fin m) ↦ y - x₀) x₀ :=
      contDiffAt_id.sub contDiffAt_const
    exact (c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds (by simpa using h0_ball1))).comp x₀ hsub
  have hv_grad_eq : ∀ y : EuclideanSpace ℝ (Fin m), ∇ v y = ∇ c₁.fn (y - x₀) := by
    intro y
    by_cases hd : DifferentiableAt ℝ c₁.fn (y - x₀)
    · have hfd : fderiv ℝ v y = fderiv ℝ c₁.fn (y - x₀) := by
        have hcomp : HasFDerivAt v (fderiv ℝ c₁.fn (y - x₀)) y := by
          simpa [v, Function.comp_def] using
            hd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
        exact hcomp.fderiv
      apply ext_inner_right ℝ; intro w
      rw [inner_gradient_left, inner_gradient_left, hfd]
    · have hnd : ¬ DifferentiableAt ℝ v y := fun h ↦ by
        have h' : DifferentiableAt ℝ v ((y - x₀) + x₀) := by simpa using h
        have hcomp : DifferentiableAt ℝ (v ∘ fun z ↦ z + x₀) (y - x₀) :=
          h'.comp (y - x₀) (differentiableAt_id.add_const x₀)
        have heq : (v ∘ fun z ↦ z + x₀) = c₁.fn := funext fun z ↦ by simp [v]
        rw [heq] at hcomp
        exact hd hcomp
      rw [gradient, gradient, fderiv_zero_of_not_differentiableAt hnd,
        fderiv_zero_of_not_differentiableAt hd]
  have hv_fderiv2_eq : ∀ y : EuclideanSpace ℝ (Fin m), y - x₀ ∈ ball 0 c₁.radius →
      fderiv ℝ (fderiv ℝ v) y = fderiv ℝ (fderiv ℝ c₁.fn) (y - x₀) := by
    intro y hy
    have hfd_eq : fderiv ℝ v =ᶠ[𝓝 y] fun y' ↦ fderiv ℝ c₁.fn (y' - x₀) := by
      have hopen : IsOpen {y' : EuclideanSpace ℝ (Fin m) | y' - x₀ ∈ ball 0 c₁.radius} :=
        isOpen_ball.preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds hy] with y' hy'
      have hd : DifferentiableAt ℝ c₁.fn (y' - x₀) :=
        (c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds hy')).differentiableAt (by norm_num)
      exact (hd.hasFDerivAt.comp y' ((hasFDerivAt_id y').sub_const x₀)).fderiv
    have hfd1_cd : DifferentiableAt ℝ (fderiv ℝ c₁.fn) (y - x₀) := by
      have h1 : ContDiffOn ℝ 1 (fderiv ℝ c₁.fn) (ball 0 c₁.radius) :=
        (c₁.contDiff.of_le (by norm_num)).fderiv_of_isOpen isOpen_ball
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      exact (h1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    rw [hfd_eq.fderiv_eq]
    exact (hfd1_cd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).fderiv
  have hv_hess_eq : ∀ y : EuclideanSpace ℝ (Fin m),
      y - x₀ ∈ ball 0 c₁.radius → graphHessianMatrix v y = graphHessianMatrix c₁.fn (y - x₀) := by
    intro y hy
    ext i j
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply, hv_fderiv2_eq y hy]
  have hv_grad0 : ∇ v x₀ = 0 := by rw [hv_grad_eq, sub_self, hc₁_grad0]
  have hv_H : ∀ᶠ y in 𝓝 x₀, graphMeanCurvature v y = 0 := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin m) | y - x₀ ∈ ball 0 c₁.radius} :=
      isOpen_ball.preimage (continuous_id.sub continuous_const)
    filter_upwards [hopen.mem_nhds (by simpa using h0_ball1)] with y hy
    have h1 := c₁.minimal (y - x₀) hy
    have hc1_cd : ContDiffAt ℝ 2 c₁.fn (y - x₀) :=
      (c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num)
    have hvy_cd : ContDiffAt ℝ 2 v y :=
      hc1_cd.comp y (contDiffAt_id.sub contDiffAt_const)
    rw [graphMeanCurvature_eq_sum hc1_cd] at h1
    rw [graphMeanCurvature_eq_sum hvy_cd]
    rw [graphAreaElement_apply] at h1
    rw [hv_grad_eq y, hv_fderiv2_eq y hy, graphAreaElement_apply, hv_grad_eq y]
    exact h1
  have hv_A2_eq : ∀ y : EuclideanSpace ℝ (Fin m), y - x₀ ∈ ball 0 c₁.radius →
      graphSecondFFNormSq v y = graphSecondFFNormSq c₁.fn (y - x₀) := by
    intro y hy
    rw [graphSecondFFNormSq_apply, graphSecondFFNormSq_apply, graphAreaElement_apply,
      graphAreaElement_apply, hv_grad_eq y, hv_hess_eq y hy]
  have hv_hom : ∀ᶠ p : ℝ × EuclideanSpace ℝ (Fin m) in 𝓝 ((1 : ℝ), x₀),
      v (p.1 • p.2) = p.1 * v p.2 := by
    have hcont_sub : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ p.2 - x₀) :=
      continuous_snd.sub continuous_const
    have hnhds_ball : {p : ℝ × EuclideanSpace ℝ (Fin m) | p.2 - x₀ ∈ ball 0 c₁.radius} ∈
        𝓝 ((1 : ℝ), x₀) :=
      (isOpen_ball.preimage hcont_sub).mem_nhds (by simpa using h0_ball1)
    have hcont_ray : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
        p.1 • c₁.map (p.2 - x₀)) ((1 : ℝ), x₀) :=
      continuousAt_fst.smul
        ((c₁.contDiffOn_map.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (by simpa using h0_ball1))).comp hcont_sub.continuousAt)
    have hnhds_dom : {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 • c₁.map (p.2 - x₀) ∈ c₁.openDom} ∈
        𝓝 ((1 : ℝ), x₀) :=
      hcont_ray.preimage_mem_nhds (c₁.isOpen_openDom.mem_nhds (by
        simpa [one_smul, sub_self] using c₁.map_mem_openDom h0_ball1))
    have hnhds_pos : {p : ℝ × EuclideanSpace ℝ (Fin m) | 0 < p.1} ∈ 𝓝 ((1 : ℝ), x₀) :=
      (isOpen_Ioi.preimage continuous_fst).mem_nhds zero_lt_one
    filter_upwards [hnhds_ball, hnhds_dom, hnhds_pos] with p hpb hpdom hpos
    have hmem_supp : c₁.map (p.2 - x₀) ∈ perimeterSupport (⊤ : Opens _) C := by
      have h : c₁.map (p.2 - x₀) ∈ perimeterSupport (⊤ : Opens _) C ∩ c₁.openDom := by
        rw [c₁.support_inter_openDom]; exact ⟨p.2 - x₀, hpb, rfl⟩
      exact h.1
    have hts : p.1 • c₁.map (p.2 - x₀) ∈ perimeterSupport (⊤ : Opens _) C :=
      (hC.smul_mem_perimeterSupport hpos).mpr hmem_supp
    have hmap_t := (c₁.map_coord_eq ⟨hts, hpdom⟩).2
    have hsim := congrArg c₁.simInv hmap_t
    rw [c₁.map_eq, ← c₁.sim_eq, c₁.simInv_sim] at hsim
    have hsim_rhs : c₁.simInv (p.1 • c₁.map (p.2 - x₀)) =
        graphSplitCLE m (p.1 • p.2 - x₀, p.1 * v p.2) := by
      rw [c₁.simInv_eq, SmoothMinimalChart.unscaleRotate_scale, inv_one, one_smul,
        SmoothMinimalChart.unscaleRotate_base, hc₀_base, ← hQ₁_v p.2, ← hQ₁_x₀, ← map_smul Q₁,
        ← map_sub Q₁, LinearIsometryEquiv.symm_apply_apply, ← graphSplitCLE_eq_graphImmersion,
        ← map_smul (graphSplitCLE m), ← map_sub (graphSplitCLE m)]
      congr 1
      ext <;> simp
    rw [hsim_rhs] at hsim
    have hhoriz := congrArg (projInit m) hsim
    rw [← graphSplitCLE_eq_graphImmersion, projInit_graphSplitCLE, projInit_graphSplitCLE] at hhoriz
    have hvert := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ w (Fin.last m)) hsim
    rw [← graphSplitCLE_eq_graphImmersion, graphSplitCLE_last, graphSplitCLE_last, hhoriz] at hvert
    exact hvert
  -- Apply `conical_simons_radial_excess_at_grad_zero` to `v` at `x₀`.
  have hsimons := conical_simons_radial_excess_at_grad_zero hR₀_pos hε hv_cd hv_H hv_grad0 hv_hom
  -- Transfer `Δ_g f_v(x₀)` to `c.scale⁻¹ ^ 2 * Δ_g f(y₀)` via `graphLaplacian_chart_eq`.
  let G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ √(c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn (c.coord z) + ε ^ 2)
  have hG_cd : ContDiffOn ℝ 2 G c.openDom := by
    have hinner : ContDiffOn ℝ 2
        (fun z ↦ c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn (c.coord z) + ε ^ 2) c.openDom := by
      have hA2 : ContDiffOn ℝ 2 (graphSecondFFNormSq c.fn) (ball 0 c.radius) :=
        contDiffOn_graphSecondFFNormSq isOpen_ball (by simpa using c.contDiff)
      exact (contDiffOn_const.mul (hA2.comp (c.contDiff_coord.of_le (by simp)).contDiffOn
        fun _ hz ↦ c.coord_mem_ball_of_mem_openDom hz)).add contDiffOn_const
    exact hinner.sqrt fun z hz ↦ by
      have hnn : 0 ≤ graphSecondFFNormSq c.fn (c.coord z) :=
        graphSecondFFNormSq_nonneg ((c.contDiff.contDiffAt
          (isOpen_ball.mem_nhds (c.coord_mem_ball_of_mem_openDom hz))).of_le (by norm_num))
      positivity
  have hlap_eq := graphLaplacian_chart_eq hm hC.isMinimizer.1 c c₁ c.isOpen_openDom hG_cd
    hy₀ h0_ball1 hc₁_map0.symm (c.map_mem_openDom hy₀)
  have hf_eq_Gc : (G ∘ c.map) =ᶠ[𝓝 y₀] f := by
    filter_upwards [isOpen_ball.mem_nhds hy₀] with y hy
    simp only [Function.comp_apply, G, f, c.coord_map,
      smoothSecondFFNormSq_chart_map hC.isMinimizer.1 c hy]
  have hlap_c : graphLaplacian c.fn (G ∘ c.map) y₀ = graphLaplacian c.fn f y₀ :=
    graphLaplacian_congr_of_eventuallyEq
      ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₀)).of_le (by norm_num))
      ((hG_cd.contDiffAt (c.isOpen_openDom.mem_nhds (c.map_mem_openDom hy₀))).comp y₀
        ((c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hy₀)).of_le (by norm_num)))
      (c.minimal y₀ hy₀) hf_eq_Gc
  let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun ξ ↦ √(graphSecondFFNormSq c₁.fn ξ + ε ^ 2)
  have hf₁_eq_Gc1 : (G ∘ c₁.map) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] f₁ := by
    have hnhds_dom : c₁.map ⁻¹' c.openDom ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)) :=
      (c₁.contDiffOn_map.continuousOn.continuousAt
        (isOpen_ball.mem_nhds h0_ball1)).preimage_mem_nhds
        (c.isOpen_openDom.mem_nhds (by rw [hc₁_map0]; exact c.map_mem_openDom hy₀))
    filter_upwards [isOpen_ball.mem_nhds h0_ball1, hnhds_dom] with ξ hξ hdom
    have hmem : c₁.map ξ ∈ perimeterSupport (⊤ : Opens _) C ∩ c₁.openDom := by
      rw [c₁.support_inter_openDom]; exact ⟨ξ, hξ, rfl⟩
    obtain ⟨hyb, hmap_eq⟩ := c.map_coord_eq ⟨hmem.1, hdom⟩
    have hA := chart_secondFFNormSq_eq hC.isMinimizer.1 c c₁ hyb hξ hmap_eq
    simp only [Function.comp_apply, G, f₁, hA, c₁, SmoothMinimalChart.unscaleRotate_scale,
      inv_one, one_pow, one_mul]
  have hlap_c1 : graphLaplacian c₁.fn (G ∘ c₁.map) 0 = graphLaplacian c₁.fn f₁ 0 :=
    graphLaplacian_congr_of_eventuallyEq
      ((c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds h0_ball1)).of_le (by norm_num))
      ((hG_cd.contDiffAt (c.isOpen_openDom.mem_nhds (by
        rw [hc₁_map0]; exact c.map_mem_openDom hy₀))).comp 0
        ((c₁.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds h0_ball1)).of_le (by norm_num)))
      (c₁.minimal 0 h0_ball1) hf₁_eq_Gc1
  let fv : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ √(graphSecondFFNormSq v y + ε ^ 2)
  have hfv_cd : ContDiffAt ℝ 2 fv x₀ := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ graphSecondFFNormSq v y + ε ^ 2) x₀ :=
      (contDiffAt_graphSecondFFNormSq hv_cd).add contDiffAt_const
    exact h1.sqrt (by
      have hnn := graphSecondFFNormSq_nonneg (hv_cd.of_le (by norm_num))
      positivity)
  have hf₁_cd : ContDiffAt ℝ 2 f₁ 0 := by
    have h1 : ContDiffAt ℝ 2 (fun ξ ↦ graphSecondFFNormSq c₁.fn ξ + ε ^ 2) 0 :=
      (contDiffAt_graphSecondFFNormSq (c₁.contDiff.contDiffAt
        (isOpen_ball.mem_nhds h0_ball1))).add contDiffAt_const
    exact h1.sqrt (by
      have hnn := graphSecondFFNormSq_nonneg
        ((c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds h0_ball1)).of_le (by norm_num))
      positivity)
  have hlap_v_eq_c1 : graphLaplacian v fv x₀ = graphLaplacian c₁.fn f₁ 0 := by
    rw [graphLaplacian_at_grad_zero (hv_cd.of_le (by norm_num)) hfv_cd hv_grad0,
      graphLaplacian_at_grad_zero ((c₁.contDiff.contDiffAt
        (isOpen_ball.mem_nhds h0_ball1)).of_le (by norm_num)) hf₁_cd hc₁_grad0]
    have hfv_eq : fv =ᶠ[𝓝 x₀] fun y ↦ f₁ (y - x₀) := by
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin m) | y - x₀ ∈ ball 0 c₁.radius} :=
        isOpen_ball.preimage (continuous_id.sub continuous_const)
      filter_upwards [hopen.mem_nhds (by simpa using h0_ball1)] with y hy
      simp only [fv, f₁, hv_A2_eq y hy]
    have hfd_eq : fderiv ℝ fv =ᶠ[𝓝 x₀] fun y ↦ fderiv ℝ f₁ (y - x₀) := by
      have hsub_cont : Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ y - x₀) :=
        continuous_id.sub continuous_const
      have hsub_tend : Tendsto (fun y : EuclideanSpace ℝ (Fin m) ↦ y - x₀) (𝓝 x₀) (𝓝 0) :=
        (hsub_cont.continuousAt (x := x₀)).tendsto.mono_right (by rw [sub_self])
      filter_upwards [hfv_eq.eventuallyEq_nhds,
        hsub_tend.eventually (hf₁_cd.eventually (by simp))] with y hy_eq hy_cd
      rw [hy_eq.fderiv_eq]
      have hd : DifferentiableAt ℝ f₁ (y - x₀) := hy_cd.differentiableAt (by norm_num)
      exact (hd.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)).fderiv
    have hfd1_d : DifferentiableAt ℝ (fderiv ℝ f₁) 0 :=
      (hf₁_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
    have hfd2 : fderiv ℝ (fderiv ℝ fv) x₀ = fderiv ℝ (fderiv ℝ f₁) 0 := by
      rw [hfd_eq.fderiv_eq]
      let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) := fun y ↦ y - x₀
      have hg_fd : HasFDerivAt g (ContinuousLinearMap.id ℝ _) x₀ :=
        (hasFDerivAt_id x₀).sub_const x₀
      have hfd1_at : HasFDerivAt (fderiv ℝ f₁) (fderiv ℝ (fderiv ℝ f₁) 0) (g x₀) := by
        simpa [g, sub_self] using hfd1_d.hasFDerivAt
      exact (hfd1_at.comp x₀ hg_fd).fderiv
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply, hfd2]
  have hA2_val : graphSecondFFNormSq v x₀ = smoothSecondFFNormSq C z₀ := by
    rw [hv_A2_eq x₀ (by simpa using h0_ball1), sub_self, ← hc₁_map0,
      smoothSecondFFNormSq_chart_map hC.isMinimizer.1 c₁ h0_ball1,
      SmoothMinimalChart.unscaleRotate_scale, inv_one, one_pow, one_mul]
  have hfv_val : fv x₀ = f y₀ := by simp only [fv, f, hA2_val, z₀]
  have hlap_final : graphLaplacian v fv x₀ = c.scale⁻¹ ^ 2 * graphLaplacian c.fn f y₀ := by
    rw [hlap_v_eq_c1, ← hlap_c1, ← hlap_c]
    have h1 := hlap_eq.symm
    simp only [c₁, SmoothMinimalChart.unscaleRotate_scale, inv_one, one_pow, one_mul] at h1
    exact h1
  change 2 * ‖z₀‖⁻¹ ^ 2 * graphSecondFFNormSq v x₀ ≤
      fv x₀ * graphLaplacian v fv x₀ + graphSecondFFNormSq v x₀ * fv x₀ ^ 2 at hsimons
  rwa [hA2_val, hfv_val, hlap_final] at hsimons

end ConicalSimonsExcess

end TauCeti
