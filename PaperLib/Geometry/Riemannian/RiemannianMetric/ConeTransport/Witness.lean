module

public import PaperLib.Geometry.RiemannianMetric.ConeTransport.BiLipAction

/-!
# Non-$C^1$ Bi-Lipschitz Witness for the Half-Density Action

Non-vacuity and strict-generality witness for `Manifold.OrientedBiLipDiffeo` and
`Manifold.coneAct` on $M = \mathbb{R}^2$: the piecewise-linear homeomorphism
$(x_0, x_1) \mapsto (\max(2 x_0, x_0), x_1)$ is orientation-preserving and globally
bi-Lipschitz, fails to be differentiable at $0$, and acts nontrivially on `MeasureTheory.ConeL2`
while preserving `MeasureTheory.conePushforwardMeasure` and `MeasureTheory.coneL2Dist`.

## Main declarations

- `Manifold.exists_nonC1_orientedBiLipDiffeo_coneAct_witness`
-/

public section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Matrix NNReal

noncomputable section

namespace Manifold

section Witness

/-- Non-vacuity and strict-generality witness on $M = \mathbb{R}^2$: the piecewise-linear map
$(x_0, x_1) \mapsto (\max(2 x_0, x_0), x_1)$ belongs to `Manifold.OrientedBiLipDiffeo` for the
standard orientation of $\mathbb{R}^2$, is **not** $C^1$ (not differentiable at $0$), and acts
nontrivially on `MeasureTheory.ConeL2` while preserving `conePushforwardMeasure` and
`coneL2Dist`. -/
theorem exists_nonC1_orientedBiLipDiffeo_coneAct_witness :
    let _ : RiemannianBundle
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      ⟨(riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 2))).toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ω)
    let o₂ : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
      TauCeti.Manifold.Orientation.model
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation (by simp)
    ∃ (γ : OrientedBiLipDiffeo o₂)
      (q : ConeL2 (N := ℝ)
        (TauCeti.riemannianVolume
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))),
      ¬ MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) γ (0 : EuclideanSpace ℝ (Fin 2)) ∧
      coneAct q γ ≠ q ∧
      conePushforwardMeasure (coneAct q γ) 0 = conePushforwardMeasure q 0 ∧
      coneL2Dist (1 / 2)
        (ConeL2.constVertex
          (TauCeti.riemannianVolume
            𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
        (coneAct q γ) =
        coneL2Dist (1 / 2)
          (ConeL2.constVertex
            (TauCeti.riemannianVolume
              𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
          q := by
  intro _ _ o₂
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let e₀ : E₂ := EuclideanSpace.single 0 (1 : ℝ)
  let f : E₂ → E₂ := fun x ↦ x + (max (2 * x 0) (x 0) - x 0) • e₀
  let g : E₂ → E₂ := fun y ↦ y + (min (y 0 / 2) (y 0) - y 0) • e₀
  have he0 : e₀ 0 = 1 := PiLp.single_eq_same 2 (β := fun _ ↦ ℝ) 0 1
  have he1 : e₀ 1 = 0 := PiLp.single_eq_of_ne 2 (β := fun _ ↦ ℝ) (by decide) 1
  have hf0 (x : E₂) : f x 0 = max (2 * x 0) (x 0) := by
    change x 0 + (max (2 * x 0) (x 0) - x 0) * e₀ 0 = _; rw [he0]; ring
  have hf1 (x : E₂) : f x 1 = x 1 := by
    change x 1 + (max (2 * x 0) (x 0) - x 0) * e₀ 1 = _; rw [he1]; ring
  have hg0 (y : E₂) : g y 0 = min (y 0 / 2) (y 0) := by
    change y 0 + (min (y 0 / 2) (y 0) - y 0) * e₀ 0 = _; rw [he0]; ring
  have hg1 (y : E₂) : g y 1 = y 1 := by
    change y 1 + (min (y 0 / 2) (y 0) - y 0) * e₀ 1 = _; rw [he1]; ring
  have hfg : LeftInverse g f := fun x ↦ by
    ext i; fin_cases i
    · change g (f x) 0 = x 0; rw [hg0, hf0]
      by_cases hx : 0 ≤ x 0
      · rw [max_eq_left (by linarith), mul_div_cancel_left₀ _ two_ne_zero,
          min_eq_left (by linarith)]
      · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    · change g (f x) 1 = x 1; rw [hg1, hf1]
  have hgf : RightInverse g f := fun y ↦ by
    ext i; fin_cases i
    · change f (g y) 0 = y 0; rw [hf0, hg0]
      by_cases hy : 0 ≤ y 0
      · rw [min_eq_left (by linarith), mul_div_cancel₀ _ two_ne_zero, max_eq_left (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · change f (g y) 1 = y 1; rw [hf1, hg1]
  have hshift_lip (u : ℝ → ℝ) {K : ℝ≥0} (hu : LipschitzWith K u) :
      LipschitzWith (1 + K + 1) (fun x : E₂ ↦ x + (u (x 0) - x 0) • e₀) := by
    have hp : LipschitzWith 1 (fun x : E₂ ↦ x 0) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply] using
          PiLp.norm_apply_le (x - y) 0
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hu' : |u (x 0) - u (y 0)| ≤ K * dist x y := by
      simpa [Real.dist_eq] using (hu.comp hp).dist_le_mul x y
    have hp' : |x 0 - y 0| ≤ 1 * dist x y := by simpa [Real.dist_eq] using hp.dist_le_mul x y
    rw [dist_eq_norm]
    calc ‖(x + (u (x 0) - x 0) • e₀) - (y + (u (y 0) - y 0) • e₀)‖
        = ‖(x - y) + ((u (x 0) - u (y 0)) - (x 0 - y 0)) • e₀‖ := by
          congr 1; ext i
          change (x i + (u (x 0) - x 0) * e₀ i) - (y i + (u (y 0) - y 0) * e₀ i) =
            (x i - y i) + ((u (x 0) - u (y 0)) - (x 0 - y 0)) * e₀ i; ring
      _ ≤ ‖x - y‖ + (|u (x 0) - u (y 0)| + |x 0 - y 0|) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
          exact abs_sub _ _
      _ ≤ ↑(1 + K + 1 : ℝ≥0) * dist x y := by rw [← dist_eq_norm]; push_cast; linarith
  have hf_lip : LipschitzWith 4 f := by
    have h2 : LipschitzWith 2 (fun t : ℝ ↦ max (2 * t) t) := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [NNReal.coe_ofNat, Real.dist_eq, Real.dist_eq]
      rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        linarith [abs_nonneg (s - t)]
      · rw [max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), ← mul_sub, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
    simpa [show (1 + 2 + 1 : ℝ≥0) = 4 by norm_num] using hshift_lip (fun t ↦ max (2 * t) t) h2
  have hg_lip : LipschitzWith 3 g := by
    have h1 : LipschitzWith 1 (fun t : ℝ ↦ min (t / 2) t) := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht
      · rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), min_eq_left (by linarith),
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_left (by linarith), min_eq_right (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_left (by linarith), min_eq_left (by linarith), ← sub_div, abs_div,
          abs_of_pos (two_pos : (0 : ℝ) < 2)]
        exact half_le_self (abs_nonneg _)
    simpa [show (1 + 1 + 1 : ℝ≥0) = 3 by norm_num] using hshift_lip (fun t ↦ min (t / 2) t) h1
  let hhomeo : E₂ ≃ₜ E₂ := ⟨⟨f, g, hfg, hgf⟩, hf_lip.continuous, hg_lip.continuous⟩
  let L₂ : E₂ ≃L[ℝ] E₂ :=
    { toLinearMap :=
        { toFun := fun x ↦ x + (x 0) • e₀
          map_add' := fun x y ↦ by
            ext i
            change (x i + y i) + (x 0 + y 0) * e₀ i = (x i + x 0 * e₀ i) + (y i + y 0 * e₀ i)
            ring
          map_smul' := fun c x ↦ by
            ext i; change (c * x i) + (c * x 0) * e₀ i = c * (x i + x 0 * e₀ i); ring }
      invFun := fun y ↦ y - (y 0 / 2) • e₀
      left_inv := fun x ↦ by
        ext i; fin_cases i
        · change (x 0 + x 0 * e₀ 0) - (x 0 + x 0 * e₀ 0) / 2 * e₀ 0 = x 0; rw [he0]; ring
        · change (x 1 + x 0 * e₀ 1) - (x 0 + x 0 * e₀ 0) / 2 * e₀ 1 = x 1
          rw [he0, he1]; ring
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · change (y 0 - y 0 / 2 * e₀ 0) + (y 0 - y 0 / 2 * e₀ 0) * e₀ 0 = y 0; rw [he0]; ring
        · change (y 1 - y 0 / 2 * e₀ 1) + (y 0 - y 0 / 2 * e₀ 0) * e₀ 1 = y 1
          rw [he0, he1]; ring
      continuous_toFun :=
        continuous_id.add ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.smul continuous_const)
      continuous_invFun := continuous_id.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.div_const 2).smul continuous_const) }
  have hL₂_det : LinearMap.det (L₂ : E₂ →ₗ[ℝ] E₂) = 2 := by
    let b₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b₂]
    have hM : LinearMap.toMatrix b₂ b₂ (L₂ : E₂ →ₗ[ℝ] E₂) = !![2, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [b₂, L₂, e₀, LinearMap.toMatrix_apply]
      norm_num
    rw [hM, Matrix.det_fin_two_of]; norm_num
  have hae_pres : ∀ᵐ x ∂TauCeti.riemannianVolume 𝓘(ℝ, E₂) E₂,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt o₂ o₂ hhomeo x := by
    let K₀ : Submodule ℝ E₂ :=
      LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) 0 : E₂ →L[ℝ] ℝ).toLinearMap
    have hK₀_ne : K₀ ≠ ⊤ := fun htop ↦ by
      have : e₀ ∈ K₀ := htop ▸ Submodule.mem_top
      have : e₀ 0 = 0 := this
      linarith [he0]
    have hnull_zero : TauCeti.riemannianVolume 𝓘(ℝ, E₂) E₂ {x : E₂ | x 0 = 0} = 0 := by
      rw [TauCeti.riemannianVolume_eq_zero_iff_image_of_subset (α := (0 : E₂))
        (by simp) (Module.finBasis ℝ E₂).addHaar]
      refine measure_mono_null (fun y ⟨x, hx, hy⟩ ↦ ?_)
        (Measure.addHaar_submodule (Module.finBasis ℝ E₂).addHaar K₀ hK₀_ne)
      rw [← hy]
      change (extChartAt 𝓘(ℝ, E₂) (0 : E₂) x) 0 = 0
      simpa using hx
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull_zero
    by_contra hx0; apply hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have heq : (hhomeo : E₂ → E₂) =ᶠ[𝓝 x] id := by
        filter_upwards [(isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
          continuous_const).mem_nhds hneg] with y hy
        ext i; fin_cases i
        · change f y 0 = y 0; rw [hf0, max_eq_right (by linarith [show y 0 < 0 from hy])]
        · change f y 1 = y 1; rw [hf1]
      exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_apply_eq_of_mfderiv_eq_id
        o₂ heq.eq_of_nhds (by rw [mfderiv_eq_fderiv, heq.fderiv_eq, fderiv_id]; rfl)
    · have heq : (hhomeo : E₂ → E₂) =ᶠ[𝓝 x] L₂ := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds hpos] with y hy
        ext i; fin_cases i
        · change f y 0 = y 0 + y 0 * e₀ 0
          rw [hf0, he0, max_eq_left (by linarith [show 0 < y 0 from hy])]; ring
        · change f y 1 = y 1 + y 0 * e₀ 1; rw [hf1, he1]; ring
      have hoL := TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos
        o₂ L₂ (by linarith [hL₂_det]) x
      obtain ⟨eL, heL, hoL'⟩ :=
        (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff o₂ o₂ L₂ x).1 hoL
      have hx_eq : hhomeo x = L₂ x := heq.eq_of_nhds
      rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff]
      refine ⟨eL, ?_, ?_⟩
      · rw [mfderiv_eq_fderiv, heq.fderiv_eq]; rw [mfderiv_eq_fderiv] at heL; exact heL
      · rw [hx_eq]; exact hoL'
  let γ : OrientedBiLipDiffeo o₂ :=
    { toHomeomorph := hhomeo
      locallyLipschitz_toFun := by
        rw [isLocallyLipschitz_def]
        refine ⟨hf_lip.continuous, fun _ ↦ ⟨4, univ, univ_mem, ?_⟩⟩
        simpa [writtenInExtChartAt, hhomeo] using hf_lip.lipschitzOnWith (s := univ)
      locallyLipschitz_invFun := by
        rw [isLocallyLipschitz_def]
        refine ⟨hg_lip.continuous, fun _ ↦ ⟨3, univ, univ_mem, ?_⟩⟩
        simpa [writtenInExtChartAt, hhomeo] using hg_lip.lipschitzOnWith (s := univ)
      ae_isOrientationPreservingAt := hae_pres }
  have hnot_diff : ¬ MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) γ (0 : E₂) := by
    rw [mdifferentiableAt_iff_differentiableAt]; intro hd
    have hd0 : DifferentiableAt ℝ (γ : E₂ → E₂) ((0 : ℝ) • e₀) := by simpa using hd
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ (γ (t • e₀)) 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt.comp (0 : ℝ)
        (hd0.comp (0 : ℝ) (differentiableAt_id.smul_const e₀))
    have hfn : (fun t : ℝ ↦ (γ (t • e₀)) 0) = fun t ↦ max (2 * t) t := by
      funext t; change f (t • e₀) 0 = _
      rw [hf0]; change max (2 * (t * e₀ 0)) (t * e₀ 0) = _
      rw [he0]; ring_nf
    rw [hfn] at hline
    have hd_pos : HasDerivWithinAt (fun t : ℝ ↦ max (2 * t) t) 2 (Ici 0) 0 := by
      refine HasDerivWithinAt.congr (f := fun t : ℝ ↦ 2 * id t) ?_ ?_ (by simp)
      · simpa only [mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).hasDerivWithinAt
      · intro t (ht : 0 ≤ t); exact max_eq_left (by linarith)
    have hd_neg : HasDerivWithinAt (fun t : ℝ ↦ max (2 * t) t) 1 (Iic 0) 0 := by
      refine HasDerivWithinAt.congr (f := id)
        (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt ?_ (by simp)
      intro t (ht : t ≤ 0); exact max_eq_right (by linarith)
    have h1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      hd_pos hline.hasDerivAt.hasDerivWithinAt
    have h2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _
      hd_neg hline.hasDerivAt.hasDerivWithinAt
    linarith [h1, h2]
  let q : ConeL2 (N := ℝ) (TauCeti.riemannianVolume 𝓘(ℝ, E₂) E₂) :=
    { toFun := fun x ↦
        have := Classical.propDecidable
        if x ∈ Metric.closedBall (0 : E₂) 1 then .ray 1 1 one_pos else .vertex
      measurable_toFun :=
        Measurable.ite measurableSet_closedBall measurable_const measurable_const
      integrable_rad_sq := by
        have hcomp : (fun x : E₂ ↦ (have := Classical.propDecidable
            if x ∈ Metric.closedBall (0 : E₂) 1
            then MetricCone.ray (1 : ℝ) 1 one_pos else .vertex).rad ^ 2) =
            (Metric.closedBall (0 : E₂) 1).indicator (fun _ ↦ (1 : ℝ)) := by
          funext x; by_cases hx : x ∈ Metric.closedBall (0 : E₂) 1 <;> simp [hx]
        rw [hcomp]
        exact (integrableOn_const (isCompact_closedBall (0 : E₂) 1).measure_lt_top.ne
          ).integrable_indicator measurableSet_closedBall }
  have hneq : coneAct q γ ≠ q := by
    intro heq
    let x₀ : E₂ := (1 / 4 : ℝ) • e₀
    have hx₀_ball : x₀ ∈ Metric.closedBall (0 : E₂) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]; norm_num
    have hγx₀ : γ x₀ = (1 / 2 : ℝ) • e₀ := by
      ext i; fin_cases i
      · change f x₀ 0 = (1 / 2 : ℝ) * e₀ 0
        rw [hf0]; change max (2 * ((1 / 4 : ℝ) * e₀ 0)) ((1 / 4 : ℝ) * e₀ 0) = _
        rw [he0]; norm_num
      · change f x₀ 1 = (1 / 2 : ℝ) * e₀ 1
        rw [hf1]; change (1 / 4 : ℝ) * e₀ 1 = _; rw [he1]; ring
    have hγx₀_ball : γ x₀ ∈ Metric.closedBall (0 : E₂) 1 := by
      rw [hγx₀, mem_closedBall_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg (by positivity)]; norm_num
    have heq_nhds : (γ : E₂ → E₂) =ᶠ[𝓝 x₀] L₂ := by
      have hx₀_pos : 0 < x₀ 0 := by change 0 < (1 / 4 : ℝ) * e₀ 0; rw [he0]; norm_num
      filter_upwards [(isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).mem_nhds hx₀_pos] with y hy
      ext i; fin_cases i
      · change f y 0 = y 0 + y 0 * e₀ 0
        rw [hf0, he0, max_eq_left (by linarith [show 0 < y 0 from hy])]; ring
      · change f y 1 = y 1 + y 0 * e₀ 1; rw [hf1, he1]; ring
    have hJ : γ.jacobian x₀ = 2 := by
      let b₀ : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E₂) x₀) :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x₀).symm.toLinearEquiv
      have hb₀ : Orthonormal ℝ b₀ := by
        rw [orthonormal_iff_ite]; intro i j
        have hi : b₀ i = (NormedSpace.fromTangentSpace x₀).symm
            (EuclideanSpace.basisFun (Fin 2) ℝ i) := rfl
        have hj : b₀ j = (NormedSpace.fromTangentSpace x₀).symm
            (EuclideanSpace.basisFun (Fin 2) ℝ j) := rfl
        rw [hi, hj]
        change (riemannianMetricVectorSpace E₂).inner x₀
            ((NormedSpace.fromTangentSpace x₀).symm (EuclideanSpace.basisFun (Fin 2) ℝ i))
            ((NormedSpace.fromTangentSpace x₀).symm (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
        change inner ℝ (EuclideanSpace.basisFun (Fin 2) ℝ i)
            (EuclideanSpace.basisFun (Fin 2) ℝ j) = _
        exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal i j
      let e₀_onb : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, E₂) x₀) :=
        b₀.toOrthonormalBasis hb₀
      have hsq : γ.jacobian x₀ ^ 2 = 2 ^ 2 := by
        rw [γ.jacobian_eq_normDet_of_boundaryless x₀, mfderiv_eq_fderiv, heq_nhds.fderiv_eq,
          L₂.fderiv]
        let D : TangentSpace 𝓘(ℝ, E₂) x₀ →ₗ[ℝ] TangentSpace 𝓘(ℝ, E₂) (γ x₀) :=
          ((NormedSpace.fromTangentSpace (γ x₀)).symm.toContinuousLinearMap ∘L
            (L₂ : E₂ →L[ℝ] E₂) ∘L
            (NormedSpace.fromTangentSpace x₀).toContinuousLinearMap).toLinearMap
        change D.normDet ^ 2 = 2 ^ 2
        have hnd := LinearMap.normDet_sq_eq_det_gram D e₀_onb
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hnd
        rw [hnd]
        let B₂ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        have hgram : Matrix.gram ℝ (fun i ↦ D (e₀_onb i)) =
            (LinearMap.toMatrix B₂ B₂ (L₂ : E₂ →ₗ[ℝ] E₂))ᵀ *
            (LinearMap.toMatrix B₂ B₂ (L₂ : E₂ →ₗ[ℝ] E₂)) := by
          ext i j
          simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
            LinearMap.toMatrix_apply]
          have he (k : Fin 2) : e₀_onb k = B₂ k := by dsimp [e₀_onb, b₀, B₂]; rfl
          simp only [he]
          change (riemannianMetricVectorSpace E₂).inner (γ x₀) (L₂ (B₂ i)) (L₂ (B₂ j)) =
            ∑ x : Fin 2, (B₂.repr (L₂ (B₂ i))) x * (B₂.repr (L₂ (B₂ j))) x
          change inner ℝ (L₂ (B₂ i)) (L₂ (B₂ j)) = _
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, B₂, EuclideanSpace.basisFun_repr]; ring
        rw [hgram, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix B₂, hL₂_det]
        ring
      exact (sq_eq_sq₀ (γ.jacobian_nonneg x₀) (by norm_num)).1 hsq
    have hrad := congrArg (fun p : ConeL2 (N := ℝ) _ ↦ (p x₀).rad ^ 2) heq
    simp only [coneAct_rad_sq, hJ] at hrad
    have hq₁ : (q x₀).rad = 1 := by simp [q, hx₀_ball]
    have hq₂ : (q (γ x₀)).rad = 1 := by simp [q, hγx₀_ball]
    rw [hq₁, hq₂] at hrad; norm_num at hrad
  refine ⟨γ, q, hnot_diff, hneq, conePushforwardMeasure_coneAct q γ 0, ?_⟩
  simpa using coneL2Dist_coneAct_right (1 / 2)
    (ConeL2.constVertex (TauCeti.riemannianVolume 𝓘(ℝ, E₂) E₂)) q γ

end Witness

end Manifold

end
