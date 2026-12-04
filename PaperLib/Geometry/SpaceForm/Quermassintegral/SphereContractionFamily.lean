module

public import PaperLib.Geometry.SpaceForm.Quermassintegral.SphereContraction

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import PaperLib.Geometry.Convex.RadialArea
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Smooth Contraction Family, Curvature Bounds, and Positivity of Volume & Area in $\mathbb{S}^{n+1}$

For a smooth strictly convex spherical domain $K_1 \subset \mathcal{H}(e_{\mathrm{last}}) \subset
\mathbb{S}^{n+1}$, this module proves under standard Lean axioms:
1. Uniform upper bound on the principal curvatures `spherePrincipalCurvatures K₀ p i` over the
   compact boundary `frontier K₀` (`SpaceForm.exists_upper_bound_spherePrincipalCurvatures`).
2. That the projective gnomonic contraction family
   $K_t = \mathrm{sphereProjectiveContract}(1 - t, y_0)(K_1)$ ($t \in [0, 1)$) forms a smooth
   1-parameter spherical family (`SpaceForm.isSmoothSphereFamily_sphereProjectiveContract`)
   satisfying the interior and complement continuity conditions at every $t_0 \in [0, 1)$.
3. Geodesic convexity of hemisphere-contained polar-dual bodies
   (`SpaceForm.isSphereConvex_of_hemisphere_dual_hemisphere`) and strict positivity of spherical
   volume (`SpaceForm.sphereVol_pos_of_nonempty_interior`) and surface area
   (`SpaceForm.sphereArea_pos_of_hemisphere`).

## Main declarations

* `SpaceForm.exists_upper_bound_spherePrincipalCurvatures`: uniform principal curvature upper bound
  on compact smooth spherical boundaries.
* `SpaceForm.isSmoothSphereFamily_sphereProjectiveContract`: `IsSmoothSphereFamily` and setwise
  continuity for projective gnomonic contractions on `Ico 0 1`.
* `SpaceForm.isSphereConvex_of_hemisphere_dual_hemisphere`: spherical convexity from double-dual
  identity and hemisphere containment.
* `SpaceForm.sphereVol_pos_of_nonempty_interior`, `SpaceForm.sphereArea_pos_of_hemisphere`:
  positivity of spherical volume and surface area under standard Lean axioms.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Topology

namespace SpaceForm

/-! ### 1. Uniform Upper Bound on Spherical Principal Curvatures -/

private lemma fderiv_snd_clm_comp_f {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E}
    (hφ : ContDiffAt ℝ 2 φ 0) (ℓ : E →L[ℝ] ℝ) (v w : V) :
    fderiv ℝ (fderiv ℝ (ℓ ∘ φ)) 0 v w = ℓ (fderiv ℝ (fderiv ℝ φ) 0 v w) := by
  have h1 : fderiv ℝ (ℓ ∘ φ) =ᶠ[𝓝 (0 : V)] fun y ↦ ℓ.comp (fderiv ℝ φ y) :=
    (hφ.eventually (by simp)).mono fun y hy ↦
      (ℓ.hasFDerivAt.comp y (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    ((hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by simp)).hasFDerivAt.differentiableAt
  have hcomp := ((ContinuousLinearMap.compL ℝ V E ℝ ℓ).hasFDerivAt.comp 0 hd.hasFDerivAt).fderiv
  have hfun : (fun y ↦ ℓ.comp (fderiv ℝ φ y)) =
      (ContinuousLinearMap.compL ℝ V E ℝ ℓ) ∘ fderiv ℝ φ := rfl
  rw [h1.fderiv_eq, hfun, hcomp, ContinuousLinearMap.comp_apply]; rfl

private lemma fderiv_comp_snd_shift_f {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : V → E} {y₀ : V}
    (hφ : ContDiffAt ℝ 2 φ y₀) (M : V →L[ℝ] V) (v w : V) :
    fderiv ℝ (fderiv ℝ (fun z ↦ φ (y₀ + M z))) 0 v w =
      fderiv ℝ (fderiv ℝ φ) y₀ (M v) (M w) := by
  let g : V → V := fun z ↦ y₀ + M z
  have hg_has : ∀ z, HasFDerivAt g M z := fun z ↦
    ((hasFDerivAt_const y₀ z).add (M.hasFDerivAt (x := z))).congr_fderiv (by simp)
  have hg_cont : Continuous g := continuous_const.add M.continuous
  have hg0 : g 0 = y₀ := by simp [g]
  have h1 : fderiv ℝ (φ ∘ g) =ᶠ[𝓝 (0 : V)] fun z ↦ (fderiv ℝ φ (g z)).comp M := by
    have hφ_ev : ∀ᶠ u in 𝓝 (g 0), DifferentiableAt ℝ φ u := by
      rw [hg0]; exact (hφ.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by simp)
    filter_upwards [hg_cont.continuousAt.eventually hφ_ev] with z hz
    exact (hz.hasFDerivAt.comp z (hg_has z)).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ φ) (g 0) := by
    rw [hg0]
    exact (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)
  let postM : (V →L[ℝ] E) →L[ℝ] (V →L[ℝ] E) := (ContinuousLinearMap.compL ℝ V V E).flip M
  have hchain : HasFDerivAt (postM ∘ fderiv ℝ φ ∘ g)
      (postM.comp ((fderiv ℝ (fderiv ℝ φ) y₀).comp M)) 0 := by
    have hstep := hd2.hasFDerivAt.comp 0 (hg_has 0)
    rw [hg0] at hstep
    exact postM.hasFDerivAt.comp 0 hstep
  have hfun : (fun z ↦ (fderiv ℝ φ (g z)).comp M) = postM ∘ fderiv ℝ φ ∘ g := rfl
  change fderiv ℝ (fderiv ℝ (φ ∘ g)) 0 v w = _
  rw [h1.fderiv_eq, hfun, hchain.fderiv]; rfl

private lemma norm_cs_unit_f {n : ℕ} {a b : EuclideanSpace ℝ (Fin (n + 2))}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (s : ℝ) :
    ‖Real.cos s • a + Real.sin s • b‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [one_pow, @norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      hab, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
      ha, hb, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _)

private lemma chart_at_shifted_pt {n : ℕ} {K : Set (SphereAmbient n)}
    {p₀ q : SphereAmbient n} {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K p₀ φ₀ ν₀)
    {ρ C₂ : ℝ} (_hρ : 0 < ρ)
    (hsub_r₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      Metric.ball 0 hc₀.choose)
    (hC₂_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ₀) y‖ ≤ C₂)
    (hlower : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ φ₀ y v‖)
    {y₀' : EuclideanSpace ℝ (Fin n)} (hy₀' : y₀' ∈ Metric.ball 0 ρ)
    (hq_val : (q.val : EuclideanSpace ℝ (Fin (n + 2))) = φ₀ y₀')
    (i : Fin n) :
    spherePrincipalCurvatures K q i ≤ 4 * C₂ := by
  let r₀ := hc₀.choose
  have hr₀ : 0 < r₀ := hc₀.choose_spec.1
  rcases hc₀.choose_spec.2 with ⟨δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d,
    hprop₀, hIso₀, huniq₀, hmem₀⟩
  let r_sh : ℝ := ρ - ‖y₀'‖
  have hr_sh : 0 < r_sh := sub_pos.mpr (mem_ball_zero_iff.mp hy₀')
  have hsh_sub_ρ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_sh,
      y₀' + z ∈ Metric.ball 0 ρ := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz ⊢
    have hadd : ‖y₀'‖ + ‖z‖ < ‖y₀'‖ + r_sh := add_lt_add_right hz ‖y₀'‖ |>.trans_eq (by ring)
    calc ‖y₀' + z‖ ≤ ‖y₀'‖ + ‖z‖ := norm_add_le _ _
      _ < ‖y₀'‖ + r_sh := hadd
      _ = ρ := add_sub_cancel _ _
  have hsh_sub_r₀ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_sh,
      y₀' + z ∈ Metric.ball 0 r₀ := fun z hz ↦
    hsub_r₀ (Metric.ball_subset_closedBall (hsh_sub_ρ z hz))
  let ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := fun z ↦ φ₀ (y₀' + z)
  let N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := fun z ↦ ν₀ (y₀' + z)
  have hψ0 : ψ 0 = (q.val : EuclideanSpace ℝ (Fin (n + 2))) := by simp [ψ, hq_val]
  have hadd_cont : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ y₀' + z) :=
    contDiff_const.add contDiff_id
  have hψd : ContDiffOn ℝ ⊤ ψ (Metric.ball 0 r_sh) :=
    hφ₀d.comp hadd_cont.contDiffOn hsh_sub_r₀
  have hNd : ContDiffOn ℝ ⊤ N (Metric.ball 0 r_sh) :=
    hν₀d.comp hadd_cont.contDiffOn hsh_sub_r₀
  have hfderiv_ψ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_sh,
      fderiv ℝ ψ z = fderiv ℝ φ₀ (y₀' + z) :=
    fun z hz ↦ by
      have hd : DifferentiableAt ℝ φ₀ (y₀' + z) :=
        (hφ₀d.contDiffAt (isOpen_ball.mem_nhds (hsh_sub_r₀ z hz))).differentiableAt (by simp)
      have hsh : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ y₀' + w)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
        ((hasFDerivAt_const y₀' z).add (hasFDerivAt_id z)).congr_fderiv
          (ContinuousLinearMap.ext fun v ↦ by simp)
      exact (hd.hasFDerivAt.comp z hsh).fderiv.trans (by simp)
  have hunit : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_sh,
      ‖ψ z‖ = 1 ∧ ‖N z‖ = 1 ∧ ⟪ψ z, N z⟫ = 0 ∧ ∀ v, ⟪fderiv ℝ ψ z v, N z⟫ = 0 := fun z hz ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hprop₀ (y₀' + z) (hsh_sub_r₀ z hz)
    exact ⟨h1, h2, h3, fun v ↦ by rw [hfderiv_ψ z hz]; exact h4 v⟩
  have hinj_ψ : Injective (fderiv ℝ ψ 0) := by
    rw [hfderiv_ψ 0 (Metric.mem_ball_self hr_sh), add_zero]
    intro u w huw
    have h0 : ‖fderiv ℝ φ₀ y₀' (u - w)‖ = 0 := by rw [map_sub, huw, sub_self, norm_zero]
    have hle := hlower y₀' hy₀' (u - w)
    rw [h0] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [norm_nonneg (u - w)]))
  have hmem_ψ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r_sh, ∀ s ∈ Ioo (-δ₀) δ₀,
      ∀ x : SphereAmbient n,
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos s • ψ z + Real.sin s • N z →
      (x ∈ K ↔ s ≤ 0) :=
    fun z hz s hs x hx ↦ (hmem₀ (y₀' + z) (hsh_sub_r₀ z hz) s hs x hx).2
  obtain ⟨M, hM, hchart⟩ := isSphereBoundaryChart_of_immersion_exists_linearEquiv
    hr_sh hδ₀ hψ0 hψd hNd hunit hinj_ψ hmem_ψ
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := ψ ∘ M
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2)) := N ∘ M
  have hφ_cd2 : ContDiffAt ℝ 2 φ 0 := by
    have hψM0 : ContDiffAt ℝ ⊤ ψ (M 0) := by
      rw [map_zero]; exact hψd.contDiffAt (Metric.ball_mem_nhds 0 hr_sh)
    exact (ContDiffAt.comp (g := ψ) (f := fun v : EuclideanSpace ℝ (Fin n) ↦ M v) 0
      hψM0 M.contDiff.contDiffAt).of_le (by simp)
  have hφ_Iso : ∀ v w, ⟪fderiv ℝ φ 0 v, fderiv ℝ φ 0 w⟫ = ⟪v, w⟫ := fun v w ↦ by
    have hd : DifferentiableAt ℝ ψ (M 0) := by
      rw [map_zero]
      exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr_sh)).differentiableAt (by simp)
    have hcomp : fderiv ℝ φ 0 = (fderiv ℝ ψ (M 0)).comp
        (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      (hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, map_zero]
    exact hM v w
  have hSymm : (TauCeti.shapeOperator φ 0 (-ν 0)).IsSymmetric :=
    isSymmetric_shapeOperator_of_orthonormal hφ_cd2 hφ_Iso (ν 0)
  rw [spherePrincipalCurvatures_eq_of_isSphereBoundaryChart hchart hSymm]
  refine eigenvalues_le_of_quad_le hSymm (fun v ↦ ?_) i
  have hinj_φ : Injective (fderiv ℝ φ 0) := fun u w huw ↦ by
    have h0 : ⟪u - w, u - w⟫ = 0 := by
      rw [← hφ_Iso (u - w) (u - w), map_sub, huw, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hν_orth : -ν 0 ∈ (fderiv ℝ φ 0).rangeᗮ := by
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩
    rw [inner_neg_right, neg_eq_zero]
    have hd : DifferentiableAt ℝ ψ (M 0) := by
      rw [map_zero]
      exact (hψd.contDiffAt (Metric.ball_mem_nhds 0 hr_sh)).differentiableAt (by simp)
    have hcomp : (fderiv ℝ φ 0) u = (fderiv ℝ ψ (M 0)) (M u) :=
      congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) ↦ F u)
        ((hd.hasFDerivAt.comp 0 M.hasFDerivAt).fderiv)
    rw [ContinuousLinearMap.coe_coe, hcomp, map_zero]
    simp only [ν, comp_apply, map_zero]
    exact (hunit 0 (Metric.mem_ball_self hr_sh)).2.2.2 (M u)
  let ℓ : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ := innerSL ℝ (-ν 0)
  have hφ₀_cd2 : ContDiffAt ℝ 2 φ₀ y₀' :=
    (hφ₀d.contDiffAt (isOpen_ball.mem_nhds (hsub_r₀ (Metric.ball_subset_closedBall hy₀')))).of_le
      (by simp)
  have hquad : ⟪TauCeti.shapeOperator φ 0 (-ν 0) v, v⟫ =
      ⟪-ν 0, fderiv ℝ (fderiv ℝ φ₀) y₀' (M v) (M v)⟫ := by
    rw [← hφ_Iso, TauCeti.inner_fderiv_shapeOperator_apply hinj_φ,
      TauCeti.inner_secondFundamentalForm_apply_of_mem_orthogonal hν_orth]
    change ℓ (fderiv ℝ (fderiv ℝ φ) 0 v v) = _
    rw [← fderiv_snd_clm_comp_f hφ_cd2 ℓ v v]
    change fderiv ℝ (fderiv ℝ (ℓ ∘ (fun z ↦ φ₀ (y₀' + M z)))) 0 v v = _
    have hcomp_cd : ContDiffAt ℝ 2 (fun z ↦ φ₀ (y₀' + M z)) 0 :=
      ContDiffAt.comp (g := φ₀) (f := fun z : EuclideanSpace ℝ (Fin n) ↦ y₀' + M z) 0
        (by simpa [map_zero] using hφ₀_cd2) (contDiff_const.add M.contDiff).contDiffAt
    have hshift : fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (y₀' + M z))) 0 v v =
        fderiv ℝ (fderiv ℝ φ₀) y₀' (M v) (M v) := by
      simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe] using
        fderiv_comp_snd_shift_f hφ₀_cd2
          (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) v v
    rw [fderiv_snd_clm_comp_f hcomp_cd ℓ v v]
    change ℓ (fderiv ℝ (fderiv ℝ (fun z ↦ φ₀ (y₀' + M z))) 0 v v) = _
    rw [hshift]; rfl
  have hMv_norm : ‖M v‖ ≤ 2 * ‖v‖ := by
    have h1 := hlower y₀' hy₀' (M v)
    have h2 : ‖fderiv ℝ φ₀ y₀' (M v)‖ = ‖v‖ := by
      have hψ0_eq : fderiv ℝ ψ 0 = fderiv ℝ φ₀ y₀' := by
        simpa [add_zero] using hfderiv_ψ 0 (Metric.mem_ball_self hr_sh)
      rw [← hψ0_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hM v v]
    linarith
  have hν0_norm : ‖-ν 0‖ = 1 := by
    simp only [norm_neg, ν, comp_apply, map_zero]
    exact (hunit 0 (Metric.mem_ball_self hr_sh)).2.1
  rw [hquad]
  calc ⟪-ν 0, fderiv ℝ (fderiv ℝ φ₀) y₀' (M v) (M v)⟫
      ≤ ‖-ν 0‖ * ‖fderiv ℝ (fderiv ℝ φ₀) y₀' (M v) (M v)‖ := real_inner_le_norm _ _
    _ = ‖fderiv ℝ (fderiv ℝ φ₀) y₀' (M v) (M v)‖ := by rw [hν0_norm, one_mul]
    _ ≤ ‖fderiv ℝ (fderiv ℝ φ₀) y₀' (M v)‖ * ‖M v‖ := (fderiv ℝ (fderiv ℝ φ₀) y₀' (M v)).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ φ₀) y₀'‖ * ‖M v‖) * ‖M v‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ φ₀) y₀').le_opNorm _) (norm_nonneg _)
    _ ≤ (C₂ * (2 * ‖v‖)) * (2 * ‖v‖) := by
        have hC₂_nn : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂_bound y₀' hy₀')
        exact mul_le_mul (mul_le_mul (hC₂_bound y₀' hy₀') hMv_norm (norm_nonneg _) hC₂_nn)
          hMv_norm (norm_nonneg _) (by positivity)
    _ = (4 * C₂) * ‖v‖ ^ 2 := by ring

private lemma local_curv_upper_bound_of_chart {n : ℕ} {K : Set (SphereAmbient n)}
    {p₀ : SphereAmbient n} {φ₀ ν₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 2))}
    (hc₀ : IsSphereBoundaryChart K p₀ φ₀ ν₀) :
    ∃ W : Set (SphereAmbient n), IsOpen W ∧ p₀ ∈ W ∧ ∃ B > 0,
      ∀ q ∈ W ∩ frontier K, ∀ i, spherePrincipalCurvatures K q i ≤ B := by
  let r₀ := hc₀.choose
  have hr₀ : 0 < r₀ := hc₀.choose_spec.1
  rcases hc₀.choose_spec.2 with ⟨δ₀, hδ₀, U₀, hU₀_open, hp₀_U₀, hφ₀0, hφ₀d, hν₀d,
    hprop₀, hIso₀, _, hmem₀⟩
  have hfd_cont : ContinuousAt (fderiv ℝ φ₀) 0 :=
    (((hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt
  obtain ⟨r₁, hr₁, hr₁_norm⟩ := Metric.continuousAt_iff.mp hfd_cont (1 / 2) (by norm_num)
  let ρ : ℝ := min (r₀ / 2) (r₁ / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr₀) (half_pos hr₁)
  have hsub_r₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ Metric.ball 0 r₀ :=
    Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hsub_r₁ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ Metric.ball 0 r₁ :=
    Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₁))
  have hfd2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ₀)) (Metric.closedBall 0 ρ) := fun y hy ↦ by
    have hy1 : ContDiffAt ℝ 2 φ₀ y :=
      (hφ₀d.contDiffAt (isOpen_ball.mem_nhds (hsub_r₀ hy))).of_le (by simp)
    have hy2 : ContDiffAt ℝ (1 : ℕ∞) (fderiv ℝ φ₀) y :=
      hy1.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact ((hy2.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt (n := 0)).continuousWithinAt
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).image_of_continuousOn
      (continuous_norm.comp_continuousOn hfd2_cont)).isBounded.exists_pos_norm_le
  have hC₂_bound : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ‖fderiv ℝ (fderiv ℝ φ₀) y‖ ≤ C₂ := fun y hy ↦ by
    have h := hC₂ _ ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
    change ‖‖fderiv ℝ (fderiv ℝ φ₀) y‖‖ ≤ C₂ at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have hlower : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      ∀ v : EuclideanSpace ℝ (Fin n), (1 / 2 : ℝ) * ‖v‖ ≤ ‖fderiv ℝ φ₀ y v‖ := by
    intro y hy v
    have hy1 : dist y 0 < r₁ := mem_ball.mp (hsub_r₁ (Metric.ball_subset_closedBall hy))
    have hdiff_lt : ‖fderiv ℝ φ₀ y - fderiv ℝ φ₀ 0‖ < 1 / 2 := by
      simpa [dist_eq_norm] using hr₁_norm hy1
    have h0_norm : ‖fderiv ℝ φ₀ 0 v‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, hIso₀ v v]
    have htri : ‖fderiv ℝ φ₀ 0 v‖ - ‖(fderiv ℝ φ₀ y - fderiv ℝ φ₀ 0) v‖ ≤ ‖fderiv ℝ φ₀ y v‖ := by
      have h := norm_sub_norm_le (fderiv ℝ φ₀ 0 v) ((fderiv ℝ φ₀ 0 - fderiv ℝ φ₀ y) v)
      have heq : fderiv ℝ φ₀ 0 v - (fderiv ℝ φ₀ 0 - fderiv ℝ φ₀ y) v = fderiv ℝ φ₀ y v := by
        simp
      have hrev : ‖(fderiv ℝ φ₀ 0 - fderiv ℝ φ₀ y) v‖ =
          ‖(fderiv ℝ φ₀ y - fderiv ℝ φ₀ 0) v‖ := by
        rw [← neg_sub (fderiv ℝ φ₀ y) (fderiv ℝ φ₀ 0), neg_apply, norm_neg]
      rw [heq, hrev] at h; exact h
    have hop : ‖(fderiv ℝ φ₀ y - fderiv ℝ φ₀ 0) v‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
      ((fderiv ℝ φ₀ y - fderiv ℝ φ₀ 0).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hdiff_lt.le (norm_nonneg v))
    linarith
  let δ₁ : ℝ := min δ₀ (Real.pi / 4)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by positivity)
  let Φ : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin (n + 2)) :=
    fun q ↦ q.2 • (Real.cos q.1.2 • φ₀ q.1.1 + Real.sin q.1.2 • ν₀ q.1.1)
  let a₀ : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ := ((0, 0), 1)
  have hφ_cd0 : ContDiffAt ℝ ⊤ φ₀ 0 := hφ₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)
  have hν_cd0 : ContDiffAt ℝ ⊤ ν₀ 0 := hν₀d.contDiffAt (Metric.ball_mem_nhds 0 hr₀)
  have hΦ_cd : ContDiffAt ℝ ⊤ Φ a₀ := by
    have hc1 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.2) a₀ :=
      contDiffAt_snd
    have hc2 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.cos q.1.2) a₀ :=
      Real.contDiff_cos.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc3 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ φ₀ q.1.1) a₀ :=
      hφ_cd0.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    have hc4 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.sin q.1.2) a₀ :=
      Real.contDiff_sin.contDiffAt.comp a₀ (contDiffAt_snd.comp a₀ contDiffAt_fst)
    have hc5 : ContDiffAt ℝ ⊤ (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ ν₀ q.1.1) a₀ :=
      hν_cd0.comp a₀ (contDiffAt_fst.comp a₀ contDiffAt_fst)
    exact hc1.smul ((hc2.smul hc3).add (hc4.smul hc5))
  let π11 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π12 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ)
  let π2 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n) × ℝ) ℝ
  let DΦ_lin : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    (fderiv ℝ φ₀ 0).comp π11 + π12.smulRight (ν₀ 0) + π2.smulRight (φ₀ 0)
  have hΦ_deriv : HasFDerivAt Φ DΦ_lin a₀ := by
    have hq2 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.2) π2 a₀ :=
      π2.hasFDerivAt
    have hq11 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.1.1) π11 a₀ :=
      π11.hasFDerivAt
    have hq12 : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.1.2) π12 a₀ :=
      π12.hasFDerivAt
    have hcos : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.cos q.1.2)
        (0 : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] ℝ) a₀ := by
      have h := (Real.hasDerivAt_cos (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.sin_zero, neg_zero, zero_smul] at h; exact h
    have hsin : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ Real.sin q.1.2)
        π12 a₀ := by
      have h := (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt a₀ hq12
      rw [Real.cos_zero, one_smul] at h; exact h
    have hφ_d : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ φ₀ q.1.1)
        ((fderiv ℝ φ₀ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := φ₀) (f := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.1.1) a₀
        ((hφ_cd0.differentiableAt (by simp)).hasFDerivAt) hq11
    have hν_d : HasFDerivAt (fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ ν₀ q.1.1)
        ((fderiv ℝ ν₀ 0).comp π11) a₀ :=
      HasFDerivAt.comp (g := ν₀) (f := fun q : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ ↦ q.1.1) a₀
        ((hν_cd0.differentiableAt (by simp)).hasFDerivAt) hq11
    refine (hq2.smul ((hcos.smul hφ_d).add (hsin.smul hν_d))).congr_fderiv
      (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp [DΦ_lin, π11, π12, π2, a₀, Real.cos_zero, Real.sin_zero]
  have hpr0 := hprop₀ 0 (Metric.mem_ball_self hr₀)
  have hφ0_orth : ∀ v, ⟪φ₀ 0, fderiv ℝ φ₀ 0 v⟫ = 0 := fun v ↦ by
    have hconst : (fun y ↦ ‖φ₀ y‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀) fun y hy ↦ by
        dsimp only; rw [(hprop₀ y hy).1, one_pow]
    have h0 : fderiv ℝ (fun y ↦ ‖φ₀ y‖ ^ 2) 0 = 0 := by rw [hconst.fderiv_eq]; simp
    have hd := ((hφ_cd0.differentiableAt (by simp)).hasFDerivAt.norm_sq).fderiv.symm.trans h0
    have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) hd
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith
  have hDΦ_inj : Injective DΦ_lin := by
    intro q₁ q₂ hq
    have hsub : DΦ_lin (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    set dq := q₁ - q₂
    have hdq_eq : fderiv ℝ φ₀ 0 dq.1.1 + dq.1.2 • ν₀ 0 + dq.2 • φ₀ 0 = 0 := hsub
    have h1 : dq.2 = 0 := by
      have h := congrArg (inner ℝ (φ₀ 0)) hdq_eq
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right, hφ0_orth,
        hpr0.2.2.1, real_inner_self_eq_norm_sq, hpr0.1, one_pow, mul_zero, mul_one, zero_add] at h
      exact h
    have h2 : dq.1.2 = 0 := by
      have h := congrArg (fun w ↦ ⟪w, ν₀ 0⟫) hdq_eq
      simp only [inner_add_left, inner_smul_left, inner_zero_left, hpr0.2.2.2, hpr0.2.1,
        real_inner_self_eq_norm_sq, one_pow, hpr0.2.2.1, starRingEnd_apply, star_trivial,
        mul_zero, mul_one, zero_add, add_zero] at h
      exact h
    have h3 : dq.1.1 = 0 := by
      rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hdq_eq
      have h0 : ⟪dq.1.1, dq.1.1⟫ = 0 := by rw [← hIso₀, hdq_eq, inner_zero_left]
      exact inner_self_eq_zero.mp h0
    exact sub_eq_zero.mp (Prod.ext (Prod.ext h3 h2) h1)
  have hdim_eq : Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) := by
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  let DΦ_equiv : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    (LinearEquiv.ofBijective DΦ_lin.toLinearMap
      ⟨hDΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hDΦ_inj⟩).toContinuousLinearEquiv
  have hΦ_deriv' : HasFDerivAt Φ
      (DΦ_equiv : ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) a₀ :=
    hΦ_deriv
  let Ψ : EuclideanSpace ℝ (Fin (n + 2)) → ((EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) :=
    ContDiffAt.localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΦa0 : Φ a₀ = (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) := by
    simp [Φ, a₀, Real.cos_zero, Real.sin_zero, hφ₀0]
  have hΨ_cd : ContDiffAt ℝ ⊤ Ψ (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) := by
    rw [← hΦa0]; exact ContDiffAt.to_localInverse hΦ_cd hΦ_deriv' (by simp)
  have hΨ_p0 : Ψ (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) = a₀ := by
    rw [← hΦa0]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_left_inverse.self_of_nhds
  have hΨ_right : ∀ᶠ z in 𝓝 (p₀.val : EuclideanSpace ℝ (Fin (n + 2))), Φ (Ψ z) = z := by
    rw [← hΦa0]
    exact (hΦ_cd.hasStrictFDerivAt hΦ_deriv' (by simp)).eventually_right_inverse
  have hΨ_cd_ev : ∀ᶠ z in 𝓝 (p₀.val : EuclideanSpace ℝ (Fin (n + 2))), ContDiffAt ℝ ⊤ Ψ z :=
    hΨ_cd.eventually (by simp)
  have hΨ_in : ∀ᶠ z in 𝓝 (p₀.val : EuclideanSpace ℝ (Fin (n + 2))),
      (Ψ z).1.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧
      (Ψ z).1.2 ∈ Ioo (-δ₁) δ₁ ∧ 0 < (Ψ z).2 := by
    have hopen_tgt : IsOpen ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ×ˢ Ioo (-δ₁) δ₁) ×ˢ
        Ioi (0 : ℝ)) := (isOpen_ball.prod isOpen_Ioo).prod isOpen_Ioi
    have ha0_mem : a₀ ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ρ ×ˢ Ioo (-δ₁) δ₁) ×ˢ
        Ioi (0 : ℝ) := ⟨⟨Metric.mem_ball_self hρ, neg_lt_zero.mpr hδ₁, hδ₁⟩, zero_lt_one⟩
    filter_upwards [hΨ_cd.continuousAt.preimage_mem_nhds
      (hopen_tgt.mem_nhds (hΨ_p0.symm ▸ ha0_mem))] with z hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  obtain ⟨εW, hεW, hεW_prop⟩ :=
    Metric.eventually_nhds_iff.mp (hΨ_right.and (hΨ_cd_ev.and hΨ_in))
  let W : Set (SphereAmbient n) :=
    U₀ ∩ {x | dist (x.val : EuclideanSpace ℝ (Fin (n + 2)))
      (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW}
  have hW_open : IsOpen W := hU₀_open.inter
    (isOpen_lt ((continuous_sphereSpace_val (n + 1) 1).dist continuous_const) continuous_const)
  have hp₀_W : p₀ ∈ W := ⟨hp₀_U₀, by simp [hεW]⟩
  have hx_mem_iff : ∀ x : SphereAmbient n,
      dist (x.val : EuclideanSpace ℝ (Fin (n + 2)))
        (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW →
      (x.val : EuclideanSpace ℝ (Fin (n + 2))) = Real.cos (Ψ x.val).1.2 • φ₀ (Ψ x.val).1.1 +
        Real.sin (Ψ x.val).1.2 • ν₀ (Ψ x.val).1.1 ∧
      (x ∈ K ↔ (Ψ x.val).1.2 ≤ 0) := fun x hx_dist ↦ by
    obtain ⟨hΦΨx, _, hyx_ρ, hsx_δ₁, hτx_pos⟩ := hεW_prop hx_dist
    have hyx_r₀ : (Ψ x.val).1.1 ∈ Metric.ball 0 r₀ :=
      hsub_r₀ (Metric.ball_subset_closedBall hyx_ρ)
    have hsx_δ₀ : (Ψ x.val).1.2 ∈ Ioo (-δ₀) δ₀ :=
      ⟨(neg_le_neg (min_le_left δ₀ (Real.pi / 4))).trans_lt hsx_δ₁.1,
        hsx_δ₁.2.trans_le (min_le_left δ₀ (Real.pi / 4))⟩
    have hpr_yx := hprop₀ (Ψ x.val).1.1 hyx_r₀
    have hnc := norm_cs_unit_f hpr_yx.1 hpr_yx.2.1 hpr_yx.2.2.1 (Ψ x.val).1.2
    have hn1 : ‖Φ (Ψ x.val)‖ = 1 := by rw [hΦΨx, x.norm_val]
    change ‖(Ψ x.val).2 • (Real.cos (Ψ x.val).1.2 • φ₀ (Ψ x.val).1.1 +
      Real.sin (Ψ x.val).1.2 • ν₀ (Ψ x.val).1.1)‖ = 1 at hn1
    rw [norm_smul, Real.norm_of_nonneg hτx_pos.le, hnc, mul_one] at hn1
    have hval_eq : (x.val : EuclideanSpace ℝ (Fin (n + 2))) =
        Real.cos (Ψ x.val).1.2 • φ₀ (Ψ x.val).1.1 +
        Real.sin (Ψ x.val).1.2 • ν₀ (Ψ x.val).1.1 := by
      have h1 := hΦΨx.symm
      change (x.val : EuclideanSpace ℝ (Fin (n + 2))) =
        (Ψ x.val).2 • (Real.cos (Ψ x.val).1.2 • φ₀ (Ψ x.val).1.1 +
          Real.sin (Ψ x.val).1.2 • ν₀ (Ψ x.val).1.1) at h1
      rwa [hn1, one_smul] at h1
    exact ⟨hval_eq, (hmem₀ (Ψ x.val).1.1 hyx_r₀ (Ψ x.val).1.2 hsx_δ₀ x hval_eq).2⟩
  refine ⟨W, hW_open, hp₀_W, 4 * C₂ + 1, by positivity, ?_⟩
  intro q ⟨⟨_, hq_dist⟩, hq_fr⟩ i
  obtain ⟨_, _, hyq_ρ, _, _⟩ := hεW_prop hq_dist
  obtain ⟨hq_eq, _⟩ := hx_mem_iff q hq_dist
  have hs_zero : (Ψ q.val).1.2 = 0 := by
    by_contra hs_ne
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_pos
    · apply hq_fr.2
      let U_in : Set (SphereAmbient n) :=
        {x | dist (x.val : EuclideanSpace ℝ (Fin (n + 2)))
          (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW ∧ (Ψ x.val).1.2 < 0}
      have hU_open : IsOpen U_in := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
        have h1 : ∀ᶠ z in 𝓝 x, dist (z.val : EuclideanSpace ℝ (Fin (n + 2)))
            (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW :=
          ((continuous_sphereSpace_val (n + 1) 1).dist
            continuous_const).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx.1)
        have hΨ_cont_x : ContinuousAt Ψ (x.val : EuclideanSpace ℝ (Fin (n + 2))) :=
          (hεW_prop hx.1).2.1.continuousAt
        have hcomp_cont : ContinuousAt
            (fun z : SphereAmbient n ↦ Ψ (z.val : EuclideanSpace ℝ (Fin (n + 2)))) x :=
          ContinuousAt.comp (g := Ψ)
            (f := fun z : SphereAmbient n ↦ (z.val : EuclideanSpace ℝ (Fin (n + 2))))
            hΨ_cont_x (continuous_sphereSpace_val (n + 1) 1).continuousAt
        have h2 : ∀ᶠ z in 𝓝 x, (Ψ z.val).1.2 < 0 :=
          ((continuous_snd.comp continuous_fst).continuousAt.comp hcomp_cont).preimage_mem_nhds
            (isOpen_Iio.mem_nhds hx.2)
        filter_upwards [h1, h2] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      have hU_sub : U_in ⊆ K := fun x hx ↦ (hx_mem_iff x hx.1).2.mpr hx.2.le
      exact interior_maximal hU_sub hU_open ⟨hq_dist, hs_neg⟩
    · let U_out : Set (SphereAmbient n) :=
        {x | dist (x.val : EuclideanSpace ℝ (Fin (n + 2)))
          (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW ∧ 0 < (Ψ x.val).1.2}
      have hU_open : IsOpen U_out := isOpen_iff_mem_nhds.mpr fun x hx ↦ by
        have h1 : ∀ᶠ z in 𝓝 x, dist (z.val : EuclideanSpace ℝ (Fin (n + 2)))
            (p₀.val : EuclideanSpace ℝ (Fin (n + 2))) < εW :=
          ((continuous_sphereSpace_val (n + 1) 1).dist
            continuous_const).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hx.1)
        have hΨ_cont_x : ContinuousAt Ψ (x.val : EuclideanSpace ℝ (Fin (n + 2))) :=
          (hεW_prop hx.1).2.1.continuousAt
        have hcomp_cont : ContinuousAt
            (fun z : SphereAmbient n ↦ Ψ (z.val : EuclideanSpace ℝ (Fin (n + 2)))) x :=
          ContinuousAt.comp (g := Ψ)
            (f := fun z : SphereAmbient n ↦ (z.val : EuclideanSpace ℝ (Fin (n + 2))))
            hΨ_cont_x (continuous_sphereSpace_val (n + 1) 1).continuousAt
        have h2 : ∀ᶠ z in 𝓝 x, 0 < (Ψ z.val).1.2 :=
          ((continuous_snd.comp continuous_fst).continuousAt.comp hcomp_cont).preimage_mem_nhds
            (isOpen_Ioi.mem_nhds hx.2)
        filter_upwards [h1, h2] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      have hdisj : Disjoint U_out K := Set.disjoint_left.mpr fun x hx hxK ↦
        not_le_of_gt hx.2 ((hx_mem_iff x hx.1).2.mp hxK)
      have hq_not_cl : q ∉ closure K := fun hcl ↦
        (mem_closure_iff.mp hcl U_out hU_open ⟨hq_dist, hs_pos⟩).elim fun x ⟨hxU, hxK⟩ ↦
          Set.disjoint_left.mp hdisj hxU hxK
      exact hq_not_cl hq_fr.1
  have hq_φ : (q.val : EuclideanSpace ℝ (Fin (n + 2))) = φ₀ (Ψ q.val).1.1 := by
    conv_lhs => rw [hq_eq]
    rw [hs_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  exact (chart_at_shifted_pt hc₀ hρ hsub_r₀ hC₂_bound hlower hyq_ρ hq_φ i).trans (by linarith)

/-- Uniform upper bound on the principal curvatures `spherePrincipalCurvatures K₀ p i` over the
compact boundary `frontier K₀` of a smooth spherical domain. -/
theorem exists_upper_bound_spherePrincipalCurvatures {n : ℕ} {K₀ : Set (SphereAmbient n)}
    (hK₀ : IsSmoothSphereDomain K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ frontier K₀, ∀ i, spherePrincipalCurvatures K₀ p i ≤ C := by
  have hfr_cpt : IsCompact (frontier K₀) := isClosed_frontier.isCompact
  have hcov : ∀ p : frontier K₀, ∃ (W : Set (SphereAmbient n)) (B : ℝ),
      IsOpen W ∧ p.1 ∈ W ∧ 0 < B ∧
      ∀ q ∈ W ∩ frontier K₀, ∀ i, spherePrincipalCurvatures K₀ q i ≤ B := fun ⟨p, hp⟩ ↦ by
    obtain ⟨φ₀, ν₀, hc₀⟩ := hK₀.2.2 p hp
    obtain ⟨W, hW, hpW, B, hB, hbound⟩ := local_curv_upper_bound_of_chart hc₀
    exact ⟨W, B, hW, hpW, hB, hbound⟩
  choose W B hW_open hpW hB_pos hB_bound using hcov
  obtain ⟨t, ht_sub⟩ := hfr_cpt.elim_finite_subcover W (fun p ↦ hW_open p)
    fun q hq ↦ Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hpW ⟨q, hq⟩⟩
  refine ⟨1 + ∑ p ∈ t, B p, by
      have : 0 ≤ ∑ p ∈ t, B p := Finset.sum_nonneg fun p _ ↦ (hB_pos p).le
      linarith,
    fun q hq i ↦ ?_⟩
  obtain ⟨p, hpt, hqW⟩ := Set.mem_iUnion₂.mp (ht_sub hq)
  have h1 := hB_bound p q ⟨hqW, hq⟩ i
  have h2 : B p ≤ ∑ p' ∈ t, B p' := Finset.single_le_sum (fun p' _ ↦ (hB_pos p').le) hpt
  linarith

/-! ### 2. `IsSmoothSphereFamily` for Projective Gnomonic Contraction -/

private lemma sphereProjectiveContract_comp_mul {n : ℕ} {a b : ℝ}
    (y₀ : EuclideanAmbient n) {x : SphereAmbient n}
    (hx : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    sphereProjectiveContract a y₀ (sphereProjectiveContract b y₀ x) =
      sphereProjectiveContract (a * b) y₀ x := by
  have hx1 := sphereProjectiveContract_mem_hemisphere b y₀ hx
  have hx2 := sphereProjectiveContract_mem_hemisphere a y₀ hx1
  have hx3 := sphereProjectiveContract_mem_hemisphere (a * b) y₀ hx
  have h2 : 0 < ⟪((sphereProjectiveContract a y₀ (sphereProjectiveContract b y₀ x)).val :
      EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    rwa [sphereOpenHemisphere_def, mem_ofPred_eq] at hx2
  have h3 : 0 < ⟪((sphereProjectiveContract (a * b) y₀ x).val :
      EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    rwa [sphereOpenHemisphere_def, mem_ofPred_eq] at hx3
  calc sphereProjectiveContract a y₀ (sphereProjectiveContract b y₀ x)
      = sphereGnomonicNorthInv
          (sphereGnomonicNorth
            (sphereProjectiveContract a y₀ (sphereProjectiveContract b y₀ x))) :=
        (sphereGnomonicNorthInv_gnomonic h2).symm
    _ = sphereGnomonicNorthInv
          (sphereGnomonicNorth (sphereProjectiveContract (a * b) y₀ x)) := by
        congr 1
        rw [sphereGnomonicNorth_sphereProjectiveContract a y₀ hx1,
          sphereGnomonicNorth_sphereProjectiveContract b y₀ hx,
          sphereGnomonicNorth_sphereProjectiveContract (a * b) y₀ hx,
          smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        congr 2; ring
    _ = sphereProjectiveContract (a * b) y₀ x := sphereGnomonicNorthInv_gnomonic h3

/-- For any smooth strictly convex domain `K₁ ⊆ sphereOpenHemisphere northPole` and `y₀ ∈ ℝ^{n+1}`,
the projective contraction family `K t := sphereProjectiveContract (1 - t) y₀ '' K₁` on `Ico 0 1`
satisfies `IsSmoothSphereFamily (Ico 0 1) t₀ K X` and the interior/complement setwise continuity
at every `t₀ ∈ Ico 0 1`. -/
theorem isSmoothSphereFamily_sphereProjectiveContract {n : ℕ}
    {K₁ : Set (SphereAmbient n)} (hK₁ : IsSphereStrictConvex K₁)
    (hK₁_hemi : K₁ ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n))
    (y₀ : EuclideanAmbient n) {t₀ : ℝ} (ht₀ : t₀ ∈ Ico (0 : ℝ) 1) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)),
      IsSmoothSphereFamily (Ico 0 1) t₀
        (fun t ↦ sphereProjectiveContract (1 - t) y₀ '' K₁) X ∧
      (∀ x ∈ interior (sphereProjectiveContract (1 - t₀) y₀ '' K₁),
        ∀ᶠ t in 𝓝[Ico 0 1] t₀, x ∈ sphereProjectiveContract (1 - t) y₀ '' K₁) ∧
      (∀ x ∈ (sphereProjectiveContract (1 - t₀) y₀ '' K₁)ᶜ,
        ∀ᶠ t in 𝓝[Ico 0 1] t₀, x ∉ sphereProjectiveContract (1 - t) y₀ '' K₁) := by
  let H := sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)
  let K : ℝ → Set (SphereAmbient n) := fun t ↦ sphereProjectiveContract (1 - t) y₀ '' K₁
  have hs₀_pos : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  let X : ℝ → EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) := fun t v ↦
    sphereNormalizeVec (sphereGnomonicContractLin ((1 - t) / (1 - t₀)) y₀ v)
  have hK_hemi : ∀ t ∈ Ico (0 : ℝ) 1, K t ⊆ H := fun t _ ↦ by
    rintro _ ⟨x, hx, rfl⟩
    exact sphereProjectiveContract_mem_hemisphere _ y₀ (hK₁_hemi hx)
  have hK_strict : ∀ t ∈ Ico (0 : ℝ) 1, IsSphereStrictConvex (K t) := fun t ht ↦
    isSphereStrictConvex_image_sphereProjectiveContract (sub_pos.mpr ht.2) (by linarith [ht.1])
      y₀ hK₁ hK₁_hemi
  have hKt_from_t₀ : ∀ t ∈ Ico (0 : ℝ) 1,
      K t = sphereProjectiveContract ((1 - t) / (1 - t₀)) y₀ '' K t₀ := fun t _ ↦ by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨sphereProjectiveContract (1 - t₀) y₀ x, ⟨x, hx, rfl⟩, ?_⟩
      rw [sphereProjectiveContract_comp_mul y₀ (hK₁_hemi hx),
        div_mul_cancel₀ _ hs₀_pos.ne']
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [sphereProjectiveContract_comp_mul y₀ (hK₁_hemi hx),
        div_mul_cancel₀ _ hs₀_pos.ne']
      exact ⟨x, hx, rfl⟩
  have hXt₀ : ∀ p ∈ frontier (K t₀), X t₀ p.val = p.val := fun p _ ↦ by
    dsimp only [X]
    rw [div_self hs₀_pos.ne']
    have hlin : sphereGnomonicContractLin 1 y₀ p.val = p.val := by
      ext i; refine Fin.lastCases ?_ ?_ i
      · simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last]
      · intro j; simp [sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
          Fin.snoc_castSucc]
    rw [hlin, sphereNormalizeVec_of_norm_one p.norm_val]
  let bd (t : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 2))) :=
    (fun x : SphereAmbient n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2)))) '' frontier (K t)
  have hbij : ∀ t ∈ Ico (0 : ℝ) 1, BijOn (X t) (bd t₀) (bd t) := fun t ht ↦ by
    have hst_pos : 0 < (1 - t) / (1 - t₀) := div_pos (sub_pos.mpr ht.2) hs₀_pos
    have hfr_eq : frontier (K t) =
        sphereProjectiveContract ((1 - t) / (1 - t₀)) y₀ '' frontier (K t₀) := by
      rw [hKt_from_t₀ t ht]
      exact frontier_image_sphereProjectiveContract hst_pos.ne' y₀
        (hK_strict t₀ ht₀).1.1 (hK_hemi t₀ ht₀)
    have hp_hemi : ∀ p ∈ frontier (K t₀), p ∈ H := fun p hp ↦
      hK_hemi t₀ ht₀ ((hK_strict t₀ ht₀).1.1.isClosed.closure_eq ▸ hp.1)
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      dsimp only [bd]
      rw [hfr_eq]
      refine ⟨sphereProjectiveContract ((1 - t) / (1 - t₀)) y₀ p, ⟨p, hp, rfl⟩, ?_⟩
      exact (coe_sphereProjectiveContract_of_mem_hemisphere ((1 - t) / (1 - t₀)) y₀
        (hp_hemi p hp))
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
      have hc1 := coe_sphereProjectiveContract_of_mem_hemisphere ((1 - t) / (1 - t₀)) y₀
        (hp_hemi p₁ hp₁)
      have hc2 := coe_sphereProjectiveContract_of_mem_hemisphere ((1 - t) / (1 - t₀)) y₀
        (hp_hemi p₂ hp₂)
      have hsp : sphereProjectiveContract ((1 - t) / (1 - t₀)) y₀ p₁ =
          sphereProjectiveContract ((1 - t) / (1 - t₀)) y₀ p₂ :=
        SphereSpace.ext (Subtype.ext (hc1.trans (heq.trans hc2.symm)))
      have hp12 : p₁ = p₂ := by
        rw [← sphereProjectiveContract_inv hst_pos.ne' y₀ (hp_hemi p₁ hp₁),
          ← sphereProjectiveContract_inv hst_pos.ne' y₀ (hp_hemi p₂ hp₂), hsp]
      rw [hp12]
    · rintro _ ⟨q, hq, rfl⟩
      rw [hfr_eq] at hq
      rcases hq with ⟨p, hp, rfl⟩
      exact ⟨p.val, ⟨p, hp, rfl⟩,
        (coe_sphereProjectiveContract_of_mem_hemisphere _ y₀ (hp_hemi p hp)).symm⟩
  have hX_cd : ∀ t ∈ Ico (0 : ℝ) 1, ∀ p ∈ frontier (K t₀),
      ContDiffAt ℝ ⊤ (Function.uncurry X) (t, p.val) := fun t _ p hp ↦ by
    have hp_h : p ∈ H := hK_hemi t₀ ht₀ ((hK_strict t₀ ht₀).1.1.isClosed.closure_eq ▸ hp.1)
    have hp_last : 0 < (p.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
      dsimp only [H] at hp_h
      rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right] at hp_h
      simpa using hp_h
    let F : ℝ × EuclideanSpace ℝ (Fin (n + 2)) → EuclideanSpace ℝ (Fin (n + 2)) :=
      fun q ↦ sphereGnomonicContractLin ((1 - q.1) / (1 - t₀)) y₀ q.2
    have hF_ne : F (t, (p.val : EuclideanSpace ℝ (Fin (n + 2)))) ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ w (Fin.last (n + 1))) h0
      simp only [F, sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last,
        PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
        zero_add, PiLp.zero_apply] at h1
      exact hp_last.ne' h1
    have hF_eq : F = fun q : ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
        ((1 - q.1) / (1 - t₀)) • sphereEquatorialLift (projFirstS q.2) +
          ((1 - (1 - q.1) / (1 - t₀)) * q.2 (Fin.last (n + 1))) • sphereEquatorialLift y₀ +
          q.2 (Fin.last (n + 1)) • EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) := by
      ext q i; refine Fin.lastCases ?_ ?_ i <;>
        simp [F, sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
          Fin.snoc_castSucc, Fin.snoc_last]
    let liftCLM : EuclideanAmbient n →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
      LinearMap.toContinuousLinearMap
        { toFun := sphereEquatorialLift
          map_add' := fun u v ↦ by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def]
          map_smul' := fun c u ↦ by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def] }
    let projCLM : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanAmbient n :=
      LinearMap.toContinuousLinearMap
        { toFun := projFirstS
          map_add' := fun _ _ ↦ by ext i; rfl
          map_smul' := fun _ _ ↦ by ext i; rfl }
    let lastCLM : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (Fin.last (n + 1))
    have hF_cd : ContDiff ℝ ⊤ F := by
      rw [hF_eq]
      have hratio : ContDiff ℝ ⊤
          (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦ (1 - q.1) / (1 - t₀)) :=
        (contDiff_const.sub contDiff_fst).div_const _
      have ht1 : ContDiff ℝ ⊤
          (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦ liftCLM (projCLM q.2)) :=
        liftCLM.contDiff.comp (projCLM.contDiff.comp contDiff_snd)
      have ht2 : ContDiff ℝ ⊤ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 2)) ↦
          (1 - (1 - q.1) / (1 - t₀)) * lastCLM q.2) :=
        (contDiff_const.sub hratio).mul (lastCLM.contDiff.comp contDiff_snd)
      exact ((hratio.smul ht1).add (ht2.smul contDiff_const)).add
        ((lastCLM.contDiff.comp contDiff_snd).smul contDiff_const)
    have hunc : Function.uncurry X = sphereNormalizeVec ∘ F := rfl
    rw [hunc]
    exact (contDiffAt_sphereNormalizeVec hF_ne).comp
      (t, (p.val : EuclideanSpace ℝ (Fin (n + 2)))) hF_cd.contDiffAt
  have hinj_X : ∀ t ∈ Ico (0 : ℝ) 1, ∀ p ∈ frontier (K t₀), ∀ φ ν,
      IsSphereBoundaryChart (K t₀) p φ ν → Injective (fderiv ℝ (X t ∘ φ) 0) :=
    fun t ht p hp φ ν hc ↦ by
      rcases hc with ⟨r, hr, _, _, _, _, _, hφ0, hφd, _, hprop, hIso, _, _⟩
      have hp_h : p ∈ H := hK_hemi t₀ ht₀ ((hK_strict t₀ ht₀).1.1.isClosed.closure_eq ▸ hp.1)
      have hp_last : 0 < (p.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
        have hp' : p ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) := hp_h
        rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
          EuclideanSpace.inner_single_right] at hp'
        simpa using hp'
      let s := (1 - t) / (1 - t₀)
      have hs : 0 < s := div_pos (sub_pos.mpr ht.2) hs₀_pos
      let L := sphereGnomonicContractLin s y₀
      let Linv := sphereGnomonicContractLin s⁻¹ y₀
      have hLφ_cd : ContDiffAt ℝ 1 (L ∘ φ) 0 :=
        L.contDiff.contDiffAt.comp 0 ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp))
      have hLφ_ne : (L ∘ φ) 0 ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ w (Fin.last (n + 1))) h0
        simp only [comp_apply, L, sphereGnomonicContractLin_apply, sphereEquatorialLift_def,
          Fin.snoc_last, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one, zero_add, PiLp.zero_apply] at h1
        rw [hφ0] at h1
        exact hp_last.ne' h1
      have hfderiv_Lφ : fderiv ℝ (L ∘ φ) 0 = L.comp (fderiv ℝ φ 0) :=
        (L.hasFDerivAt.comp 0
          ((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt
            (by simp)).hasFDerivAt).fderiv
      have hinj_Lφ : Injective (fderiv ℝ (L ∘ φ) 0) := by
        rw [hfderiv_Lφ]
        intro u v huv
        have hLu := congrArg Linv huv
        dsimp only [L, Linv, ContinuousLinearMap.comp_apply] at hLu
        rw [sphereGnomonicContractLin_inv hs.ne' y₀, sphereGnomonicContractLin_inv hs.ne' y₀] at hLu
        have h0 : ⟪u - v, u - v⟫ = 0 := by
          rw [← hIso (u - v) (u - v), map_sub, hLu, sub_self, inner_zero_left]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
      have hφ_orth0 : ∀ v, ⟪φ 0, fderiv ℝ φ 0 v⟫ = 0 := fun v ↦ by
        have hconst : (fun y ↦ ‖φ y‖ ^ 2) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun y hy ↦ by
            dsimp only; rw [(hprop y hy).1, one_pow]
        have h0 : fderiv ℝ (fun y ↦ ‖φ y‖ ^ 2) 0 = 0 := by rw [hconst.fderiv_eq]; simp
        have hd := (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).differentiableAt
          (by simp)).hasFDerivAt.norm_sq).fderiv.symm.trans h0
        have hv := congrArg (fun F : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ F v) hd
        simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at hv
        linarith
      have hrad_Lφ : (L ∘ φ) 0 ∉ LinearMap.range (fderiv ℝ (L ∘ φ) 0).toLinearMap := by
        rw [hfderiv_Lφ]
        rintro ⟨u, hu⟩
        have h1 := congrArg Linv hu
        dsimp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          Function.comp_apply, L, Linv] at h1
        rw [sphereGnomonicContractLin_inv hs.ne' y₀, sphereGnomonicContractLin_inv hs.ne' y₀] at h1
        have h2 := congrArg (inner ℝ (φ 0)) h1
        rw [hφ_orth0 u, real_inner_self_eq_norm_sq, (hprop 0 (Metric.mem_ball_self hr)).1,
          one_pow] at h2
        exact zero_ne_one h2
      exact injective_fderiv_sphereNormalizeVec_comp hLφ_cd hLφ_ne hinj_Lφ hrad_Lφ
  have hfam : IsSmoothSphereFamily (Ico 0 1) t₀ K X :=
    ⟨ht₀, fun t ht ↦ (hK_strict t ht).1, hXt₀, hbij, hX_cd, hinj_X⟩
  -- Continuity of `t ↦ sphereProjectiveContract (1 - t)⁻¹ y₀ x` at `t₀` for `x ∈ H`
  have hinv_contAt : ∀ x ∈ H,
      ContinuousAt (fun t : ℝ ↦ sphereProjectiveContract (1 - t)⁻¹ y₀ x) t₀ := fun x hx ↦ by
    have hx_last : 0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := by
      have hx' : x ∈ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n) := hx
      rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right] at hx'
      simpa using hx'
    let g : ℝ → EuclideanSpace ℝ (Fin (n + 2)) :=
      fun t ↦ sphereGnomonicContractLin (1 - t)⁻¹ y₀ x.val
    have hg_t₀_ne : g t₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) ↦ w (Fin.last (n + 1))) h0
      simp only [g, sphereGnomonicContractLin_apply, sphereEquatorialLift_def, Fin.snoc_last,
        PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
        zero_add, PiLp.zero_apply] at h1
      exact hx_last.ne' h1
    have hg_cont : ContinuousAt g t₀ := by
      have h1 : ContinuousAt (fun t : ℝ ↦ (1 - t)⁻¹) t₀ :=
        (continuousAt_const.sub continuousAt_id).inv₀ hs₀_pos.ne'
      have hg_eq : g = fun t ↦ (1 - t)⁻¹ • sphereEquatorialLift (projFirstS x.val) +
          ((1 - (1 - t)⁻¹) *
            (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) •
            sphereEquatorialLift y₀ +
          (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) •
            EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) := by
        ext t i; refine Fin.lastCases ?_ ?_ i <;>
          simp [g, sphereGnomonicContractLin_apply, sphereEquatorialLift_def, projFirstS_apply,
            Fin.snoc_castSucc, Fin.snoc_last]
      rw [hg_eq]
      exact ((h1.smul continuousAt_const).add
        (((continuousAt_const.sub h1).mul continuousAt_const).smul continuousAt_const)).add
        continuousAt_const
    have hnorm_cont : ContinuousAt (fun t : ℝ ↦ sphereNormalizeVec (g t)) t₀ :=
      (contDiffAt_sphereNormalizeVec hg_t₀_ne).continuousAt.comp hg_cont
    have hval_cont : ContinuousAt
        (fun t : ℝ ↦ ((sphereProjectiveContract (1 - t)⁻¹ y₀ x).val :
          EuclideanSpace ℝ (Fin (n + 2)))) t₀ :=
      hnorm_cont.congr (Eventually.of_forall fun t ↦
        (coe_sphereProjectiveContract_of_mem_hemisphere (1 - t)⁻¹ y₀ hx).symm)
    have hsub_cont : ContinuousAt
        (fun t : ℝ ↦ (sphereProjectiveContract (1 - t)⁻¹ y₀ x).val) t₀ :=
      tendsto_subtype_rng.mpr hval_cont
    exact ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.continuousAt.comp
      hsub_cont).congr (Eventually.of_forall fun t ↦ by
        apply SphereSpace.ext; apply Subtype.ext; simp [SphereSpace.toSphereHomeomorph_symm_apply])
  refine ⟨X, hfam, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_h : x ∈ H := hK_hemi t₀ ht₀ (interior_subset hx)
    rw [interior_image_sphereProjectiveContract hs₀_pos.ne' y₀ hK₁_hemi] at hx
    rcases hx with ⟨x₁, hx₁_int, rfl⟩
    have hpre_t₀ : sphereProjectiveContract (1 - t₀)⁻¹ y₀
        (sphereProjectiveContract (1 - t₀) y₀ x₁) = x₁ :=
      sphereProjectiveContract_inv hs₀_pos.ne' y₀ (hK₁_hemi (interior_subset hx₁_int))
    have hev_nhds : ∀ᶠ t in 𝓝 t₀,
        sphereProjectiveContract (1 - t)⁻¹ y₀
          (sphereProjectiveContract (1 - t₀) y₀ x₁) ∈ interior K₁ :=
      (hinv_contAt _ hx_h).preimage_mem_nhds (isOpen_interior.mem_nhds (hpre_t₀.symm ▸ hx₁_int))
    filter_upwards [nhdsWithin_le_nhds hev_nhds, self_mem_nhdsWithin] with t ht_in ht_Ico
    have hst : 1 - t ≠ 0 := (sub_pos.mpr ht_Ico.2).ne'
    refine ⟨sphereProjectiveContract (1 - t)⁻¹ y₀
      (sphereProjectiveContract (1 - t₀) y₀ x₁), interior_subset ht_in, ?_⟩
    simpa using sphereProjectiveContract_inv (inv_ne_zero hst) y₀ hx_h
  · by_cases hx_h : x ∈ H
    · have hnot_K₁ : sphereProjectiveContract (1 - t₀)⁻¹ y₀ x ∉ K₁ := fun hmem ↦
        hx ⟨_, hmem, by simpa using sphereProjectiveContract_inv (inv_ne_zero hs₀_pos.ne') y₀ hx_h⟩
      have hev_nhds : ∀ᶠ t in 𝓝 t₀, sphereProjectiveContract (1 - t)⁻¹ y₀ x ∈ K₁ᶜ :=
        (hinv_contAt x hx_h).preimage_mem_nhds (hK₁.1.1.isClosed.isOpen_compl.mem_nhds hnot_K₁)
      filter_upwards [nhdsWithin_le_nhds hev_nhds, self_mem_nhdsWithin] with t ht_out ht_Ico hmem
      rcases hmem with ⟨w, hw, rfl⟩
      have hst : 1 - t ≠ 0 := (sub_pos.mpr ht_Ico.2).ne'
      rw [sphereProjectiveContract_inv hst y₀ (hK₁_hemi hw)] at ht_out
      exact ht_out hw
    · filter_upwards [self_mem_nhdsWithin] with t ht_Ico hmem
      exact hx_h (hK_hemi t ht_Ico hmem)

/-! ### 3. Spherical Convexity of Polar Duals and Positivity of Volume & Area -/

/-- Any subset `K ⊆ sphereOpenHemisphere z` equal to the polar dual `sphereDual L` of a subset `L`
is geodesically convex (`IsSphereConvex K`). -/
theorem isSphereConvex_of_hemisphere_dual_hemisphere {n : ℕ} {z : SphereAmbient n}
    {K L : Set (SphereAmbient n)} (hK_hemi : K ⊆ sphereOpenHemisphere z)
    (hK_eq : K = sphereDual L) : IsSphereConvex K := by
  obtain ⟨U, hU⟩ := exists_sphereLinearIsometryEquiv_northPole z
  let f : SphereAmbient n ≃ᵢ SphereAmbient n := SphereSpace.ofLinearIsometryEquiv U.symm
  have hf_z : f z = SphereSpace.northPole := by
    apply SphereSpace.ext; apply Subtype.ext
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, ← hU, U.symm_apply_apply]
  let K₁ : Set (SphereAmbient n) := f '' K
  let L₁ : Set (SphereAmbient n) := f '' L
  have hK₁_eq : K₁ = sphereDual L₁ := by
    dsimp only [K₁, L₁]
    rw [hK_eq, ← sphereDual_image_linearIsometry U.symm L]
  have hK₁_hemi : ∀ y ∈ K₁, 0 < ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 := hK_hemi hy
    rw [sphereOpenHemisphere_def, mem_ofPred_eq] at h1
    rw [SphereSpace.coe_val_ofLinearIsometryEquiv, ← hf_z,
      SphereSpace.coe_val_ofLinearIsometryEquiv, U.symm.inner_map_map]
    exact h1
  have hK₁_conv : IsSphereConvex K₁ := by
    rw [isSphereConvex_iff_convex_gnomonic hK₁_hemi]
    have hgn_eq : sphereGnomonic (SphereSpace.northPole : SphereAmbient n) '' K₁ =
        {w : EuclideanSpace ℝ (Fin (n + 2)) |
          ⟪w, ((SphereSpace.northPole : SphereAmbient n).val :
            EuclideanSpace ℝ (Fin (n + 2)))⟫ = 1} ∩
        ⋂ x ∈ L₁, {w : EuclideanSpace ℝ (Fin (n + 2)) |
          ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))), w⟫ ≤ 0} := by
      ext w; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_iInter,
        sphereGnomonic_def]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy_pos := hK₁_hemi y hy
        have hy_dual : y ∈ sphereDual L₁ := hK₁_eq ▸ hy
        refine ⟨?_, fun x hx ↦ ?_⟩
        · rw [real_inner_smul_left, inv_mul_cancel₀ hy_pos.ne']
        · rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hy_pos.le) (hy_dual x hx)
      · rintro ⟨hw1, hw_le⟩
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          rw [h0, inner_zero_left] at hw1
          exact zero_ne_one hw1
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        let y : SphereAmbient n := ⟨⟨‖w‖⁻¹ • w, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']⟩⟩
        have hy_pos : ⟪(y.val : EuclideanSpace ℝ (Fin (n + 2))),
            ((SphereSpace.northPole : SphereAmbient n).val :
              EuclideanSpace ℝ (Fin (n + 2)))⟫ = ‖w‖⁻¹ := by
          change ⟪‖w‖⁻¹ • w, _⟫ = ‖w‖⁻¹
          rw [real_inner_smul_left, hw1, mul_one]
        have hy_K₁ : y ∈ K₁ := by
          rw [hK₁_eq, mem_sphereDual_iff]
          intro x hx
          change ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))), ‖w‖⁻¹ • w⟫ ≤ 0
          rw [real_inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwn.le) (hw_le x hx)
        refine ⟨y, hy_K₁, ?_⟩
        rw [hy_pos, inv_inv]
        change ‖w‖ • (‖w‖⁻¹ • w) = w
        rw [smul_smul, mul_inv_cancel₀ hwn.ne', one_smul]
    rw [hgn_eq]
    refine Convex.inter ?_ (convex_iInter fun x ↦ convex_iInter fun _ ↦ ?_)
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hw₁, hw₂]; linarith
    · intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      rw [mem_ofPred_eq] at hw₁ hw₂ ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; nlinarith
  have hK_back : K = SphereSpace.ofLinearIsometryEquiv U '' K₁ := by
    ext x; constructor
    · intro hx; refine ⟨f x, ⟨x, hx, rfl⟩, ?_⟩
      apply SphereSpace.ext; apply Subtype.ext
      simp only [f, SphereSpace.coe_val_ofLinearIsometryEquiv, U.apply_symm_apply]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      convert hy using 1
      apply SphereSpace.ext; apply Subtype.ext
      simp only [f, SphereSpace.coe_val_ofLinearIsometryEquiv, U.apply_symm_apply]
  rw [hK_back]
  exact SphereSpace.isSphereConvex_ofLinearIsometryEquiv_image U hK₁_conv

/-- Strict positivity of spherical volume `0 < sphereVol K` for any subset
`K ⊆ SphereAmbient n` (`1 ≤ n`) with nonempty interior. -/
theorem sphereVol_pos_of_nonempty_interior {n : ℕ} (hn : 1 ≤ n) {K : Set (SphereAmbient n)}
    (hK_int : (interior K).Nonempty) :
    0 < sphereVol K := by
  obtain ⟨z, hz⟩ := hK_int
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let r : ℝ := min ε (Real.pi / 4)
  have hr0 : 0 < r := lt_min hε (by positivity)
  have hr_pi : r < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hsub : sphereGeodesicBall z r ⊆ K := by
    rw [sphereGeodesicBall_def]
    exact fun x hx ↦ hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  have hball_pos : 0 < sphereVol (sphereGeodesicBall z r) := by
    rw [sphereVol_geodesicBall hn z hr0 hr_pi]
    refine mul_pos (TauCeti.roundSphereVolume_pos n) ?_
    refine intervalIntegral.integral_pos hr0 (by fun_prop) (fun t ht ↦ ?_)
      ⟨r / 2, ⟨by linarith, by linarith⟩, pow_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hr0)
        (by linarith [Real.pi_pos])) n⟩
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
      (ht.2.trans (by linarith [Real.pi_pos]))) n
  have hfin : μHE[n + 1] K ≠ ⊤ := by
    have h := euclideanHausdorffMeasure_sphereSpace_eq (n := n + 1) (c := 1) zero_lt_one (n + 1) K
    rw [← h]
    have huniv : μHE[n + 1]
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / Real.sqrt 1))) <
        ⊤ := by
      let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) (1 / Real.sqrt 1)
      have hiso : Isometry ((↑) : S → EuclideanSpace ℝ (Fin (n + 2))) := isometry_subtype_coe
      have hS_eq : S = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := by
        simp [S]
      rw [← hiso.euclideanHausdorffMeasure_image, Subtype.coe_image_univ, hS_eq]
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1 :=
        finrank_euclideanSpace_fin
      rw [TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim]
      exact ENNReal.ofReal_lt_top
    exact ((measure_mono (subset_univ _)).trans_lt huniv).ne
  rw [sphereVol_def] at hball_pos ⊢
  exact hball_pos.trans_le (ENNReal.toReal_mono hfin (measure_mono hsub))

/-- On any subset `S` of the open northern hemisphere bounded away from the equator by
`m ≤ x (Fin.last (n + 1))` (`0 < m`), northern gnomonic projection `sphereGnomonicNorth` is
Lipschitz with a positive constant. -/
theorem sphereGnomonicNorth_lipschitzOn {n : ℕ} {S : Set (SphereAmbient n)}
    {m : ℝ} (hm : 0 < m)
    (hS_m : ∀ x ∈ S, m ≤ (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :
    ∃ C : ℝ≥0, C ≠ 0 ∧
      LipschitzOnWith C (sphereGnomonicNorth (n := n + 1) (c := 1)) S := by
  let Cval : ℝ := 2 / m ^ 2
  have hC_pos : 0 < Cval := by positivity
  refine ⟨⟨Cval, hC_pos.le⟩, (NNReal.coe_ne_zero.mp hC_pos.ne'),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx_m := hS_m x hx
  have hy_m := hS_m y hy
  have hx_pos : 0 < (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := hm.trans_le hx_m
  have hy_pos : 0 < (y.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) := hm.trans_le hy_m
  rw [dist_eq_norm]
  set zx := (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
  set zy := (y.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
  set px : EuclideanAmbient n :=
    WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc)
  set py : EuclideanAmbient n :=
    WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (y.val : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc)
  have hgnx : sphereGnomonicNorth x = zx⁻¹ • px := by rw [sphereGnomonicNorth_def]
  have hgny : sphereGnomonicNorth y = zy⁻¹ • py := by rw [sphereGnomonicNorth_def]
  rw [hgnx, hgny]
  have hsplit : zx⁻¹ • px - zy⁻¹ • py =
      zx⁻¹ • (px - py) + (zx⁻¹ - zy⁻¹) • py := by rw [smul_sub, sub_smul]; abel
  have hpx_sub : ‖px - py‖ ≤
      ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    have hsum_eq : ∑ i : Fin (n + 1), ‖(px - py) i‖ ^ 2 =
        ∑ i : Fin (n + 1),
          ‖((x.val : EuclideanSpace ℝ (Fin (n + 2))) -
            (y.val : EuclideanSpace ℝ (Fin (n + 2)))) i.castSucc‖ ^ 2 := rfl
    rw [hsum_eq, Fin.sum_univ_castSucc
      (f := fun i : Fin (n + 2) ↦
        ‖((x.val : EuclideanSpace ℝ (Fin (n + 2))) -
          (y.val : EuclideanSpace ℝ (Fin (n + 2)))) i‖ ^ 2)]
    linarith [sq_nonneg
      ‖((x.val : EuclideanSpace ℝ (Fin (n + 2))) -
        (y.val : EuclideanSpace ℝ (Fin (n + 2)))) (Fin.last (n + 1))‖]
  have hz_sub : |zy - zx| ≤
      ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ := by
    rw [abs_sub_comm]
    simpa [zx, zy, Real.norm_eq_abs] using
      PiLp.norm_apply_le
        ((x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2))))
        (Fin.last (n + 1))
  have hpy_le1 : ‖py‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    have hnorm := y.norm_val
    have hsq : ‖(y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc] at hsq
    have hpeq : ∑ i : Fin (n + 1), ‖py i‖ ^ 2 =
        ∑ i : Fin (n + 1), ‖(y.val : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc‖ ^ 2 := rfl
    rw [hpeq]
    linarith [sq_nonneg ‖(y.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))‖]
  have hm_le1 : m ≤ 1 := by
    have hle := PiLp.norm_apply_le (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
    rw [x.norm_val, Real.norm_eq_abs, abs_of_pos hx_pos] at hle
    exact hx_m.trans hle
  have hval_le_dist :
      ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ ≤
        dist x y := by
    have h1 := SphereSpace.norm_sub_val_eq_two_mul_sin x y
    rw [SphereSpace.scale_of_pos zero_lt_one, Real.sqrt_one, one_mul] at h1
    rw [h1]
    have hsin := Real.sin_le (div_nonneg dist_nonneg zero_le_two : 0 ≤ dist x y / 2)
    linarith
  have h1 : ‖zx⁻¹ • (px - py)‖ ≤ (1 / m ^ 2) * dist x y := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
    have hzx_inv : zx⁻¹ ≤ 1 / m ^ 2 := by
      calc zx⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hx_pos hm).mpr hx_m
        _ ≤ 1 / m ^ 2 := by
            rw [inv_eq_one_div, div_le_div_iff₀ hm (sq_pos_of_pos hm)]
            nlinarith
    calc zx⁻¹ * ‖px - py‖ ≤ (1 / m ^ 2) *
            ‖(x.val : EuclideanSpace ℝ (Fin (n + 2))) - (y.val : EuclideanSpace ℝ (Fin (n + 2)))‖ :=
          mul_le_mul hzx_inv hpx_sub (norm_nonneg _) (by positivity)
      _ ≤ (1 / m ^ 2) * dist x y := mul_le_mul_of_nonneg_left hval_le_dist (by positivity)
  have h2 : ‖(zx⁻¹ - zy⁻¹) • py‖ ≤ (1 / m ^ 2) * dist x y := by
    rw [norm_smul, Real.norm_eq_abs,
      show zx⁻¹ - zy⁻¹ = (zy - zx) / (zx * zy) by field_simp [hx_pos.ne', hy_pos.ne'],
      abs_div, abs_of_pos (mul_pos hx_pos hy_pos)]
    have hden_ge : m ^ 2 ≤ zx * zy := by nlinarith
    calc (|zy - zx| / (zx * zy)) * ‖py‖
        ≤ |zy - zx| / (zx * zy) := mul_le_of_le_one_right (by positivity) hpy_le1
      _ ≤ |zy - zx| / m ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) hden_ge
      _ ≤ dist x y / m ^ 2 := div_le_div_of_nonneg_right (hz_sub.trans hval_le_dist) (sq_nonneg m)
      _ = (1 / m ^ 2) * dist x y := by ring
  rw [hsplit]
  calc ‖zx⁻¹ • (px - py) + (zx⁻¹ - zy⁻¹) • py‖
      ≤ ‖zx⁻¹ • (px - py)‖ + ‖(zx⁻¹ - zy⁻¹) • py‖ := norm_add_le _ _
    _ ≤ (1 / m ^ 2) * dist x y + (1 / m ^ 2) * dist x y := add_le_add h1 h2
    _ = ((⟨Cval, hC_pos.le⟩ : ℝ≥0) : ℝ) * dist x y := by dsimp [Cval]; ring

/-- The inverse northern gnomonic map `sphereGnomonicNorthInv (c := 1)` is globally `π`-Lipschitz
from $\mathbb{R}^{n+1}$ to $\mathbb{S}^{n+1}$. -/
theorem lipschitzWith_sphereGnomonicNorthInv (n : ℕ) :
    LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ (sphereGnomonicNorthInv (n := n + 1) (c := 1)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  set s₁ := Real.sqrt (1 + ‖y₁‖ ^ 2)
  set s₂ := Real.sqrt (1 + ‖y₂‖ ^ 2)
  have hs₁ : 1 ≤ s₁ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y₁‖])
  have hs₂ : 1 ≤ s₂ := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖y₂‖])
  have hs₁_pos : 0 < s₁ := zero_lt_one.trans_le hs₁
  have hs₂_pos : 0 < s₂ := zero_lt_one.trans_le hs₂
  let v₁ : EuclideanSpace ℝ (Fin (n + 2)) :=
    sphereEquatorialLift y₁ + EuclideanSpace.single (Fin.last (n + 1)) 1
  let v₂ : EuclideanSpace ℝ (Fin (n + 2)) :=
    sphereEquatorialLift y₂ + EuclideanSpace.single (Fin.last (n + 1)) 1
  have hv₁_norm : ‖v₁‖ = s₁ := (sq_eq_sq₀ (norm_nonneg _) hs₁_pos.le).mp (by
    have h1 : ⟪sphereEquatorialLift y₁, EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)⟫ = 0 := by
      simpa [SphereSpace.coe_val_northPole] using inner_sphereEquatorialLift_northPole (c := 1) y₁
    rw [@norm_add_sq_real, h1, norm_sphereEquatorialLift, PiLp.norm_single,
      Real.sq_sqrt (by positivity)]; simp; ring)
  have hv₂_norm : ‖v₂‖ = s₂ := (sq_eq_sq₀ (norm_nonneg _) hs₂_pos.le).mp (by
    have h1 : ⟪sphereEquatorialLift y₂, EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ)⟫ = 0 := by
      simpa [SphereSpace.coe_val_northPole] using inner_sphereEquatorialLift_northPole (c := 1) y₂
    rw [@norm_add_sq_real, h1, norm_sphereEquatorialLift, PiLp.norm_single,
      Real.sq_sqrt (by positivity)]; simp; ring)
  have hv_sub : ‖v₁ - v₂‖ = ‖y₁ - y₂‖ := by
    have hsub_eq : v₁ - v₂ = sphereEquatorialLift (y₁ - y₂) := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [v₁, v₂, sphereEquatorialLift_def]
    rw [hsub_eq, norm_sphereEquatorialLift]
  have hs_sub : |s₂ - s₁| ≤ ‖y₁ - y₂‖ := by
    rw [abs_sub_comm, ← hv₁_norm, ← hv₂_norm, ← hv_sub]
    exact abs_norm_sub_norm_le v₁ v₂
  have hunit_sub :
      ‖((sphereGnomonicNorthInv (c := 1) y₁).val : EuclideanSpace ℝ (Fin (n + 2))) -
        ((sphereGnomonicNorthInv (c := 1) y₂).val : EuclideanSpace ℝ (Fin (n + 2)))‖ ≤
        2 * ‖y₁ - y₂‖ := by
    rw [coe_sphereGnomonicNorthInv, coe_sphereGnomonicNorthInv]
    change ‖s₁⁻¹ • v₁ - s₂⁻¹ • v₂‖ ≤ 2 * ‖y₁ - y₂‖
    have hsp : s₁⁻¹ • v₁ - s₂⁻¹ • v₂ = s₁⁻¹ • (v₁ - v₂) + (s₁⁻¹ - s₂⁻¹) • v₂ := by
      rw [smul_sub, sub_smul]; abel
    rw [hsp]
    have ha : ‖s₁⁻¹ • (v₁ - v₂)‖ ≤ ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_pos.le), hv_sub]
      exact mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ hs₁_pos).mpr hs₁)
    have hb : ‖(s₁⁻¹ - s₂⁻¹) • v₂‖ ≤ ‖y₁ - y₂‖ := by
      rw [norm_smul, hv₂_norm, Real.norm_eq_abs,
        show s₁⁻¹ - s₂⁻¹ = (s₂ - s₁) / (s₁ * s₂) by field_simp [hs₁_pos.ne', hs₂_pos.ne'],
        abs_div, abs_of_pos (mul_pos hs₁_pos hs₂_pos), div_mul_eq_mul_div,
        mul_div_mul_right _ _ hs₂_pos.ne']
      exact (div_le_self (abs_nonneg _) hs₁).trans hs_sub
    linarith [norm_add_le (s₁⁻¹ • (v₁ - v₂)) ((s₁⁻¹ - s₂⁻¹) • v₂)]
  set d := dist (sphereGnomonicNorthInv (c := 1) y₁) (sphereGnomonicNorthInv (c := 1) y₂)
  have hd_le_pi : d ≤ Real.pi := by
    simpa [d] using SphereSpace.dist_le_pi_div_sqrt zero_lt_one
      (sphereGnomonicNorthInv (c := 1) y₁) (sphereGnomonicNorthInv (c := 1) y₂)
  have hj := Real.mul_le_sin (div_nonneg dist_nonneg zero_le_two : 0 ≤ d / 2)
    (by linarith : d / 2 ≤ Real.pi / 2)
  have hchord := SphereSpace.norm_sub_val_eq_two_mul_sin
    (sphereGnomonicNorthInv (c := 1) y₁) (sphereGnomonicNorthInv (c := 1) y₂)
  rw [SphereSpace.scale_of_pos zero_lt_one, Real.sqrt_one, one_mul] at hchord
  have hd_chord : d ≤ (Real.pi / 2) *
      ‖((sphereGnomonicNorthInv (c := 1) y₁).val : EuclideanSpace ℝ (Fin (n + 2))) -
        ((sphereGnomonicNorthInv (c := 1) y₂).val : EuclideanSpace ℝ (Fin (n + 2)))‖ := by
    rw [hchord]
    calc d = (Real.pi / 2) * (2 * (2 / Real.pi * (d / 2))) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi / 2) * (2 * Real.sin (d / 2)) := by gcongr
  calc d ≤ (Real.pi / 2) * (2 * ‖y₁ - y₂‖) :=
        hd_chord.trans (mul_le_mul_of_nonneg_left hunit_sub (by positivity))
    _ = ((⟨Real.pi, Real.pi_pos.le⟩ : ℝ≥0) : ℝ) * dist y₁ y₂ := by
        rw [dist_eq_norm]; push_cast; ring

/-- Strict positivity of spherical surface area `0 < sphereArea K` for any compact geodesically
convex domain `K ⊆ sphereOpenHemisphere northPole` (`1 ≤ n`) with nonempty interior. -/
theorem sphereArea_pos_of_hemisphere {n : ℕ} (hn : 1 ≤ n) {K : Set (SphereAmbient n)}
    (hK_cpt : IsCompact K) (hK_conv : IsSphereConvex K) (hK_int : (interior K).Nonempty)
    (hK_hemi : K ⊆ sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) :
    0 < sphereArea K := by
  obtain ⟨x₀, hx₀_int⟩ := hK_int
  have hx₀_K : x₀ ∈ K := interior_subset hx₀_int
  have hhemi' : ∀ x ∈ K, 0 < ⟪(x.val : EuclideanSpace ℝ (Fin (n + 2))),
      ((SphereSpace.northPole : SphereAmbient n).val : EuclideanSpace ℝ (Fin (n + 2)))⟫ :=
    fun x hx ↦ hK_hemi hx
  let y₀ : EuclideanAmbient n := sphereGnomonicNorth x₀
  have hcont_last : Continuous
      (fun x : SphereAmbient n ↦ (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))) :=
    (PiLp.continuous_apply 2 _ (Fin.last (n + 1))).comp (continuous_sphereSpace_val (n + 1) 1)
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hK_cpt.exists_isMinOn ⟨x₀, hx₀_K⟩ hcont_last.continuousOn
  set m : ℝ := (xmin.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1))
  have hm_pos : 0 < m := by
    have h := hhemi' xmin hxmin_mem
    rw [SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right] at h
    simpa [m] using h
  obtain ⟨C, hC_ne, hgn_lip⟩ :=
    sphereGnomonicNorth_lipschitzOn (S := frontier K) hm_pos fun x hx ↦
      hxmin_min (hK_cpt.isClosed.closure_eq ▸ hx.1)
  let Ω : Set (EuclideanAmbient n) := sphereGnomonicNorth '' K
  have hgn_cont_H : ContinuousOn (sphereGnomonicNorth (n := n + 1) (c := 1))
      (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := fun x hx ↦ by
    have hx_pos : (x.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) ≠ 0 := by
      have h := hx
      rw [sphereOpenHemisphere_def, mem_ofPred_eq, SphereSpace.coe_val_northPole,
        EuclideanSpace.inner_single_right] at h
      simp at h; exact h.ne'
    rw [show (sphereGnomonicNorth (n := n + 1) (c := 1)) = fun z ↦
        ((z.val : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)))⁻¹ • projFirstS z.val from
      funext fun z ↦ sphereGnomonicNorth_def z]
    exact ((hcont_last.continuousAt.inv₀ hx_pos).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin (n + 1) ↦
        (PiLp.continuous_apply 2 _ i.castSucc).comp
          (continuous_sphereSpace_val (n + 1) 1))).continuousAt).continuousWithinAt
  have hgn_inv_cont : Continuous (sphereGnomonicNorthInv (n := n + 1) (c := 1)) := by
    refine ((SphereSpace.toSphereHomeomorph (n + 1) 1).symm.continuous.comp
      (Continuous.subtype_mk
        (p := fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v ∈ Metric.sphere 0 1)
        ?_ fun u ↦ (sphereGnomonicNorthInv (c := 1) u).val.2)).congr fun u ↦ by
      apply SphereSpace.ext; apply Subtype.ext; simp [SphereSpace.toSphereHomeomorph_symm_apply]
    have h1 : Continuous fun u : EuclideanAmbient n ↦ (Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ :=
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
        fun u ↦ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ‖u‖ ^ 2)).ne'
    have h2 : Continuous fun u : EuclideanAmbient n ↦
        sphereEquatorialLift u + EuclideanSpace.single (Fin.last (n + 1)) (1 : ℝ) := by
      refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).add continuous_const
      refine Fin.lastCases ?_ ?_ i
      · simp only [sphereEquatorialLift_def, PiLp.toLp_apply, Fin.snoc_last]; exact continuous_const
      · intro j
        simp only [sphereEquatorialLift_def, PiLp.toLp_apply, Fin.snoc_castSucc]
        exact PiLp.continuous_apply 2 _ j
    exact (h1.smul h2).congr fun u ↦ (coe_sphereGnomonicNorthInv u).symm
  have hΩ_cpt : IsCompact Ω := hK_cpt.image_of_continuousOn (hgn_cont_H.mono hK_hemi)
  have hΩ_conv : Convex ℝ Ω := by
    let projCLM : EuclideanSpace ℝ (Fin (n + 2)) →ₗ[ℝ] EuclideanAmbient n :=
      { toFun := projFirstS
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    have himg : Ω = projCLM '' (sphereGnomonic SphereSpace.northPole '' K) := by
      dsimp only [Ω]; rw [← image_comp]; refine image_congr fun x _ ↦ ?_
      rw [comp_apply, sphereGnomonicNorth_def, sphereGnomonic_def,
        SphereSpace.coe_val_northPole, EuclideanSpace.inner_single_right]
      simp only [conj_trivial, one_mul, map_smul]
      rfl
    rw [himg]
    exact ((isSphereConvex_iff_convex_gnomonic hhemi').mp hK_conv).linear_image projCLM
  have hy₀_int : y₀ ∈ interior Ω := by
    have hsub : sphereGnomonicNorthInv (c := 1) ⁻¹' interior K ⊆ Ω := fun y hy ↦
      ⟨sphereGnomonicNorthInv y, interior_subset hy, sphereGnomonicNorth_inv y⟩
    exact interior_maximal hsub (isOpen_interior.preimage hgn_inv_cont)
      (by simpa [y₀, sphereGnomonicNorthInv_gnomonic (hhemi' x₀ hx₀_K)] using hx₀_int)
  let τ : EuclideanAmbient n ≃ᵢ EuclideanAmbient n := IsometryEquiv.vaddConst (-y₀)
  let Ω₀ : Set (EuclideanAmbient n) := τ '' Ω
  have hΩ₀_cpt : IsCompact Ω₀ := hΩ_cpt.image τ.continuous
  have hΩ₀_conv : Convex ℝ Ω₀ := by
    have heq : Ω₀ = (fun y ↦ -y₀ + y) '' Ω := by
      ext z; simp [Ω₀, τ, vadd_eq_add, add_comm]
    rw [heq]; exact hΩ_conv.translate (-y₀)
  have h0_Ω₀ : (0 : EuclideanAmbient n) ∈ interior Ω₀ := by
    rw [show Ω₀ = τ.toHomeomorph '' Ω from rfl, ← τ.toHomeomorph.image_interior]
    exact ⟨y₀, hy₀_int, by simp [τ]⟩
  have hfr_Ω₀_pos : 0 < (μHE[n] (frontier Ω₀)).toReal := by
    have harea := Convex.euclideanHausdorffMeasure_frontier_eq_integral_radial
      (by omega : 2 ≤ n + 1) hΩ₀_cpt hΩ₀_conv h0_Ω₀
    rw [Nat.add_sub_cancel] at harea
    rw [harea]
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0_Ω₀)
    have hρ_ge : ∀ u : Metric.sphere (0 : EuclideanAmbient n) 1,
        r ≤ Convex.radialFun Ω₀ (u : EuclideanAmbient n) := fun u ↦ by
      have hu_ne : (u : EuclideanAmbient n) ≠ 0 := fun h0 ↦ by
        have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
      exact le_csSup (Convex.bddAbove_radialSet hΩ₀_cpt hu_ne)
        ⟨hr_pos.le, hr_sub (by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
            norm_eq_of_mem_sphere u, mul_one])⟩
    have hlow : ∀ u : Metric.sphere (0 : EuclideanAmbient n) 1,
        r ^ n ≤ (Convex.radialFun Ω₀ (u : EuclideanAmbient n)) ^ n /
          Convex.radialCosAngle Ω₀ u := fun u ↦ by
      calc r ^ n ≤ (Convex.radialFun Ω₀ (u : EuclideanAmbient n)) ^ n :=
            pow_le_pow_left₀ hr_pos.le (hρ_ge u) n
        _ = (Convex.radialFun Ω₀ (u : EuclideanAmbient n)) ^ n / 1 := (div_one _).symm
        _ ≤ (Convex.radialFun Ω₀ (u : EuclideanAmbient n)) ^ n / Convex.radialCosAngle Ω₀ u :=
            div_le_div_of_nonneg_left (pow_nonneg (Convex.radialFun_nonneg Ω₀ _) n)
              (Convex.radialCosAngle_pos hΩ₀_cpt h0_Ω₀ u) (Convex.radialCosAngle_le_one Ω₀ u)
    have : IsFiniteMeasure (volume : Measure (EuclideanAmbient n)).toSphere :=
      ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
    have hint_ge := integral_mono (integrable_const (r ^ n))
      (by simpa [Nat.add_sub_cancel] using
        Convex.integrable_radial_surface_density (by omega : 2 ≤ n + 1) hΩ₀_cpt hΩ₀_conv h0_Ω₀)
      hlow
    rw [integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal] at hint_ge
    exact lt_of_lt_of_le (mul_pos (TauCeti.roundSphereVolume_pos n) (pow_pos hr_pos n)) hint_ge
  have hfr_Ω_eq : μHE[n] (frontier Ω₀) = μHE[n] (frontier Ω) := by
    have hfr_t : frontier Ω₀ = τ '' frontier Ω := (τ.toHomeomorph.image_frontier Ω).symm
    rw [hfr_t, τ.isometry.euclideanHausdorffMeasure_image]
  have hfr_Ω_pos : 0 < μHE[n] (frontier Ω) := by
    rw [← hfr_Ω_eq]
    exact ENNReal.toReal_pos_iff.mp hfr_Ω₀_pos |>.1
  have hfr_sub : frontier Ω ⊆ sphereGnomonicNorth '' frontier K := by
    rintro y ⟨hy_cl, hy_ni⟩
    rw [hΩ_cpt.isClosed.closure_eq] at hy_cl
    rcases hy_cl with ⟨x, hxK, rfl⟩
    refine ⟨x, ⟨hK_cpt.isClosed.closure_eq.symm ▸ hxK, fun hx_int ↦ hy_ni ?_⟩, rfl⟩
    have hopen_H : IsOpen (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := by
      rw [sphereOpenHemisphere_def]
      exact isOpen_lt continuous_const
        ((continuous_sphereSpace_val (n + 1) 1).inner continuous_const)
    have hsub_Ω : sphereGnomonicNorth '' interior K ⊆ Ω := image_mono interior_subset
    have hopen_img : IsOpen (sphereGnomonicNorth '' interior K) := by
      have heq : sphereGnomonicNorth '' interior K =
          sphereGnomonicNorthInv (c := 1) ⁻¹' interior K := by
        ext u; constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_preimage, sphereGnomonicNorthInv_gnomonic (hhemi' w (interior_subset hw))]
          exact hw
        · intro hu; exact ⟨sphereGnomonicNorthInv u, hu, sphereGnomonicNorth_inv u⟩
      rw [heq]; exact isOpen_interior.preimage hgn_inv_cont
    exact interior_maximal hsub_Ω hopen_img ⟨x, hx_int, rfl⟩
  have hmeas_le := (measure_mono hfr_sub).trans (hgn_lip.euclideanHausdorffMeasure_image_le n)
  have hfrK_pos : 0 < μHE[n] (frontier K) := by
    by_contra h0
    have hz : μHE[n] (frontier K) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hz, mul_zero] at hmeas_le
    exact hfr_Ω_pos.ne' (nonpos_iff_eq_zero.mp hmeas_le)
  have hfrK_fin : μHE[n] (frontier K) < ⊤ := by
    have hinv_lip := lipschitzWith_sphereGnomonicNorthInv n
    have hfrK_sub : frontier K ⊆ sphereGnomonicNorthInv (c := 1) '' frontier Ω := by
      intro x hx
      have hxK : x ∈ K := hK_cpt.isClosed.closure_eq ▸ hx.1
      refine ⟨sphereGnomonicNorth x, ⟨?_, fun hy_int ↦ hx.2 ?_⟩,
        sphereGnomonicNorthInv_gnomonic (hhemi' x hxK)⟩
      · rw [hΩ_cpt.isClosed.closure_eq]; exact ⟨x, hxK, rfl⟩
      · have hopen_H : IsOpen (sphereOpenHemisphere (SphereSpace.northPole : SphereAmbient n)) := by
          rw [sphereOpenHemisphere_def]
          exact isOpen_lt continuous_const
            ((continuous_sphereSpace_val (n + 1) 1).inner continuous_const)
        have hsub_K : sphereOpenHemisphere SphereSpace.northPole ∩
            sphereGnomonicNorth ⁻¹' interior Ω ⊆ K := fun z hz ↦ by
          rcases interior_subset hz.2 with ⟨w, hwK, hweq⟩
          rwa [← sphereGnomonicNorthInv_gnomonic hz.1, ← hweq,
            sphereGnomonicNorthInv_gnomonic (hhemi' w hwK)]
        exact interior_maximal hsub_K (hgn_cont_H.isOpen_inter_preimage hopen_H isOpen_interior)
          ⟨hK_hemi hxK, hy_int⟩
    have hΩ_fin : μHE[n] (frontier Ω) < ⊤ := by
      rw [← hfr_Ω_eq]
      exact (ENNReal.toReal_pos_iff.mp hfr_Ω₀_pos).2
    exact ((measure_mono hfrK_sub).trans
      (hinv_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le n)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top).lt_top hΩ_fin)
  rw [sphereArea_def]
  exact ENNReal.toReal_pos hfrK_pos.ne' hfrK_fin.ne

end SpaceForm
