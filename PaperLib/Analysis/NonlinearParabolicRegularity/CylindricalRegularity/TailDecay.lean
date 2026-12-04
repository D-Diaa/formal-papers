module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Uniform Left-Tail Decay on Unbounded Euclidean Cylinders

Under standard Lean axioms, uniform left-tail decay on `closure (cylLeftHalf Ω b)` for
bounded-gradient functions with
finite `L²` norm on a left half-cylinder `D_{-∞}^b(Ω) = (-∞, b) × Ω` over a smooth bounded cross
section `Ω ⊆ ℝ^{n-1}`.

## Main declarations

* `TauCeti.PDE.uniform_left_decay_of_sq_integrable_and_grad_le`: uniform decay `w_inf x → 0` on
  `closure (cylDomain Ω)` as `axialCoord x → -∞` from continuity on `closure (cylLeftHalf Ω b)`,
  uniformly bounded gradient, and finite `L²` energy on `cylLeftHalf Ω b`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

/-! ### Under standard Lean axioms, uniform left-tail decay from finite `L²` energy and bounded
gradient -/

section UniformLeftTailDecay

variable {n : ℕ}

private lemma norm_cylCoordInsert_sub_eq (hn : 0 < n)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (n - 1))) (s : ℝ) :
    ‖cylCoordInsert y₁ s - cylCoordInsert y₂ s‖ = ‖y₁ - y₂‖ := by
  have heq : cylCoordInsert y₁ s - cylCoordInsert y₂ s = cylCoordInsert (y₁ - y₂) 0 := by
    simpa [sub_self] using ((cylSplitEquiv hn).symm.map_sub (y₁, s) (y₂, s)).symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [heq, norm_cylCoordInsert_sq hn]; ring)

private lemma norm_sq_eq_cylCrossProj_add_axialCoord (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖cylCrossProj x‖ ^ 2 + (axialCoord x) ^ 2 := by
  conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn x]
  exact norm_cylCoordInsert_sq hn (cylCrossProj x) (axialCoord x)

private lemma abs_axialCoord_le_norm (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    |axialCoord x| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (by
    nlinarith [norm_sq_eq_cylCrossProj_add_axialCoord hn x, sq_nonneg ‖cylCrossProj x‖])

private lemma exists_local_interior_ball_shift {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsSmoothBoundedDomain Ω)
    {y₀ : EuclideanSpace ℝ (Fin m)} (hy₀ : y₀ ∈ closure Ω) :
    ∃ (R₀ : ℝ) (ν' : EuclideanSpace ℝ (Fin m)), 0 < R₀ ∧ ‖ν'‖ ≤ 1 ∧
      ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ R₀ → ∀ y ∈ Ω ∩ ball y₀ R₀,
        segment ℝ y (y + s₁ • ν') ⊆ Ω ∧ ball (y + s₁ • ν') (s₁ / 4) ⊆ Ω := by
  by_cases hy_in : y₀ ∈ Ω
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ.isOpen y₀ hy_in
    refine ⟨r / 2, 0, by positivity, by simp, fun s₁ hs₁ hs₁_le y hy ↦ ?_⟩
    simp only [smul_zero, add_zero, segment_same, singleton_subset_iff]
    exact ⟨hy.1, fun q hq ↦ hr_sub (by
      have hy2 : dist y y₀ < r / 2 := hy.2; rw [mem_ball] at hq ⊢; linarith [dist_triangle q y y₀])⟩
  · have hy_fr : y₀ ∈ frontier Ω := by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hy₀, hy_in⟩
    rcases (isSmoothBoundedDomain_iff.mp hΩ).2.2 y₀ hy_fr with
      ⟨V, φ, hV_open, hy₀V, hφ_smooth, -, hgrad_ne, hVΩ⟩
    set g₀ : ℝ := ‖gradient φ y₀‖; have hg₀_pos : 0 < g₀ := norm_pos_iff.mpr hgrad_ne
    set ν' : EuclideanSpace ℝ (Fin m) := (-g₀⁻¹) • gradient φ y₀
    have hν'_norm : ‖ν'‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hg₀_pos),
        inv_mul_cancel₀ hg₀_pos.ne']
    have hφ_c1 : ContDiff ℝ 1 φ := hφ_smooth.of_le (by simp)
    have hgrad_cont : Continuous (gradient φ) := hφ_c1.continuous_gradient one_ne_zero
    have hinner_y₀ : inner ℝ (gradient φ y₀) ν' = -g₀ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hg₀_pos.ne']; ring
    rcases Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and (hV_open.mem_nhds hy₀V)
        (((hgrad_cont.inner continuous_const).tendsto y₀ |>.eventually (gt_mem_nhds
            (show inner ℝ (gradient φ y₀) ν' < -(g₀ / 2) by linarith [hinner_y₀]))).and
          (hgrad_cont.norm.tendsto y₀ |>.eventually
            (gt_mem_nhds (by change g₀ < 2 * g₀; linarith))))) with ⟨R_raw, hR_raw_pos, hR_raw⟩
    let R₀ : ℝ := R_raw / 3
    refine ⟨R₀, ν', by positivity, hν'_norm.le, fun s₁ hs₁ hs₁_le y hy ↦ ?_⟩
    have hy2 : dist y y₀ < R₀ := hy.2
    have hφy : φ y < 0 := by
      have hy_i : y ∈ V ∩ Ω :=
        ⟨(hR_raw y (by rw [mem_ball]; linarith [show R₀ = R_raw / 3 from rfl])).1, hy.1⟩
      rw [hVΩ] at hy_i; exact hy_i.2
    have hray_in : ∀ t ∈ Icc (0 : ℝ) s₁, y + t • ν' ∈ ball y₀ R_raw := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm]
      calc ‖(y + t • ν') - y₀‖ = ‖(y - y₀) + t • ν'‖ := by abel_nf
        _ ≤ dist y y₀ + |t| * ‖ν'‖ := by
          simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs] using norm_add_le (y - y₀) (t • ν')
        _ < R_raw := by
          rw [abs_of_nonneg ht.1, hν'_norm, mul_one]; dsimp [R₀] at hs₁_le hy2 ⊢; linarith [ht.2]
    have hφ_decay : ∀ t ∈ Icc (0 : ℝ) s₁, φ (y + t • ν') ≤ φ y - (g₀ / 2) * t := fun t ht ↦ by
      have hderiv_ray : ∀ τ : ℝ,
          HasDerivAt (fun r : ℝ ↦ φ (y + r • ν')) (inner ℝ (gradient φ (y + τ • ν')) ν') τ := by
        intro τ
        have hcomp : HasDerivAt (fun r : ℝ ↦ φ (y + r • ν')) (fderiv ℝ φ (y + τ • ν') ν') τ :=
          (hφ_c1.differentiable one_ne_zero (y + τ • ν')).hasFDerivAt.comp_hasDerivAt τ
            (by simpa using ((hasDerivAt_id τ).smul_const ν').const_add y)
        rwa [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)] at hcomp
      have h_mvt := (convex_Icc (0 : ℝ) s₁).image_sub_le_mul_sub_of_deriv_le
        (fun r _ ↦ (hderiv_ray r).continuousAt.continuousWithinAt)
        (fun r _ ↦ (hderiv_ray r).differentiableAt.differentiableWithinAt) (C := -(g₀ / 2))
        (fun r hr ↦ by
          rw [(hderiv_ray r).deriv]; exact (hR_raw _ (hray_in r (interior_subset hr))).2.1.le)
        0 ⟨le_rfl, hs₁.le⟩ t ht ht.1
      simp only [zero_smul, add_zero, sub_zero] at h_mvt; linarith
    refine ⟨?_, ?_⟩
    · rw [segment_eq_image]; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
      rw [show (1 - θ) • y + θ • (y + s₁ • ν') = y + (θ * s₁) • ν' by ext i; simp; ring]
      have hθs : θ * s₁ ∈ Icc (0 : ℝ) s₁ :=
        ⟨mul_nonneg hθ.1 hs₁.le, mul_le_of_le_one_left hs₁.le hθ.2⟩
      have hmem : y + (θ * s₁) • ν' ∈ V ∩ {z | φ z < 0} :=
        ⟨(hR_raw _ (hray_in _ hθs)).1, show φ (y + (θ * s₁) • ν') < 0 by
          linarith [hφ_decay (θ * s₁) hθs, mul_nonneg (show 0 ≤ g₀ / 2 by positivity) hθs.1]⟩
      rw [← hVΩ] at hmem; exact hmem.2
    · intro q hq
      have hball_sub : ball (y + s₁ • ν') (s₁ / 4) ⊆ ball y₀ R_raw := fun z hz ↦ by
        rw [mem_ball] at hz ⊢
        have hc : dist (y + s₁ • ν') y₀ < 2 * R₀ := by
          rw [dist_eq_norm]
          calc ‖(y + s₁ • ν') - y₀‖ = ‖(y - y₀) + s₁ • ν'‖ := by abel_nf
            _ ≤ dist y y₀ + s₁ := by
              simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁, hν'_norm] using
                norm_add_le (y - y₀) (s₁ • ν')
            _ < 2 * R₀ := by linarith
        dsimp [R₀] at hs₁_le hc ⊢; linarith [dist_triangle z (y + s₁ • ν') y₀]
      have hφ_lip := (convex_ball (y + s₁ • ν') (s₁ / 4)).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := φ) (C := 2 * g₀) (fun z _ ↦ hφ_c1.differentiable one_ne_zero z)
        (fun z hz ↦ by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hR_raw z (hball_sub hz)).2.2.le)
        (mem_ball_self (by positivity)) hq
      have hq_dist : ‖q - (y + s₁ • ν')‖ < s₁ / 4 := by simpa [mem_ball, dist_eq_norm] using hq
      have hφ_sub : φ q - φ (y + s₁ • ν') ≤ (2 * g₀) * ‖q - (y + s₁ • ν')‖ := by
        simpa [Real.norm_eq_abs] using (le_abs_self (φ q - φ (y + s₁ • ν'))).trans hφ_lip
      have hmem : q ∈ V ∩ {z | φ z < 0} := ⟨(hR_raw q (hball_sub hq)).1, show φ q < 0 by
        linarith [hφ_decay s₁ ⟨hs₁.le, le_rfl⟩,
          mul_lt_mul_of_pos_left hq_dist (show 0 < 2 * g₀ by positivity)]⟩
      rw [← hVΩ] at hmem; exact hmem.2

private lemma exists_uniform_cross_section_ball_shift {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsSmoothBoundedDomain Ω) (hne : Ω.Nonempty) :
    ∃ R_min : ℝ, 0 < R_min ∧ ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ R_min → ∀ y ∈ Ω,
      ∃ c_y : EuclideanSpace ℝ (Fin m),
        segment ℝ y c_y ⊆ Ω ∧ ‖c_y - y‖ ≤ s₁ ∧ ball c_y (s₁ / 4) ⊆ Ω := by
  choose! R_fn ν_fn hR_pos hν_le hshift using
    fun (y₀ : EuclideanSpace ℝ (Fin m)) (hy₀ : y₀ ∈ closure Ω) ↦
      exists_local_interior_ball_shift hΩ hy₀
  obtain ⟨t_fin, ht_cov⟩ := hΩ.isCompact_closure.elim_nhds_subcover'
    (fun y₀ _ ↦ ball y₀ (R_fn y₀)) (fun y₀ hy₀ ↦ ball_mem_nhds _ (hR_pos y₀ hy₀))
  obtain ⟨y_wit, hy_wit⟩ := hne
  have ht_ne : t_fin.Nonempty :=
    let ⟨y₀, hy₀, _⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hy_wit)); ⟨y₀, hy₀⟩
  refine ⟨t_fin.inf' ht_ne fun y₀ : closure Ω ↦ R_fn y₀,
    (Finset.lt_inf'_iff ht_ne).mpr fun y₀ _ ↦ hR_pos y₀ y₀.2, fun s₁ hs₁ hs₁_le y hy ↦ ?_⟩
  obtain ⟨y₀, hy₀_mem, hy_ball⟩ := mem_iUnion₂.mp (ht_cov (subset_closure hy))
  obtain ⟨hseg, hball⟩ := hshift y₀ y₀.2 s₁ hs₁
    (hs₁_le.trans (Finset.inf'_le (fun z : closure Ω ↦ R_fn z) hy₀_mem)) y ⟨hy, hy_ball⟩
  refine ⟨y + s₁ • ν_fn y₀, hseg, ?_, hball⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁]
  exact mul_le_of_le_one_right hs₁.le (hν_le y₀ y₀.2)

private lemma shifted_ball_sq_lower_bound (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {b C_grad s₁ η : ℝ}
    (hC : 0 < C_grad) (hs₁_pos : 0 < s₁) (hs₁_half : s₁ ≤ 1 / 2)
    (hCs₁ : C_grad * s₁ ≤ η / 8) {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ x ∈ cylLeftHalf Ω b, DifferentiableAt ℝ w_inf x)
    (hgrad : ∀ x ∈ cylLeftHalf Ω b, ‖gradient w_inf x‖ ≤ C_grad)
    {z : EuclideanSpace ℝ (Fin n)} {c_y : EuclideanSpace ℝ (Fin (n - 1))}
    (hz_b : axialCoord z < b - 1) (hz_val : 3 * η / 4 < |w_inf z|)
    (hc_seg : segment ℝ (cylCrossProj z) c_y ⊆ Ω)
    (hc_dist : ‖c_y - cylCrossProj z‖ ≤ s₁) (hc_ball : ball c_y (s₁ / 4) ⊆ Ω) :
    let z_hat := cylCoordInsert c_y (axialCoord z)
    ball z_hat (s₁ / 4) ⊆ cylLeftHalf Ω b ∧
      ∀ x ∈ ball z_hat (s₁ / 4), (η / 2) ^ 2 ≤ w_inf x ^ 2 := by
  intro z_hat
  have hB_sub : ball z_hat (s₁ / 4) ⊆ cylLeftHalf Ω b := fun x hx ↦ by
    have hnorm : ‖x - z_hat‖ < s₁ / 4 := by simpa [mem_ball, dist_eq_norm] using hx
    have hcr_le : ‖cylCrossProj x - c_y‖ ≤ ‖x - z_hat‖ := by
      have hcr_eq : cylCrossProj (x - z_hat) = cylCrossProj x - c_y := by ext j; simp [z_hat, hn]
      rw [← hcr_eq]; nlinarith [norm_sq_eq_cylCrossProj_add_axialCoord hn (x - z_hat),
        sq_nonneg (axialCoord (x - z_hat)), norm_nonneg (x - z_hat),
        norm_nonneg (cylCrossProj (x - z_hat))]
    have hax_le : |axialCoord x - axialCoord z| ≤ ‖x - z_hat‖ := by
      simpa [z_hat, hn] using abs_axialCoord_le_norm hn (x - z_hat)
    exact mem_cylLeftHalf_iff.mpr
      ⟨mem_cylDomain_iff.mpr
        ⟨hn, hc_ball (by rw [mem_ball, dist_eq_norm]; exact hcr_le.trans_lt hnorm)⟩,
        by linarith [(abs_lt.mp (hax_le.trans_lt hnorm)).2, hs₁_half]⟩
  have hseg_sub : segment ℝ z z_hat ⊆ cylLeftHalf Ω b := by
    rw [segment_eq_image]; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
    have h_eq : (1 - θ) • z + θ • z_hat =
        cylCoordInsert ((1 - θ) • cylCrossProj z + θ • c_y) (axialCoord z) := by
      have h1 := (cylSplitEquiv hn).symm.map_add
        ((1 - θ) • (cylCrossProj z, axialCoord z)) (θ • (c_y, axialCoord z))
      have h2 : (1 - θ) • (cylCrossProj z, axialCoord z) + θ • (c_y, axialCoord z) =
          ((1 - θ) • cylCrossProj z + θ • c_y, axialCoord z) := Prod.ext rfl (by dsimp; ring)
      rw [h2, (cylSplitEquiv hn).symm.map_smul, (cylSplitEquiv hn).symm.map_smul,
        cylSplitEquiv_symm_apply, cylSplitEquiv_symm_apply, cylSplitEquiv_symm_apply,
        cylCoordInsert_cylCrossProj_axialCoord hn] at h1
      exact h1.symm
    rw [h_eq]
    exact mem_cylLeftHalf_iff.mpr ⟨mem_cylDomain_iff.mpr ⟨hn, by
        rw [cylCrossProj_cylCoordInsert hn]
        exact hc_seg (by rw [segment_eq_image]; exact ⟨θ, hθ, rfl⟩)⟩,
      by rw [axialCoord_cylCoordInsert hn]; linarith⟩
  refine ⟨hB_sub, fun x hx ↦ ?_⟩
  have hseg_diff := (convex_segment z z_hat).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := w_inf) (C := C_grad) (fun y hy ↦ hdiff y (hseg_sub hy))
    (fun y hy ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hgrad y (hseg_sub hy))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hnorm_zhat : ‖z_hat - z‖ = ‖c_y - cylCrossProj z‖ := by
    conv_lhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn z]
    exact norm_cylCoordInsert_sub_eq hn _ _ _
  have hdiff1 : |w_inf z - w_inf z_hat| ≤ η / 8 := by
    rw [abs_sub_comm]; rw [Real.norm_eq_abs, hnorm_zhat] at hseg_diff
    exact hseg_diff.trans ((mul_le_mul_of_nonneg_left hc_dist hC.le).trans hCs₁)
  have hball_diff := (convex_ball z_hat (s₁ / 4)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := w_inf) (C := C_grad) (fun y hy ↦ hdiff y (hB_sub hy))
    (fun y hy ↦ by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact hgrad y (hB_sub hy))
    (mem_ball_self (by positivity)) hx
  have hdiff2 : |w_inf z_hat - w_inf x| ≤ η / 8 := by
    rw [abs_sub_comm]; rw [Real.norm_eq_abs] at hball_diff
    have hq : ‖x - z_hat‖ < s₁ / 4 := by simpa [mem_ball, dist_eq_norm] using hx
    exact hball_diff.trans ((mul_le_mul_of_nonneg_left (by linarith) hC.le).trans hCs₁)
  have habs_x : η / 2 ≤ |w_inf x| := by
    have htri1 := abs_sub_le (w_inf z) (w_inf z_hat) (w_inf x)
    have htri2 := abs_sub_le (w_inf z) (w_inf x) 0; simp only [sub_zero] at htri2; linarith
  simpa [sq] using mul_self_le_mul_self (by linarith [mul_pos hC hs₁_pos] : 0 ≤ η / 2) habs_x

private lemma exists_open_left_decay_of_sq_integrable (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {b C_grad R_min η : ℝ}
    (hC : 0 < C_grad) (hR_min_pos : 0 < R_min) (hη : 0 < η)
    (hshift : ∀ s₁ : ℝ, 0 < s₁ → s₁ ≤ R_min → ∀ y ∈ Ω,
      ∃ c_y : EuclideanSpace ℝ (Fin (n - 1)),
        segment ℝ y c_y ⊆ Ω ∧ ‖c_y - y‖ ≤ s₁ ∧ ball c_y (s₁ / 4) ⊆ Ω)
    {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hdiff : ∀ x ∈ cylLeftHalf Ω b, DifferentiableAt ℝ w_inf x)
    (hgrad : ∀ x ∈ cylLeftHalf Ω b, ‖gradient w_inf x‖ ≤ C_grad)
    (hint : IntegrableOn (fun x ↦ w_inf x ^ 2) (cylLeftHalf Ω b) volume) :
    ∃ M₁ ≤ b - 1, ∀ z ∈ cylDomain Ω, axialCoord z < M₁ → |w_inf z| ≤ 3 * η / 4 := by
  let s₁ : ℝ := min R_min (min (1 / 2) (η / (8 * (C_grad + 1))))
  have hs₁_pos : 0 < s₁ := lt_min hR_min_pos (lt_min (by norm_num) (by positivity))
  have hs₁_half : s₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hCs₁ : C_grad * s₁ ≤ η / 8 := by
    have h1 : C_grad * s₁ ≤ (C_grad + 1) * (η / (8 * (C_grad + 1))) :=
      mul_le_mul (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
        hs₁_pos.le (by positivity)
    have h2 : (C_grad + 1) * (η / (8 * (C_grad + 1))) = η / 8 := by
      field_simp [show C_grad + 1 ≠ 0 by linarith]
    linarith
  by_contra! hno
  choose z_next hz_dom hz_ax hz_val using fun M : ℝ ↦ hno (min M (b - 1)) (min_le_right M (b - 1))
  let z_seq : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    Nat.recOn m (z_next (b - 1)) fun _ z_prev ↦ z_next (axialCoord z_prev - 1)
  have hz_seq_step : ∀ m : ℕ, axialCoord (z_seq (m + 1)) < axialCoord (z_seq m) - 1 :=
    fun m ↦ (hz_ax (axialCoord (z_seq m) - 1)).trans_le (min_le_left _ _)
  have hz_seq_gap : ∀ {i j : ℕ}, i < j → axialCoord (z_seq j) ≤ axialCoord (z_seq i) - 1 := by
    intro i j hij; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction k with
    | zero => exact (hz_seq_step i).le
    | succ k ih =>
      have hprev := ih (by omega); have hstep := hz_seq_step (i + k + 1)
      rw [show i + (k + 1) + 1 = i + k + 1 + 1 by omega]; linarith
  choose c_seq hc_seg hc_dist hc_ball using fun m : ℕ ↦
    hshift s₁ hs₁_pos (min_le_left _ _) (cylCrossProj (z_seq m))
      (mem_cylDomain_iff.mp (by cases m <;> exact hz_dom _)).2
  let z_hat : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦
    cylCoordInsert (c_seq m) (axialCoord (z_seq m))
  let B_seq : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦ ball (z_hat m) (s₁ / 4)
  have hB_props : ∀ m : ℕ, B_seq m ⊆ cylLeftHalf Ω b ∧
      ∀ x ∈ B_seq m, (η / 2) ^ 2 ≤ w_inf x ^ 2 := fun m ↦
    shifted_ball_sq_lower_bound hn hC hs₁_pos hs₁_half hCs₁ hdiff hgrad
      (by cases m <;> exact (hz_ax _).trans_le (min_le_right _ _))
      (by cases m <;> exact hz_val _) (hc_seg m) (hc_dist m) (hc_ball m)
  have hdisj : Pairwise fun i j ↦ Disjoint (B_seq i) (B_seq j) := by
    intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
    have hni : |axialCoord x - axialCoord (z_seq i)| < s₁ / 4 := lt_of_le_of_lt
      (show |axialCoord x - axialCoord (z_seq i)| ≤ ‖x - z_hat i‖ by
        simpa [z_hat, hn] using abs_axialCoord_le_norm hn (x - z_hat i))
      (by simpa [B_seq, mem_ball, dist_eq_norm] using hxi)
    have hnj : |axialCoord x - axialCoord (z_seq j)| < s₁ / 4 := lt_of_le_of_lt
      (show |axialCoord x - axialCoord (z_seq j)| ≤ ‖x - z_hat j‖ by
        simpa [z_hat, hn] using abs_axialCoord_le_norm hn (x - z_hat j))
      (by simpa [B_seq, mem_ball, dist_eq_norm] using hxj)
    rcases lt_or_gt_of_ne hij with hlt | hgt <;>
      linarith [hz_seq_gap (by assumption), (abs_lt.mp hni).1, (abs_lt.mp hni).2,
        (abs_lt.mp hnj).1, (abs_lt.mp hnj).2, hs₁_half]
  let μ₀ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (s₁ / 4))).toReal
  have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  have hsum_le : ∀ K : ℕ,
      (K : ℝ) * ((η / 2) ^ 2 * μ₀) ≤ ∫ x in cylLeftHalf Ω b, w_inf x ^ 2 := fun K ↦ by
    have hint_B : ∀ m ∈ Finset.range K, IntegrableOn (fun x ↦ w_inf x ^ 2) (B_seq m) volume :=
      fun m _ ↦ hint.mono_set (hB_props m).1
    have h_each : ∀ m ∈ Finset.range K, (η / 2) ^ 2 * μ₀ ≤ ∫ x in B_seq m, w_inf x ^ 2 := by
      intro m hm
      have hle := setIntegral_mono_on
        (integrableOn_const (by simpa [B_seq] using measure_ball_lt_top.ne)) (hint_B m hm)
        measurableSet_ball (hB_props m).2
      have hvol : (volume (B_seq m)).toReal = μ₀ := by
        dsimp [B_seq, μ₀]; rw [Measure.addHaar_ball_center]
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol, mul_comm] at hle; exact hle
    calc (K : ℝ) * ((η / 2) ^ 2 * μ₀) = ∑ _m ∈ Finset.range K, (η / 2) ^ 2 * μ₀ := by simp
      _ ≤ ∑ m ∈ Finset.range K, ∫ x in B_seq m, w_inf x ^ 2 := Finset.sum_le_sum h_each
      _ = ∫ x in ⋃ m ∈ Finset.range K, B_seq m, w_inf x ^ 2 :=
        (integral_biUnion_finset (Finset.range K) (fun _ _ ↦ measurableSet_ball)
          (fun _ _ _ _ hij ↦ hdisj hij) hint_B).symm
      _ ≤ ∫ x in cylLeftHalf Ω b, w_inf x ^ 2 := setIntegral_mono_set hint
        (ae_of_all _ fun x ↦ sq_nonneg (w_inf x))
        (Eventually.of_forall (iUnion₂_subset fun m _ ↦ (hB_props m).1))
  have hstep_pos : 0 < (η / 2) ^ 2 * μ₀ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((∫ x in cylLeftHalf Ω b, w_inf x ^ 2) / ((η / 2) ^ 2 * μ₀))
  linarith [hsum_le K, (div_lt_iff₀ hstep_pos).mp hK]

/-- **Uniform left-tail decay on `closure (cylLeftHalf Ω b)` from finite `L²` norm and bounded
gradient**: if `Ω` is a smooth bounded domain and `w_inf` is continuous on
`closure (cylLeftHalf Ω b)`, differentiable on `cylLeftHalf Ω b` with
`‖gradient w_inf x‖ ≤ C_grad` (`0 < C_grad`), and square-integrable on `cylLeftHalf Ω b`, then
`w_inf x → 0` uniformly on `closure (cylDomain Ω)` as `axialCoord x → -∞`. -/
theorem uniform_left_decay_of_sq_integrable_and_grad_le
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : IsSmoothBoundedDomain Ω)
    {b C_grad : ℝ} (hC : 0 < C_grad) {w_inf : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcont : ContinuousOn w_inf (closure (cylLeftHalf Ω b)))
    (hdiff : ∀ x ∈ cylLeftHalf Ω b, DifferentiableAt ℝ w_inf x)
    (hgrad : ∀ x ∈ cylLeftHalf Ω b, ‖gradient w_inf x‖ ≤ C_grad)
    (hint : IntegrableOn (fun x ↦ w_inf x ^ 2) (cylLeftHalf Ω b) volume) :
    ∀ η : ℝ, 0 < η → ∃ M_η ≤ b, ∀ x ∈ closure (cylDomain Ω),
      axialCoord x ≤ M_η → |w_inf x| < η := by
  intro η hη
  by_cases hn : 0 < n
  · by_cases hΩ_ne : Ω.Nonempty
    · obtain ⟨R_min, hR_min_pos, hshift⟩ := exists_uniform_cross_section_ball_shift hΩ hΩ_ne
      obtain ⟨M₁, hM₁_b, hM₁⟩ := exists_open_left_decay_of_sq_integrable hn hC hR_min_pos hη
        hshift hdiff hgrad hint
      refine ⟨M₁ - 1, by linarith, fun x hx hax ↦ ?_⟩
      have hx_cl : x ∈ closure (cylLeftHalf Ω M₁) := by
        rw [closure_cylLeftHalf hn]; exact ⟨hx, by linarith⟩
      have hcont_M₁ : ContinuousOn (fun z ↦ |w_inf z|) (closure (cylLeftHalf Ω M₁)) :=
        continuous_abs.comp_continuousOn (hcont.mono (closure_mono fun z hz ↦
          let ⟨hz1, hz2⟩ := mem_cylLeftHalf_iff.mp hz
          mem_cylLeftHalf_iff.mpr ⟨hz1, hz2.trans_le (by linarith)⟩))
      have : (𝓝[cylLeftHalf Ω M₁] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
      have hle_cl : |w_inf x| ≤ 3 * η / 4 :=
        le_of_tendsto ((hcont_M₁ x hx_cl).mono subset_closure)
          (eventually_nhdsWithin_of_forall fun z hz ↦
            let ⟨hz1, hz2⟩ := mem_cylLeftHalf_iff.mp hz; hM₁ z hz1 hz2)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hΩ_ne
      exact ⟨b, le_rfl, fun x hx _ ↦ by
        rw [hΩ_ne, closure_cylDomain hn, closure_empty, preimage_empty] at hx; exact hx.elim⟩
  · exact ⟨b, le_rfl, fun x hx _ ↦ by
      have hemp : cylDomain Ω = ∅ := by ext z; simp [hn]
      rw [hemp, closure_empty] at hx; exact hx.elim⟩

end UniformLeftTailDecay

end TauCeti.PDE

end
