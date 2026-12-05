module

public import PaperLib.Geometry.SpaceForm.BlaschkeRolling.SphereLocal

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Blaschke's Rolling Theorem in Spherical Space Forms

Two-dimensional gnomonic rolling proof, higher-dimensional slice reduction, curvature rescaling,
the full spherical Blaschke rolling theorem for spherical convex bodies in
`SpaceForm.SphereSpace n c` ($n \ge 2$, $c > 0$, $\lambda > 0$), and examples and counterexamples
(spherical $\lambda$-balls and lenses) on `SpaceForm.SphereSpace 2 1`.

## Main declarations

* `SpaceForm.subset_sphereLambdaBall_of_isLocallyLambdaConvex`,
  `SpaceForm.blaschke_rolling_sphere`,
  `SpaceForm.isLocallyLambdaConvexSphere_iff_isGloballyLambdaConvex`: the spherical Blaschke
  rolling theorem for spherical convex bodies in `SphereSpace n c` ($n \ge 2$, $c > 0$,
  $\lambda > 0$).
* `SpaceForm.isGloballyLambdaConvexSphere_sphereLambdaBall`,
  `SpaceForm.isLocallyLambdaConvexSphere_sphereLambdaBall`,
  `SpaceForm.not_isLocallyLambdaConvexSphere_closedBall_gt`,
  `SpaceForm.isGloballyLambdaConvexSphere_inter_sphereLambdaBall`,
  `SpaceForm.isLocallyLambdaConvexSphere_inter_sphereLambdaBall`,
  `SpaceForm.sphereLambdaLens`,
  `SpaceForm.isGloballyLambdaConvexSphere_lens_sphereSpace`,
  `SpaceForm.isLocallyLambdaConvexSphere_lens_sphereSpace`,
  `SpaceForm.lens_sphereSpace_isLambdaConvexBody`: examples and counterexamples
  (spherical $\lambda$-balls, intersections, and lenses) on `SphereSpace 2 1`.
-/

public section
noncomputable section

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Two-dimensional spherical Blaschke rolling theorem -/

section SphericalBlaschke2D

private abbrev En (n : ℕ) : Type := EuclideanSpace ℝ (Fin (n + 1))

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private def vec3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

private lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl

private lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl

private lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

private lemma vec3_eq_sum (a b c : ℝ) : vec3 a b c =
    a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
      c • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [vec3]

private lemma norm_sq_E3 (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

private lemma inner_E3 (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three, mul_comm]

private def mkSph2 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : SphereSpace 2 1 :=
  ⟨⟨vec3 a b c, mem_sphere_zero_iff_norm.mpr <| (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [norm_sq_E3, vec3_zero, vec3_one, vec3_two, one_pow]; exact h⟩⟩

private lemma coe_val_mkSph2 (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ((mkSph2 a b c h).val : E3) = vec3 a b c := rfl

private def reflY3 : E3 ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv :=
    { toFun := fun v ↦ vec3 (v 0) (-v 1) (v 2), invFun := fun v ↦ vec3 (v 0) (-v 1) (v 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec3, add_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec3]
      left_inv := fun _ ↦ by ext i; fin_cases i <;> simp [vec3]
      right_inv := fun _ ↦ by ext i; fin_cases i <;> simp [vec3] }
  norm_map' _ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_E3, norm_sq_E3]; simp [vec3_zero, vec3_one, vec3_two]

private lemma orthonormal_three_norm_eq {m : ℕ} {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin m)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₃ : ‖e₃‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) (v : E3) :
    ‖v 0 • e₁ + v 1 • e₂ + v 2 • e₃‖ = ‖v‖ := by
  have h123 : ⟪v 0 • e₁ + v 1 • e₂, v 2 • e₃⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h13,
      real_inner_smul_left, real_inner_smul_right, h23]; ring
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(v 0 • e₁ + v 1 • e₂) + v 2 • e₃‖ ^ 2 = ‖v‖ ^ 2
  rw [norm_add_sq_real, h123, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    h12, norm_smul (v 0) e₁, norm_smul (v 1) e₂, norm_smul (v 2) e₃, he₁, he₂, he₃,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, mul_one,
    sq_abs, sq_abs, sq_abs, norm_sq_E3]; ring

private lemma exists_slice_frame {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hsinR : 0 < Real.sin R)
    (hcosR : 0 ≤ Real.cos R) (p z y : SphereSpace n 1)
    (hpz : ⟪(p.val : En n), z.val⟫ = Real.cos R) :
    ∃ e₁ e₂ e₃ : En n, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧ e₃ = z.val ∧
      (p.val : En n) = Real.sin R • e₁ + Real.cos R • e₃ ∧
      ∃ v_y : E3, ‖v_y‖ = 1 ∧ (y.val : En n) = v_y 0 • e₁ + v_y 1 • e₂ + v_y 2 • e₃ := by
  obtain ⟨hn1, ho1, hp_eq⟩ :=
    unit_orth_of_inner_cos hsinR hcosR z.norm_val p.norm_val (by rw [real_inner_comm]; exact hpz)
  let e₃ : En n := z.val; let e₁ : En n := -((Real.sin R)⁻¹ • (Real.cos R • e₃ - p.val))
  have he₁ : ‖e₁‖ = 1 := by rw [norm_neg]; exact hn1
  have he₁₃ : ⟪e₁, e₃⟫ = 0 := by rw [real_inner_comm, inner_neg_right, ho1, neg_zero]
  have hp_decomp : (p.val : En n) = Real.sin R • e₁ + Real.cos R • e₃ := by
    rw [hp_eq]; dsimp only [e₁, e₃]; rw [smul_neg]; abel
  set a₁ : ℝ := ⟪(y.val : En n), e₁⟫; set a₃ : ℝ := ⟪(y.val : En n), e₃⟫
  set yp : En n := (y.val : En n) - a₁ • e₁ - a₃ • e₃
  obtain ⟨e₂, a₂, he₂, he₁₂, he₂₃, hy_eq⟩ : ∃ (e₂ : En n) (a₂ : ℝ), ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
      ⟪e₂, e₃⟫ = 0 ∧ (y.val : En n) = a₁ • e₁ + a₂ • e₂ + a₃ • e₃ := by
    by_cases hyp : yp = 0
    · obtain ⟨e₂, he₂, he₂₁, he₂₃⟩ := exists_unit_orth_two (by omega : 3 ≤ n + 1) e₁ e₃
      have h0 : (y.val : En n) - (a₁ • e₁ + a₃ • e₃) = 0 := by simpa [yp, sub_sub] using hyp
      exact ⟨e₂, 0, he₂, by rw [real_inner_comm]; exact he₂₁, he₂₃,
        by rw [sub_eq_zero.mp h0]; simp⟩
    · have hyp_pos : 0 < ‖yp‖ := norm_pos_iff.mpr hyp; let e₂ : En n := ‖yp‖⁻¹ • yp
      have hyp₁ : ⟪yp, e₁⟫ = 0 := by
        change ⟪(y.val : En n) - a₁ • e₁ - a₃ • e₃, e₁⟫ = 0
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left e₁ e₁ a₁,
          real_inner_smul_left e₃ e₁ a₃, real_inner_self_eq_norm_sq, he₁,
          real_inner_comm e₁ e₃, he₁₃]; ring
      have hyp₃ : ⟪yp, e₃⟫ = 0 := by
        change ⟪(y.val : En n) - a₁ • e₁ - a₃ • e₃, e₃⟫ = 0
        rw [inner_sub_left, inner_sub_left, real_inner_smul_left e₁ e₃ a₁,
          real_inner_smul_left e₃ e₃ a₃, real_inner_self_eq_norm_sq, z.norm_val, he₁₃]; ring
      exact ⟨e₂, ‖yp‖,
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyp_pos.le),
            inv_mul_cancel₀ hyp_pos.ne'],
        by rw [real_inner_comm, real_inner_smul_left, hyp₁, mul_zero],
        by rw [real_inner_smul_left, hyp₃, mul_zero],
        by simp only [e₂, smul_smul, mul_inv_cancel₀ hyp_pos.ne', one_smul, yp]; abel⟩
  refine ⟨e₁, e₂, e₃, he₁, he₂, z.norm_val, he₁₂, he₁₃, he₂₃, rfl, hp_decomp, vec3 a₁ a₂ a₃,
    ?_, by simp [vec3_zero, vec3_one, vec3_two, hy_eq]⟩
  have h := orthonormal_three_norm_eq he₁ he₂ z.norm_val he₁₂ he₁₃ he₂₃ (vec3 a₁ a₂ a₃)
  rw [vec3_zero, vec3_one, vec3_two, ← hy_eq, y.norm_val] at h; exact h.symm

private lemma exists_rot_E3 {R : ℝ} (hsin : 0 < Real.sin R) (hcos : 0 ≤ Real.cos R)
    (p z : SphereSpace 2 1) (hpz : ⟪(p.val : E3), z.val⟫ = Real.cos R) :
    ∃ e : E3 ≃ₗᵢ[ℝ] E3,
      e z.val = vec3 0 0 1 ∧ e p.val = vec3 (Real.sin R) 0 (Real.cos R) := by
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, h12, h13, h23, he₃_eq, hp_eq, _⟩ :=
    exists_slice_frame (by decide : 2 ≤ 2) hsin hcos p z p hpz
  let L : E3 →ₗ[ℝ] E3 :=
    { toFun := fun v ↦ v 0 • e₁ + v 1 • e₂ + v 2 • e₃
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hL_norm : ∀ v : E3, ‖L v‖ = ‖v‖ := orthonormal_three_norm_eq he₁ he₂ he₃ h12 h13 h23
  let e_inv : E3 ≃ₗᵢ[ℝ] E3 :=
    { toLinearEquiv := LinearEquiv.ofInjectiveEndo L fun u v huv ↦ by
        have h0 : ‖L (u - v)‖ = 0 := by rw [map_sub, huv, sub_self, norm_zero]
        rwa [hL_norm, norm_eq_zero, sub_eq_zero] at h0
      norm_map' := hL_norm }
  refine ⟨e_inv.symm, e_inv.symm_apply_eq.mpr (by
      change (z.val : E3) = (vec3 0 0 1) 0 • e₁ + (vec3 0 0 1) 1 • e₂ + (vec3 0 0 1) 2 • e₃
      simp [vec3_zero, vec3_one, vec3_two, he₃_eq]),
    e_inv.symm_apply_eq.mpr (by
      change (p.val : E3) = (vec3 (Real.sin R) 0 (Real.cos R)) 0 • e₁ +
        (vec3 (Real.sin R) 0 (Real.cos R)) 1 • e₂ + (vec3 (Real.sin R) 0 (Real.cos R)) 2 • e₃
      rw [hp_eq]; simp [vec3_zero, vec3_one, vec3_two])⟩

private lemma isSphereConvexBody_ofLinearIsometryEquiv_image {n : ℕ} {c : ℝ}
    (e : En n ≃ₗᵢ[ℝ] En n) {S : Set (SphereSpace n c)} (hS : IsSphereConvexBody S) :
    IsSphereConvexBody (SphereSpace.ofLinearIsometryEquiv e '' S) := by
  let φ := SphereSpace.ofLinearIsometryEquiv (c := c) e
  rcases isSphereConvexBody_iff.mp hS with ⟨hSc, hSv, ⟨o, ho⟩, u, hu⟩
  refine isSphereConvexBody_iff.mpr ⟨hSc.image φ.continuous,
    SphereSpace.isSphereConvex_ofLinearIsometryEquiv_image e hSv,
    ⟨φ o, by
      change φ.toHomeomorph o ∈ interior (φ.toHomeomorph '' S)
      rw [← φ.toHomeomorph.image_interior]; exact mem_image_of_mem _ ho⟩,
    φ u, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  dsimp only [φ]
  rw [SphereSpace.coe_val_ofLinearIsometryEquiv, SphereSpace.coe_val_ofLinearIsometryEquiv,
    e.inner_map_map]
  exact hu y hy

private lemma isLocallyLambdaConvexSphere_ofLinearIsometryEquiv_image {n : ℕ} {c lam : ℝ}
    (e : En n ≃ₗᵢ[ℝ] En n) {S : Set (SphereSpace n c)} (hS : IsLocallyLambdaConvexSphere c lam S) :
    IsLocallyLambdaConvexSphere c lam (SphereSpace.ofLinearIsometryEquiv e '' S) := by
  let φ := SphereSpace.ofLinearIsometryEquiv (c := c) e
  rw [isLocallyLambdaConvexSphere_iff] at hS ⊢; intro q hq
  change q ∈ frontier (φ.toHomeomorph '' S) at hq
  rw [← φ.toHomeomorph.image_frontier] at hq; rcases hq with ⟨q₀, hq₀, rfl⟩
  obtain ⟨w₀, V, hV, hw₀, hV_sub⟩ := hS q₀ hq₀
  refine ⟨φ w₀, φ '' V, φ.toHomeomorph.isOpenMap.image_mem_nhds hV,
    Metric.mem_sphere.mpr ((φ.dist_eq q₀ w₀).trans (Metric.mem_sphere.mp hw₀)), ?_⟩
  rintro x ⟨⟨v, hvV, rfl⟩, hxfr⟩
  change φ.toHomeomorph v ∈ frontier (φ.toHomeomorph '' S) at hxfr
  rw [← φ.toHomeomorph.image_frontier] at hxfr; rcases hxfr with ⟨v', hv'fr, hv'eq⟩
  rw [← SphereSpace.ofLinearIsometryEquiv_sphereLambdaBall e w₀]
  exact mem_image_of_mem _ (hV_sub ⟨hvV, φ.injective hv'eq ▸ hv'fr⟩)

private lemma sqrt_one_add_sq_quad_upper (t₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, |t - t₀| < δ → Real.sqrt (1 + t ^ 2) ≤ Real.sqrt (1 + t₀ ^ 2) +
      (t₀ / Real.sqrt (1 + t₀ ^ 2)) * (t - t₀) +
      (1 / (2 * Real.sqrt (1 + t₀ ^ 2) ^ 3) + ε) * (t - t₀) ^ 2 := by
  set s₀ : ℝ := Real.sqrt (1 + t₀ ^ 2); have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  let B : ℝ → ℝ := fun t ↦ s₀ + (t₀ / s₀) * (t - t₀)
  let D : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2) + B t
  have hD_cont : Continuous D := by dsimp only [D, B]; fun_prop
  have hD_t₀ : D t₀ = 2 * s₀ := by simp only [D, B, sub_self, mul_zero, add_zero]; ring
  have hinv_cont : ContinuousAt (fun t ↦ (s₀ ^ 2 * D t)⁻¹) t₀ :=
    (continuous_const.mul hD_cont).continuousAt.inv₀
      (by change s₀ ^ 2 * D t₀ ≠ 0; rw [hD_t₀]; positivity)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp <|
    (hD_cont.continuousAt.eventually (Ioi_mem_nhds (by rw [hD_t₀]; positivity))).and
      (hinv_cont.eventually (Iio_mem_nhds (show (s₀ ^ 2 * D t₀)⁻¹ < 1 / (2 * s₀ ^ 3) + ε by
        have : (s₀ ^ 2 * D t₀)⁻¹ = 1 / (2 * s₀ ^ 3) := by rw [hD_t₀]; field_simp [hs₀.ne']
        linarith)))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩; obtain ⟨hDt_pos, hinv_lt⟩ := hδ_sub (by rwa [Real.dist_eq])
  have hdiff : Real.sqrt (1 + t ^ 2) ^ 2 - B t ^ 2 = (t - t₀) ^ 2 / s₀ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; dsimp only [B]; field_simp [hs₀.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t₀ ^ 2 by positivity)]
  have hAB : Real.sqrt (1 + t ^ 2) - B t = (t - t₀) ^ 2 * (s₀ ^ 2 * D t)⁻¹ := by
    rw [(eq_div_iff hDt_pos.ne').mpr (by dsimp only [D]; nlinarith [hdiff] :
      (Real.sqrt (1 + t ^ 2) - B t) * D t = (t - t₀) ^ 2 / s₀ ^ 2)]
    field_simp [hs₀.ne', hDt_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hinv_lt.le (sq_nonneg (t - t₀))
  dsimp only [B] at hAB
  linarith

private lemma local_quadratic_lower_bound_of_sphereBall {lam t₀ : ℝ} (hlam : 0 < lam)
    {f : ℝ → ℝ} (hf_cont : ContinuousAt f t₀) {ν : E3} (hν_norm : ‖ν‖ = 1)
    (hν2_neg : ν 2 < 0) (hν_orth : ⟪vec3 t₀ 1 (f t₀), ν⟫ = 0)
    (hsupp : ∀ᶠ t in 𝓝 t₀, f t₀ + (-(ν 0) / ν 2) * (t - t₀) ≤ f t)
    (hball : ∀ᶠ t in 𝓝 t₀, Real.cos (sphereLambdaRadius 1 lam) * ‖vec3 t 1 (f t)‖ ≤
      ⟪vec3 t 1 (f t), Real.cos (sphereLambdaRadius 1 lam) •
        (‖vec3 t₀ 1 (f t₀)‖⁻¹ • vec3 t₀ 1 (f t₀)) - Real.sin (sphereLambdaRadius 1 lam) • ν⟫)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ t, |t - t₀| < δ →
      f t₀ + (-(ν 0) / ν 2) * (t - t₀) +
        (lam / (2 * Real.sqrt (1 + t₀ ^ 2) ^ 3) - ε) * (t - t₀) ^ 2 ≤ f t := by
  obtain ⟨_, _, hsinR, hcosR, hcot⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; set m : ℝ := -(ν 0) / ν 2
  set s₀ : ℝ := Real.sqrt (1 + t₀ ^ 2); set u : ℝ → E3 := fun t ↦ vec3 t 1 (f t)
  set N₀ : ℝ := ‖u t₀‖; have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hN₀_sq : N₀ ^ 2 = t₀ ^ 2 + 1 + f t₀ ^ 2 := by
    rw [norm_sq_E3]; simp [u, vec3_zero, vec3_one, vec3_two]
  have hN₀_pos : 0 < N₀ := by nlinarith [norm_nonneg (u t₀), hN₀_sq, sq_nonneg t₀, sq_nonneg (f t₀)]
  have hν0_eq : ν 0 = -m * ν 2 := by
    dsimp only [m]; rw [neg_div, neg_neg, div_mul_cancel₀ _ hν2_neg.ne]
  have hν1_eq : ν 1 = (m * t₀ - f t₀) * ν 2 := by
    rw [inner_E3] at hν_orth; simp only [vec3_zero, vec3_one, vec3_two, hν0_eq] at hν_orth; linarith
  set C₀ : ℝ := 1 + m ^ 2 + (m * t₀ - f t₀) ^ 2
  have hC₀_eq : (-ν 2) ^ 2 * C₀ = 1 := by
    have h1 := norm_sq_E3 ν; rw [hν_norm, one_pow, hν0_eq, hν1_eq] at h1; dsimp only [C₀]; nlinarith
  have hνN_pos : 0 < (-ν 2) * N₀ := mul_pos (neg_pos.mpr hν2_neg) hN₀_pos
  have hνN_le : (-ν 2) * N₀ ≤ s₀ := by
    have h1 : N₀ ^ 2 ≤ (1 + t₀ ^ 2) * C₀ := by
      have hid : (1 + t₀ ^ 2) * C₀ = N₀ ^ 2 + (m * (1 + t₀ ^ 2) - t₀ * f t₀) ^ 2 := by
        dsimp only [C₀]; rw [hN₀_sq]; ring
      nlinarith [sq_nonneg (m * (1 + t₀ ^ 2) - t₀ * f t₀)]
    have hsq : ((-ν 2) * N₀) ^ 2 ≤ s₀ ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (-ν 2)), hC₀_eq]
    nlinarith [hνN_pos, hs₀_pos]
  have hlim_ge : lam / (2 * s₀ ^ 3) ≤ lam * C₀ / (2 * (-ν 2) * N₀ ^ 3) := by
    rw [show lam * C₀ / (2 * (-ν 2) * N₀ ^ 3) = lam / (2 * ((-ν 2) * N₀) ^ 3) by
      rw [eq_inv_of_mul_eq_one_right hC₀_eq]; field_simp [(neg_pos.mpr hν2_neg).ne', hN₀_pos.ne']]
    exact div_le_div_of_nonneg_left hlam.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hνN_pos.le hνN_le 3) zero_le_two)
  set K₀ : ℝ := lam / s₀ ^ 3; set L₀ : ℝ := |m + t₀ * (m * t₀ - f t₀)|
  have hu_cont : ContinuousAt u t₀ :=
    (by simp only [vec3_eq_sum]; fun_prop : Continuous fun p : ℝ × ℝ ↦ vec3 p.1 1 p.2)
      |>.continuousAt.comp (continuousAt_id.prodMk hf_cont)
  let D : ℝ → ℝ := fun t ↦ ‖u t‖ + N₀⁻¹ * ⟪u t, u t₀⟫
  have hD_cont : ContinuousAt D t₀ :=
    hu_cont.norm.add (continuousAt_const.mul (hu_cont.inner continuousAt_const))
  have hD_at : D t₀ = 2 * N₀ := by
    dsimp only [D]; rw [real_inner_self_eq_norm_sq]; field_simp [hN₀_pos.ne']; ring
  let Q : ℝ → ℝ := fun t ↦ lam * (C₀ - 2 * L₀ * K₀ * |t - t₀|) / ((-ν 2) * N₀ ^ 2 * D t)
  have hQ_cont : ContinuousAt Q t₀ :=
    (by fun_prop : ContinuousAt (fun t ↦ lam * (C₀ - 2 * L₀ * K₀ * |t - t₀|)) t₀).div
      (continuousAt_const.mul hD_cont)
      (by change (-ν 2) * N₀ ^ 2 * D t₀ ≠ 0; rw [hD_at]; positivity [neg_pos.mpr hν2_neg])
  have hQ_gt0 : lam / (2 * s₀ ^ 3) - ε < Q t₀ := by
    have : Q t₀ = lam * C₀ / (2 * (-ν 2) * N₀ ^ 3) := by
      dsimp only [Q]; rw [sub_self, abs_zero, mul_zero, sub_zero, hD_at]; ring
    linarith
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp <|
    (hD_cont.eventually (Ioi_mem_nhds (by rw [hD_at]; positivity))).and
      ((hQ_cont.eventually (Ioi_mem_nhds hQ_gt0)).and (hsupp.and hball))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨hDt_pos, hQt_gt, hsup_t, hball_t⟩ := hδ_sub (by rwa [Real.dist_eq])
  set d : ℝ := t - t₀; set r : ℝ := f t - f t₀ - m * d
  have hr_nn : 0 ≤ r := by dsimp only [r, d]; linarith
  by_cases hr_big : K₀ * d ^ 2 ≤ r
  · have hK : lam / (2 * s₀ ^ 3) - ε ≤ K₀ := by
      have : 0 < K₀ := by dsimp only [K₀]; positivity
      have : lam / (2 * s₀ ^ 3) = K₀ / 2 := by dsimp only [K₀]; ring
      linarith
    have := mul_le_mul_of_nonneg_right hK (sq_nonneg d); dsimp only [r, d] at hr_big; linarith
  · push Not at hr_big
    have huν : ⟪u t, ν⟫ = r * ν 2 := by
      rw [inner_E3]; simp only [u, vec3_zero, vec3_one, vec3_two, hν0_eq, hν1_eq]
      dsimp only [r, d]; ring
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      huν] at hball_t
    have hlag : N₀ ^ 2 * ‖u t‖ ^ 2 - ⟪u t, u t₀⟫ ^ 2 =
        C₀ * d ^ 2 + 2 * d * r * (m + t₀ * (m * t₀ - f t₀)) + r ^ 2 * (1 + t₀ ^ 2) := by
      rw [hN₀_sq, norm_sq_E3, inner_E3]; simp only [u, vec3_zero, vec3_one, vec3_two]
      rw [show f t = f t₀ + m * d + r by dsimp only [r]; ring,
        show t = t₀ + d by dsimp only [d]; ring]; dsimp only [C₀]; ring
    have hcross : |2 * d * r * (m + t₀ * (m * t₀ - f t₀))| ≤ 2 * L₀ * K₀ * |d| * d ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg hr_nn]
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_big.le
        (by positivity : 0 ≤ 2 * |d|)) (abs_nonneg (m + t₀ * (m * t₀ - f t₀)))
      dsimp only [L₀]; linarith
    have hdiff_ge : (C₀ - 2 * L₀ * K₀ * |d|) * d ^ 2 / (N₀ ^ 2 * D t) ≤
        ‖u t‖ - N₀⁻¹ * ⟪u t, u t₀⟫ := by
      rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hN₀_pos) hDt_pos)]
      have hid : (‖u t‖ - N₀⁻¹ * ⟪u t, u t₀⟫) * (N₀ ^ 2 * D t) =
          N₀ ^ 2 * ‖u t‖ ^ 2 - ⟪u t, u t₀⟫ ^ 2 := by
        dsimp only [D]; field_simp [hN₀_pos.ne']; ring
      linarith [(abs_le.mp hcross).1, mul_nonneg (sq_nonneg r) (by positivity : 0 ≤ 1 + t₀ ^ 2)]
    have hr_ge : Q t * d ^ 2 ≤ r := by
      have h2 : Real.cos R * ((C₀ - 2 * L₀ * K₀ * |d|) * d ^ 2 / (N₀ ^ 2 * D t)) ≤
          Real.sin R * ((-ν 2) * r) :=
        (mul_le_mul_of_nonneg_left hdiff_ge hcosR.le).trans (by linarith)
      have h3 : lam * ((C₀ - 2 * L₀ * K₀ * |d|) * d ^ 2 / (N₀ ^ 2 * D t)) ≤ (-ν 2) * r := by
        have hc : Real.cos R / Real.sin R = lam := hcot
        rw [← hc, div_mul_eq_mul_div, div_le_iff₀ hsinR]; linarith
      rw [show Q t * d ^ 2 =
          lam * ((C₀ - 2 * L₀ * K₀ * |d|) * d ^ 2 / (N₀ ^ 2 * D t)) / (-ν 2) by
        dsimp only [Q, d]; field_simp [(neg_pos.mpr hν2_neg).ne', hN₀_pos.ne', hDt_pos.ne'],
        div_le_iff₀ (neg_pos.mpr hν2_neg)]; linarith
    have := mul_le_mul_of_nonneg_right hQt_gt.le (sq_nonneg d); dsimp only [r, d] at hr_ge; linarith

private lemma vec3_mid_ne_zero (q : ℝ × ℝ) : vec3 q.1 1 q.2 ≠ 0 := fun h ↦ by
  have := congrArg (fun v : E3 ↦ v 1) h; simp [vec3_one] at this

private def gnomonicMap2D (q : ℝ × ℝ) : SphereSpace 2 1 :=
  projSphere (c := 1) (vec3 q.1 1 q.2) (vec3_mid_ne_zero q)

private lemma coe_val_gnomonicMap2D (q : ℝ × ℝ) :
    ((gnomonicMap2D q).val : E3) = ‖vec3 q.1 1 q.2‖⁻¹ • vec3 q.1 1 q.2 :=
  coe_val_projSphere _ _

private lemma continuous_gnomonicMap2D : Continuous gnomonicMap2D := by
  have hv : Continuous (fun q : ℝ × ℝ ↦ vec3 q.1 1 q.2) := by simp only [vec3_eq_sum]; fun_prop
  have hfun : gnomonicMap2D = fun q ↦
      ⟨⟨‖vec3 q.1 1 q.2‖⁻¹ • vec3 q.1 1 q.2, unit_sphere_mem_of_ne_zero (vec3_mid_ne_zero q)⟩⟩ :=
    funext fun q ↦ SphereSpace.ext (Subtype.ext (coe_val_gnomonicMap2D q))
  rw [hfun]
  exact continuous_mkSphere
    ((hv.norm.inv₀ fun q ↦ norm_ne_zero_iff.mpr (vec3_mid_ne_zero q)).smul hv)
    (fun q ↦ unit_sphere_mem_of_ne_zero (vec3_mid_ne_zero q))

private lemma gnomonicMap2D_inv (x : SphereSpace 2 1) (hx1 : 0 < (x.val : E3) 1) :
    gnomonicMap2D ((x.val : E3) 0 / (x.val : E3) 1, (x.val : E3) 2 / (x.val : E3) 1) = x := by
  set xv : E3 := x.val.val; apply SphereSpace.ext; apply Subtype.ext
  rw [coe_val_gnomonicMap2D]
  have hv : vec3 (xv 0 / xv 1) 1 (xv 2 / xv 1) = (xv 1)⁻¹ • xv := by
    ext i; fin_cases i <;> simp [vec3, div_eq_inv_mul, inv_mul_cancel₀ hx1.ne']
  rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx1.le), x.norm_val, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ hx1.ne', one_smul]

private lemma convex_preimage_gnomonicMap2D {K : Set (SphereSpace 2 1)} (hK : IsSphereConvex K) :
    Convex ℝ (gnomonicMap2D ⁻¹' K) := fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ by
  change gnomonicMap2D (a • q₁ + b • q₂) ∈ K
  let v : E3 := a • vec3 q₁.1 1 q₁.2 + b • vec3 q₂.1 1 q₂.2
  have hv_eq : v = vec3 (a * q₁.1 + b * q₂.1) 1 (a * q₁.2 + b * q₂.2) := by
    ext i; fin_cases i <;> simp [v, vec3, hab]
  refine (isSphereConvex_iff.mp hK) (gnomonicMap2D q₁) hq₁ (gnomonicMap2D q₂) hq₂
    (mem_sphereGeodesicSegment.mpr ⟨‖v‖⁻¹ * a * ‖vec3 q₁.1 1 q₁.2‖,
      ‖v‖⁻¹ * b * ‖vec3 q₂.1 1 q₂.2‖, by positivity, by positivity, ?_⟩)
  rw [coe_val_gnomonicMap2D, coe_val_gnomonicMap2D, coe_val_gnomonicMap2D]
  change ‖vec3 (a * q₁.1 + b * q₂.1) 1 (a * q₁.2 + b * q₂.2)‖⁻¹ •
    vec3 (a * q₁.1 + b * q₂.1) 1 (a * q₁.2 + b * q₂.2) = _
  rw [← hv_eq, smul_smul, smul_smul,
    show ‖v‖⁻¹ * a * ‖vec3 q₁.1 1 q₁.2‖ * ‖vec3 q₁.1 1 q₁.2‖⁻¹ = ‖v‖⁻¹ * a by
      field_simp [norm_ne_zero_iff.mpr (vec3_mid_ne_zero q₁)],
    show ‖v‖⁻¹ * b * ‖vec3 q₂.1 1 q₂.2‖ * ‖vec3 q₂.1 1 q₂.2‖⁻¹ = ‖v‖⁻¹ * b by
      field_simp [norm_ne_zero_iff.mpr (vec3_mid_ne_zero q₂)],
    mul_smul, mul_smul, ← smul_add]

private lemma gnomonic_tendsto_atTop {lam ty C : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_lo : ∀ t ≥ ty, lam * t ≤ f t) (hf_hi : ∀ t ≥ ty, f t ≤ lam * t + C) {p : SphereSpace 2 1}
    (hp_eq : (p.val : E3) =
      vec3 (Real.sin (sphereLambdaRadius 1 lam)) 0 (Real.cos (sphereLambdaRadius 1 lam))) :
    Tendsto (fun t ↦ gnomonicMap2D (t, f t)) atTop (𝓝 p) := by
  obtain ⟨_, _, hsinR, _, hcot⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam
  have h1_cs : Real.cos R = lam * Real.sin R := by
    have hc : Real.cos R / Real.sin R = lam := hcot; rw [← hc]; field_simp [hsinR.ne']
  have hsin_eq : Real.sin R = (Real.sqrt (1 + lam ^ 2))⁻¹ := by
    have h2 : (Real.sqrt (1 + lam ^ 2) * Real.sin R) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
      have hid := Real.sin_sq_add_cos_sq R; rw [h1_cs] at hid; linarith
    exact eq_inv_of_mul_eq_one_right ((sq_eq_sq₀ (by positivity) zero_le_one).mp h2)
  have hdiv_tend : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 lam) := by
    have hhi_tend : Tendsto (fun t : ℝ ↦ lam + C / t) atTop (𝓝 lam) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := lam)).add ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max ty 1)] with t ht
      rw [le_div_iff₀ (lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht))]
      exact hf_lo t ((le_max_left _ _).trans ht)
    · filter_upwards [Filter.eventually_ge_atTop (max ty 1)] with t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
      rw [div_le_iff₀ ht0]; field_simp [ht0.ne']; linarith [hf_hi t ((le_max_left _ _).trans ht)]
  have hrad_inv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹) atTop
      (𝓝 (Real.sin R)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹ ^ 2 + (f t / t) ^ 2) atTop (𝓝 (1 + 0 ^ 2 + lam ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.pow 2)).add
        (hdiv_tend.pow 2)
    rw [zero_pow two_ne_zero, add_zero] at h1; rw [hsin_eq]
    exact ((Real.continuous_sqrt.tendsto _).comp h1).inv₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine tendsto_sphereSpace_of_val (Tendsto.congr' ?_ (by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹)
        atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.mul hrad_inv
    have h2 : Tendsto (fun t : ℝ ↦ (f t / t) * (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹)
        atTop (𝓝 (Real.cos R)) := h1_cs ▸ hdiv_tend.mul hrad_inv
    rw [hp_eq, vec3_eq_sum]; simp only [vec3_eq_sum]
    exact ((hrad_inv.smul_const _).add (h0.smul_const _)).add (h2.smul_const _) :
      Tendsto (fun t ↦ vec3 (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹
        (t⁻¹ * (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹)
        ((f t / t) * (Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2))⁻¹)) atTop (𝓝 (p.val : E3))))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hrp : 0 < Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hN : ‖vec3 t 1 (f t)‖ = t * Real.sqrt (1 + t⁻¹ ^ 2 + (f t / t) ^ 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [norm_sq_E3, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [vec3_zero, vec3_one, vec3_two]; field_simp [ht0.ne']
  rw [coe_val_gnomonicMap2D]; ext i; fin_cases i
  · change (vec3 _ _ _) 0 = ‖vec3 t 1 (f t)‖⁻¹ * (vec3 t 1 (f t)) 0
    rw [vec3_zero, vec3_zero, hN]; field_simp [ht0.ne', hrp.ne']
  · change (vec3 _ _ _) 1 = ‖vec3 t 1 (f t)‖⁻¹ * (vec3 t 1 (f t)) 1
    rw [vec3_one, vec3_one, hN]; field_simp [ht0.ne', hrp.ne']
  · change (vec3 _ _ _) 2 = ‖vec3 t 1 (f t)‖⁻¹ * (vec3 t 1 (f t)) 2
    rw [vec3_two, vec3_two, hN]; field_simp [ht0.ne', hrp.ne']

private lemma gnomonic_normal_coord_neg {G : Set (ℝ × ℝ)} (hG_conv : Convex ℝ G)
    {I : Set ℝ} {f : ℝ → ℝ} (hf_mem : ∀ t ∈ I, (t, f t) ∈ G)
    (hf_le : ∀ {t w}, (t, w) ∈ G → f t ≤ w) {ty wy t₀ : ℝ}
    (hy_intG : (ty, wy) ∈ interior G) (ht₀ : t₀ ∈ interior I)
    {ν : E3} (hν_norm : ‖ν‖ = 1) (hν_orth : ⟪vec3 t₀ 1 (f t₀), ν⟫ = 0)
    (hν_G : ∀ q ∈ G, ⟪vec3 q.1 1 q.2, ν⟫ ≤ 0) : ν 2 < 0 := by
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (ty, wy) hy_intG
  have hpm : ∀ sgn : ℝ, |sgn| = 1 → (ty, wy + sgn * (r / 2)) ∈ G := fun sgn hsgn ↦
    interior_subset <| hr_sub <| by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hr, by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn, one_mul, abs_of_pos (half_pos hr)]
        exact half_lt_self hr⟩
  have hhi : (ty, wy + r / 2) ∈ G := by simpa using hpm 1 (by norm_num)
  have hlo : (ty, wy - r / 2) ∈ G := by simpa [sub_eq_add_neg] using hpm (-1) (by norm_num)
  obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  have hη_I : ∀ sgn : ℝ, |sgn| = 1 → t₀ + sgn * (η / 2) ∈ I := fun sgn hsgn ↦
    interior_subset <| hη_sub <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, hsgn, one_mul,
        abs_of_pos (half_pos hη)]; exact half_lt_self hη
  obtain ⟨w₁, hw₁_gt, hw₁_G⟩ : ∃ w₁ > f t₀, (t₀, w₁) ∈ G := by
    by_cases heq : t₀ = ty; · subst heq; exact ⟨wy + r / 2, by linarith [hf_le hlo], hhi⟩
    · let sgn : ℝ := if ty < t₀ then 1 else -1
      have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      let t₃ : ℝ := t₀ + sgn * (η / 2); let α : ℝ := (t₀ - ty) / (t₃ - ty)
      have hα : α ∈ Ioo (0 : ℝ) 1 := by
        dsimp only [α, t₃, sgn]; split_ifs with hlt
        · exact ⟨div_pos (sub_pos.mpr hlt) (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith)⟩
        · have := lt_of_le_of_ne (not_lt.mp hlt) heq
          exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
            (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
      have hcomb : (1 - α) * ty + α * t₃ = t₀ := by
        have hne : t₃ - ty ≠ 0 := by
          dsimp only [t₃, sgn]
          split_ifs with hlt <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp hlt) heq]]
        dsimp only [α]; field_simp [hne]; ring
      have h1 : (t₀, (1 - α) * (wy + r / 2) + α * f t₃) ∈ G := by
        simpa [hcomb] using hG_conv hhi (hf_mem t₃ (hη_I sgn hsgn))
          (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
      have h2 : (t₀, (1 - α) * (wy - r / 2) + α * f t₃) ∈ G := by
        simpa [hcomb] using hG_conv hlo (hf_mem t₃ (hη_I sgn hsgn))
          (sub_nonneg.mpr hα.2.le) hα.1.le (sub_add_cancel 1 α)
      exact ⟨_, by nlinarith [hf_le h2, sub_pos.mpr hα.2], h1⟩
  have hν2_le : ν 2 ≤ 0 := by
    have h1 := hν_G (t₀, w₁) hw₁_G; have h2 := hν_orth
    rw [inner_E3] at h1 h2; simp only [vec3_zero, vec3_one, vec3_two] at h1 h2
    exact nonpos_of_mul_nonpos_right (show (w₁ - f t₀) * ν 2 ≤ 0 by linarith) (sub_pos.mpr hw₁_gt)
  refine lt_of_le_of_ne hν2_le fun hν2_zero ↦ ?_
  have hp1 := hν_G (t₀ + 1 * (η / 2), f (t₀ + 1 * (η / 2))) (hf_mem _ (hη_I 1 (by norm_num)))
  have hm1 := hν_G (t₀ + (-1) * (η / 2), f (t₀ + (-1) * (η / 2)))
    (hf_mem _ (hη_I (-1) (by norm_num)))
  have h2 := hν_orth; rw [inner_E3] at hp1 hm1 h2
  simp only [vec3_zero, vec3_one, vec3_two, hν2_zero, mul_zero, add_zero] at hp1 hm1 h2
  have hν0 : ν 0 = 0 := (mul_eq_zero.mp (le_antisymm (show (η / 2) * ν 0 ≤ 0 by linarith)
    (show 0 ≤ (η / 2) * ν 0 by linarith))).resolve_left (half_pos hη).ne'
  have hsq := norm_sq_E3 ν
  rw [hν_norm, hν0, show ν 1 = 0 by rw [hν0] at h2; linarith, hν2_zero] at hsq; norm_num at hsq

private lemma gnomonic_diff_convexOn {lam : ℝ} (hlam : 0 < lam) {K : Set (SphereSpace 2 1)}
    (hK : IsSphereConvexBody K) (hloc : IsLocallyLambdaConvexSphere 1 lam K)
    {G : Set (ℝ × ℝ)} (hG_eq : G = gnomonicMap2D ⁻¹' K) {I : Set ℝ} (hI_eq : I = Prod.fst '' G)
    {f : ℝ → ℝ} (hf_mem : ∀ t ∈ I, (t, f t) ∈ G) (hf_le : ∀ {t w}, (t, w) ∈ G → f t ≤ w)
    {ty wy : ℝ} (hy_intG : (ty, wy) ∈ interior G) :
    ConvexOn ℝ (interior I) (fun t ↦ f t - lam * Real.sqrt (1 + t ^ 2)) := by
  obtain ⟨hR0, hRpi, hsinR, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; subst hG_eq hI_eq
  rcases isSphereConvexBody_iff.mp hK with ⟨hK_cpt, hK_conv, _, u₀, hu₀⟩
  have hG_conv : Convex ℝ (gnomonicMap2D ⁻¹' K) := convex_preimage_gnomonicMap2D hK_conv
  have hI_conv : Convex ℝ (Prod.fst '' (gnomonicMap2D ⁻¹' K)) :=
    hG_conv.linear_image (LinearMap.fst ℝ ℝ ℝ)
  have hf_conv : ConvexOn ℝ (Prod.fst '' (gnomonicMap2D ⁻¹' K)) f :=
    ⟨hI_conv, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦
      hf_le (hG_conv (hf_mem t₁ ht₁) (hf_mem t₂ ht₂) ha hb hab)⟩
  refine convexOn_of_local_quadratic_support hI_conv.interior
    (hf_conv.continuousOn_interior.sub (continuousOn_const.mul (by fun_prop))) fun t₀ ht₀ ↦ ?_
  have ht₀_I := interior_subset ht₀; set q₀ : SphereSpace 2 1 := gnomonicMap2D (t₀, f t₀)
  have hq_fr : q₀ ∈ frontier K := by
    refine ⟨subset_closure (hf_mem t₀ ht₀_I), fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage continuous_gnomonicMap2D).mem_nhds hint)
    linarith [hf_le (preimage_mono interior_subset (hδ_sub (show (t₀, f t₀ - δ / 2) ∈
      Metric.ball (t₀, f t₀) δ by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hδ, by
          rw [Real.dist_eq, show f t₀ - δ / 2 - f t₀ = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ)]; exact half_lt_self hδ⟩)))]
  obtain ⟨w₀, V₀, hV₀, hw₀_sph, hV₀_fr⟩ := (isLocallyLambdaConvexSphere_iff.mp hloc) q₀ hq_fr
  obtain ⟨V, hV, hVK⟩ := (isLocallyLambdaConvexSphere_iff_local_body (by decide : 2 ≤ 2)
    zero_lt_one hlam hK_cpt.isClosed hK_conv hq_fr hw₀_sph).mp ⟨V₀, hV₀, hV₀_fr⟩
  obtain ⟨hν_norm, hν_orth_q, hw₀_eq⟩ := unit_orth_of_inner_cos hsinR hcosR.le q₀.norm_val
    w₀.norm_val (unit_inner_of_mem_sphere hw₀_sph)
  let ν : E3 := (Real.sin R)⁻¹ • (Real.cos R • (q₀.val : E3) - w₀.val)
  have hν_orth : ⟪vec3 t₀ 1 (f t₀), ν⟫ = 0 := (mul_eq_zero.mp
    ((real_inner_smul_left _ _ _).symm.trans (coe_val_gnomonicMap2D (t₀, f t₀) ▸ hν_orth_q)))
    |>.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr (vec3_mid_ne_zero (t₀, f t₀))))
  have hν_G : ∀ q ∈ gnomonicMap2D ⁻¹' K, ⟪vec3 q.1 1 q.2, ν⟫ ≤ 0 := fun q hq ↦ by
    have h' := inner_ge_cos_mul_of_local_sphereBall hlam hK_conv hu₀ (hf_mem t₀ ht₀_I) hw₀_sph
      hV hVK hq
    rw [hw₀_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at h'
    have h1 : ⟪((gnomonicMap2D q).val : E3), ν⟫ ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith) hsinR
    rw [coe_val_gnomonicMap2D, real_inner_smul_left] at h1
    exact nonpos_of_mul_nonpos_right h1 (inv_pos.mpr (norm_pos_iff.mpr (vec3_mid_ne_zero q)))
  have hν2_neg : ν 2 < 0 :=
    gnomonic_normal_coord_neg hG_conv hf_mem hf_le hy_intG ht₀ hν_norm hν_orth hν_G
  set m : ℝ := -(ν 0) / ν 2; set s₀ : ℝ := Real.sqrt (1 + t₀ ^ 2)
  have hsupp_f : ∀ᶠ t in 𝓝 t₀, f t₀ + m * (t - t₀) ≤ f t := by
    filter_upwards [isOpen_interior.mem_nhds ht₀] with t ht
    have h1 := hν_G (t, f t) (hf_mem t (interior_subset ht)); have h2 := hν_orth
    rw [inner_E3] at h1 h2; simp only [vec3_zero, vec3_one, vec3_two] at h1 h2
    have h3 : ν 0 = -m * ν 2 := by
      dsimp only [m]; rw [neg_div, neg_neg, div_mul_cancel₀ _ hν2_neg.ne]
    rw [h3] at h1 h2; linarith [nonneg_of_mul_nonpos_left
      (show (f t - f t₀ - m * (t - t₀)) * ν 2 ≤ 0 by linarith) hν2_neg]
  have hf_cont_at : ContinuousAt f t₀ :=
    hf_conv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds ht₀)
  have hball_f : ∀ᶠ t in 𝓝 t₀, Real.cos R * ‖vec3 t 1 (f t)‖ ≤
      ⟪vec3 t 1 (f t),
        Real.cos R • (‖vec3 t₀ 1 (f t₀)‖⁻¹ • vec3 t₀ 1 (f t₀)) - Real.sin R • ν⟫ := by
    filter_upwards [isOpen_interior.mem_nhds ht₀,
      (continuous_gnomonicMap2D.continuousAt.comp
        (continuousAt_id.prodMk hf_cont_at)).eventually hV] with t ht htV
    have hmem_cb : gnomonicMap2D (t, f t) ∈ Metric.closedBall w₀ R := by
      rw [← sphereLambdaBall_def]; exact hVK ⟨htV, hf_mem t (interior_subset ht)⟩
    have hin := (unit_mem_closedBall_iff hR0.le (by linarith) w₀ (gnomonicMap2D (t, f t))).mp
      hmem_cb
    have hq₀_val : (q₀.val : E3) = ‖vec3 t₀ 1 (f t₀)‖⁻¹ • vec3 t₀ 1 (f t₀) :=
      coe_val_gnomonicMap2D (t₀, f t₀)
    have hw₀_ν : (w₀.val : E3) =
        Real.cos R • (‖vec3 t₀ 1 (f t₀)‖⁻¹ • vec3 t₀ 1 (f t₀)) - Real.sin R • ν := by
      rw [← hq₀_val]; exact hw₀_eq
    rw [hw₀_ν, coe_val_gnomonicMap2D, real_inner_smul_left] at hin
    have hN : 0 < ‖vec3 t 1 (f t)‖ := norm_pos_iff.mpr (vec3_mid_ne_zero (t, f t))
    have := mul_le_mul_of_nonneg_left hin hN.le
    rwa [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul, mul_comm ‖vec3 t 1 (f t)‖] at this
  refine ⟨m - lam * (t₀ / s₀), fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := local_quadratic_lower_bound_of_sphereBall hlam hf_cont_at
    hν_norm hν2_neg hν_orth hsupp_f hball_f (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := sqrt_one_add_sq_quad_upper t₀ (div_pos (half_pos hε) hlam)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
  have ha := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
  have hb := mul_le_mul_of_nonneg_left (h2 t (lt_of_lt_of_le ht (min_le_right _ _))) hlam.le
  rw [mul_add, mul_add, show lam * ((1 / (2 * s₀ ^ 3) + ε / 2 / lam) * (t - t₀) ^ 2) =
    (lam / (2 * s₀ ^ 3) + ε / 2) * (t - t₀) ^ 2 by field_simp [hlam.ne']] at hb
  dsimp only [s₀]; linarith

private lemma upper_half_subset_sphereLambdaBall_2D {lam : ℝ} (hlam : 0 < lam)
    {K : Set (SphereSpace 2 1)} (hK : IsSphereConvexBody K)
    (hloc : IsLocallyLambdaConvexSphere 1 lam K) {p z : SphereSpace 2 1} (hp : p ∈ frontier K)
    (hz_eq : (z.val : E3) = vec3 0 0 1)
    (hp_eq : (p.val : E3) =
      vec3 (Real.sin (sphereLambdaRadius 1 lam)) 0 (Real.cos (sphereLambdaRadius 1 lam)))
    {U : Set (SphereSpace 2 1)} (hU : U ∈ 𝓝 p) (hUK : U ∩ K ⊆ sphereLambdaBall 1 lam z)
    {y₀ : SphereSpace 2 1} (hy₀ : y₀ ∈ interior K) (hy₀1 : 0 < (y₀.val : E3) 1) :
    y₀ ∈ sphereLambdaBall 1 lam z := by
  obtain ⟨hR0, hRpi, hsinR, _, hcot⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; set yv : E3 := y₀.val.val
  rcases isSphereConvexBody_iff.mp hK with ⟨hK_cpt, hK_conv, _, u₀, hu₀⟩
  have hpK : p ∈ K := frontier_subset_iff_isClosed.mpr hK_cpt.isClosed hp
  have hpz : p ∈ Metric.sphere z R := Metric.mem_sphere.mpr <|
    unit_dist_eq_of_inner hR0.le (by linarith) <| by
      rw [inner_E3, hp_eq, hz_eq]; simp [vec3_zero, vec3_one, vec3_two]
  let G : Set (ℝ × ℝ) := gnomonicMap2D ⁻¹' K
  have hG_closed : IsClosed G := hK_cpt.isClosed.preimage continuous_gnomonicMap2D
  have hG_lower : ∀ q ∈ G, lam * q.1 ≤ q.2 := fun q hq ↦ by
    have h := inner_ge_cos_mul_of_local_sphereBall hlam hK_conv hu₀ hpK hpz hU hUK hq
    rw [inner_E3, inner_E3, hp_eq, hz_eq] at h
    simp only [vec3_zero, vec3_one, vec3_two, mul_zero, mul_one, zero_add, add_zero] at h
    set x := ((gnomonicMap2D q).val : E3)
    change Real.cos R * (x 0 * Real.sin R + x 2 * Real.cos R) ≤ x 2 at h
    have h1 : Real.cos R * Real.sin R * x 0 ≤ Real.sin R ^ 2 * x 2 := by
      have hid : Real.sin R ^ 2 * x 2 - Real.cos R * Real.sin R * x 0 =
          (x 2 - Real.cos R * (x 0 * Real.sin R + x 2 * Real.cos R)) -
          (1 - (Real.sin R ^ 2 + Real.cos R ^ 2)) * x 2 := by ring
      rw [Real.sin_sq_add_cos_sq, sub_self, zero_mul, sub_zero] at hid; linarith
    have hc : Real.cos R / Real.sin R = lam := hcot
    have hx_le : lam * x 0 ≤ x 2 := by
      rw [← hc, div_mul_eq_mul_div, div_le_iff₀ hsinR]; nlinarith
    have hN : 0 < ‖vec3 q.1 1 q.2‖ := norm_pos_iff.mpr (vec3_mid_ne_zero q)
    have hx_eq : x = ‖vec3 q.1 1 q.2‖⁻¹ • vec3 q.1 1 q.2 := coe_val_gnomonicMap2D q
    rw [hx_eq] at hx_le
    change lam * (‖vec3 q.1 1 q.2‖⁻¹ * q.1) ≤ ‖vec3 q.1 1 q.2‖⁻¹ * q.2 at hx_le
    nlinarith [mul_le_mul_of_nonneg_left hx_le hN.le, mul_inv_cancel₀ hN.ne']
  set ty : ℝ := yv 0 / yv 1; set wy : ℝ := yv 2 / yv 1
  have hy_intG : (ty, wy) ∈ interior G := interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage continuous_gnomonicMap2D)
    (by simp [ty, wy, yv, gnomonicMap2D_inv y₀ hy₀1, hy₀])
  let I : Set ℝ := Prod.fst '' G; let f : ℝ → ℝ := fun t ↦ sInf {w | (t, w) ∈ G}
  have hf_bdd : ∀ t, BddBelow {w | (t, w) ∈ G} := fun t ↦ ⟨lam * t, fun w hw ↦ hG_lower (t, w) hw⟩
  have hf_mem : ∀ t ∈ I, (t, f t) ∈ G := fun t ⟨⟨t', w'⟩, htw', hteq⟩ ↦ by
    subst hteq
    exact (hG_closed.preimage (continuous_const.prodMk continuous_id)).csInf_mem
      ⟨w', htw'⟩ (hf_bdd _)
  have hf_le : ∀ {t w}, (t, w) ∈ G → f t ≤ w := fun {t w} hw ↦ csInf_le (hf_bdd t) hw
  have hf_ge_lam : ∀ t ∈ I, lam * t ≤ f t := fun t ht ↦ hG_lower (t, f t) (hf_mem t ht)
  set C : ℝ := wy - lam * ty
  have hray_G : ∀ t ≥ ty, (t, lam * t + C) ∈ G := fun t ht ↦ by
    set s : ℝ := (t - ty) * yv 1 / Real.sin R
    have hs : 0 ≤ s := div_nonneg (mul_nonneg (sub_nonneg.mpr ht) hy₀1.le) hsinR.le
    let v : E3 := s • (p.val : E3) + yv
    have hv1 : v 1 = yv 1 := by simp [v, hp_eq, vec3_one]
    have hv_ne : v ≠ 0 := fun h ↦ by
      have := congrArg (fun w : E3 ↦ w 1) h; rw [hv1] at this; simp at this; linarith
    have hv_eq : gnomonicMap2D (t, lam * t + C) = projSphere (c := 1) v hv_ne := by
      have hv0 : v 0 = t * yv 1 := by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp_eq, vec3_zero]
        dsimp only [s, ty]; field_simp [hsinR.ne', hy₀1.ne']; ring
      have hv2 : v 2 = (lam * t + C) * yv 1 := by
        simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp_eq, vec3_two]
        have hcs : Real.cos R = lam * Real.sin R := by
          have hc : Real.cos R / Real.sin R = lam := hcot; rw [← hc]; field_simp [hsinR.ne']
        dsimp only [s, C, ty, wy]; rw [hcs]; field_simp [hsinR.ne', hy₀1.ne']; ring
      have hv_vec : v = yv 1 • vec3 t 1 (lam * t + C) := by
        ext i; fin_cases i <;> [simp [hv0, vec3_zero, mul_comm]; simp [hv1, vec3_one];
          simp [hv2, vec3_two, mul_comm]]
      apply SphereSpace.ext; apply Subtype.ext
      rw [coe_val_gnomonicMap2D, coe_val_projSphere, hv_vec, norm_smul,
        Real.norm_of_nonneg hy₀1.le, mul_inv, smul_smul,
        show (yv 1)⁻¹ * ‖vec3 t 1 (lam * t + C)‖⁻¹ * yv 1 = ‖vec3 t 1 (lam * t + C)‖⁻¹ by
          field_simp [hy₀1.ne']]
    change gnomonicMap2D (t, lam * t + C) ∈ K; rw [hv_eq]
    exact (isSphereConvex_iff.mp hK_conv) p hpK y₀ (interior_subset hy₀)
      (mem_sphereGeodesicSegment.mpr ⟨‖v‖⁻¹ * s, ‖v‖⁻¹, by positivity, by positivity, by
        simp only [coe_val_projSphere, v, yv, smul_add, smul_smul]⟩)
  have hIci : Ici ty ⊆ I := fun t ht ↦ ⟨(t, lam * t + C), hray_G t ht, rfl⟩
  have hty_intI : ty ∈ interior I := by
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (ty, wy) hy_intG
    refine mem_interior.mpr ⟨Metric.ball ty r, fun t ht ↦ ⟨(t, wy), interior_subset (hr_sub ?_),
      rfl⟩, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp ht, by simpa using hr⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((gnomonic_tendsto_atTop hlam (fun t ht ↦ hf_ge_lam t (hIci ht))
      (fun t ht ↦ hf_le (hray_G t ht)) hp_eq).eventually hU)
  set M : ℝ := max M₀ (max ty 1) + 1
  have hM_gt_ty : ty < M := by
    dsimp only [M]; linarith [le_max_right M₀ (max ty 1), le_max_left ty 1]
  have hM_Ici : Ici M ⊆ interior I := fun t ht ↦
    interior_maximal (Ioi_subset_Ici_self.trans hIci) isOpen_Ioi (lt_of_lt_of_le hM_gt_ty ht)
  let g : ℝ → ℝ := fun t ↦ f t - lam * Real.sqrt (1 + t ^ 2)
  have hg_M : 0 ≤ g M := by
    have hM_M₀ : M₀ ≤ M := by dsimp only [M]; linarith [le_max_left M₀ (max ty 1)]
    have hM_pos : 0 < M := by
      dsimp only [M]; linarith [le_max_right M₀ (max ty 1), le_max_right ty 1]
    have hin := (mem_sphereLambdaBall_iff_inner zero_lt_one hlam).mp
      (hUK ⟨hM₀ M hM_M₀, hf_mem M (hIci hM_gt_ty.le)⟩)
    rw [Real.sqrt_one, div_one, div_one, real_inner_smul_right, coe_val_gnomonicMap2D,
      hz_eq, inner_E3] at hin
    simp only [vec3_zero, vec3_one, vec3_two, mul_zero, mul_one, zero_add,
      PiLp.smul_apply, smul_eq_mul] at hin
    have hN : 0 < ‖vec3 M 1 (f M)‖ := norm_pos_iff.mpr (vec3_mid_ne_zero (M, f M))
    have hfM_pos : 0 < f M := lt_of_lt_of_le (mul_pos hlam hM_pos) (hf_ge_lam M (hIci hM_gt_ty.le))
    have h1 : lam * ‖vec3 M 1 (f M)‖ ≤ Real.sqrt (1 + lam ^ 2) * f M := by
      have := mul_le_mul_of_nonneg_right hin hN.le
      have hrhs : Real.sqrt (1 + lam ^ 2) * (‖vec3 M 1 (f M)‖⁻¹ * f M) * ‖vec3 M 1 (f M)‖ =
          Real.sqrt (1 + lam ^ 2) * f M := by field_simp [hN.ne']
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, norm_sq_E3, Real.sq_sqrt (by positivity)] at hsq
    simp only [vec3_zero, vec3_one, vec3_two] at hsq
    have hle : lam * Real.sqrt (1 + M ^ 2) ≤ f M := (sq_le_sq₀ (by positivity) hfM_pos.le).mp
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)
    dsimp only [g]; linarith
  have hg_bdd : ∀ t ≥ M, g t ≤ C := fun t ht ↦ by
    have ht_nn : 0 ≤ t := by
      dsimp only [M] at ht; linarith [le_max_right M₀ (max ty 1), le_max_right ty 1]
    have htsq : t ≤ Real.sqrt (1 + t ^ 2) :=
      (sq_le_sq₀ ht_nn (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (by positivity)]; linarith)
    dsimp only [g]; nlinarith [hf_le (hray_G t (le_trans hM_gt_ty.le ht))]
  have hg_ty : 0 ≤ g ty := hg_M.trans
    ((antitoneOn_of_convexOn_bddAbove_Ici
      (gnomonic_diff_convexOn hlam hK hloc rfl rfl hf_mem hf_le hy_intG) hM_Ici hg_bdd)
      hty_intI (hM_Ici le_rfl) hM_gt_ty.le)
  have hwy_ge : lam * Real.sqrt (1 + ty ^ 2) ≤ wy := by
    have : f ty ≤ wy := hf_le (interior_subset hy_intG); dsimp only [g] at hg_ty; linarith
  rw [mem_sphereLambdaBall_iff_inner zero_lt_one hlam, Real.sqrt_one, div_one, div_one,
    real_inner_smul_right, hz_eq, inner_E3]
  simp only [vec3_zero, vec3_one, vec3_two, mul_zero, mul_one, zero_add]
  have hy_norm : yv 0 ^ 2 + yv 1 ^ 2 + yv 2 ^ 2 = 1 := by
    have := norm_sq_E3 yv; rw [y₀.norm_val, one_pow] at this; exact this.symm
  have hsq2 : lam ^ 2 * (yv 1 ^ 2 + yv 0 ^ 2) ≤ yv 2 ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (by positivity) hwy_ge 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq1
    have := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg (yv 1))
    dsimp only [ty, wy] at this; field_simp [hy₀1.ne'] at this; linarith
  have hy2_pos : 0 < yv 2 := by
    rw [show yv 2 = wy * yv 1 by dsimp only [wy]; field_simp [hy₀1.ne']]
    exact mul_pos (lt_of_lt_of_le (by positivity) hwy_ge) hy₀1
  change lam ≤ Real.sqrt (1 + lam ^ 2) * yv 2
  exact (sq_le_sq₀ hlam.le (by positivity)).mp
    (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)

private lemma subset_sphereLambdaBall_2D_unit {lam : ℝ} (hlam : 0 < lam)
    {K : Set (SphereSpace 2 1)} (hK : IsSphereConvexBody K)
    (hloc : IsLocallyLambdaConvexSphere 1 lam K) {p z : SphereSpace 2 1} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius 1 lam))
    {U : Set (SphereSpace 2 1)} (hU : U ∈ 𝓝 p) (hUK : U ∩ K ⊆ sphereLambdaBall 1 lam z) :
    K ⊆ sphereLambdaBall 1 lam z := by
  obtain ⟨_, _, hsinR, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam
  obtain ⟨e, hez, hep⟩ := exists_rot_E3 hsinR hcosR.le p z (unit_inner_of_mem_sphere hpz)
  have h_half : ∀ (f : E3 ≃ₗᵢ[ℝ] E3), f z.val = vec3 0 0 1 →
      f p.val = vec3 (Real.sin R) 0 (Real.cos R) →
      ∀ y ∈ interior K, 0 < (f y.val) 1 → y ∈ sphereLambdaBall 1 lam z :=
    fun f hfz hfp y hy hy1 ↦ by
      let ψ := SphereSpace.ofLinearIsometryEquiv (c := 1) f
      have hψUK : (ψ '' U) ∩ (ψ '' K) ⊆ sphereLambdaBall 1 lam (ψ z) := by
        rintro x ⟨⟨u, hu, rfl⟩, ⟨k, hk, hku⟩⟩; obtain rfl : k = u := ψ.injective hku
        rw [← SphereSpace.ofLinearIsometryEquiv_sphereLambdaBall f z]
        exact mem_image_of_mem _ (hUK ⟨hu, hk⟩)
      have hmem := upper_half_subset_sphereLambdaBall_2D hlam
        (isSphereConvexBody_ofLinearIsometryEquiv_image f hK)
        (isLocallyLambdaConvexSphere_ofLinearIsometryEquiv_image f hloc)
        (p := ψ p) (z := ψ z)
        (by change ψ.toHomeomorph p ∈ frontier (ψ.toHomeomorph '' K)
            rw [← ψ.toHomeomorph.image_frontier]; exact mem_image_of_mem _ hp)
        (by dsimp only [ψ]; rw [SphereSpace.coe_val_ofLinearIsometryEquiv]; exact hfz)
        (by dsimp only [ψ]; rw [SphereSpace.coe_val_ofLinearIsometryEquiv]; exact hfp)
        (ψ.toHomeomorph.isOpenMap.image_mem_nhds hU) hψUK (y₀ := ψ y)
        (by change ψ.toHomeomorph y ∈ interior (ψ.toHomeomorph '' K)
            rw [← ψ.toHomeomorph.image_interior]; exact mem_image_of_mem _ hy)
        (by dsimp only [ψ]; rwa [SphereSpace.coe_val_ofLinearIsometryEquiv])
      rw [← SphereSpace.ofLinearIsometryEquiv_sphereLambdaBall f z] at hmem
      rcases hmem with ⟨y', hy', hy'eq⟩; exact ψ.injective hy'eq ▸ hy'
  have hne0 : ∀ y ∈ interior K, (e y.val) 1 ≠ 0 → y ∈ sphereLambdaBall 1 lam z := fun y hy hy1 ↦ by
    rcases lt_or_gt_of_ne hy1 with hneg | hpos
    · exact h_half (e.trans reflY3)
        (by change reflY3 (e z.val) = _; rw [hez]; ext i; fin_cases i <;> simp [reflY3, vec3])
        (by change reflY3 (e p.val) = _; rw [hep]; ext i; fin_cases i <;> simp [reflY3, vec3])
        y hy (by change 0 < (reflY3 (e y.val)) 1; simp [reflY3, vec3_one]; linarith)
    · exact h_half e hez hep y hy hpos
  have hint_sub : interior K ⊆ sphereLambdaBall 1 lam z := fun y hy ↦ by
    by_cases hy1 : (e y.val) 1 ≠ 0; · exact hne0 y hy hy1
    · push Not at hy1; let e₂ : E3 := e.symm (vec3 0 1 0)
      have he₂_norm : ‖e₂‖ = 1 := by
        rw [e.symm.norm_map]; refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [norm_sq_E3]; simp [vec3_zero, vec3_one, vec3_two]
      have hy_orth : ⟪(y.val : E3), e₂⟫ = 0 := by
        rw [← e.inner_map_map, show e e₂ = vec3 0 1 0 from e.apply_symm_apply _, inner_E3]
        simp [vec3_zero, vec3_one, vec3_two, hy1]
      let γ : ℝ → SphereSpace 2 1 := fun θ ↦
        ⟨⟨Real.cos θ • (y.val : E3) + Real.sin θ • e₂,
          mem_unitSphere_cos_sin y.norm_val he₂_norm hy_orth θ⟩⟩
      have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y) := by
        have hγ0 : γ 0 = y := SphereSpace.ext <| Subtype.ext <| by
          change Real.cos 0 • (y.val : E3) + Real.sin 0 • e₂ = y.val; simp
        exact hγ0 ▸ ((continuous_mkSphere (by fun_prop) _).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), γ θ ∈ sphereLambdaBall 1 lam z := by
        filter_upwards [hγ_tend.eventually (isOpen_interior.mem_nhds hy),
          Ioo_mem_nhdsGT Real.pi_pos] with θ hθ hθ_pi
        refine hne0 _ hθ ?_
        change (e (Real.cos θ • (y.val : E3) + Real.sin θ • e₂)) 1 ≠ 0
        rw [map_add, map_smul, map_smul, show e e₂ = vec3 0 1 0 from e.apply_symm_apply _]
        simp [hy1, vec3_one, (Real.sin_pos_of_pos_of_lt_pi hθ_pi.1 hθ_pi.2).ne']
      rw [sphereLambdaBall_def]
      exact isClosed_closedBall.mem_of_tendsto hγ_tend
        (by simpa only [sphereLambdaBall_def] using hev)
  rw [← closure_interior_eq_of_isSphereConvexBody hK, sphereLambdaBall_def]
  exact closure_minimal (by simpa only [sphereLambdaBall_def] using hint_sub) isClosed_closedBall

end SphericalBlaschke2D

/-! ### Higher-dimensional slice reduction, curvature rescaling, and Blaschke rolling -/

section SliceAndRescale

private lemma slice_isLocallyLambdaConvex {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (SphereSpace n 1)} (hK_closed : IsClosed K) (hK_conv : IsSphereConvex K)
    (hloc : IsLocallyLambdaConvexSphere 1 lam K) {ι : SphereSpace 2 1 → SphereSpace n 1}
    (hι_cont : Continuous ι) {proj : En n → E3}
    (hL_adj : ∀ (q : SphereSpace 2 1) (w : En n), ⟪((ι q).val : En n), w⟫ = ⟪(q.val : E3), proj w⟫)
    (hproj_norm_le : ∀ w : En n, ‖proj w‖ ≤ ‖w‖) :
    IsLocallyLambdaConvexSphere 1 lam (ι ⁻¹' K) := by
  obtain ⟨hR0, hRpi, hsinR, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; rw [isLocallyLambdaConvexSphere_iff]; intro q' hq'
  have hq_fr : ι q' ∈ frontier K :=
    ⟨subset_closure ((frontier_subset_iff_isClosed.mpr (hK_closed.preimage hι_cont)) hq'),
      fun hi ↦ hq'.2 <| interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage hι_cont) hi⟩
  obtain ⟨w, V₀, hV₀, hw_sph, hV₀_fr⟩ := (isLocallyLambdaConvexSphere_iff.mp hloc) (ι q') hq_fr
  obtain ⟨V, hV, hVK⟩ := (isLocallyLambdaConvexSphere_iff_local_body hn zero_lt_one hlam
    hK_closed hK_conv hq_fr hw_sph).mp ⟨V₀, hV₀, hV₀_fr⟩
  have hqw_in : ⟪(q'.val : E3), proj w.val⟫ = Real.cos R :=
    (hL_adj q' w.val).symm.trans (unit_inner_of_mem_sphere hw_sph)
  set v_perp : E3 := proj w.val - Real.cos R • (q'.val : E3)
  have hqv_orth : ⟪(q'.val : E3), v_perp⟫ = 0 := by
    dsimp only [v_perp]; rw [inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, q'.norm_val, hqw_in]; ring
  have hv_norm_le : ‖v_perp‖ ≤ Real.sin R := by
    have hpyth : ‖proj w.val‖ ^ 2 = Real.cos R ^ 2 + ‖v_perp‖ ^ 2 := by
      conv_lhs => rw [show proj w.val = Real.cos R • (q'.val : E3) + v_perp by simp [v_perp]]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hcosR.le, q'.norm_val,
        real_inner_smul_left, hqv_orth]; ring
    exact (sq_le_sq₀ (norm_nonneg _) hsinR.le).mp (by
      nlinarith [Real.sin_sq_add_cos_sq R, pow_le_pow_left₀ (norm_nonneg _)
        ((hproj_norm_le w.val).trans_eq w.norm_val) 2])
  obtain ⟨t_u, ht_norm, hqt_orth, hv_smul⟩ :
      ∃ t_u : E3, ‖t_u‖ = 1 ∧ ⟪(q'.val : E3), t_u⟫ = 0 ∧ v_perp = ‖v_perp‖ • t_u := by
    by_cases hv0 : v_perp = 0
    · obtain ⟨t₀, ht₀, ht₀q, _⟩ := exists_unit_orth_two (by decide : 3 ≤ 3) q'.val q'.val
      exact ⟨t₀, ht₀, by rw [real_inner_comm]; exact ht₀q, by simp [hv0]⟩
    · have hv_pos : 0 < ‖v_perp‖ := norm_pos_iff.mpr hv0
      exact ⟨‖v_perp‖⁻¹ • v_perp, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
            inv_mul_cancel₀ hv_pos.ne'],
        by rw [real_inner_smul_right, hqv_orth, mul_zero],
        by rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]⟩
  let w' : SphereSpace 2 1 := ⟨⟨Real.cos R • (q'.val : E3) + Real.sin R • t_u,
    mem_unitSphere_cos_sin q'.norm_val ht_norm hqt_orth R⟩⟩
  have hq'w' : q' ∈ Metric.sphere w' R := Metric.mem_sphere.mpr <|
    unit_dist_eq_of_inner hR0.le (by linarith) <| by
      change ⟪(q'.val : E3), Real.cos R • (q'.val : E3) + Real.sin R • t_u⟫ = Real.cos R
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, q'.norm_val, hqt_orth]; ring
  refine ⟨w', ι ⁻¹' V, hι_cont.continuousAt.preimage_mem_nhds hV, hq'w', fun x' ⟨hx'V, hx'fr⟩ ↦ ?_⟩
  have hin : Real.cos R ≤ ⟪(x'.val : E3), proj w.val⟫ := by
    rw [← hL_adj]; exact (unit_mem_closedBall_iff hR0.le (by linarith) w (ι x')).mp
      (by simpa only [sphereLambdaBall_def] using hVK ⟨hx'V,
        frontier_subset_iff_isClosed.mpr (hK_closed.preimage hι_cont) hx'fr⟩)
  rw [show proj w.val = Real.cos R • (q'.val : E3) + ‖v_perp‖ • t_u by
    rw [← hv_smul]; simp [v_perp], inner_add_right, real_inner_smul_right,
    real_inner_smul_right] at hin
  have hxq_le : ⟪(x'.val : E3), q'.val⟫ ≤ 1 := (le_abs_self _).trans
    ((abs_real_inner_le_norm _ _).trans_eq (by rw [x'.norm_val, q'.norm_val, mul_one]))
  rw [sphereLambdaBall_def]; refine (unit_mem_closedBall_iff hR0.le (by linarith) w' x').mpr ?_
  change Real.cos R ≤ ⟪(x'.val : E3), Real.cos R • (q'.val : E3) + Real.sin R • t_u⟫
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  by_cases hv0 : ‖v_perp‖ = 0
  · rw [hv0, zero_mul, add_zero] at hin
    have hx'_eq : (x'.val : E3) = q'.val := (inner_eq_one_iff_of_norm_eq_one x'.norm_val
      q'.norm_val).mp (le_antisymm hxq_le (by nlinarith [hcosR]))
    rw [hx'_eq, real_inner_self_eq_norm_sq, q'.norm_val, hqt_orth]; linarith
  · have hxt_nn : 0 ≤ ⟪(x'.val : E3), t_u⟫ := nonneg_of_mul_nonneg_left
      (by nlinarith [hcosR, hxq_le]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
    linarith [mul_le_mul_of_nonneg_right hv_norm_le hxt_nn]

private lemma subset_sphereLambdaBall_unit {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (SphereSpace n 1)} (hK : IsSphereConvexBody K)
    (hloc : IsLocallyLambdaConvexSphere 1 lam K) {p z : SphereSpace n 1} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius 1 lam))
    {U : Set (SphereSpace n 1)} (hU : U ∈ 𝓝 p) (hUK : U ∩ K ⊆ sphereLambdaBall 1 lam z) :
    K ⊆ sphereLambdaBall 1 lam z := by
  obtain ⟨hR0, hRpi, hsinR, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam
  rcases isSphereConvexBody_iff.mp hK with ⟨hK_cpt, hK_conv, _, u₀, hu₀⟩
  suffices hint_sub : interior K ⊆ sphereLambdaBall 1 lam z by
    rw [← closure_interior_eq_of_isSphereConvexBody hK, sphereLambdaBall_def]
    exact closure_minimal (by simpa only [sphereLambdaBall_def] using hint_sub) isClosed_closedBall
  intro y hy
  obtain ⟨e₁, e₂, e₃, he₁, he₂, he₃, he₁₂, he₁₃, he₂₃, he₃_eq, hp_decomp, v_y, hv_y, hy_decomp⟩ :=
    exists_slice_frame hn hsinR hcosR.le p z y (unit_inner_of_mem_sphere hpz)
  let L : E3 →ₗᵢ[ℝ] En n :=
    { toFun := fun v ↦ v 0 • e₁ + v 1 • e₂ + v 2 • e₃
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; module
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module
      norm_map' := orthonormal_three_norm_eq he₁ he₂ he₃ he₁₂ he₁₃ he₂₃ }
  let proj : En n → E3 := fun w ↦ vec3 ⟪e₁, w⟫ ⟪e₂, w⟫ ⟪e₃, w⟫
  have hL_adj : ∀ (v : E3) (w : En n), ⟪L v, w⟫ = ⟪v, proj w⟫ := fun v w ↦ by
    rw [inner_E3]; simp only [L, proj, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      vec3_zero, vec3_one, vec3_two, inner_add_left, real_inner_smul_left]
  have hproj_le : ∀ w : En n, ‖proj w‖ ≤ ‖w‖ := fun w ↦ by
    have horth : ⟪L (proj w), w - L (proj w)⟫ = 0 := by
      rw [inner_sub_right, hL_adj, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq (L (proj w)), L.norm_map, sub_self]
    have hpyth : ‖w‖ ^ 2 = ‖proj w‖ ^ 2 + ‖w - L (proj w)‖ ^ 2 := by
      conv_lhs => rw [show w = L (proj w) + (w - L (proj w)) by abel]
      rw [norm_add_sq_real, horth, L.norm_map]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖w - L (proj w)‖])
  let ι : SphereSpace 2 1 → SphereSpace n 1 :=
    fun a ↦ ⟨⟨L a.val, by rw [mem_sphere_zero_iff_norm, L.norm_map, a.norm_val]⟩⟩
  have hι_dist : ∀ a b : SphereSpace 2 1, dist (ι a) (ι b) = dist a b := fun a b ↦ by
    have h2 := SphereSpace.cos_sqrt_mul_dist zero_lt_one a b; rw [Real.sqrt_one, one_mul] at h2
    have hd2 := SphereSpace.dist_le_pi_div_sqrt zero_lt_one a b; rw [Real.sqrt_one, div_one] at hd2
    exact unit_dist_eq_of_inner dist_nonneg hd2 (by rw [show ⟪((ι a).val : En n), (ι b).val⟫ =
      ⟪(a.val : E3), b.val⟫ from L.inner_map_map a.val b.val, h2])
  have hι_cont : Continuous ι :=
    continuous_mkSphere (L.continuous.comp (continuous_sphereSpace_coe_val 2 1)) _
  let K₂ : Set (SphereSpace 2 1) := ι ⁻¹' K
  let y' : SphereSpace 2 1 := ⟨⟨v_y, mem_sphere_zero_iff_norm.mpr hv_y⟩⟩
  have hy'_eq : ι y' = y := SphereSpace.ext <| Subtype.ext <| hy_decomp.symm
  have hy'_int : y' ∈ interior K₂ := interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage hι_cont) (by simp [hy'_eq, hy])
  let z' : SphereSpace 2 1 := mkSph2 0 0 1 (by norm_num)
  have hz'_eq : ι z' = z := SphereSpace.ext <| Subtype.ext <| by
    change L (vec3 0 0 1) = z.val; simp [L, vec3_zero, vec3_one, vec3_two, he₃_eq]
  let p' : SphereSpace 2 1 := mkSph2 (Real.sin R) 0 (Real.cos R) (by simp [Real.sin_sq_add_cos_sq])
  have hp'_eq : ι p' = p := SphereSpace.ext <| Subtype.ext <| by
    change L (vec3 (Real.sin R) 0 (Real.cos R)) = p.val
    rw [hp_decomp]; simp [L, vec3_zero, vec3_one, vec3_two]
  have hp'z' : p' ∈ Metric.sphere z' R := by
    rw [Metric.mem_sphere, ← hι_dist, hp'_eq, hz'_eq]; exact Metric.mem_sphere.mp hpz
  have hK₂_body : IsSphereConvexBody K₂ := by
    refine isSphereConvexBody_iff.mpr ⟨(hK_cpt.isClosed.preimage hι_cont).isCompact, ?_,
      ⟨y', hy'_int⟩, ?_⟩
    · rw [isSphereConvex_iff]; intro a ha b hb w hw
      rcases mem_sphereGeodesicSegment.mp hw with ⟨α, β, hα, hβ, hw_eq⟩
      exact (isSphereConvex_iff.mp hK_conv) (ι a) ha (ι b) hb (mem_sphereGeodesicSegment.mpr
        ⟨α, β, hα, hβ, by change L w.val = _; rw [hw_eq, map_add, map_smul, map_smul]⟩)
    · have hu_pos : 0 < ⟪(y'.val : E3), proj u₀.val⟫ := by
        rw [← hL_adj]
        change 0 < ⟪((ι y').val : En n), u₀.val⟫
        rw [hy'_eq]
        exact hu₀ y (interior_subset hy)
      have hu_ne : proj u₀.val ≠ 0 := fun h ↦ by simp [h] at hu_pos
      refine ⟨projSphere (c := 1) (proj u₀.val) hu_ne, fun a ha ↦ ?_⟩
      rw [coe_val_projSphere, real_inner_smul_right, ← hL_adj]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu_ne)) (hu₀ (ι a) ha)
  have hU₂ : ι ⁻¹' U ∈ 𝓝 p' := hι_cont.continuousAt.preimage_mem_nhds (hp'_eq ▸ hU)
  have hU₂K₂ : (ι ⁻¹' U) ∩ K₂ ⊆ sphereLambdaBall 1 lam z' := fun a ⟨haU, haK⟩ ↦ by
    rw [mem_sphereLambdaBall, ← hι_dist, hz'_eq]; exact mem_sphereLambdaBall.mp (hUK ⟨haU, haK⟩)
  have hp'_fr : p' ∈ frontier K₂ := by
    refine ⟨subset_closure (show ι p' ∈ K by
      rw [hp'_eq]; exact frontier_subset_iff_isClosed.mpr hK_cpt.isClosed hp), fun hp'_int ↦ ?_⟩
    obtain ⟨ρ₀, hρ₀, hball_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU₂ (isOpen_interior.mem_nhds hp'_int))
    set ρ : ℝ := min ρ₀ R; have hρ : 0 < ρ := lt_min hρ₀ hR0
    let q_out : SphereSpace 2 1 := mkSph2 (Real.sin (R + ρ / 2)) 0 (Real.cos (R + ρ / 2))
      (by simp [Real.sin_sq_add_cos_sq])
    have hq_ball : q_out ∈ Metric.ball p' ρ₀ := Metric.ball_subset_ball (min_le_left _ _) <|
      (unit_mem_ball_iff hρ.le (by linarith [min_le_right ρ₀ R]) p' q_out).mpr <| by
        rw [inner_E3]; simp only [q_out, p', coe_val_mkSph2, vec3_zero, vec3_one, vec3_two,
          mul_zero, add_zero]
        have hcos_id : Real.sin (R + ρ / 2) * Real.sin R + Real.cos (R + ρ / 2) * Real.cos R =
            Real.cos (ρ / 2) := by
          have h := Real.cos_sub (R + ρ / 2) R
          rw [add_sub_cancel_left] at h; linarith
        rw [hcos_id]
        exact Real.strictAntiOn_cos ⟨by positivity, by linarith [min_le_right ρ₀ R]⟩
          ⟨hρ.le, by linarith [min_le_right ρ₀ R]⟩ (half_lt_self hρ)
    have hcos_le := (unit_mem_closedBall_iff hR0.le (by linarith) z' q_out).mp
      (by simpa only [sphereLambdaBall_def] using
        hU₂K₂ ⟨(hball_sub hq_ball).1, interior_subset (hball_sub hq_ball).2⟩)
    rw [inner_E3] at hcos_le
    simp only [q_out, z', coe_val_mkSph2, vec3_zero, vec3_one, vec3_two,
      mul_zero, mul_one, zero_add] at hcos_le
    exact not_lt_of_ge hcos_le (Real.strictAntiOn_cos ⟨hR0.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [min_le_right ρ₀ R]⟩ (by linarith))
  have hy'_mem := subset_sphereLambdaBall_2D_unit hlam hK₂_body
    (slice_isLocallyLambdaConvex hn hlam hK_cpt.isClosed hK_conv hloc hι_cont
      (fun q w ↦ hL_adj q.val w) hproj_le) hp'_fr hp'z' hU₂ hU₂K₂ (interior_subset hy'_int)
  rw [mem_sphereLambdaBall, ← hy'_eq, ← hz'_eq, hι_dist]; exact mem_sphereLambdaBall.mp hy'_mem

/-- **Spherical Blaschke rolling theorem (supporting-ball form)**: if `K` is a locally
$\lambda$-convex spherical convex body in `SphereSpace n c` ($n \ge 2$, $c > 0$, $\lambda > 0$)
and $z$ is the center of a local supporting spherical $\lambda$-ball at $p \in \partial K$, then
`K ⊆ sphereLambdaBall c lam z` globally. -/
theorem subset_sphereLambdaBall_of_isLocallyLambdaConvex {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (hloc : IsLocallyLambdaConvexSphere c lam K) {p z : SphereSpace n c} (hp : p ∈ frontier K)
    (hpz : p ∈ Metric.sphere z (sphereLambdaRadius c lam)) {U : Set (SphereSpace n c)}
    (hU : U ∈ 𝓝 p) (hU_fr : U ∩ frontier K ⊆ sphereLambdaBall c lam z) :
    K ⊆ sphereLambdaBall c lam z := by
  rcases isSphereConvexBody_iff.mp hK with ⟨hK_cpt, hK_conv, _, _, _⟩
  obtain ⟨V, hV, hVK⟩ := (isLocallyLambdaConvexSphere_iff_local_body hn hc hlam
    hK_cpt.isClosed hK_conv hp hpz).mp ⟨U, hU, hU_fr⟩
  let φ := toUnitSphere n c
  have hsub₁ := subset_sphereLambdaBall_unit hn (div_pos hlam (Real.sqrt_pos.mpr hc))
    (isSphereConvexBody_toUnitSphere_image hK)
    (isLocallyLambdaConvexSphere_toUnitSphere_image hc hloc)
    (by rw [← φ.image_frontier]; exact mem_image_of_mem _ hp)
    (by rw [Metric.mem_sphere, dist_toUnitSphere hc, sphereLambdaRadius_one_div_sqrt hc,
        Metric.mem_sphere.mp hpz])
    (φ.isOpenMap.image_mem_nhds hV) (by
      rintro x ⟨⟨v, hvV, rfl⟩, ⟨k, hkK, hkv⟩⟩; obtain rfl : k = v := φ.injective hkv
      rw [← toUnitSphere_sphereLambdaBall hc]; exact mem_image_of_mem _ (hVK ⟨hvV, hkK⟩))
  intro x hx; have hmem := hsub₁ (mem_image_of_mem φ hx)
  rw [← toUnitSphere_sphereLambdaBall hc] at hmem
  rcases hmem with ⟨x', hx', hx'eq⟩; exact φ.injective hx'eq ▸ hx'

/-- **Spherical Blaschke rolling theorem**: every locally $\lambda$-convex spherical convex body
in `SphereSpace n c` ($n \ge 2$, $c > 0$, $\lambda > 0$) is globally $\lambda$-convex. -/
theorem blaschke_rolling_sphere {n : ℕ} (hn : 2 ≤ n) {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    {K : Set (SphereSpace n c)} (hK : IsSphereConvexBody K)
    (hloc : IsLocallyLambdaConvexSphere c lam K) :
    IsGloballyLambdaConvexSphere c lam K := by
  rw [isGloballyLambdaConvexSphere_iff]
  intro p hp
  obtain ⟨z, U, hU, hpz, hU_fr⟩ := isLocallyLambdaConvexSphere_iff.mp hloc p hp
  exact ⟨z, hpz,
    subset_sphereLambdaBall_of_isLocallyLambdaConvex hn hc hlam hK hloc hp hpz hU hU_fr⟩

/-- Equivalence between local and global $\lambda$-convexity for spherical convex bodies in
`SphereSpace n c` ($n \ge 2$, $c > 0$, $\lambda > 0$). -/
theorem isLocallyLambdaConvexSphere_iff_isGloballyLambdaConvex {n : ℕ} (hn : 2 ≤ n)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) {K : Set (SphereSpace n c)}
    (hK : IsSphereConvexBody K) :
    IsLocallyLambdaConvexSphere c lam K ↔ IsGloballyLambdaConvexSphere c lam K :=
  ⟨blaschke_rolling_sphere hn hc hlam hK,
    fun h ↦ h.isLocallyLambdaConvex (isSphereConvexBody_iff.mp hK).1.isClosed⟩

end SliceAndRescale

/-! ### Non-vacuity witnesses on `SphereSpace 2 1` -/

section Witnesses

/-- Every spherical $\lambda$-ball `sphereLambdaBall c lam z` is globally $\lambda$-convex. -/
theorem isGloballyLambdaConvexSphere_sphereLambdaBall {n : ℕ} {c lam : ℝ} (z : SphereSpace n c) :
    IsGloballyLambdaConvexSphere c lam (sphereLambdaBall c lam z) := by
  rw [isGloballyLambdaConvexSphere_iff]
  intro p hp
  rw [sphereLambdaBall_def] at hp
  exact ⟨z, Metric.mem_sphere.mpr (le_antisymm
    (Metric.mem_closedBall.mp ((frontier_subset_iff_isClosed.mpr isClosed_closedBall) hp))
    (not_lt.mp (Metric.mem_ball.not.mp fun hb ↦ hp.2 (Metric.ball_subset_interior_closedBall hb)))),
    Subset.rfl⟩

/-- Every spherical $\lambda$-ball `sphereLambdaBall c lam z` is locally $\lambda$-convex. -/
theorem isLocallyLambdaConvexSphere_sphereLambdaBall {n : ℕ} {c lam : ℝ} (z : SphereSpace n c) :
    IsLocallyLambdaConvexSphere c lam (sphereLambdaBall c lam z) :=
  (isGloballyLambdaConvexSphere_sphereLambdaBall z).isLocallyLambdaConvex
    (by rw [sphereLambdaBall_def]; exact isClosed_closedBall)

/-- **Negative sharpness witness**: on `SphereSpace 2 1`, any closed geodesic ball of radius `r`
strictly between `sphereLambdaRadius 1 lam` and `π / 2` ($\lambda > 0$) is a spherical convex body
that fails to be locally $\lambda$-convex. -/
theorem not_isLocallyLambdaConvexSphere_closedBall_gt {lam r : ℝ} (hlam : 0 < lam)
    (hr : sphereLambdaRadius 1 lam < r) (hr_pi : r < Real.pi / 2) :
    ¬ IsLocallyLambdaConvexSphere 1 lam
      (Metric.closedBall (SphereSpace.northPole : SphereSpace 2 1) r) := by
  intro hloc; have hr0 : 0 < r := (sphereLambdaRadius_pos zero_lt_one hlam).trans hr
  have hglob := blaschke_rolling_sphere (by decide : 2 ≤ 2) zero_lt_one hlam
    (isSphereConvexBody_closedBall zero_lt_one hr0 (by simpa [Real.sqrt_one] using hr_pi)
      SphereSpace.northPole) hloc
  let pt : ℝ → SphereSpace 2 1 :=
    fun θ ↦ mkSph2 (Real.sin θ) 0 (Real.cos θ) (by simp [Real.sin_sq_add_cos_sq])
  have hpt0 : pt 0 = SphereSpace.northPole := SphereSpace.ext <| Subtype.ext <| by
    ext i; fin_cases i <;> simp [pt, coe_val_mkSph2, SphereSpace.coe_val_northPole, vec3]
  have hdist_pt : ∀ α β : ℝ, |α - β| ≤ Real.pi → dist (pt α) (pt β) = |α - β| := fun α β h ↦
    unit_dist_eq_of_inner (abs_nonneg _) h <| by
      rw [inner_E3, Real.cos_abs, Real.cos_sub]
      simp [pt, coe_val_mkSph2, vec3_zero, vec3_one, vec3_two]; ring
  have hp1_fr : pt r ∈ frontier (Metric.closedBall SphereSpace.northPole r) := by
    refine ⟨subset_closure (Metric.mem_closedBall.mpr <| by
      rw [← hpt0, hdist_pt r 0 (by rw [sub_zero, abs_of_pos hr0]; linarith), sub_zero,
        abs_of_pos hr0]), fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    set η : ℝ := min (δ / 2) ((Real.pi - r) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (by linarith [Real.pi_pos]))
    have hη_pi : r + η ≤ Real.pi := by
      have hmin := (min_le_right (δ / 2) ((Real.pi - r) / 2)).trans (half_le_self (by linarith))
      linarith
    have hmem := Metric.mem_closedBall.mp <| interior_subset <| hδ_sub <| Metric.mem_ball.mpr <| by
      rw [hdist_pt (r + η) r (by rw [add_sub_cancel_left, abs_of_pos hη_pos]; linarith),
        add_sub_cancel_left, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    rw [← hpt0, hdist_pt (r + η) 0 (by rw [sub_zero, abs_of_pos (by positivity)]; exact hη_pi),
      sub_zero, abs_of_pos (by positivity)] at hmem; linarith
  obtain ⟨z, hp1z, hsub⟩ := isGloballyLambdaConvexSphere_iff.mp hglob (pt r) hp1_fr
  have hd2 : dist (pt (-r)) z ≤ sphereLambdaRadius 1 lam := mem_sphereLambdaBall.mp <| hsub <|
    Metric.mem_closedBall.mpr <| by
      rw [← hpt0, hdist_pt (-r) 0 (by rw [sub_zero, abs_neg, abs_of_pos hr0]; linarith),
        sub_zero, abs_neg, abs_of_pos hr0]
  have hd12 : dist (pt r) (pt (-r)) = 2 * r := by
    rw [hdist_pt r (-r) (by rw [sub_neg_eq_add, abs_of_pos (by positivity)]; linarith),
      sub_neg_eq_add, abs_of_pos (by positivity)]; ring
  linarith [dist_triangle_right (pt r) (pt (-r)) z, Metric.mem_sphere.mp hp1z]

/-- Intersection of any two spherical $\lambda$-balls is globally $\lambda$-convex. -/
theorem isGloballyLambdaConvexSphere_inter_sphereLambdaBall {n : ℕ} {c lam : ℝ}
    (z₁ z₂ : SphereSpace n c) :
    IsGloballyLambdaConvexSphere c lam
      (sphereLambdaBall c lam z₁ ∩ sphereLambdaBall c lam z₂) := by
  rw [isGloballyLambdaConvexSphere_iff]
  intro p hp
  have hp_cl := (frontier_subset_iff_isClosed.mpr (by
    rw [sphereLambdaBall_def, sphereLambdaBall_def]
    exact isClosed_closedBall.inter isClosed_closedBall)) hp
  by_cases hd1 : dist p z₁ = sphereLambdaRadius c lam
  · exact ⟨z₁, Metric.mem_sphere.mpr hd1, inter_subset_left⟩
  · refine ⟨z₂, Metric.mem_sphere.mpr (le_antisymm (mem_sphereLambdaBall.mp hp_cl.2)
      (not_lt.mp fun hlt2 ↦ hp.2 <| interior_maximal (by
        rw [sphereLambdaBall_def, sphereLambdaBall_def]
        exact inter_subset_inter Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨Metric.mem_ball.mpr (lt_of_le_of_ne (mem_sphereLambdaBall.mp hp_cl.1) hd1),
          Metric.mem_ball.mpr hlt2⟩)), inter_subset_right⟩

/-- Intersection of any two spherical $\lambda$-balls is locally $\lambda$-convex. -/
theorem isLocallyLambdaConvexSphere_inter_sphereLambdaBall {n : ℕ} {c lam : ℝ}
    (z₁ z₂ : SphereSpace n c) :
    IsLocallyLambdaConvexSphere c lam (sphereLambdaBall c lam z₁ ∩ sphereLambdaBall c lam z₂) :=
  (isGloballyLambdaConvexSphere_inter_sphereLambdaBall z₁ z₂).isLocallyLambdaConvex (by
    rw [sphereLambdaBall_def, sphereLambdaBall_def]
    exact isClosed_closedBall.inter isClosed_closedBall)

/-- Canonical symmetric 2-ball spherical lens on `SphereSpace 2 1` for $\lambda > 0$. -/
def sphereLambdaLens (lam : ℝ) : Set (SphereSpace 2 1) :=
  let α := 2 * sphereLambdaRadius 1 lam / 3
  sphereLambdaBall 1 lam (mkSph2 (Real.sin α) 0 (Real.cos α) (by simp [Real.sin_sq_add_cos_sq])) ∩
    sphereLambdaBall 1 lam (mkSph2 (-Real.sin α) 0 (Real.cos α) (by simp [Real.sin_sq_add_cos_sq]))

/-- `sphereLambdaLens lam` is globally $\lambda$-convex on `SphereSpace 2 1`. -/
theorem isGloballyLambdaConvexSphere_lens_sphereSpace (lam : ℝ) :
    IsGloballyLambdaConvexSphere 1 lam (sphereLambdaLens lam) :=
  isGloballyLambdaConvexSphere_inter_sphereLambdaBall _ _

/-- `sphereLambdaLens lam` is locally $\lambda$-convex on `SphereSpace 2 1`. -/
theorem isLocallyLambdaConvexSphere_lens_sphereSpace (lam : ℝ) :
    IsLocallyLambdaConvexSphere 1 lam (sphereLambdaLens lam) :=
  isLocallyLambdaConvexSphere_inter_sphereLambdaBall _ _

/-- **Non-ball lens witness**: for every $\lambda > 0$, `sphereLambdaLens lam` on `SphereSpace 2 1`
is a locally and globally $\lambda$-convex spherical convex body that is not itself a single
spherical $\lambda$-ball. -/
theorem lens_sphereSpace_isLambdaConvexBody {lam : ℝ} (hlam : 0 < lam) :
    IsSphereConvexBody (sphereLambdaLens lam) ∧
      IsLocallyLambdaConvexSphere 1 lam (sphereLambdaLens lam) ∧
      IsGloballyLambdaConvexSphere 1 lam (sphereLambdaLens lam) ∧
      ∀ w : SphereSpace 2 1, sphereLambdaLens lam ≠ sphereLambdaBall 1 lam w := by
  obtain ⟨hR0, hRpi, _, hcosR, _⟩ := sphereLambdaRadius_one_props hlam
  set R : ℝ := sphereLambdaRadius 1 lam; set α : ℝ := 2 * R / 3
  let z₁ : SphereSpace 2 1 := mkSph2 (Real.sin α) 0 (Real.cos α) (by simp [Real.sin_sq_add_cos_sq])
  let z₂ : SphereSpace 2 1 := mkSph2 (-Real.sin α) 0 (Real.cos α) (by simp [Real.sin_sq_add_cos_sq])
  have hlens : sphereLambdaLens lam = sphereLambdaBall 1 lam z₁ ∩ sphereLambdaBall 1 lam z₂ := rfl
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_ltR : α < R := by dsimp only [α]; linarith
  have hd_np : ∀ z₀ : SphereSpace 2 1, (z₀.val : E3) 2 = Real.cos α →
      dist (SphereSpace.northPole : SphereSpace 2 1) z₀ = α := fun z₀ hz₀ ↦
    unit_dist_eq_of_inner hα_pos.le (by linarith) <| by
      rw [show ((SphereSpace.northPole : SphereSpace 2 1).val : E3) = vec3 0 0 1 by
        ext i; fin_cases i <;> simp [SphereSpace.coe_val_northPole, vec3], inner_E3]
      simp [vec3_zero, vec3_one, vec3_two, hz₀]
  rcases isSphereConvexBody_iff.mp (isSphereConvexBody_sphereLambdaBall zero_lt_one hlam z₁)
    with ⟨hc1, hv1, _, u₀, hu₀⟩
  rcases isSphereConvexBody_iff.mp (isSphereConvexBody_sphereLambdaBall zero_lt_one hlam z₂)
    with ⟨hc2, hv2, _, _, _⟩
  refine ⟨by
    rw [hlens, isSphereConvexBody_iff]
    refine ⟨(hc1.isClosed.inter hc2.isClosed).isCompact, isSphereConvex_iff.mpr fun x hx y hy q hq ↦
        ⟨(isSphereConvex_iff.mp hv1) x hx.1 y hy.1 hq,
          (isSphereConvex_iff.mp hv2) x hx.2 y hy.2 hq⟩,
      ⟨SphereSpace.northPole, interior_maximal (by
          rw [sphereLambdaBall_def, sphereLambdaBall_def]
          exact inter_subset_inter Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
        (Metric.isOpen_ball.inter Metric.isOpen_ball)
        ⟨Metric.mem_ball.mpr ((hd_np z₁ rfl).trans_lt hα_ltR),
         Metric.mem_ball.mpr ((hd_np z₂ rfl).trans_lt hα_ltR)⟩⟩,
      u₀, fun x hx ↦ hu₀ x hx.1⟩,
    isLocallyLambdaConvexSphere_lens_sphereSpace lam,
    isGloballyLambdaConvexSphere_lens_sphereSpace lam, fun w hw_eq ↦ ?_⟩
  have hsub_eq : ∀ u : SphereSpace 2 1,
      sphereLambdaBall 1 lam w ⊆ sphereLambdaBall 1 lam u → w = u := fun u hsub ↦ by
    obtain ⟨v, hv_norm, hvw, hvu⟩ := exists_unit_orth_two (by decide : 3 ≤ 3) w.val u.val
    let q : SphereSpace 2 1 := ⟨⟨Real.cos R • (w.val : E3) + Real.sin R • v,
      mem_unitSphere_cos_sin w.norm_val hv_norm (by rw [real_inner_comm]; exact hvw) R⟩⟩
    have hin := (unit_mem_closedBall_iff hR0.le (by linarith) u q).mp
      (by simpa only [sphereLambdaBall_def] using hsub (by
        rw [sphereLambdaBall_def]; refine (unit_mem_closedBall_iff hR0.le (by linarith) w q).mpr ?_
        change Real.cos R ≤ ⟪Real.cos R • (w.val : E3) + Real.sin R • v, w.val⟫
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, w.norm_val, hvw]; linarith))
    change Real.cos R ≤ ⟪Real.cos R • (w.val : E3) + Real.sin R • v, u.val⟫ at hin
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hvu, mul_zero, add_zero] at hin
    have hwu_le : ⟪(w.val : E3), u.val⟫ ≤ 1 := (le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [w.norm_val, u.norm_val, mul_one]))
    exact SphereSpace.ext (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one w.norm_val u.norm_val).mp
      (le_antisymm hwu_le (by nlinarith))))
  have h0 := congrArg (fun x : SphereSpace 2 1 ↦ (x.val : E3) 0)
    ((hsub_eq z₁ (hw_eq ▸ hlens ▸ inter_subset_left)).symm.trans
      (hsub_eq z₂ (hw_eq ▸ hlens ▸ inter_subset_right)))
  simp only [z₁, z₂, coe_val_mkSph2, vec3_zero] at h0
  linarith [Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])]

end Witnesses

end SpaceForm
