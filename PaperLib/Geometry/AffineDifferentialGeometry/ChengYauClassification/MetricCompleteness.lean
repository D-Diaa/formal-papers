module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialPot
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SimplexNormalization
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.PogorelovEstimates
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ExactBarriers
public import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Metric Completeness of the Blaschke Metric of a Cheng–Yau Potential

This module proves the Cheng–Yau universal Blaschke gradient estimate and deduces metric
completeness of the Blaschke metric `g = (-u)⁻¹ D²u` for every classical Cheng–Yau potential `u`
on a bounded nonempty open convex domain `Ω ⊆ ℝⁿ` (`1 ≤ n`).

## Proof outline

1. **Projective reparametrization at `x₀ ∈ Ω`**: letting `s₀ = -u x₀ > 0` and `p₀ = ∇ u x₀`,
   strict convexity gives `w(y) = s₀ - ⟪p₀, y - x₀⟫ > 0` on `closure Ω`. The projective map
   `P(y) = (w y)⁻¹ • (y - x₀)` maps `Ω` diffeomorphically onto a bounded open convex domain
   `Ω̃ ∋ 0` with inverse `Q(z) = x₀ + (s₀ / (1 + ⟪p₀, z⟫)) • z`. The transformed potential
   `ũ(z) = s₀⁻¹ (1 + ⟪p₀, z⟫) u(Q z)` satisfies `ũ 0 = -1`, `∇ ũ 0 = 0`, exact Hessian identity
   `D² ũ(z) = (λ z / s₀) T(z)ᵀ D² u(Q z) T(z)`, and `(-ũ)^{n+2} det(D² ũ) = s₀⁻²`.
2. **Simplex affine normalization + Pogorelov bound**: normalizing `Ω̃` to
   `ball 0 1 ⊆ Ω̂ ⊆ ball 0 K` and rescaling yields a Cheng–Yau potential `û` on `Ω̂` with
   `∇ û x̂₀ = 0` and `1 ≤ -û x̂₀ ≤ M₀(n)`.
   The quantitative supporting-simplex barrier (`SimplexNormalization`) gives a sublevel ball
   margin `r₁(n)` and gradient bound `M₁(n)` on `{û < -1/2}`, `PogorelovEstimates` gives an upper
   Hessian bound at `x̂₀`, and `DirectionalCalculus` converts it into a lower Hessian bound
   `c₂(n) ‖w‖² ≤ ⟪D² û(x̂₀) w, w⟫`. Positivity of `1 + ⟪p₀, z⟫` on `Ω̃` then yields
   `⟪∇ u x₀, v⟫² ≤ blaschkeGradConst n * (-u x₀) * ⟪D² u(x₀) v, v⟫`.
3. **Metric completeness**: the gradient estimate means `φ(p) = log (-u p)` is `√(C(n))`-Lipschitz
   with respect to the Blaschke Riemannian distance, so every metric Cauchy sequence stays inside
   a compact sublevel set `{z ∈ closure Ω | u z ≤ -δ} ⊆ Ω` and converges along a Euclidean cluster
   point via `IsRiemannianManifold.edist_le_of_norm_mfderiv_le`.

## Main declarations

- `TauCeti.blaschkeGradConst`, `TauCeti.blaschkeGradConst_pos`.
- `TauCeti.sq_inner_gradient_le_mul_hessian_of_isChengYauPotential`.
- `TauCeti.completeSpace_blaschkeMetric_of_isChengYauPotential`.
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Module Set TopologicalSpace Topology InnerProductSpace
open scoped Bundle ContDiff ENNReal Gradient Manifold Matrix NNReal RealInnerProductSpace

namespace TauCeti

section GradientAndCompleteness

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Universal Blaschke gradient constant -/

/-- Universal dimension-dependent constant `C(n) > 0` in the Cheng–Yau Blaschke gradient
estimate `⟪∇ u x, v⟫² ≤ C(n) * (-u x) * ⟪D² u(x) v, v⟫`. -/
noncomputable def blaschkeGradConst (n : ℕ) : ℝ :=
  let K := simplexOuterRadius n
  let M₀ := K ^ ((n : ℝ) / ((n : ℝ) + 1))
  let r₁ := sublevelMargin n K (1 / 2)
  let M₁ := M₀ / r₁
  let Λ := 4 * pogorelovConst n M₀ M₁ 0 0
  let d := M₀ ^ (-(n + 2 : ℤ))
  let c₂ := d / Λ ^ (n - 1)
  M₀ / (r₁ ^ 2 * c₂)

@[simp]
theorem blaschkeGradConst_def (n : ℕ) :
    blaschkeGradConst n =
      let K := simplexOuterRadius n
      let M₀ := K ^ ((n : ℝ) / ((n : ℝ) + 1))
      let r₁ := sublevelMargin n K (1 / 2)
      let M₁ := M₀ / r₁
      let Λ := 4 * pogorelovConst n M₀ M₁ 0 0
      let d := M₀ ^ (-(n + 2 : ℤ))
      let c₂ := d / Λ ^ (n - 1)
      M₀ / (r₁ ^ 2 * c₂) := rfl

lemma blaschkeGradConst_pos (n : ℕ) : 0 < blaschkeGradConst n := by
  rw [blaschkeGradConst_def]
  dsimp only
  have hK : 0 < simplexOuterRadius n := simplexOuterRadius_pos n
  have hM₀ : 0 < simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)) :=
    Real.rpow_pos_of_pos hK _
  have hr₁ : 0 < sublevelMargin n (simplexOuterRadius n) (1 / 2) :=
    sublevelMargin_pos hK (by norm_num)
  have hM₁ : 0 ≤ simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)) /
      sublevelMargin n (simplexOuterRadius n) (1 / 2) := div_nonneg hM₀.le hr₁.le
  have hpog : 0 < pogorelovConst n (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)))
      (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)) /
        sublevelMargin n (simplexOuterRadius n) (1 / 2)) 0 0 := by
    rw [pogorelovConst_def]
    positivity
  have hΛ : 0 < 4 * pogorelovConst n (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)))
      (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)) /
        sublevelMargin n (simplexOuterRadius n) (1 / 2)) 0 0 := by positivity
  have hd : 0 < (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (-(n + 2 : ℤ)) :=
    zpow_pos hM₀ _
  have hc₂ : 0 < (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1))) ^ (-(n + 2 : ℤ)) /
      (4 * pogorelovConst n (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)))
        (simplexOuterRadius n ^ ((n : ℝ) / ((n : ℝ) + 1)) /
          sublevelMargin n (simplexOuterRadius n) (1 / 2)) 0 0) ^ (n - 1) :=
    div_pos hd (pow_pos hΛ _)
  exact div_pos hM₀ (mul_pos (pow_pos hr₁ 2) hc₂)

/-! ### Rank-one determinant identity -/

private lemma det_id_sub_smulRight (hn : 1 ≤ n) (a b : E) :
    (ContinuousLinearMap.id ℝ E -
      (InnerProductSpace.toDual ℝ E a).smulRight b).det = 1 - ⟪a, b⟫_ℝ := by
  by_cases ha : a = 0
  · subst ha
    have hA : ContinuousLinearMap.id ℝ E -
        (InnerProductSpace.toDual ℝ E (0 : E)).smulRight b = ContinuousLinearMap.id ℝ E := by
      ext v; simp
    rw [hA, inner_zero_left, sub_zero]
    exact LinearMap.det_id
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let e₀ : E := ‖a‖⁻¹ • a
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    let i₀ : Fin n := ⟨0, hn⟩
    have horth : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict fun _ : Fin n ↦ e₀) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      have hi0 : i = i₀ := mem_singleton_iff.mp hi
      have hj0 : j = i₀ := mem_singleton_iff.mp hj
      have hij : (⟨i, hi⟩ : ({i₀} : Set (Fin n))) = ⟨j, hj⟩ := Subtype.ext (hi0.trans hj0.symm)
      simp [hij, Set.domRestrict_apply, he₀_norm]
    have hcard : Module.finrank ℝ E = Fintype.card (Fin n) := by
      rw [finrank_euclideanSpace_fin, Fintype.card_fin]
    obtain ⟨B, hB⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hB0 : B i₀ = e₀ := hB i₀ (mem_singleton i₀)
    have ha_eq : a = ‖a‖ • B i₀ := by
      rw [hB0]; simp [e₀, smul_smul, mul_inv_cancel₀ ha_pos.ne']
    let Q : E ≃ₗᵢ[ℝ] E := B.repr
    let A : E →L[ℝ] E :=
      ContinuousLinearMap.id ℝ E - (InnerProductSpace.toDual ℝ E a).smulRight b
    let T : E →L[ℝ] E := Q.toContinuousLinearMap.comp (A.comp Q.symm.toContinuousLinearMap)
    have hdetT : T.det = A.det := by
      change (Q.toContinuousLinearMap.toLinearMap.comp
        (A.toLinearMap.comp Q.symm.toContinuousLinearMap.toLinearMap)).det = A.toLinearMap.det
      rw [LinearMap.det_comp, LinearMap.det_comp]
      have hQinv : Q.toContinuousLinearMap.toLinearMap.det *
          Q.symm.toContinuousLinearMap.toLinearMap.det = 1 := by
        rw [← LinearMap.det_comp]
        have hid : Q.toContinuousLinearMap.toLinearMap.comp
            Q.symm.toContinuousLinearMap.toLinearMap = LinearMap.id :=
          LinearMap.ext fun w ↦ Q.apply_symm_apply w
        rw [hid, LinearMap.det_id]
      linear_combination A.toLinearMap.det * hQinv
    have hQsymm_single : ∀ j : Fin n, Q.symm (EuclideanSpace.single j (1 : ℝ)) = B j := fun j ↦ by
      apply Q.injective
      rw [Q.apply_symm_apply]
      ext i
      change (EuclideanSpace.single j (1 : ℝ)).ofLp i = (B.repr (B j)).ofLp i
      rw [PiLp.single_apply, B.repr_apply_apply, orthonormal_iff_ite.mp B.orthonormal i j]
    have hmat : coordMatrix T =
        Matrix.updateCol (1 : Matrix (Fin n) (Fin n) ℝ) i₀
          (fun i ↦ (if i = i₀ then (1 : ℝ) else 0) - ‖a‖ * ⟪B i, b⟫_ℝ) := by
      ext i j
      rw [coordMatrix_apply]
      have hinner : ⟪T (EuclideanSpace.single j (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          ⟪B i, A (B j)⟫_ℝ := by
        have h1 : Q (B i) = EuclideanSpace.single i (1 : ℝ) := by
          rw [← hQsymm_single i, Q.apply_symm_apply]
        rw [real_inner_comm, ← h1]
        change ⟪Q (B i), Q (A (Q.symm (EuclideanSpace.single j (1 : ℝ))))⟫_ℝ = _
        rw [Q.inner_map_map, hQsymm_single j]
      rw [hinner]
      have hABj : A (B j) = B j - ⟪a, B j⟫_ℝ • b := by
        simp [A, InnerProductSpace.toDual_apply_apply]
      have haBj : ⟪a, B j⟫_ℝ = if j = i₀ then ‖a‖ else 0 := by
        conv_lhs => rw [ha_eq]
        rw [real_inner_smul_left, orthonormal_iff_ite.mp B.orthonormal i₀ j]
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [hABj, inner_sub_right, real_inner_smul_right, haBj,
        orthonormal_iff_ite.mp B.orthonormal i j]
      by_cases hj : j = i₀
      · subst hj
        rw [Matrix.updateCol_self]
        simp
      · rw [Matrix.updateCol_ne hj, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), Matrix.one_apply]
        ring
    rw [← hdetT, det_toLinearMap_eq_coordMatrix_det, hmat, det_updateCol_one]
    simp only [ite_true]
    conv_rhs => rw [ha_eq]
    rw [real_inner_smul_left]

/-! ### Strict positivity of supporting tangent hyperplane -/

private lemma support_linear_pos_on_closure {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) {u : E → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ ∞ u Ω) (hu_neg : ∀ z ∈ Ω, u z < 0)
    (hu_fr : ∀ z ∈ frontier Ω, u z = 0)
    (hu_pd : ∀ z ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) z v, v⟫_ℝ)
    {x₀ y : E} (hx₀ : x₀ ∈ Ω) (hy : y ∈ closure Ω) :
    0 < -u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ := by
  by_cases hyΩ : y ∈ Ω
  · have htan := le_add_inner_gradient_of_convex_hessian hΩ_open hΩ_conv
      (hu_cd.of_le (by simp))
      (fun z hz v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · exact (hu_pd z hz v hv).le)
      hx₀ hyΩ
    linarith [hu_neg y hyΩ]
  · have hy_fr : y ∈ frontier Ω := ⟨hy, by rwa [hΩ_open.interior_eq]⟩
    have hy_ne : y ≠ x₀ := fun h ↦ hyΩ (h ▸ hx₀)
    have hv_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hy_ne
    obtain ⟨r, hr_pos, hr⟩ := Metric.isOpen_iff.mp hΩ_open x₀ hx₀
    have hseg_open : ∀ t ∈ Ico (0 : ℝ) 1, x₀ + t • (y - x₀) ∈ Ω := fun t ⟨ht0, ht1⟩ ↦ by
      let xt : E := x₀ + t • (y - x₀)
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hball_cl : ball xt ((1 - t) * r) ⊆ closure Ω := fun z hz ↦ by
        let wz : E := (1 - t)⁻¹ • (z - t • y)
        have hdiff : wz - x₀ = (1 - t)⁻¹ • (z - xt) := by
          simp only [wz, xt]
          have h1 : (1 - t) • x₀ = x₀ - t • x₀ := by rw [sub_smul, one_smul]
          calc (1 - t)⁻¹ • (z - t • y) - x₀
              = (1 - t)⁻¹ • (z - t • y) - (1 - t)⁻¹ • ((1 - t) • x₀) := by
                  rw [smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
            _ = (1 - t)⁻¹ • (z - t • y - (1 - t) • x₀) := (smul_sub _ _ _).symm
            _ = (1 - t)⁻¹ • (z - (x₀ + t • (y - x₀))) := by
                  congr 1; rw [h1, smul_sub]; abel
        have hwz_mem : wz ∈ Ω := hr (by
          rw [mem_ball, dist_eq_norm, hdiff, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
          rw [mem_ball, dist_eq_norm] at hz
          calc (1 - t)⁻¹ * ‖z - xt‖ < (1 - t)⁻¹ * ((1 - t) * r) :=
                mul_lt_mul_of_pos_left hz (inv_pos.mpr h1t)
            _ = r := inv_mul_cancel_left₀ h1t.ne' r)
        have hz_comb : z = (1 - t) • wz + t • y := by
          simp only [wz, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul, sub_add_cancel]
        rw [hz_comb]
        exact hΩ_conv.closure (subset_closure hwz_mem) hy h1t.le ht0 (by ring)
      have hxt_int : xt ∈ interior (closure Ω) :=
        mem_interior.mpr ⟨ball xt ((1 - t) * r), hball_cl, isOpen_ball,
          mem_ball_self (mul_pos h1t hr_pos)⟩
      rwa [interior_closure_eq_of_isOpen_convex hΩ_open hΩ_conv] at hxt_int
    have hseg_cl : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (y - x₀) ∈ closure Ω := fun t ⟨ht0, ht1⟩ ↦ by
      have heq : x₀ + t • (y - x₀) = (1 - t) • x₀ + t • y := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hΩ_conv.closure (subset_closure hx₀) hy (sub_nonneg.mpr ht1) ht0 (by ring)
    let g : ℝ → ℝ := fun t ↦ u (x₀ + t • (y - x₀))
    let h : ℝ → ℝ := fun t ↦ g t - g 0 - t * ⟪∇ u x₀, y - x₀⟫_ℝ
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • (y - x₀)) (y - x₀) t := fun t ↦
      ((hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).smul_const (y - x₀))).congr_deriv
        (by simp)
    have hg' : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivAt g ⟪∇ u (x₀ + t • (y - x₀)), y - x₀⟫_ℝ t := fun t ht ↦ by
      have hu_at := (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
        (hΩ_open.mem_nhds (hseg_open t ht))
      have h1 := (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        (hline_deriv t)
      rw [InnerProductSpace.toDual_apply_apply] at h1
      exact h1
    have hg'' : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ ⟪∇ u (x₀ + s • (y - x₀)), y - x₀⟫_ℝ)
          ⟪fderiv ℝ (∇ u) (x₀ + t • (y - x₀)) (y - x₀), y - x₀⟫_ℝ t := fun t ht ↦ by
      have hu_at := (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
        (hΩ_open.mem_nhds (hseg_open t ht))
      have hcd1 : ContDiffAt ℝ 1 (∇ u) (x₀ + t • (y - x₀)) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (x₀ + t • (y - x₀))
          (hu_at.fderiv_right (m := (1 : ℕ)) (by decide))
      have h1 := (hcd1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline_deriv t)
      exact (h1.inner ℝ (hasDerivAt_const t (y - x₀))).congr_deriv (by simp)
    have hh' : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivAt h (⟪∇ u (x₀ + t • (y - x₀)), y - x₀⟫_ℝ - ⟪∇ u x₀, y - x₀⟫_ℝ) t := fun t ht ↦
      (((hg' t ht).fun_sub (hasDerivAt_const t (g 0))).fun_sub
        ((hasDerivAt_id t).mul_const ⟪∇ u x₀, y - x₀⟫_ℝ)).congr_deriv (by ring)
    have hg'_strict : ∀ b : ℝ, 0 < b → b < 1 →
        StrictMonoOn (fun s : ℝ ↦ ⟪∇ u (x₀ + s • (y - x₀)), y - x₀⟫_ℝ) (Icc (0 : ℝ) b) :=
      fun b hb0 hb1 ↦
        strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) b)
          (fun t ht ↦ (hg'' t ⟨ht.1, lt_of_le_of_lt ht.2 hb1⟩).continuousAt.continuousWithinAt)
          (fun t ht ↦ by
            have ht' : t ∈ Ico (0 : ℝ) 1 :=
              ⟨(interior_subset ht).1, lt_of_le_of_lt (interior_subset ht).2 hb1⟩
            rw [(hg'' t ht').deriv]
            exact hu_pd _ (hseg_open t ht') (y - x₀) hv_ne)
    have hh_strict : StrictMonoOn h (Icc (0 : ℝ) (1 / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 2))
        (fun t ht ↦
          (hh' t ⟨ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le, lt_trans ht.2 (by norm_num)⟩
          rw [(hh' t ht').deriv]
          have hgt := hg'_strict (1 / 2) (by norm_num) (by norm_num)
            ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
          simp only [zero_smul, add_zero] at hgt
          linarith)
    have hh_half_pos : 0 < h (1 / 2) := by
      have h0 : h 0 = 0 := by simp [h]
      rw [← h0]
      exact hh_strict ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    have hh_ge_half : ∀ t ∈ Ico (1 / 2 : ℝ) 1, h (1 / 2) ≤ h t := fun t ⟨ht1, ht2⟩ ↦ by
      have hmono_t : MonotoneOn h (Icc (1 / 2 : ℝ) t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2 : ℝ) t)
          (fun s hs ↦
            (hh' s ⟨le_trans (by norm_num) hs.1,
              lt_of_le_of_lt hs.2 ht2⟩).continuousAt.continuousWithinAt)
          (fun s hs ↦
            (hh' s ⟨le_trans (by norm_num) (interior_subset hs).1,
              lt_of_le_of_lt (interior_subset hs).2 ht2⟩).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hs' : s ∈ Ico (0 : ℝ) 1 :=
              ⟨le_trans (by norm_num) (interior_subset hs).1,
                lt_of_le_of_lt (interior_subset hs).2 ht2⟩
            rw [(hh' s hs').deriv]
            have hge := (hg'_strict t (lt_of_lt_of_le (by norm_num) ht1) ht2).monotoneOn
              ⟨le_rfl, le_trans (by norm_num) ht1⟩
              ⟨hs'.1, (interior_subset hs).2⟩ hs'.1
            simp only [zero_smul, add_zero] at hge
            linarith)
      exact hmono_t ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
    have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := by
      have hline_cont : Continuous fun t : ℝ ↦ x₀ + t • (y - x₀) := by fun_prop
      have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
        hu_cont.comp hline_cont.continuousOn hseg_cl
      exact (hg_cont.sub continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
    have htend : Tendsto h (𝓝[<] (1 : ℝ)) (𝓝 (h 1)) := by
      have hmem_Icc : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) fun t ht ↦
          ⟨ht.1.le, ht.2.le⟩
      have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem_Icc)
      exact (hh_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left hsub
    have hh1_ge : h (1 / 2) ≤ h 1 := by
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      exact hh_ge_half t ⟨ht.1.le, ht.2⟩
    have hh1_eq : h 1 = -u x₀ - ⟪∇ u x₀, y - x₀⟫_ℝ := by
      simp only [h, g, one_smul, add_sub_cancel, zero_smul, add_zero, one_mul, hu_fr y hy_fr]
      ring
    linarith

/-! ### Projective transformation at an interior point -/

/-- Exact linear-fractional increment identity for the projective inverse map
`Q(z) = x₀ + (s₀ / (1 + ⟪p₀, z⟫)) • z`. -/
theorem projective_Q_sub_eq {x₀ p₀ : E} {s₀ : ℝ} {z v : E} {t : ℝ}
    (hlz : 0 < 1 + ⟪p₀, z⟫_ℝ) (hlzt : 0 < 1 + ⟪p₀, z + t • v⟫_ℝ) :
    (x₀ + (s₀ / (1 + ⟪p₀, z + t • v⟫_ℝ)) • (z + t • v)) -
      (x₀ + (s₀ / (1 + ⟪p₀, z⟫_ℝ)) • z) =
    (t / (1 + t * (⟪p₀, v⟫_ℝ / (1 + ⟪p₀, z⟫_ℝ)))) •
      ((s₀ / (1 + ⟪p₀, z⟫_ℝ)) • v -
        (s₀ / (1 + ⟪p₀, z⟫_ℝ) ^ 2 * ⟪p₀, v⟫_ℝ) • z) := by
  set lamz : ℝ := 1 + ⟪p₀, z⟫_ℝ
  set μ : ℝ := ⟪p₀, v⟫_ℝ
  have hlamzt : 1 + ⟪p₀, z + t • v⟫_ℝ = lamz + t * μ := by
    simp only [lamz, μ, inner_add_right, real_inner_smul_right]; ring
  have hlamzt_ne : lamz + t * μ ≠ 0 := by rw [← hlamzt]; exact hlzt.ne'
  have hfac_ne : 1 + t * (μ / lamz) ≠ 0 := by
    intro h0
    apply hlamzt_ne
    have h1 : lamz * (1 + t * (μ / lamz)) = lamz + t * μ := by field_simp [hlz.ne']
    rw [← h1, h0, mul_zero]
  rw [hlamzt, add_sub_add_left_eq_sub, smul_add, smul_smul, smul_sub, smul_smul, smul_smul]
  have hc1 : s₀ / (lamz + t * μ) * t = t / (1 + t * (μ / lamz)) * (s₀ / lamz) := by
    field_simp [hlz.ne', hlamzt_ne, hfac_ne]
  have hc2 : s₀ / (lamz + t * μ) - s₀ / lamz =
      -(t / (1 + t * (μ / lamz)) * (s₀ / lamz ^ 2 * μ)) := by
    field_simp [hlz.ne', hlamzt_ne, hfac_ne]; ring
  calc (s₀ / (lamz + t * μ)) • z + (s₀ / (lamz + t * μ) * t) • v - (s₀ / lamz) • z
      = (s₀ / (lamz + t * μ) * t) • v + (s₀ / (lamz + t * μ) - s₀ / lamz) • z := by
          rw [sub_smul]; abel
    _ = (t / (1 + t * (μ / lamz)) * (s₀ / lamz)) • v -
        (t / (1 + t * (μ / lamz)) * (s₀ / lamz ^ 2 * μ)) • z := by
          rw [hc1, hc2, neg_smul, sub_eq_add_neg]

/-- **Projective transformation of strictly convex potentials**: reparametrizing a smooth strictly
convex negative potential `u` vanishing on `frontier Ω` around an interior point `x₀ ∈ Ω` by
`P(y) = (s₀ - ⟪p₀, y - x₀⟫)⁻¹ • (y - x₀)` (with inverse `Q(z) = x₀ + (s₀ / (1 + ⟪p₀, z⟫)) • z`)
and `u'(z) = s₀⁻¹ (1 + ⟪p₀, z⟫) u(Q z)` preserves strict convexity, normalizes `u' 0 = -1` and
`∇ u' 0 = 0`, and transforms the Monge–Ampère operator `(-u)^{n+2} det(D²u)` by the constant factor
`s₀⁻²`. -/
theorem projective_transform_mongeAmpere (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu_cont : ContinuousOn u (closure Ω)) (hu_cd : ContDiffOn ℝ ∞ u Ω)
    (hu_neg : ∀ z ∈ Ω, u z < 0) (hu_fr : ∀ z ∈ frontier Ω, u z = 0)
    (hu_pd : ∀ z ∈ Ω, ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) z v, v⟫_ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    let s₀ : ℝ := -u x₀
    let p₀ : E := ∇ u x₀
    let w : E → ℝ := fun y ↦ s₀ - ⟪p₀, y - x₀⟫_ℝ
    let P : E → E := fun y ↦ (w y)⁻¹ • (y - x₀)
    let lam : E → ℝ := fun z ↦ 1 + ⟪p₀, z⟫_ℝ
    let Q : E → E := fun z ↦ x₀ + (s₀ / lam z) • z
    let Ω' : Set E := P '' Ω
    let u' : E → ℝ := fun z ↦ s₀⁻¹ * lam z * u (Q z)
    IsOpen Ω' ∧ Convex ℝ Ω' ∧ Bornology.IsBounded Ω' ∧ (0 : E) ∈ Ω' ∧
      (∀ y ∈ closure Ω, 0 < w y) ∧
      (∀ z ∈ closure Ω', 0 < lam z) ∧
      (∀ z ∈ Ω', Q z ∈ Ω) ∧
      ContinuousOn u' (closure Ω') ∧ ContDiffOn ℝ ∞ u' Ω' ∧
      (∀ z ∈ Ω', u' z < 0) ∧ (∀ z ∈ frontier Ω', u' z = 0) ∧
      u' 0 = -1 ∧ ∇ u' 0 = 0 ∧
      (∀ z ∈ Ω', ∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u') z v, v⟫_ℝ) ∧
      (∀ v : E, ⟪fderiv ℝ (∇ u') 0 v, v⟫_ℝ = s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) ∧
      (∀ z ∈ Ω', (-u' z) ^ (n + 2) * (fderiv ℝ (∇ u') z).det =
        s₀⁻¹ ^ 2 * ((-u (Q z)) ^ (n + 2) * (fderiv ℝ (∇ u) (Q z)).det)) := by
  intro s₀ p₀ w P lam Q Ω' u'
  have hs₀ : 0 < s₀ := neg_pos.mpr (hu_neg x₀ hx₀)
  have hw_pos : ∀ y ∈ closure Ω, 0 < w y := fun y hy ↦
    support_linear_pos_on_closure hΩ_open hΩ_conv hu_cont hu_cd hu_neg hu_fr hu_pd hx₀ hy
  have hlam_P : ∀ y : E, 0 < w y → lam (P y) = s₀ / w y := fun y hwy ↦ by
    have hwy' : s₀ - ⟪p₀, y - x₀⟫_ℝ ≠ 0 := hwy.ne'
    simp only [lam, P, real_inner_smul_right, w]
    field_simp [hwy']
    ring
  have hQP : ∀ y : E, 0 < w y → Q (P y) = y := fun y hwy ↦ by
    simp only [Q, hlam_P y hwy, P, smul_smul]
    have h1 : s₀ / (s₀ / w y) * (w y)⁻¹ = 1 := by field_simp [hs₀.ne', hwy.ne']
    rw [h1, one_smul, add_sub_cancel]
  have hw_Q : ∀ z : E, 0 < lam z → w (Q z) = s₀ / lam z := fun z hlz ↦ by
    have hlz' : 1 + ⟪p₀, z⟫_ℝ ≠ 0 := hlz.ne'
    simp only [w, Q, add_sub_cancel_left, real_inner_smul_right, lam]
    field_simp [hlz']
    ring
  have hPQ : ∀ z : E, 0 < lam z → P (Q z) = z := fun z hlz ↦ by
    simp only [P, hw_Q z hlz, Q, add_sub_cancel_left, smul_smul]
    have h1 : (s₀ / lam z)⁻¹ * (s₀ / lam z) = 1 := by field_simp [hs₀.ne', hlz.ne']
    rw [h1, one_smul]
  let Uw : Set E := {y : E | 0 < w y}
  let Ulam : Set E := {z : E | 0 < lam z}
  have hw_cont : Continuous w := by
    change Continuous fun y : E ↦ s₀ - ⟪p₀, y - x₀⟫_ℝ
    fun_prop
  have hlam_cont : Continuous lam := by
    change Continuous fun z : E ↦ 1 + ⟪p₀, z⟫_ℝ
    fun_prop
  have hUw_open : IsOpen Uw := isOpen_lt continuous_const hw_cont
  have hUlam_open : IsOpen Ulam := isOpen_lt continuous_const hlam_cont
  have hP_contOn : ContinuousOn P Uw := fun y hy ↦
    ((hw_cont.continuousAt.inv₀ (ne_of_gt hy)).smul
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  have hQ_contOn : ContinuousOn Q Ulam := fun z hz ↦
    (continuousAt_const.add
      ((continuousAt_const.div hlam_cont.continuousAt (ne_of_gt hz)).smul
        continuousAt_id)).continuousWithinAt
  have hΩ'_eq : Ω' = Ulam ∩ Q ⁻¹' Ω := by
    ext z
    constructor
    · rintro ⟨y, hyΩ, rfl⟩
      have hwy : 0 < w y := hw_pos y (subset_closure hyΩ)
      refine ⟨?_, ?_⟩
      · change 0 < lam (P y); rw [hlam_P y hwy]; exact div_pos hs₀ hwy
      · change Q (P y) ∈ Ω; rwa [hQP y hwy]
    · rintro ⟨hlz, hQz⟩
      exact ⟨Q z, hQz, hPQ z hlz⟩
  have hΩ'_open : IsOpen Ω' := by
    rw [hΩ'_eq]
    exact hQ_contOn.isOpen_inter_preimage hUlam_open hΩ_open
  have hΩ'_conv : Convex ℝ Ω' := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    have hw₁ : 0 < w y₁ := hw_pos y₁ (subset_closure hy₁)
    have hw₂ : 0 < w y₂ := hw_pos y₂ (subset_closure hy₂)
    let D : ℝ := a * w y₂ + b * w y₁
    have hD_pos : 0 < D := by
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        simp only [D, ha0, hb1, zero_mul, one_mul, zero_add]; exact hw₁
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : 0 < a * w y₂ := mul_pos ha_pos hw₂
        have h2 : 0 ≤ b * w y₁ := mul_nonneg hb hw₁.le
        linarith
    let α : ℝ := a * w y₂ / D
    let β : ℝ := b * w y₁ / D
    have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hw₂.le) hD_pos.le
    have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hw₁.le) hD_pos.le
    have hαβ : α + β = 1 := by
      simp only [α, β, ← add_div, D]
      exact div_self hD_pos.ne'
    have hy_mem : α • y₁ + β • y₂ ∈ Ω := hΩ_conv hy₁ hy₂ hα hβ hαβ
    refine ⟨α • y₁ + β • y₂, hy_mem, ?_⟩
    have hw_comb : w (α • y₁ + β • y₂) = α * w y₁ + β * w y₂ := by
      have hsub : α • y₁ + β • y₂ - x₀ = α • (y₁ - x₀) + β • (y₂ - x₀) := by
        calc α • y₁ + β • y₂ - x₀ = α • y₁ + β • y₂ - (α + β) • x₀ := by rw [hαβ, one_smul]
          _ = α • (y₁ - x₀) + β • (y₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [w, hsub, inner_add_right, real_inner_smul_right]
      linear_combination s₀ * hαβ.symm
    have hdenom : w (α • y₁ + β • y₂) = w y₁ * w y₂ / D := by
      rw [hw_comb]
      calc α * w y₁ + β * w y₂ = (a + b) * (w y₁ * w y₂) / D := by
            simp only [α, β]; ring
        _ = w y₁ * w y₂ / D := by rw [hab, one_mul]
    have hsub : α • y₁ + β • y₂ - x₀ = α • (y₁ - x₀) + β • (y₂ - x₀) := by
      calc α • y₁ + β • y₂ - x₀ = α • y₁ + β • y₂ - (α + β) • x₀ := by rw [hαβ, one_smul]
        _ = α • (y₁ - x₀) + β • (y₂ - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    simp only [P, hdenom, hsub, smul_add, smul_smul]
    congr 1
    · congr 1; simp only [α]; field_simp [hD_pos.ne', hw₁.ne', hw₂.ne']
    · congr 1; simp only [β]; field_simp [hD_pos.ne', hw₁.ne', hw₂.ne']
  have hcl_comp : IsCompact (P '' closure Ω) :=
    hΩ_bdd.isCompact_closure.image_of_continuousOn (hP_contOn.mono fun y hy ↦ hw_pos y hy)
  have hΩ'_bdd : Bornology.IsBounded Ω' :=
    hcl_comp.isBounded.subset (image_mono subset_closure)
  have h0_mem : (0 : E) ∈ Ω' := ⟨x₀, hx₀, by simp [P]⟩
  have hcl_eq : closure Ω' = P '' closure Ω := by
    refine Subset.antisymm (closure_minimal (image_mono subset_closure) hcl_comp.isClosed) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hPc : ContinuousAt P y := hP_contOn.continuousAt (hUw_open.mem_nhds (hw_pos y hy))
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨x, hxU, hxΩ⟩ := mem_closure_iff_nhds.mp hy (P ⁻¹' U) (hPc.tendsto hU)
    exact ⟨P x, hxU, x, hxΩ, rfl⟩
  have hlam_pos_cl : ∀ z ∈ closure Ω', 0 < lam z := fun z hz ↦ by
    rw [hcl_eq] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [hlam_P y (hw_pos y hy)]
    exact div_pos hs₀ (hw_pos y hy)
  have hQ_maps_Ω : ∀ z ∈ Ω', Q z ∈ Ω := fun z hz ↦ by
    rw [hΩ'_eq] at hz; exact hz.2
  have hfr_eq : frontier Ω' = P '' frontier Ω := by
    ext z
    constructor
    · rintro ⟨hz_cl, hz_not⟩
      rw [hΩ'_open.interior_eq] at hz_not
      rw [hcl_eq] at hz_cl
      obtain ⟨y, hy_cl, rfl⟩ := hz_cl
      refine ⟨y, ⟨hy_cl, ?_⟩, rfl⟩
      rw [hΩ_open.interior_eq]
      exact fun hyΩ ↦ hz_not ⟨y, hyΩ, rfl⟩
    · rintro ⟨y, ⟨hy_cl, hy_not⟩, rfl⟩
      rw [hΩ_open.interior_eq] at hy_not
      refine ⟨by rw [hcl_eq]; exact ⟨y, hy_cl, rfl⟩, ?_⟩
      rw [hΩ'_open.interior_eq]
      rintro ⟨y', hy'Ω, hPy⟩
      have hy_eq : y' = y := by
        rw [← hQP y' (hw_pos y' (subset_closure hy'Ω)), hPy, hQP y (hw_pos y hy_cl)]
      exact hy_not (hy_eq ▸ hy'Ω)
  have hu'_contOn : ContinuousOn u' (closure Ω') := by
    have hQ_maps : MapsTo Q (closure Ω') (closure Ω) := fun z hz ↦ by
      rw [hcl_eq] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rwa [hQP y (hw_pos y hy)]
    have hQ_c : ContinuousOn Q (closure Ω') := hQ_contOn.mono fun z hz ↦ hlam_pos_cl z hz
    exact (continuousOn_const.mul hlam_cont.continuousOn).mul (hu_cont.comp hQ_c hQ_maps)
  have hQ_cd : ContDiffOn ℝ ∞ Q Ulam := by
    intro z hz
    have hlam_cd : ContDiffAt ℝ ∞ lam z :=
      contDiffAt_const.add (contDiffAt_const.inner ℝ contDiffAt_id)
    have hdiv_cd : ContDiffAt ℝ ∞ (fun w : E ↦ s₀ / lam w) z :=
      contDiffAt_const.div hlam_cd (ne_of_gt hz)
    exact (contDiffAt_const.add (hdiv_cd.smul contDiffAt_id)).contDiffWithinAt
  have hu'_cd : ContDiffOn ℝ ∞ u' Ω' := by
    intro z hz
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    have hlam_cd : ContDiffAt ℝ ∞ lam z :=
      contDiffAt_const.add (contDiffAt_const.inner ℝ contDiffAt_id)
    have hQ_at : ContDiffAt ℝ ∞ Q z := hQ_cd.contDiffAt (hUlam_open.mem_nhds hlz)
    have hu_at : ContDiffAt ℝ ∞ u (Q z) := hu_cd.contDiffAt (hΩ_open.mem_nhds hQz)
    exact ((contDiffAt_const.mul hlam_cd).mul (hu_at.comp z hQ_at)).contDiffWithinAt
  have hu'_neg : ∀ z ∈ Ω', u' z < 0 := fun z hz ↦ by
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    exact mul_neg_of_pos_of_neg (mul_pos (inv_pos.mpr hs₀) hlz) (hu_neg (Q z) hQz)
  have hu'_fr : ∀ z ∈ frontier Ω', u' z = 0 := fun z hz ↦ by
    rw [hfr_eq] at hz
    obtain ⟨y, hy_fr, rfl⟩ := hz
    simp only [u', hQP y (hw_pos y hy_fr.1), hu_fr y hy_fr, mul_zero]
  have hu'_0 : u' 0 = -1 := by
    have hQ0 : Q 0 = x₀ := by simp [Q]
    have hlam0 : lam 0 = 1 := by simp [lam]
    simp only [u', hQ0, hlam0, mul_one]
    have hu0 : u x₀ = -s₀ := by simp [s₀]
    rw [hu0, mul_neg, inv_mul_cancel₀ hs₀.ne']
  -- Differential `T z = D Q(z)` on `Ulam`
  let T : E → E →L[ℝ] E := fun z ↦
    (s₀ / lam z) • (ContinuousLinearMap.id ℝ E -
      ((lam z)⁻¹ • InnerProductSpace.toDual ℝ E p₀).smulRight z)
  have hT_apply : ∀ z v : E,
      T z v = (s₀ / lam z) • v - (s₀ / (lam z) ^ 2 * ⟪p₀, v⟫_ℝ) • z := fun z v ↦ by
    simp only [T, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply, smul_sub,
      smul_smul, smul_eq_mul]
    congr 2
    rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]
    ring
  have hlam_deriv : ∀ z : E, HasFDerivAt lam (InnerProductSpace.toDual ℝ E p₀) z := fun z ↦ by
    have h1 := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) z).fun_add
      ((InnerProductSpace.toDual ℝ E p₀).hasFDerivAt (x := z))
    exact h1.congr_fderiv (by simp)
  have hQ_deriv : ∀ z ∈ Ulam, HasFDerivAt Q (T z) z := fun z hz ↦ by
    have hne : lam z ≠ 0 := ne_of_gt hz
    have hinv : HasFDerivAt (fun w : E ↦ s₀ / lam w)
        ((-(s₀ / (lam z) ^ 2)) • InnerProductSpace.toDual ℝ E p₀) z := by
      have h1 : HasFDerivAt (fun w : E ↦ s₀ * (lam w)⁻¹)
          (s₀ • (-(lam z ^ 2)⁻¹ • InnerProductSpace.toDual ℝ E p₀)) z :=
        ((hasDerivAt_inv hne).comp_hasFDerivAt z (hlam_deriv z)).const_mul s₀
      have hfun : (fun w : E ↦ s₀ / lam w) = (fun w : E ↦ s₀ * (lam w)⁻¹) := by
        ext w; exact div_eq_mul_inv s₀ (lam w)
      rw [hfun]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      rw [div_eq_mul_inv]; ring
    have hsm : HasFDerivAt (fun w : E ↦ (s₀ / lam w) • w) (T z) z := by
      have h1 := hinv.smul (hasFDerivAt_id (𝕜 := ℝ) z)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      rw [hT_apply]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, smul_eq_mul,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, neg_smul,
        id_eq, sub_eq_add_neg]
    have hadd := (hasFDerivAt_const (𝕜 := ℝ) x₀ z).fun_add hsm
    exact hadd.congr_fderiv (by simp)
  -- Gradient formula for `u'` on `Ω'`
  let φ : E → ℝ := fun z ↦ s₀⁻¹ * u (Q z) - (lam z)⁻¹ * ⟪∇ u (Q z), z⟫_ℝ
  have hgrad_all : ∀ z ∈ Ω', ∇ u' z = ∇ u (Q z) + φ z • p₀ := fun z hz ↦ by
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    have hu_at := (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
      (hΩ_open.mem_nhds hQz)
    have hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ E (∇ u (Q z))) (Q z) :=
      (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    have huQ : HasFDerivAt (fun w : E ↦ u (Q w))
        ((InnerProductSpace.toDual ℝ E (∇ u (Q z))).comp (T z)) z :=
      hdu.comp z (hQ_deriv z hlz)
    have hf1 : HasFDerivAt (fun w : E ↦ s₀⁻¹ * lam w)
        (s₀⁻¹ • InnerProductSpace.toDual ℝ E p₀) z :=
      (hlam_deriv z).const_mul s₀⁻¹
    have hprod := hf1.mul huQ
    have hgu' : HasGradientAt u' (∇ u (Q z) + φ z • p₀) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change s₀⁻¹ * lam z * ⟪∇ u (Q z), T z v⟫_ℝ + u (Q z) * (s₀⁻¹ * ⟪p₀, v⟫_ℝ) =
        ⟪∇ u (Q z) + φ z • p₀, v⟫_ℝ
      rw [hT_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        inner_add_left, real_inner_smul_left]
      simp only [φ]
      field_simp [hs₀.ne', hlz.ne']
      ring
    exact hgu'.gradient
  have hgrad_0 : ∇ u' 0 = 0 := by
    rw [hgrad_all 0 h0_mem]
    have hQ0 : Q 0 = x₀ := by simp [Q]
    have hlam0 : lam 0 = 1 := by simp [lam]
    have hu0 : u x₀ = -s₀ := by simp [s₀]
    simp only [φ, hQ0, hlam0, hu0, inner_zero_right, mul_zero, sub_zero, mul_neg,
      inv_mul_cancel₀ hs₀.ne', neg_smul, one_smul, p₀, add_neg_cancel]
  -- Exact Hessian operator formula for `u'` on `Ω'`
  have hhess_all : ∀ z ∈ Ω',
      fderiv ℝ (∇ u') z =
        (lam z / s₀) • ((ContinuousLinearMap.adjoint (T z)).comp
          ((fderiv ℝ (∇ u) (Q z)).comp (T z))) := fun z hz ↦ by
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    have hu_at := (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
      (hΩ_open.mem_nhds hQz)
    have hdu : HasFDerivAt u (InnerProductSpace.toDual ℝ E (∇ u (Q z))) (Q z) :=
      (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt
    have hcd1 : ContDiffAt ℝ 1 (∇ u) (Q z) :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp (Q z)
        (hu_at.fderiv_right (m := (1 : ℕ)) (by decide))
    have hgrad_diff : HasFDerivAt (fun w : E ↦ ∇ u (Q w))
        ((fderiv ℝ (∇ u) (Q z)).comp (T z)) z :=
      (hcd1.differentiableAt (by simp)).hasFDerivAt.comp z (hQ_deriv z hlz)
    have hinner_diff : HasFDerivAt (fun w : E ↦ ⟪∇ u (Q w), w⟫_ℝ)
        ((InnerProductSpace.toDual ℝ E (∇ u (Q z))).comp (ContinuousLinearMap.id ℝ E) +
          (InnerProductSpace.toDual ℝ E z).comp ((fderiv ℝ (∇ u) (Q z)).comp (T z))) z := by
      have h1 := hgrad_diff.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) z)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply]
      change ⟪∇ u (Q z), v⟫_ℝ + ⟪(fderiv ℝ (∇ u) (Q z)) (T z v), z⟫_ℝ = _
      rw [real_inner_comm z]
    have hinv_lam : HasFDerivAt (fun w : E ↦ (lam w)⁻¹)
        ((-(lam z ^ 2)⁻¹) • InnerProductSpace.toDual ℝ E p₀) z :=
      (hasDerivAt_inv (ne_of_gt hlz)).comp_hasFDerivAt z (hlam_deriv z)
    have hterm2 := hinv_lam.mul hinner_diff
    have hterm1 : HasFDerivAt (fun w : E ↦ s₀⁻¹ * u (Q w))
        (s₀⁻¹ • ((InnerProductSpace.toDual ℝ E (∇ u (Q z))).comp (T z))) z :=
      (hdu.comp z (hQ_deriv z hlz)).const_mul s₀⁻¹
    have hφ_deriv : HasFDerivAt φ
        ((-(lam z)⁻¹) • ((InnerProductSpace.toDual ℝ E z).comp
          ((fderiv ℝ (∇ u) (Q z)).comp (T z)))) z := by
      refine (hterm1.fun_sub hterm2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change s₀⁻¹ * ⟪∇ u (Q z), T z v⟫_ℝ -
        ((lam z)⁻¹ * (⟪∇ u (Q z), v⟫_ℝ + ⟪z, fderiv ℝ (∇ u) (Q z) (T z v)⟫_ℝ) +
          ⟪∇ u (Q z), z⟫_ℝ * ((-(lam z ^ 2)⁻¹) * ⟪p₀, v⟫_ℝ)) =
        (-(lam z)⁻¹) * ⟪z, fderiv ℝ (∇ u) (Q z) (T z v)⟫_ℝ
      rw [hT_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      field_simp [hs₀.ne', hlz.ne']
      ring
    have hsum_deriv : HasFDerivAt (fun w : E ↦ ∇ u (Q w) + φ w • p₀)
        ((lam z / s₀) • ((ContinuousLinearMap.adjoint (T z)).comp
          ((fderiv ℝ (∇ u) (Q z)).comp (T z)))) z := by
      have h1 := hgrad_diff.fun_add (hφ_deriv.smul_const p₀)
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      apply ext_inner_right ℝ; intro w
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left,
        ContinuousLinearMap.adjoint_inner_left]
      rw [hT_apply z w, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm z]
      field_simp [hs₀.ne', hlz.ne']
      ring
    have hev : ∇ u' =ᶠ[𝓝 z] fun w : E ↦ ∇ u (Q w) + φ w • p₀ := by
      filter_upwards [hΩ'_open.mem_nhds hz] with w hw
      exact hgrad_all w hw
    rw [hev.fderiv_eq, hsum_deriv.fderiv]
  -- Determinant of `T z`
  have hdet_T : ∀ z ∈ Ulam, (T z).det = s₀ ^ n / (lam z) ^ (n + 1) := fun z hz ↦ by
    have hlz : 0 < lam z := hz
    change ((s₀ / lam z) • (ContinuousLinearMap.id ℝ E -
      ((lam z)⁻¹ • InnerProductSpace.toDual ℝ E p₀).smulRight z)).toLinearMap.det = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
    have heq_op : (ContinuousLinearMap.id ℝ E -
        ((lam z)⁻¹ • InnerProductSpace.toDual ℝ E p₀).smulRight z) =
        ContinuousLinearMap.id ℝ E -
          (InnerProductSpace.toDual ℝ E ((lam z)⁻¹ • p₀)).smulRight z := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    change (s₀ / lam z) ^ n * (ContinuousLinearMap.id ℝ E -
      ((lam z)⁻¹ • InnerProductSpace.toDual ℝ E p₀).smulRight z).det = _
    rw [heq_op, det_id_sub_smulRight hn, real_inner_smul_left]
    have hfactor : 1 - (lam z)⁻¹ * ⟪p₀, z⟫_ℝ = (lam z)⁻¹ := by
      have hlz' : 1 + ⟪p₀, z⟫_ℝ ≠ 0 := hlz.ne'
      simp only [lam]
      field_simp [hlz']
      ring
    rw [hfactor, div_pow, pow_succ]
    field_simp [hlz.ne']
  -- Assemble all conclusions
  refine ⟨hΩ'_open, hΩ'_conv, hΩ'_bdd, h0_mem, hw_pos, hlam_pos_cl, hQ_maps_Ω, hu'_contOn,
    hu'_cd, hu'_neg, hu'_fr, hu'_0, hgrad_0, ?_, ?_, ?_⟩
  · intro z hz v hv
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    rw [hhess_all z hz]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    have hTv_ne : T z v ≠ 0 := by
      intro h0
      have hdet_ne : LinearMap.det (T z).toLinearMap ≠ 0 := by
        change (T z).det ≠ 0; rw [hdet_T z hlz]; positivity
      obtain ⟨eL, heL⟩ :=
        (LinearMap.isUnit_iff_isUnit_det (T z).toLinearMap).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
      have hv0 : v = 0 := by
        have h1 : (↑eL⁻¹ * ↑eL : E →ₗ[ℝ] E) v = v := by rw [Units.inv_mul]; rfl
        rw [← h1, mul_apply_eq_comp, heL]
        change (↑eL⁻¹ : E →ₗ[ℝ] E) (T z v) = 0
        rw [h0, map_zero]
      exact hv hv0
    exact mul_pos (div_pos hlz hs₀) (hu_pd (Q z) hQz (T z v) hTv_ne)
  · intro v
    rw [hhess_all 0 h0_mem]
    have hQ0 : Q 0 = x₀ := by simp [Q]
    have hlam0 : lam 0 = 1 := by simp [lam]
    have hT0 : T 0 v = s₀ • v := by simp [hT_apply, hlam0]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left, hQ0, hlam0, hT0, map_smul, real_inner_smul_right]
    field_simp [hs₀.ne']
  · intro z hz
    have hlz : 0 < lam z := hlam_pos_cl z (subset_closure hz)
    have hQz : Q z ∈ Ω := hQ_maps_Ω z hz
    have hdet_hess : (fderiv ℝ (∇ u') z).det =
        (lam z / s₀) ^ n * (T z).det ^ 2 * (fderiv ℝ (∇ u) (Q z)).det := by
      rw [hhess_all z hz]
      change ((lam z / s₀) • ((ContinuousLinearMap.adjoint (T z)).comp
        ((fderiv ℝ (∇ u) (Q z)).comp (T z)))).toLinearMap.det = _
      rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
      change (lam z / s₀) ^ n * ((ContinuousLinearMap.adjoint (T z)).toLinearMap.comp
        ((fderiv ℝ (∇ u) (Q z)).toLinearMap.comp (T z).toLinearMap)).det = _
      rw [LinearMap.det_comp, LinearMap.det_comp]
      change (lam z / s₀) ^ n * ((ContinuousLinearMap.adjoint (T z)).det *
        ((fderiv ℝ (∇ u) (Q z)).det * (T z).det)) = _
      rw [det_adjoint]
      ring
    have hneg_u' : -u' z = s₀⁻¹ * lam z * (-u (Q z)) := by simp [u']
    rw [hneg_u', hdet_hess, hdet_T z hlz]
    have hpow : (lam z) ^ (n + 2) * (lam z) ^ n = (lam z) ^ (2 * n + 2) := by
      rw [← pow_add]; congr 1; omega
    have hpow2 : ((lam z) ^ (n + 1)) ^ 2 = (lam z) ^ (2 * n + 2) := by
      rw [← pow_mul]; congr 1; omega
    have hs_pow : s₀ ^ (2 * n) = s₀ ^ n * s₀ ^ n := by rw [← pow_add]; congr 1; omega
    have hs_pow2 : s₀ ^ (n + 2) = s₀ ^ n * s₀ ^ 2 := by rw [pow_add]
    have hcoeff : (s₀⁻¹ * lam z) ^ (n + 2) *
        ((lam z / s₀) ^ n * (s₀ ^ n / (lam z) ^ (n + 1)) ^ 2) = s₀⁻¹ ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow, div_pow, div_pow, hpow2, ← pow_mul, mul_comm n 2, hs_pow]
      field_simp [hs₀.ne', hlz.ne']
      rw [hpow, mul_assoc _ (s₀ ^ n), ← hs_pow2]; ring
    calc (s₀⁻¹ * lam z * -u (Q z)) ^ (n + 2) *
          ((lam z / s₀) ^ n * (s₀ ^ n / (lam z) ^ (n + 1)) ^ 2 * (fderiv ℝ (∇ u) (Q z)).det)
        = ((s₀⁻¹ * lam z) ^ (n + 2) *
            ((lam z / s₀) ^ n * (s₀ ^ n / (lam z) ^ (n + 1)) ^ 2)) *
            ((-u (Q z)) ^ (n + 2) * (fderiv ℝ (∇ u) (Q z)).det) := by
              rw [mul_pow]; ring
      _ = s₀⁻¹ ^ 2 * ((-u (Q z)) ^ (n + 2) * (fderiv ℝ (∇ u) (Q z)).det) := by rw [hcoeff]

/-! ### Cheng–Yau universal Blaschke gradient estimate -/

/-- **Cheng–Yau Blaschke gradient estimate**: for every classical Cheng–Yau potential `u` on a
bounded open convex domain `Ω ⊆ ℝⁿ` (`1 ≤ n`), at every point `x₀ ∈ Ω` and direction `v ∈ ℝⁿ`,
`⟪∇ u x₀, v⟫² ≤ blaschkeGradConst n * (-u x₀) * ⟪D² u(x₀) v, v⟫`. -/
theorem sq_inner_gradient_le_mul_hessian_of_isChengYauPotential (hn : 1 ≤ n)
    {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {u : E → ℝ} (hu : IsChengYauPotential Ω u) {x₀ : E} (hx₀ : x₀ ∈ Ω) (v : E) :
    ⟪∇ u x₀, v⟫_ℝ ^ 2 ≤ blaschkeGradConst n * (-u x₀) * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := by
  let s₀ : ℝ := -u x₀
  let p₀ : E := ∇ u x₀
  let w : E → ℝ := fun y ↦ s₀ - ⟪p₀, y - x₀⟫_ℝ
  let P : E → E := fun y ↦ (w y)⁻¹ • (y - x₀)
  let lam : E → ℝ := fun z ↦ 1 + ⟪p₀, z⟫_ℝ
  let Q : E → E := fun z ↦ x₀ + (s₀ / lam z) • z
  let Ω' : Set E := P '' Ω
  let u' : E → ℝ := fun z ↦ s₀⁻¹ * lam z * u (Q z)
  have hs₀ : 0 < s₀ := neg_pos.mpr (hu.neg_on x₀ hx₀)
  obtain ⟨hΩ'_open, hΩ'_conv, hΩ'_bdd, h0_mem, -, hlam_pos_cl, hQ_maps_Ω, hu'_contOn, hu'_cd,
    hu'_neg, hu'_fr, hu'_0, hgrad'_0, hu'_pd, hhess'_0, hu'_pde⟩ :=
    projective_transform_mongeAmpere hn hΩ_open hΩ_conv hΩ_bdd hu.continuousOn hu.contDiffOn
      hu.neg_on hu.zero_on_frontier hu.posDef_hessian hx₀
  obtain ⟨L, b, hball_sub, hsub_ball⟩ :=
    exists_affine_normalization_of_bounded_open_convex hn hΩ'_open ⟨0, h0_mem⟩ hΩ'_conv hΩ'_bdd
  let K : ℝ := simplexOuterRadius n
  have hK_pos : 0 < K := simplexOuterRadius_pos n
  let Φ : E ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight b)
  have hΦ_apply : ∀ z : E, Φ z = L z + b := fun _ ↦ rfl
  have hΦ_symm : ∀ z : E, Φ.symm z = L.symm (z - b) := fun _ ↦ rfl
  let Ωhat : Set E := Φ '' Ω'
  have hΩhat_eq : Ωhat = (fun z ↦ L z + b) '' Ω' := rfl
  have hΩhat_open : IsOpen Ωhat := Φ.isOpenMap Ω' hΩ'_open
  have hΩhat_conv : Convex ℝ Ωhat := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a c ha hc hac
    refine ⟨a • z₁ + c • z₂, hΩ'_conv hz₁ hz₂ ha hc hac, ?_⟩
    simp only [hΦ_apply, map_add, map_smul]
    calc a • L z₁ + c • L z₂ + b = a • L z₁ + c • L z₂ + (a + c) • b := by rw [hac, one_smul]
      _ = a • (L z₁ + b) + c • (L z₂ + b) := by rw [add_smul, smul_add, smul_add]; abel
  have hΩhat_bdd : Bornology.IsBounded Ωhat := isBounded_ball.subset hsub_ball
  have hcl_hat : closure Ωhat = Φ '' closure Ω' := Φ.image_closure Ω' |>.symm
  have hfr_hat : frontier Ωhat = Φ '' frontier Ω' := by
    ext z
    constructor
    · rintro ⟨hz_cl, hz_not⟩
      rw [hΩhat_open.interior_eq] at hz_not
      rw [hcl_hat] at hz_cl
      obtain ⟨y, hy_cl, rfl⟩ := hz_cl
      exact ⟨y, ⟨hy_cl, by rw [hΩ'_open.interior_eq]; exact fun hy ↦ hz_not ⟨y, hy, rfl⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hy_cl, hy_not⟩, rfl⟩
      rw [hΩ'_open.interior_eq] at hy_not
      refine ⟨by rw [hcl_hat]; exact ⟨y, hy_cl, rfl⟩, ?_⟩
      rw [hΩhat_open.interior_eq]
      rintro ⟨y', hy', hEq⟩
      exact hy_not (Φ.injective hEq ▸ hy')
  have hdetL_ne : L.toContinuousLinearMap.det ≠ 0 := by
    intro h0
    have hprod : L.toContinuousLinearMap.toLinearMap.det *
        L.symm.toContinuousLinearMap.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      have hid : L.toContinuousLinearMap.toLinearMap.comp
          L.symm.toContinuousLinearMap.toLinearMap = LinearMap.id :=
        LinearMap.ext fun y ↦ L.apply_symm_apply y
      rw [hid, LinearMap.det_id]
    change L.toContinuousLinearMap.toLinearMap.det = 0 at h0
    rw [h0, zero_mul] at hprod
    exact zero_ne_one hprod
  let J : ℝ := |L.toContinuousLinearMap.det|
  have hJ_pos : 0 < J := abs_pos.mpr hdetL_ne
  let α : ℝ := (J * s₀) ^ (1 / ((n : ℝ) + 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (mul_pos hJ_pos hs₀) _
  let uhat : E → ℝ := fun z ↦ α * u' (L.symm (z - b))
  have htrans := chengYauPDE_comp_affineEquiv hΩ'_open (hu'_cd.of_le (by simp)) L b hα_pos
  have huhat : IsChengYauPotential Ωhat uhat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmaps : MapsTo (fun z : E ↦ L.symm (z - b)) (closure Ωhat) (closure Ω') := fun z hz ↦ by
        rw [hcl_hat] at hz
        obtain ⟨y, hy, rfl⟩ := hz; simpa [hΦ_apply] using hy
      have haff_cont : Continuous fun z : E ↦ L.symm (z - b) :=
        L.symm.continuous.comp (continuous_id.sub continuous_const)
      exact continuousOn_const.mul (hu'_contOn.comp haff_cont.continuousOn hmaps)
    · intro z hz
      have hpre : L.symm (z - b) ∈ Ω' := by
        obtain ⟨y, hy, rfl⟩ := hz; simpa [hΦ_apply] using hy
      have haff_cd : ContDiff ℝ ∞ fun y : E ↦ L.symm (y - b) :=
        L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
      exact (contDiffAt_const.mul
        ((hu'_cd.contDiffAt (hΩ'_open.mem_nhds hpre)).comp z haff_cd.contDiffAt)).contDiffWithinAt
    · rintro _ ⟨y, hy, rfl⟩
      simp only [uhat, hΦ_apply, add_sub_cancel_right, L.symm_apply_apply]
      exact mul_neg_of_pos_of_neg hα_pos (hu'_neg y hy)
    · intro z hz
      rw [hfr_hat] at hz
      obtain ⟨y, hy_fr, rfl⟩ := hz
      change α * u' (L.symm (L y + b - b)) = 0
      rw [add_sub_cancel_right, L.symm_apply_apply]
      exact mul_eq_zero_of_right α (hu'_fr y hy_fr)
    · rintro _ ⟨y, hy, rfl⟩ w hw
      have hmem : L.symm ((Φ y) - b) ∈ Ω' := by
        change L.symm (L y + b - b) ∈ Ω'
        rwa [add_sub_cancel_right, L.symm_apply_apply]
      have h1 := (htrans (Φ y) hmem).2.2.1 (L.symm w)
      rw [L.apply_symm_apply] at h1
      change 0 < ⟪fderiv ℝ (∇ uhat) (Φ y) w, w⟫_ℝ
      rw [h1]
      exact mul_pos hα_pos (hu'_pd _ hmem (L.symm w) fun h0 ↦
        hw (by simpa using congrArg L h0))
    · rintro _ ⟨y, hy, rfl⟩
      have hmem : L.symm ((Φ y) - b) ∈ Ω' := by
        change L.symm (L y + b - b) ∈ Ω'
        rwa [add_sub_cancel_right, L.symm_apply_apply]
      have hpde := (htrans (Φ y) hmem).2.2.2
      change (-uhat (Φ y)) ^ (n + 2) * (fderiv ℝ (∇ uhat) (Φ y)).det = 1
      rw [hpde, hu'_pde _ hmem, hu.pde _ (hQ_maps_Ω _ hmem), mul_one]
      have hα_pow : α ^ (2 * n + 2) = J ^ 2 * s₀ ^ 2 := by
        simp only [α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hJ_pos hs₀).le]
        have hexp : 1 / ((n : ℝ) + 1) * ((2 * n + 2 : ℕ) : ℝ) = 2 := by
          push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
        rw [hexp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
      have hJ_sq : L.toContinuousLinearMap.det ^ 2 = J ^ 2 := (sq_abs _).symm
      rw [hα_pow, hJ_sq]
      change (J ^ 2 * s₀ ^ 2) * (J ^ 2)⁻¹ * (s₀⁻¹ ^ 2) = 1
      field_simp [hJ_pos.ne', hs₀.ne']
  have hb_mem : b ∈ Ωhat := ⟨0, h0_mem, by simp [hΦ_apply]⟩
  have huhat_b : uhat b = -α := by
    change α * u' (L.symm (b - b)) = -α
    have h0 : u' 0 = -1 := hu'_0
    rw [sub_self, map_zero, h0]
    ring
  have hgrad_hat_b : ∇ uhat b = 0 := by
    have hmem : L.symm (b - b) ∈ Ω' := by rw [sub_self, map_zero]; exact h0_mem
    have h1 := (htrans b hmem).1
    change ∇ uhat b = _ at h1
    rw [sub_self, map_zero, hgrad'_0, map_zero, smul_zero] at h1
    exact h1
  have hhess_hat_b : ∀ w : E,
      ⟪fderiv ℝ (∇ uhat) b (L w), L w⟫_ℝ = α * s₀ * ⟪fderiv ℝ (∇ u) x₀ w, w⟫_ℝ := fun w ↦ by
    have hmem : L.symm (b - b) ∈ Ω' := by rw [sub_self, map_zero]; exact h0_mem
    have h1 := (htrans b hmem).2.2.1 w
    change ⟪fderiv ℝ (∇ uhat) b (L w), L w⟫_ℝ = _ at h1
    rw [sub_self, map_zero, hhess'_0 w] at h1
    linarith
  -- Global minimum of `uhat` is at `b`: `-α ≤ uhat z` for all `z ∈ Ωhat`
  have huhat_ge_b : ∀ z ∈ Ωhat, -α ≤ uhat z := fun z hz ↦ by
    have htan := le_add_inner_gradient_of_convex_hessian hΩhat_open hΩhat_conv
      (huhat.contDiffOn.of_le (by simp))
      (fun y hy w ↦ by
        by_cases hw : w = 0
        · subst hw; simp
        · exact (huhat.posDef_hessian y hy w hw).le)
      hb_mem hz
    rw [huhat_b, hgrad_hat_b, inner_zero_left, add_zero] at htan
    exact htan
  -- Lower bound `1 ≤ α` from `ball 0 1 ⊆ Ωhat`
  have hα_ge_one : 1 ≤ α := by
    have hcl_ball : closedBall (0 : E) 1 ⊆ closure Ωhat := by
      rw [← closure_ball (0 : E) one_ne_zero]
      exact closure_mono hball_sub
    have hneg_0 := neg_ge_rpow_of_ball_subset_chengYauPDE (u := uhat) (x₀ := (0 : E)) (R := 1)
      one_pos
      (huhat.continuousOn.mono hcl_ball)
      ((huhat.contDiffOn.of_le (by simp)).mono hball_sub)
      (fun z hz ↦ huhat.neg_on z (hball_sub hz))
      (fun z hz w hw ↦ huhat.posDef_hessian z (hball_sub hz) w hw)
      (fun z hz ↦ by
        have hcl : z ∈ closure Ωhat := hcl_ball (sphere_subset_closedBall hz)
        by_cases hzΩ : z ∈ Ωhat
        · exact (huhat.neg_on z hzΩ).le
        · exact (huhat.zero_on_frontier z ⟨hcl, by rwa [hΩhat_open.interior_eq]⟩).le)
      (fun z hz ↦ huhat.pde z (hball_sub hz))
    rw [Real.one_rpow] at hneg_0
    have h0_hat : (0 : E) ∈ Ωhat := hball_sub (mem_ball_self one_pos)
    linarith [huhat_ge_b 0 h0_hat]
  -- Upper bound `α ≤ M₀ := K^(n/(n+1))` from `Ωhat ⊆ ball 0 K` via `ballBarrier 0 K`
  let M₀ : ℝ := K ^ ((n : ℝ) / ((n : ℝ) + 1))
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos hK_pos _
  have hα_le_M₀ : α ≤ M₀ := by
    have hcl_sub : closure Ωhat ⊆ closedBall (0 : E) K := by
      rw [← closure_ball (0 : E) hK_pos.ne']
      exact closure_mono hsub_ball
    have hcmp := le_of_chengYau_ge_of_le_frontier hΩhat_open hΩhat_bdd
      ((continuousOn_ballBarrier (0 : E) K).mono hcl_sub)
      huhat.continuousOn
      (((contDiffOn_ballBarrier (0 : E) hK_pos).of_le (by simp)).mono hsub_ball)
      (huhat.contDiffOn.of_le (by simp))
      (fun z hz ↦ ballBarrier_neg hK_pos (hsub_ball hz))
      (fun z hz ↦ huhat.neg_on z hz)
      (fun z hz w hw ↦ inner_fderiv_gradient_ballBarrier_pos hK_pos (hsub_ball hz) hw)
      (fun z hz ↦ by
        rw [huhat.zero_on_frontier z hz, ballBarrier_apply]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.rpow_pos_of_pos hK_pos _).le)
          (Real.sqrt_nonneg _))
      (fun z hz ↦ by
        rw [chengYauPDE_ballBarrier hK_pos (hsub_ball hz), huhat.pde z hz])
    have hb_cmp := hcmp b (subset_closure hb_mem)
    have hbb_ge : -M₀ ≤ ballBarrier (0 : E) K b := by
      rw [← neg_neg M₀, ← ballBarrier_center (0 : E) hK_pos, neg_neg,
        ballBarrier_apply, ballBarrier_apply]
      have hsq : Real.sqrt (K ^ 2 - ‖b - 0‖ ^ 2) ≤ Real.sqrt (K ^ 2 - ‖(0 : E) - 0‖ ^ 2) :=
        Real.sqrt_le_sqrt (by simp)
      have hc_nn : 0 ≤ K ^ (-(1 / ((n : ℝ) + 1))) := (Real.rpow_pos_of_pos hK_pos _).le
      nlinarith
    linarith [huhat_b]
  -- Sublevel ball margin & convexity gradient bound on `{uhat < -1/2}`
  let r₁ : ℝ := sublevelMargin n K (1 / 2)
  have hr₁_pos : 0 < r₁ := sublevelMargin_pos hK_pos (by norm_num)
  let M₁ : ℝ := M₀ / r₁
  have hM₁_nonneg : 0 ≤ M₁ := div_nonneg hM₀_pos.le hr₁_pos.le
  have hball_sublevel : ∀ z ∈ Ωhat, uhat z < -(1 / 2 : ℝ) → ball z r₁ ⊆ Ωhat := fun z hz hlt ↦
    ball_subset_of_chengYauPotential_lt hn hΩhat_open hΩhat_conv hK_pos hsub_ball huhat
      (by norm_num) hz hlt
  have hbd₀ : ∀ z ∈ Ωhat, uhat z < -(1 / 2 : ℝ) → -uhat z - 1 / 2 ≤ M₀ := fun z hz _ ↦ by
    linarith [huhat_ge_b z hz, hα_le_M₀]
  have hbd₁ : ∀ z ∈ Ωhat, uhat z < -(1 / 2 : ℝ) → ‖∇ uhat z‖ ≤ M₁ := fun z hz hlt ↦
    norm_gradient_le_of_convex_ball hΩhat_open hΩhat_conv (huhat.contDiffOn.of_le (by simp))
      (fun y hy w ↦ by
        by_cases hw : w = 0
        · subst hw; simp
        · exact (huhat.posDef_hessian y hy w hw).le)
      hM₀_pos.le hr₁_pos
      (fun y hy ↦ huhat.neg_on y hy)
      (fun y hy ↦ by linarith [huhat_ge_b y hy, hα_le_M₀])
      (hball_sublevel z hz hlt)
  -- Pogorelov upper Hessian bound at `b`
  have hb_lt : uhat b < -(1 / 2 : ℝ) := by linarith [huhat_b, hα_ge_one]
  let Λ : ℝ := 4 * pogorelovConst n M₀ M₁ 0 0
  have hΛ_pos : 0 < Λ := by
    simp only [Λ]
    rw [pogorelovConst_def]
    positivity
  have hhess_up : ∀ w : E, ⟪fderiv ℝ (∇ uhat) b w, w⟫_ℝ ≤ Λ * ‖w‖ ^ 2 := fun w ↦ by
    have hpog := pogorelov_hessian_bound_of_isChengYauPotential hn hΩhat_open hΩhat_bdd huhat
      (by norm_num : (0 : ℝ) < 1 / 2) hM₀_pos.le hM₁_nonneg hbd₀ hbd₁ b hb_mem hb_lt w
    have hcoeff : (1 / 4 : ℝ) ≤ (-uhat b - 1 / 2) ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ -uhat b - 1 / 2 := by linarith [huhat_b, hα_ge_one]
      nlinarith
    have hnn : 0 ≤ ⟪fderiv ℝ (∇ uhat) b w, w⟫_ℝ := by
      by_cases hw : w = 0
      · subst hw; simp
      · exact (huhat.posDef_hessian b hb_mem w hw).le
    have hmul : (1 / 4 : ℝ) * ⟪fderiv ℝ (∇ uhat) b w, w⟫_ℝ ≤
        pogorelovConst n M₀ M₁ 0 0 * ‖w‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hcoeff hnn) hpog
    linarith
  -- Determinant lower bound and hence lower Hessian bound at `b`
  let d : ℝ := M₀ ^ (-(n + 2 : ℤ))
  have hd_pos : 0 < d := zpow_pos hM₀_pos _
  have hdet_low : d ≤ (fderiv ℝ (∇ uhat) b).det := by
    have hpde_b := huhat.pde b hb_mem
    rw [huhat_b, neg_neg] at hpde_b
    have hdet_eq : (fderiv ℝ (∇ uhat) b).det = (α ^ (n + 2))⁻¹ :=
      eq_inv_of_mul_eq_one_right hpde_b
    rw [hdet_eq]
    have hd_eq : d = (M₀ ^ (n + 2))⁻¹ := by
      simp only [d, zpow_neg]; norm_cast
    rw [hd_eq]
    exact inv_anti₀ (pow_pos hα_pos _) (pow_le_pow_left₀ hα_pos.le hα_le_M₀ _)
  let c₂ : ℝ := d / Λ ^ (n - 1)
  have hc₂_pos : 0 < c₂ := div_pos hd_pos (pow_pos hΛ_pos _)
  have hhess_low : ∀ w : E, c₂ * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ uhat) b w, w⟫_ℝ := fun w ↦
    hessian_lower_bound_of_upper_and_det hn
      (isSymmetric_fderiv_gradient_of_contDiffOn hΩhat_open (huhat.contDiffOn.of_le (by simp))
        hb_mem)
      (fun y hy ↦ huhat.posDef_hessian b hb_mem y hy)
      hΛ_pos hhess_up hd_pos hdet_low w
  -- Bound `|⟪p₀, v⟫| ≤ r₁⁻¹ * ‖L v‖` using `ball b r₁ ⊆ Ωhat` and `0 < 1 + ⟪p₀, z⟫` on `Ω'`
  have hball_b : ball b r₁ ⊆ Ωhat := hball_sublevel b hb_mem hb_lt
  have hinner_bound : r₁ * |⟪p₀, v⟫_ℝ| ≤ ‖L v‖ := by
    by_cases hLv : L v = 0
    · have hv0 : v = 0 := L.injective (by simpa using hLv)
      subst hv0; simp
    · have hLv_pos : 0 < ‖L v‖ := norm_pos_iff.mpr hLv
      have hlt_all : ∀ t ∈ Ioo (0 : ℝ) r₁, t * |⟪p₀, v⟫_ℝ| ≤ ‖L v‖ := fun t ⟨ht0, htr⟩ ↦ by
        let σ : ℝ := if 0 ≤ ⟪p₀, v⟫_ℝ then -1 else 1
        have hσ_abs : |σ| = 1 := by simp only [σ]; split_ifs <;> norm_num
        have hσ_mul : σ * ⟪p₀, v⟫_ℝ = -|⟪p₀, v⟫_ℝ| := by
          simp only [σ]; split_ifs with h
          · rw [abs_of_nonneg h]; ring
          · rw [abs_of_neg (not_le.mp h)]; ring
        let wt : E := (σ * t / ‖L v‖) • L v
        have hmem_hat : b + wt ∈ Ωhat := hball_b (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_div, abs_mul, hσ_abs, one_mul, abs_of_pos ht0, abs_of_pos hLv_pos,
            div_mul_cancel₀ t hLv_pos.ne']
          exact htr)
        have hmem_Ω' : L.symm wt ∈ Ω' := by
          obtain ⟨y, hy, hEq⟩ := hmem_hat
          have hy_eq : y = L.symm wt := by
            apply L.injective
            rw [L.apply_symm_apply]
            have : L y + b = b + wt := hEq
            exact add_right_cancel (by rw [this, add_comm])
          rwa [← hy_eq]
        have hlam_pos : 0 < lam (L.symm wt) := hlam_pos_cl _ (subset_closure hmem_Ω')
        have hLsymm : L.symm wt = (σ * t / ‖L v‖) • v := by
          simp [wt, map_smul, L.symm_apply_apply]
        simp only [lam, hLsymm, real_inner_smul_right] at hlam_pos
        have h1 : 0 < 1 - t * |⟪p₀, v⟫_ℝ| / ‖L v‖ := by
          have : σ * t / ‖L v‖ * ⟪p₀, v⟫_ℝ = -(t * |⟪p₀, v⟫_ℝ| / ‖L v‖) := by
            calc σ * t / ‖L v‖ * ⟪p₀, v⟫_ℝ = t * (σ * ⟪p₀, v⟫_ℝ) / ‖L v‖ := by ring
              _ = -(t * |⟪p₀, v⟫_ℝ| / ‖L v‖) := by rw [hσ_mul]; ring
          linarith
        have h2 : t * |⟪p₀, v⟫_ℝ| / ‖L v‖ < 1 := by linarith
        exact ((div_lt_one hLv_pos).mp h2).le
      have hcont : Continuous fun t : ℝ ↦ t * |⟪p₀, v⟫_ℝ| := by fun_prop
      exact le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [Ioo_mem_nhdsLT hr₁_pos] with t ht
          exact hlt_all t ht)
  -- Final combination
  have hsq_p₀ : ⟪p₀, v⟫_ℝ ^ 2 ≤ (r₁ ^ 2)⁻¹ * ‖L v‖ ^ 2 := by
    have h1 : (r₁ * |⟪p₀, v⟫_ℝ|) ^ 2 ≤ ‖L v‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr₁_pos.le (abs_nonneg _)) hinner_bound 2
    rw [mul_pow, sq_abs] at h1
    calc ⟪p₀, v⟫_ℝ ^ 2 = (r₁ ^ 2)⁻¹ * (r₁ ^ 2 * ⟪p₀, v⟫_ℝ ^ 2) := by
            field_simp [hr₁_pos.ne']
      _ ≤ (r₁ ^ 2)⁻¹ * ‖L v‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg r₁))
  have hLv_hess : ‖L v‖ ^ 2 ≤ c₂⁻¹ * (α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) := by
    have h1 := hhess_low (L v)
    rw [hhess_hat_b v] at h1
    calc ‖L v‖ ^ 2 = c₂⁻¹ * (c₂ * ‖L v‖ ^ 2) := by field_simp [hc₂_pos.ne']
      _ ≤ c₂⁻¹ * (α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₂_pos.le)
  have hH_nn : 0 ≤ ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := by
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hu.posDef_hessian x₀ hx₀ v hv).le
  have hconst_eq : (r₁ ^ 2)⁻¹ * (c₂⁻¹ * M₀) = blaschkeGradConst n := by
    rw [blaschkeGradConst_def]
    dsimp only
    change (r₁ ^ 2)⁻¹ * (c₂⁻¹ * M₀) = M₀ / (r₁ ^ 2 * c₂)
    field_simp [hr₁_pos.ne', hc₂_pos.ne']
  calc ⟪∇ u x₀, v⟫_ℝ ^ 2
      ≤ (r₁ ^ 2)⁻¹ * ‖L v‖ ^ 2 := hsq_p₀
    _ ≤ (r₁ ^ 2)⁻¹ * (c₂⁻¹ * (α * s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ)) :=
          mul_le_mul_of_nonneg_left hLv_hess (inv_nonneg.mpr (sq_nonneg r₁))
    _ ≤ (r₁ ^ 2)⁻¹ * (c₂⁻¹ * (M₀ * s₀ * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ)) := by
          gcongr
    _ = ((r₁ ^ 2)⁻¹ * (c₂⁻¹ * M₀)) * (-u x₀) * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := by
          simp only [s₀]; ring
    _ = blaschkeGradConst n * (-u x₀) * ⟪fderiv ℝ (∇ u) x₀ v, v⟫_ℝ := by
          rw [hconst_eq]

/-! ### Metric completeness of the Blaschke metric -/

/-- **Completeness of the Blaschke metric**: for every classical Cheng–Yau potential `u` on a
bounded open convex domain `Ω ⊆ ℝⁿ` (`1 ≤ n`), every Riemannian metric space compatible with the
Blaschke metric `g = (-u)⁻¹ D²u` is metrically complete. -/
theorem completeSpace_blaschkeMetric_of_isChengYauPotential (hn : 1 ≤ n)
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (hΩ_conv : Convex ℝ Ω.1)
    (hΩ_bdd : Bornology.IsBounded Ω.1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsChengYauPotential Ω.1 u)
    [instM : MetricSpace (WithMetric (blaschkeMetric Ω u hu))]
    [IsRiemannianManifold (𝓡 n) (WithMetric (blaschkeMetric Ω u hu))] :
    CompleteSpace (WithMetric (blaschkeMetric Ω u hu)) := by
  let g := blaschkeMetric Ω u hu
  let M := WithMetric g
  let C_nn : ℝ≥0 := ⟨Real.sqrt (blaschkeGradConst n), Real.sqrt_nonneg _⟩
  have hC_sq : (C_nn : ℝ) ^ 2 = blaschkeGradConst n :=
    Real.sq_sqrt (blaschkeGradConst_pos n).le
  let φ_E : E → ℝ := fun z ↦ Real.log (-u z)
  let φ : M → ℝ := fun p ↦ φ_E p.ofWithMetric.1
  have hφ_E_cd : ContDiffOn ℝ ∞ φ_E Ω.1 := fun z hz ↦
    ((hu.contDiffOn.contDiffAt (Ω.isOpen.mem_nhds hz)).neg.log
      (neg_pos.mpr (hu.neg_on z hz)).ne').contDiffWithinAt
  have hφ_cd : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ := by
    have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ_E ∘ Subtype.val : Ω → ℝ) := fun x ↦ by
      have hsub : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (Subtype.val : Ω → E) x :=
        contMDiff_subtype_val.contMDiffAt
      have hcd : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ_E x.1 :=
        (contMDiffAt_iff_contDiffAt.mpr (hφ_E_cd.contDiffAt (Ω.isOpen.mem_nhds x.2)))
      exact hcd.comp x hsub
    exact h1.comp (WithMetric.contMDiff_ofWithMetric (g := g))
  have hφ_deriv_bound : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      ‖mvfderiv (𝓡 n) φ p v‖ₑ ≤ (C_nn : ℝ≥0∞) * ‖v‖ₑ := fun p v ↦ by
    let x : E := p.ofWithMetric.1
    have hx : x ∈ Ω.1 := p.ofWithMetric.2
    let w : E := cyOpenVec p.ofWithMetric
      (mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : M → Ω) p v)
    have hval : mvfderiv (𝓡 n) φ p v = (-u x)⁻¹ * (-⟪∇ u x, w⟫_ℝ) := by
      rw [show φ = (φ_E ∘ Subtype.val) ∘ WithMetric.ofWithMetric from rfl,
        WithMetric.mvfderiv_comp_ofWithMetric_apply (φ_E ∘ Subtype.val) p v,
        cyMvfderiv_comp_open]
      have hu_at := (hu.contDiffOn.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
        (Ω.isOpen.mem_nhds hx)
      have hneg_u : HasFDerivAt (fun y : E ↦ -u y)
          (-(InnerProductSpace.toDual ℝ E (∇ u x))) x :=
        (hu_at.differentiableAt (by simp)).hasGradientAt.hasFDerivAt.neg
      have hlog : HasFDerivAt φ_E
          ((-u x)⁻¹ • (-(InnerProductSpace.toDual ℝ E (∇ u x)))) x := by
        have h1 := hneg_u.log (neg_pos.mpr (hu.neg_on x hx)).ne'
        refine h1.congr_fderiv (ContinuousLinearMap.ext fun y ↦ ?_)
        simp
      rw [hlog.fderiv]
      simp only [smul_apply, neg_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      rfl
    have hnorm_v_sq : ‖v‖ ^ 2 = (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, blaschkeMetric_inner]
    have hnorm_le : ‖mvfderiv (𝓡 n) φ p v‖ ≤ (C_nn : ℝ) * ‖v‖ := by
      have hsq : ‖mvfderiv (𝓡 n) φ p v‖ ^ 2 ≤ ((C_nn : ℝ) * ‖v‖) ^ 2 := by
        rw [hval, Real.norm_eq_abs, sq_abs, mul_pow, neg_sq, mul_pow, hC_sq, hnorm_v_sq]
        have hgrad := sq_inner_gradient_le_mul_hessian_of_isChengYauPotential hn Ω.isOpen hΩ_conv
          hΩ_bdd hu hx w
        have hs_pos : 0 < -u x := neg_pos.mpr (hu.neg_on x hx)
        calc (-u x)⁻¹ ^ 2 * ⟪∇ u x, w⟫_ℝ ^ 2
            ≤ (-u x)⁻¹ ^ 2 * (blaschkeGradConst n * (-u x) * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ) :=
              mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
          _ = blaschkeGradConst n * ((-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ) := by
              field_simp [hs_pos.ne']
      nlinarith [norm_nonneg (mvfderiv (𝓡 n) φ p v),
        mul_nonneg C_nn.coe_nonneg (norm_nonneg v)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C_nn.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  -- `φ` is `C_nn`-Lipschitz with respect to the Blaschke Riemannian distance
  have hφ_lip : ∀ p q : M, ‖φ q - φ p‖ₑ ≤ (C_nn : ℝ≥0∞) * edist p q := fun p q ↦ by
    rw [IsRiemannianManifold.out (I := 𝓡 n) p q]
    have hC_pos : (0 : ℝ≥0∞) < (C_nn : ℝ≥0∞) :=
      ENNReal.coe_pos.mpr (Real.sqrt_pos.mpr (blaschkeGradConst_pos n))
    have hC_top : (C_nn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [mul_comm (C_nn : ℝ≥0∞), ← ENNReal.div_le_iff hC_pos.ne' hC_top]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    rw [ENNReal.div_le_iff hC_pos.ne' hC_top, mul_comm _ (C_nn : ℝ≥0∞)]
    have hlen := TauCeti.Manifold.enorm_sub_le_mul_pathELength (I := 𝓡 n) (f := φ) (γ := γ)
      zero_le_one
      (hγ.mdifferentiableOn one_ne_zero)
      ((hφ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp_contMDiffOn hγ)
      (fun t _ ↦ (hφ_cd.contMDiffAt).mdifferentiableAt (by simp))
      (fun t _ ↦ hφ_deriv_bound (γ t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc 0 1) t 1))
    rwa [h0, h1] at hlen
  -- Prove completeness directly via Cauchy sequences
  refine Metric.complete_of_cauchySeq_tendsto fun seq hseq ↦ ?_
  obtain ⟨R, hR⟩ := hseq.isBounded_range.subset_closedBall (seq 0)
  have hR_nonneg : 0 ≤ R := le_trans dist_nonneg (hR ⟨0, rfl⟩)
  let δ : ℝ := (-u (seq 0).ofWithMetric.1) * Real.exp (-((C_nn : ℝ) * R))
  have hδ_pos : 0 < δ :=
    mul_pos (neg_pos.mpr (hu.neg_on _ (seq 0).ofWithMetric.2)) (Real.exp_pos _)
  have hseq_sublevel : ∀ k : ℕ, u (seq k).ofWithMetric.1 ≤ -δ := fun k ↦ by
    have hdist : dist (seq 0) (seq k) ≤ R := by
      have hk := hR ⟨k, rfl⟩
      rw [mem_closedBall, dist_comm] at hk
      exact hk
    have hed : edist (seq 0) (seq k) ≤ ENNReal.ofReal R := by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist
    have hlip : ‖φ (seq k) - φ (seq 0)‖ₑ ≤ (C_nn : ℝ≥0∞) * ENNReal.ofReal R :=
      (hφ_lip (seq 0) (seq k)).trans (by gcongr)
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C_nn.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C_nn.coe_nonneg hR_nonneg)] at hlip
    have habs : |φ (seq k) - φ (seq 0)| ≤ (C_nn : ℝ) * R := by
      rwa [Real.norm_eq_abs] at hlip
    have hlog_ge : φ (seq 0) - (C_nn : ℝ) * R ≤ φ (seq k) := by
      linarith [(abs_le.mp habs).1]
    have hexp_le := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_sub, Real.exp_log (neg_pos.mpr (hu.neg_on _ (seq 0).ofWithMetric.2)),
      Real.exp_log (neg_pos.mpr (hu.neg_on _ (seq k).ofWithMetric.2)),
      div_eq_mul_inv, ← Real.exp_neg] at hexp_le
    linarith
  let Ksub : Set E := {z ∈ closure Ω.1 | u z ≤ -δ}
  have hKsub_comp : IsCompact Ksub := by
    have hclosed : IsClosed Ksub := by
      have h1 := hu.continuousOn.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := -δ))
      have hKeq : Ksub = closure Ω.1 ∩ u ⁻¹' Iic (-δ) := rfl
      rwa [hKeq]
    exact hΩ_bdd.isCompact_closure.of_isClosed_subset hclosed fun _ hz ↦ hz.1
  have hKsub_sub : Ksub ⊆ Ω.1 := fun z ⟨hz_cl, hz_le⟩ ↦ by
    by_contra hz_not
    have hopen : IsOpen Ω.1 := Ω.isOpen
    have hz_fr : z ∈ frontier Ω.1 := ⟨hz_cl, by rwa [hopen.interior_eq]⟩
    linarith [hu.zero_on_frontier z hz_fr]
  have hseq_mem_K : ∀ k : ℕ, (seq k).ofWithMetric.1 ∈ Ksub := fun k ↦
    ⟨subset_closure (seq k).ofWithMetric.2, hseq_sublevel k⟩
  obtain ⟨z₀, hz₀_K, subseq, hsub_mono, hsub_tend⟩ := hKsub_comp.tendsto_subseq hseq_mem_K
  have hz₀_Ω : z₀ ∈ Ω.1 := hKsub_sub hz₀_K
  let p₀ : M := WithMetric.toWithMetric g ⟨z₀, hz₀_Ω⟩
  -- Bound the Blaschke metric locally on a closed ball `closedBall z₀ ρ ⊆ Ω.1`
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀_Ω
  let ρ : ℝ := ρ₀ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₀_pos
  have hcb_sub : closedBall z₀ ρ ⊆ Ω.1 :=
    (closedBall_subset_ball (half_lt_self hρ₀_pos)).trans hρ₀
  have hcb_comp : IsCompact (closedBall z₀ ρ) := isCompact_closedBall z₀ ρ
  have hnorm_cont : ContinuousOn (fun z : E ↦ (-u z)⁻¹ * ‖fderiv ℝ (∇ u) z‖) (closedBall z₀ ρ) := by
    have hu_cont : ContinuousOn u (closedBall z₀ ρ) :=
      (hu.contDiffOn.continuousOn).mono hcb_sub
    have hH_cont : ContinuousOn (fderiv ℝ (∇ u)) (closedBall z₀ ρ) := by
      intro z hz
      have hu_at := (hu.contDiffOn.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffAt
        (Ω.isOpen.mem_nhds (hcb_sub hz))
      have hcd1 : ContDiffAt ℝ 1 (∇ u) z :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z
          (hu_at.fderiv_right (m := (1 : ℕ)) (by decide))
      exact (hcd1.continuousAt_fderiv (by simp)).continuousWithinAt
    exact (hu_cont.neg.inv₀ fun z hz ↦ (neg_pos.mpr (hu.neg_on z (hcb_sub hz))).ne').mul
      hH_cont.norm
  obtain ⟨z_max, -, hmax⟩ := hcb_comp.exists_isMaxOn ⟨z₀, mem_closedBall_self hρ_pos.le⟩ hnorm_cont
  let Λ_loc : ℝ := max 1 ((-u z_max)⁻¹ * ‖fderiv ℝ (∇ u) z_max‖)
  have hΛ_loc_pos : 0 < Λ_loc := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hloc_bound : ∀ z ∈ closedBall z₀ ρ, ∀ w : E,
      (-u z)⁻¹ * ⟪fderiv ℝ (∇ u) z w, w⟫_ℝ ≤ Λ_loc * ‖w‖ ^ 2 := fun z hz w ↦ by
    have hcs : ⟪fderiv ℝ (∇ u) z w, w⟫_ℝ ≤ ‖fderiv ℝ (∇ u) z‖ * ‖w‖ ^ 2 := by
      calc ⟪fderiv ℝ (∇ u) z w, w⟫_ℝ ≤ |⟪fderiv ℝ (∇ u) z w, w⟫_ℝ| := le_abs_self _
        _ ≤ ‖fderiv ℝ (∇ u) z w‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (∇ u) z‖ * ‖w‖) * ‖w‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖fderiv ℝ (∇ u) z‖ * ‖w‖ ^ 2 := by ring
    have hpos : 0 < (-u z)⁻¹ := inv_pos.mpr (neg_pos.mpr (hu.neg_on z (hcb_sub hz)))
    calc (-u z)⁻¹ * ⟪fderiv ℝ (∇ u) z w, w⟫_ℝ
        ≤ (-u z)⁻¹ * (‖fderiv ℝ (∇ u) z‖ * ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hpos.le
      _ = ((-u z)⁻¹ * ‖fderiv ℝ (∇ u) z‖) * ‖w‖ ^ 2 := by ring
      _ ≤ Λ_loc * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (hmax hz) (le_max_right _ _)) (sq_nonneg _)
  -- Local distance bound on `closedBall z₀ ρ` via clamped straight-line paths
  have hedist_le : ∀ (z : E) (hz : z ∈ closedBall z₀ ρ),
      edist (WithMetric.toWithMetric g ⟨z, hcb_sub hz⟩) p₀ ≤
        ENNReal.ofReal (Real.sqrt Λ_loc * ‖z₀ - z‖) := fun z hz ↦ by
    let cl : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    have hcl_mem : ∀ t : ℝ, cl t ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hcl_eq : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ⟨ht0, ht1⟩ ↦ by
      simp only [cl, min_eq_right ht1, max_eq_right ht0]
    let γ_E : ℝ → E := fun t ↦ z + cl t • (z₀ - z)
    have hγ_cb : ∀ t : ℝ, γ_E t ∈ closedBall z₀ ρ := fun t ↦ by
      have hseg : segment ℝ z z₀ ⊆ closedBall z₀ ρ :=
        (convex_closedBall z₀ ρ).segment_subset hz (mem_closedBall_self hρ_pos.le)
      exact hseg (segment_eq_image' ℝ z z₀ ▸ ⟨cl t, hcl_mem t, rfl⟩)
    let γ_Ω : ℝ → Ω := fun t ↦ ⟨γ_E t, hcb_sub (hγ_cb t)⟩
    let γ : ℝ → M := fun t ↦ WithMetric.toWithMetric g (γ_Ω t)
    let line : ℝ → E := fun t ↦ z + t • (z₀ - z)
    have hline_cd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ line :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hγ_Ω_cd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ_Ω (Icc 0 1) := fun t ht ↦ by
      have hval_cd : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (Subtype.val ∘ γ_Ω) (Icc 0 1) t :=
        hline_cd.contMDiffAt.contMDiffWithinAt.congr
          (fun s hs ↦ by change z + cl s • (z₀ - z) = z + s • (z₀ - z); rw [hcl_eq s hs])
          (by change z + cl t • (z₀ - z) = z + t • (z₀ - z); rw [hcl_eq t ht])
      exact ((ContMDiffWithinAt.subtypeVal_comp_iff Ω γ_Ω (Icc 0 1) t).mp hval_cd).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hγ_cd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) :=
      ((WithMetric.contMDiff_toWithMetric (g := g)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp_contMDiffOn hγ_Ω_cd
    have hγ0 : γ 0 = WithMetric.toWithMetric g ⟨z, hcb_sub hz⟩ := by
      ext; simp [γ, γ_Ω, γ_E, cl]
    have hγ1 : γ 1 = p₀ := by
      ext; simp [γ, γ_Ω, γ_E, cl, p₀]
    rw [← hγ0, ← hγ1, IsRiemannianManifold.out (I := 𝓡 n) (γ 0) (γ 1)]
    refine (Manifold.riemannianEDist_le_pathELength hγ_cd rfl rfl zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    have hconst_int :
        (∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt Λ_loc * ‖z₀ - z‖)) =
          ENNReal.ofReal (Real.sqrt Λ_loc * ‖z₀ - z‖) := by
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [← hconst_int]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) 1 γ t :=
      hγ_cd.contMDiffAt (Ioo_subset_Icc_self |> Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht))
    have hvel : cyOpenVec (γ t).ofWithMetric
        (mfderiv (𝓡 n) (𝓡 n) (WithMetric.ofWithMetric : M → Ω) (γ t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)) = z₀ - z := by
      have hcomp_cd :
          ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ((Subtype.val : Ω → E) ∘ WithMetric.ofWithMetric) :=
        contMDiff_subtype_val.comp (WithMetric.contMDiff_ofWithMetric (g := g))
      have hev : ((Subtype.val : Ω → E) ∘ WithMetric.ofWithMetric ∘ γ) =ᶠ[𝓝 t] line := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        change z + cl s • (z₀ - z) = z + s • (z₀ - z)
        rw [hcl_eq s (Ioo_subset_Icc_self hs)]
      have hline_deriv : HasDerivAt line (z₀ - z) t :=
        ((hasDerivAt_const t z).fun_add ((hasDerivAt_id t).smul_const (z₀ - z))).congr_deriv
          (by simp)
      have h2 : mvfderiv 𝓘(ℝ, ℝ) ((Subtype.val : Ω → E) ∘ WithMetric.ofWithMetric ∘ γ) t 1 =
          z₀ - z := by
        rw [hev.mvfderiv_eq, mvfderiv_eq_fderiv_apply, hline_deriv.hasFDerivAt.fderiv]
        change (1 : ℝ) • (z₀ - z) = z₀ - z
        exact one_smul ℝ _
      rw [show ((Subtype.val : Ω → E) ∘ WithMetric.ofWithMetric ∘ γ) =
          ((Subtype.val : Ω → E) ∘ WithMetric.ofWithMetric) ∘ γ from rfl,
        mvfderiv_comp_apply t (hcomp_cd.contMDiffAt.mdifferentiableAt (by simp))
          (hγ_at.mdifferentiableAt one_ne_zero),
        WithMetric.mvfderiv_comp_ofWithMetric_apply (Subtype.val : Ω → E) (γ t),
        mvfderiv_open_val] at h2
      exact h2
    have hnorm_sq : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ ^ 2 ≤ (Real.sqrt Λ_loc * ‖z₀ - z‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, blaschkeMetric_inner, hvel,
        mul_pow, Real.sq_sqrt hΛ_loc_pos.le]
      exact hloc_bound (γ_E t) (hγ_cb t) (z₀ - z)
    have hnorm_le : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ ≤ Real.sqrt Λ_loc * ‖z₀ - z‖ := by
      nlinarith [norm_nonneg (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1),
        mul_nonneg (Real.sqrt_nonneg Λ_loc) (norm_nonneg (z₀ - z))]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  -- Subsequence `seq ∘ subseq` converges to `p₀` in the metric topology of `M`
  have hsub_tend_M :
      Tendsto (seq ∘ subseq) atTop (@nhds M instM.toUniformSpace.toTopologicalSpace p₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrad_pos : 0 < min ρ (ε / (2 * Real.sqrt Λ_loc)) :=
      lt_min hρ_pos (div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr hΛ_loc_pos)))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsub_tend) _ hrad_pos
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdk := hN k hk
    rw [dist_eq_norm] at hdk
    have hmem_cb : (seq (subseq k)).ofWithMetric.1 ∈ closedBall z₀ ρ := by
      rw [mem_closedBall, dist_eq_norm]
      exact le_trans hdk.le (min_le_left _ _)
    have hpt_eq :
        WithMetric.toWithMetric g ⟨(seq (subseq k)).ofWithMetric.1, hcb_sub hmem_cb⟩ =
          seq (subseq k) := by
      ext; rfl
    have hed := hedist_le _ hmem_cb
    rw [hpt_eq, edist_dist,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hed
    have hlt_eps : Real.sqrt Λ_loc * ‖z₀ - (seq (subseq k)).ofWithMetric.1‖ < ε := by
      rw [norm_sub_rev]
      have h1 : ‖(seq (subseq k)).ofWithMetric.1 - z₀‖ < ε / (2 * Real.sqrt Λ_loc) :=
        lt_of_lt_of_le hdk (min_le_right _ _)
      have hsqrt_pos : 0 < Real.sqrt Λ_loc := Real.sqrt_pos.mpr hΛ_loc_pos
      calc Real.sqrt Λ_loc * ‖(seq (subseq k)).ofWithMetric.1 - z₀‖
          < Real.sqrt Λ_loc * (ε / (2 * Real.sqrt Λ_loc)) :=
            mul_lt_mul_of_pos_left h1 hsqrt_pos
        _ = ε / 2 := by field_simp [hsqrt_pos.ne']
        _ < ε := half_lt_self hε
    exact lt_of_le_of_lt hed hlt_eps
  exact ⟨p₀, tendsto_nhds_of_cauchySeq_of_subseq hseq hsub_mono.tendsto_atTop hsub_tend_M⟩

end GradientAndCompleteness

end TauCeti
