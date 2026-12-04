module

public import PaperLib.Analysis.Semigroups.FractionalSemigroup.Subordination
public import PaperLib.Analysis.OperatorSemigroup.Regularity

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Operator-Norm Continuity and Immediate Compactness of Subordinated Semigroups

Establishes identity-semigroup evaluation, operator-norm continuity on $(0, \infty)$, immediate
operator compactness, and sharpness without immediate compactness for the Mainardi–Wright
subordinated operator families $\mathcal{S}_\alpha(t)$, $\mathcal{K}_\alpha(t)$, and
$\mathcal{P}_\alpha(t) = t^{\alpha - 1} \mathcal{K}_\alpha(t)$ associated with a uniformly bounded
$C_0$-semigroup $S$ on a real Banach space $X$ (without separability hypotheses on $X$):

1. **Identity-semigroup evaluation**: evaluates $\mathcal{S}_\alpha(t)$, $\mathcal{K}_\alpha(t)$,
   and $\mathcal{P}_\alpha(t)$ explicitly on `StronglyContinuousSemigroup.id X`.
2. **Operator-norm continuity on $(0, \infty)$**: proves that immediate norm continuity of $S$
   implies continuity in the uniform operator norm of $\mathcal{L}(X)$ on $(0, \infty)$ for
   $\mathcal{S}_\alpha$, $\mathcal{K}_\alpha$, and $\mathcal{P}_\alpha$.
3. **Immediate compactness and sharpness**: proves that immediate compactness of $S$ implies that
   $\mathcal{S}_\alpha(t)$, $\mathcal{K}_\alpha(t)$, and $\mathcal{P}_\alpha(t)$ are compact
   operators on $X$ for every $t > 0$, and that none is compact on an infinite-dimensional Banach
   space when $S$ is the identity semigroup.

## Main results

(All declarations below lie in `PaperLib.Semigroups`.)

* `StronglyContinuousSemigroup.subordinatedResolvent_id_eq`,
  `StronglyContinuousSemigroup.subordinatedKernel_id_eq`,
  `StronglyContinuousSemigroup.rlPropagator_id_eq`: exact evaluation on the identity semigroup.
* `StronglyContinuousSemigroup.isImmediatelyNormContinuous_subordinatedResolvent`,
  `StronglyContinuousSemigroup.isImmediatelyNormContinuous_subordinatedKernel`,
  `StronglyContinuousSemigroup.isImmediatelyNormContinuous_rlPropagator`: continuity in the
  uniform operator norm on $(0, \infty)$ under immediate norm continuity.
* `StronglyContinuousSemigroup.isCompactOperator_subordinatedResolvent`,
  `StronglyContinuousSemigroup.isCompactOperator_subordinatedKernel`,
  `StronglyContinuousSemigroup.isCompactOperator_rlPropagator`: compactness of subordinated
  operators at every $t > 0$ under immediate compactness.
* `StronglyContinuousSemigroup.not_isCompactOperator_subordinatedResolvent_id`,
  `StronglyContinuousSemigroup.not_isCompactOperator_subordinatedKernel_id`,
  `StronglyContinuousSemigroup.not_isCompactOperator_rlPropagator_id`: sharpness on
  infinite-dimensional Banach spaces without immediate compactness.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, `doi:10.1007/b97696`.
* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* Y. Zhou and F. Jiao, *Nonlocal Cauchy problem for fractional evolution equations*,
  Nonlinear Anal. Real World Appl. 11 (2010), 4465–4475, `doi:10.1016/j.nonrwa.2010.05.029`.
* F. Mainardi and R. Gorenflo, *On Mittag-Leffler-type functions in fractional evolution
  processes*, J. Comput. Appl. Math. 118 (2000), 283–299, `doi:10.1016/s0377-0427(00)00294-6`.
* W. Arendt, *Vector-valued Laplace transforms and Cauchy problems*, Israel J. Math. (1987),
  `doi:10.1007/bf02774144`.

## Tags

C0-semigroups, subordination, Mainardi-Wright density, operator-norm continuity, immediate
compactness
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Semigroups PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace PaperLib.Semigroups

namespace StronglyContinuousSemigroup

section IdentityAndNormContinuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma isUniformlyBounded_id : IsUniformlyBounded (StronglyContinuousSemigroup.id X) :=
  IsUniformlyBounded.of_norm_le fun t ↦ by rw [StronglyContinuousSemigroup.id_apply]

/-- On the identity semigroup, $\mathcal{S}_\alpha(t) = \mathrm{id}_X$ for $\alpha \in (0, 1]$
and $t \ge 0$. -/
theorem subordinatedResolvent_id_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    subordinatedResolvent (StronglyContinuousSemigroup.id X) α t =
      ContinuousLinearMap.id ℝ X := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedResolvent_one_eq _ ht, StronglyContinuousSemigroup.id_apply]
  · ext x
    rw [subordinatedResolvent_apply_of_lt_one isUniformlyBounded_id hα0 hlt ht x]
    simp only [StronglyContinuousSemigroup.id_apply_apply, ContinuousLinearMap.id_apply]
    rw [integral_smul_const, integral_mainardiWrightDensity_Ioi hα0 hlt, one_smul]

/-- On the identity semigroup, $\mathcal{K}_\alpha(t) = \Gamma(\alpha)^{-1} \mathrm{id}_X$ for
$\alpha \in (0, 1]$ and $t \ge 0$. -/
theorem subordinatedKernel_id_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 ≤ t) :
    subordinatedKernel (StronglyContinuousSemigroup.id X) α t =
      (Real.Gamma α)⁻¹ • ContinuousLinearMap.id ℝ X := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedKernel_one_eq _ ht, StronglyContinuousSemigroup.id_apply,
      Real.Gamma_one, inv_one, one_smul]
  · ext x
    rw [subordinatedKernel_apply_of_lt_one isUniformlyBounded_id hα0 hlt ht x]
    simp only [StronglyContinuousSemigroup.id_apply_apply, smul_apply,
      ContinuousLinearMap.id_apply]
    rw [integral_smul_const, smul_smul, alpha_mul_integral_id_mul_mainardiWrightDensity hα0 hlt]

/-- On the identity semigroup, $\mathcal{P}_\alpha(t) = t^{\alpha - 1} \Gamma(\alpha)^{-1}
\mathrm{id}_X$ for $\alpha \in (0, 1]$ and $t > 0$. -/
theorem rlPropagator_id_eq {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    rlPropagator (StronglyContinuousSemigroup.id X) α t =
      (t ^ (α - 1) * (Real.Gamma α)⁻¹) • ContinuousLinearMap.id ℝ X := by
  rw [rlPropagator_of_pos _ hα0 hα1 ht, subordinatedKernel_id_eq hα0 hα1 ht.le, smul_smul]

private lemma integrableOn_shifted_weight_smul_orbit {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) {w : ℝ → ℝ} (hw_meas : Measurable w)
    (hw_nn : ∀ θ : ℝ, 0 ≤ w θ) {θ_min : ℝ} (hw_int : IntegrableOn w (Ioi θ_min))
    (c η : ℝ) (x : X) :
    IntegrableOn (fun θ : ℝ ↦ w θ • S (Real.toNNReal (c * θ - η)) x) (Ioi θ_min) := by
  have hm_vec : StronglyMeasurable (fun θ : ℝ ↦ S (Real.toNNReal (c * θ - η)) x) := by
    have hc_op : Continuous (fun θ : ℝ ↦ S.realOperator (c * θ - η) x) :=
      (S.continuous_realOperator_apply x).comp
        ((continuous_const.mul continuous_id).sub continuous_const)
    simpa only [Function.comp_def, S.realOperator_def] using hc_op.stronglyMeasurable
  refine (hw_int.const_mul (M * ‖x‖)).mono'
    (hw_meas.aestronglyMeasurable.smul hm_vec.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ _
  rw [norm_smul, Real.norm_of_nonneg (hw_nn θ), mul_comm (M * ‖x‖)]
  exact mul_le_mul_of_nonneg_left
    (((S _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x))) (hw_nn θ)

private lemma continuousOn_integral_weight_smul_orbit
    {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hcont : S.IsImmediatelyNormContinuous)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ θ : ℝ, 0 ≤ w θ)
    {θ_min : ℝ} (hθ_min : 0 ≤ θ_min) (hw_int : IntegrableOn w (Ioi θ_min))
    {α η : ℝ} (hα0 : 0 < α) (_hη : 0 ≤ η)
    {D : Set ℝ} (hD_open : IsOpen D) (hD_pos : ∀ t ∈ D, 0 < t)
    (hD_shift : ∀ t ∈ D, ∀ θ : ℝ, θ_min < θ → 0 < t ^ α * θ - η) :
    ContinuousOn
      (fun t : ℝ ↦
        (⟨⟨fun x ↦ ∫ θ in Ioi θ_min, w θ • S (Real.toNNReal (t ^ α * θ - η)) x,
          fun x y ↦ by
            have hadd : (fun θ : ℝ ↦ w θ • S (Real.toNNReal (t ^ α * θ - η)) (x + y)) =
                (fun θ ↦ w θ • S (Real.toNNReal (t ^ α * θ - η)) x) +
                  (fun θ ↦ w θ • S (Real.toNNReal (t ^ α * θ - η)) y) :=
              funext fun _ ↦ by rw [ContinuousLinearMap.map_add, smul_add]; rfl
            rw [hadd]
            exact integral_add
              (integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) η x)
              (integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) η y)⟩,
          fun c x ↦ by
            dsimp only [RingHom.id_apply]; rw [← integral_smul]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
              rw [ContinuousLinearMap.map_smul, smul_comm]⟩ : X →ₗ[ℝ] X).mkContinuous
          (M * ∫ θ in Ioi θ_min, w θ)
          (fun x ↦ by
            calc ‖∫ θ in Ioi θ_min, w θ • S (Real.toNNReal (t ^ α * θ - η)) x‖
                ≤ ∫ θ in Ioi θ_min, (M * ‖x‖) * w θ :=
                  norm_integral_le_of_norm_le (hw_int.const_mul (M * ‖x‖))
                    (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦ by
                      rw [norm_smul, Real.norm_of_nonneg (hw_nn θ), mul_comm (M * ‖x‖)]
                      exact mul_le_mul_of_nonneg_left
                        (((S _).le_opNorm x).trans
                          (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg x))) (hw_nn θ))
              _ = M * (∫ θ in Ioi θ_min, w θ) * ‖x‖ := by rw [integral_const_mul]; ring))
      D := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  let M' : ℝ := M + 1
  have hM'_pos : 0 < M' := by linarith
  let W : ℝ := (∫ θ in Ioi θ_min, w θ) + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ ∫ θ in Ioi θ_min, w θ := integral_nonneg hw_nn
    linarith
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have ht₀_pos : 0 < t₀ := hD_pos t₀ ht₀
  let A : ℕ → Set ℝ := fun n ↦ Icc (θ_min + (n + 1 : ℝ)⁻¹) (θ_min + (n + 1 : ℝ))
  have hA_sub : ∀ n : ℕ, A n ⊆ Ioi θ_min := fun n θ hθ ↦
    lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.mpr (by positivity))) hθ.1
  have hA_mono : Monotone A := fun m n hmn θ hθ ↦ by
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hle : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨(add_le_add_right (inv_anti₀ hm1 hle) θ_min).trans hθ.1,
      hθ.2.trans (add_le_add_right hle θ_min)⟩
  have hA_union : (⋃ n : ℕ, A n) = Ioi θ_min := by
    ext θ; simp only [mem_iUnion, A, mem_Icc, mem_Ioi]
    refine ⟨fun ⟨n, h1, _⟩ ↦ lt_of_lt_of_le
      (lt_add_of_pos_right _ (inv_pos.mpr (by positivity))) h1, fun hθ ↦ ?_⟩
    have hdiff_pos : 0 < θ - θ_min := sub_pos.mpr hθ
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (θ - θ_min)⁻¹
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (θ - θ_min)
    have hmax1 : (n₁ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
    have hmax2 : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
    refine ⟨max n₁ n₂, ?_, ?_⟩
    · have h1 : (θ - θ_min)⁻¹ ≤ (max n₁ n₂ : ℕ) + 1 := by linarith [hn₁.le, hmax1]
      have h2 : (((max n₁ n₂ : ℕ) : ℝ) + 1)⁻¹ ≤ θ - θ_min :=
        (inv_anti₀ (inv_pos.mpr hdiff_pos) h1).trans_eq (inv_inv _)
      linarith
    · linarith [hn₂.le, hmax2]
  have htend_in := MeasureTheory.tendsto_setIntegral_of_monotone
    (fun _ ↦ measurableSet_Icc) hA_mono (hA_union ▸ hw_int)
  rw [hA_union] at htend_in
  have htend_tail : Tendsto (fun n : ℕ ↦ ∫ θ in Ioi θ_min \ A n, w θ) atTop (𝓝 0) := by
    have hsub : ∀ n : ℕ, (∫ θ in Ioi θ_min \ A n, w θ) =
        (∫ θ in Ioi θ_min, w θ) - ∫ θ in A n, w θ := fun n ↦ by
      have hunion : A n ∪ (Ioi θ_min \ A n) = Ioi θ_min := union_sdiff_cancel (hA_sub n)
      calc (∫ θ in Ioi θ_min \ A n, w θ)
          = ((∫ θ in A n, w θ) + ∫ θ in Ioi θ_min \ A n, w θ) - ∫ θ in A n, w θ := by ring
        _ = (∫ θ in A n ∪ (Ioi θ_min \ A n), w θ) - ∫ θ in A n, w θ := by
            rw [setIntegral_union disjoint_sdiff_self_right
              (measurableSet_Ioi.diff measurableSet_Icc)
              (hw_int.mono_set (hA_sub n)) (hw_int.mono_set sdiff_subset)]
        _ = (∫ θ in Ioi θ_min, w θ) - ∫ θ in A n, w θ := by rw [hunion]
    have htend2 :
        Tendsto (fun n : ℕ ↦ (∫ θ in Ioi θ_min, w θ) - ∫ θ in A n, w θ) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ θ in Ioi θ_min, w θ)).sub htend_in
    exact htend2.congr fun n ↦ (hsub n).symm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε / (4 * M')) (by positivity)
  specialize hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg (measurableSet_Ioi.diff measurableSet_Icc) fun _ _ ↦ hw_nn _)] at hN
  let a : ℝ := θ_min + (N + 1 : ℝ)⁻¹
  let b : ℝ := θ_min + (N + 1 : ℝ)
  have ha_gt : θ_min < a := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
  have ha_pos : 0 < a := lt_of_le_of_lt hθ_min ha_gt
  have hb_pos : 0 < b := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hD_open t₀ ht₀
  let r₁ : ℝ := min (t₀ / 2) r₀
  have hr₁_pos : 0 < r₁ := lt_min (half_pos ht₀_pos) hr₀_pos
  have ht_low_mem : t₀ - r₁ / 2 ∈ D := by
    refine hr₀_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
    linarith [min_le_right (t₀ / 2) r₀]
  have ht_low_pos : 0 < t₀ - r₁ / 2 := by linarith [min_le_left (t₀ / 2) r₀]
  let u_min : ℝ := (t₀ - r₁ / 2) ^ α * a - η
  let u_max : ℝ := (t₀ + r₁ / 2) ^ α * b - η
  have hu_min_pos : 0 < u_min := hD_shift _ ht_low_mem a ha_gt
  have hK_sub : Icc u_min u_max ⊆ Ioi 0 := fun u hu ↦ lt_of_lt_of_le hu_min_pos hu.1
  have huc : UniformContinuousOn S.realOperator (Icc u_min u_max) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hcont.continuousOn_Ioi.mono hK_sub)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * W)) (by positivity)
  have hpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ α * b) t₀ :=
    ((Real.continuous_rpow_const hα0.le).mul continuous_const).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hpow_cont δ₁ hδ₁_pos
  refine ⟨min (r₁ / 2) δ₂, lt_min (half_pos hr₁_pos) hδ₂_pos, fun t ht hdist ↦ ?_⟩
  have ht_pos : 0 < t := hD_pos t ht
  have ht_band : t₀ - r₁ / 2 ≤ t ∧ t ≤ t₀ + r₁ / 2 := by
    have h1 : |t - t₀| < r₁ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    rw [abs_lt] at h1; constructor <;> linarith
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ (3 / 4) * ε)
    (fun x ↦ ?_)).trans_lt (by linarith)
  rw [add_apply, neg_apply,
    LinearMap.mkContinuous_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    neg_add_eq_sub, norm_sub_rev]
  have hint_t := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) η x
  have hint_t₀ := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t₀ ^ α) η x
  have hint_sub : IntegrableOn
      (fun θ ↦ w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
        w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x) (Ioi θ_min) := hint_t.sub hint_t₀
  rw [← integral_sub hint_t hint_t₀]
  have hunion : A N ∪ (Ioi θ_min \ A N) = Ioi θ_min := union_sdiff_cancel (hA_sub N)
  rw [← hunion, setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Ioi.diff measurableSet_Icc)
    (hint_sub.mono_set (hA_sub N)) (hint_sub.mono_set sdiff_subset)]
  have hmain_bound : ‖∫ θ in A N, (w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
      w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x)‖ ≤ (ε / 4) * ‖x‖ := by
    calc ‖∫ θ in A N, (w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
            w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x)‖
        ≤ ∫ θ in A N, (ε / (4 * W) * ‖x‖) * w θ :=
          norm_integral_le_of_norm_le ((hw_int.mono_set (hA_sub N)).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ ↦ by
              have hθ_pos : 0 < θ := lt_of_lt_of_le ha_pos hθ.1
              have hu₁_mem : t ^ α * θ - η ∈ Icc u_min u_max := by
                refine ⟨?_, ?_⟩
                · have hp : (t₀ - r₁ / 2) ^ α ≤ t ^ α :=
                    Real.rpow_le_rpow ht_low_pos.le ht_band.1 hα0.le
                  have hmul : (t₀ - r₁ / 2) ^ α * a ≤ t ^ α * θ :=
                    mul_le_mul hp hθ.1 ha_pos.le (Real.rpow_nonneg ht_pos.le α)
                  dsimp [u_min]; linarith
                · have hp : t ^ α ≤ (t₀ + r₁ / 2) ^ α :=
                    Real.rpow_le_rpow ht_pos.le ht_band.2 hα0.le
                  have hmul : t ^ α * θ ≤ (t₀ + r₁ / 2) ^ α * b :=
                    mul_le_mul hp hθ.2 hθ_pos.le (Real.rpow_nonneg (by linarith) α)
                  dsimp [u_max]; linarith
              have hu₂_mem : t₀ ^ α * θ - η ∈ Icc u_min u_max := by
                refine ⟨?_, ?_⟩
                · have hp : (t₀ - r₁ / 2) ^ α ≤ t₀ ^ α :=
                    Real.rpow_le_rpow ht_low_pos.le (by linarith) hα0.le
                  have hmul : (t₀ - r₁ / 2) ^ α * a ≤ t₀ ^ α * θ :=
                    mul_le_mul hp hθ.1 ha_pos.le (Real.rpow_nonneg ht₀_pos.le α)
                  dsimp [u_min]; linarith
                · have hp : t₀ ^ α ≤ (t₀ + r₁ / 2) ^ α :=
                    Real.rpow_le_rpow ht₀_pos.le (by linarith) hα0.le
                  have hmul : t₀ ^ α * θ ≤ (t₀ + r₁ / 2) ^ α * b :=
                    mul_le_mul hp hθ.2 hθ_pos.le (Real.rpow_nonneg (by linarith) α)
                  dsimp [u_max]; linarith
              have hdist_u : dist (t ^ α * θ - η) (t₀ ^ α * θ - η) < δ₁ := by
                have h2 := hδ₂ (lt_of_lt_of_le hdist (min_le_right _ _))
                rw [Real.dist_eq] at h2 ⊢
                have heq : (t ^ α * θ - η) - (t₀ ^ α * θ - η) = (t ^ α - t₀ ^ α) * θ := by ring
                rw [heq, abs_mul, abs_of_pos hθ_pos]
                calc |t ^ α - t₀ ^ α| * θ ≤ |t ^ α - t₀ ^ α| * b :=
                      mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _)
                  _ = |t ^ α * b - t₀ ^ α * b| := by
                      rw [← sub_mul, abs_mul, abs_of_pos hb_pos]
                  _ < δ₁ := h2
              have hop := (hδ₁ _ hu₁_mem _ hu₂_mem hdist_u).le
              rw [dist_eq_norm, S.realOperator_def, S.realOperator_def] at hop
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_nn θ)]
              calc w θ * ‖S (Real.toNNReal (t ^ α * θ - η)) x -
                      S (Real.toNNReal (t₀ ^ α * θ - η)) x‖
                  ≤ w θ * (‖S (Real.toNNReal (t ^ α * θ - η)) -
                      S (Real.toNNReal (t₀ ^ α * θ - η))‖ * ‖x‖) :=
                    mul_le_mul_of_nonneg_left
                      ((S (Real.toNNReal (t ^ α * θ - η)) -
                        S (Real.toNNReal (t₀ ^ α * θ - η))).le_opNorm x) (hw_nn θ)
                _ ≤ w θ * ((ε / (4 * W)) * ‖x‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hop (norm_nonneg x)) (hw_nn θ)
                _ = (ε / (4 * W) * ‖x‖) * w θ := by ring)
      _ = (ε / (4 * W) * ‖x‖) * ∫ θ in A N, w θ := integral_const_mul _ _
      _ ≤ (ε / (4 * W) * ‖x‖) * W := by
          gcongr
          calc ∫ θ in A N, w θ ≤ ∫ θ in Ioi θ_min, w θ :=
                setIntegral_mono_set hw_int (ae_of_all _ hw_nn)
                  (Filter.EventuallySubset.of_subset (hA_sub N))
            _ ≤ W := le_add_of_nonneg_right zero_le_one
      _ = (ε / 4) * ‖x‖ := by field_simp [hW_pos.ne']
  have htail_bound : ‖∫ θ in Ioi θ_min \ A N, (w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
      w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x)‖ ≤ (ε / 2) * ‖x‖ := by
    calc ‖∫ θ in Ioi θ_min \ A N, (w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
            w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x)‖
        ≤ ∫ θ in Ioi θ_min \ A N, (2 * M' * ‖x‖) * w θ :=
          norm_integral_le_of_norm_le ((hw_int.mono_set sdiff_subset).const_mul _)
            (ae_restrict_of_forall_mem (measurableSet_Ioi.diff measurableSet_Icc) fun θ _ ↦ by
              refine (norm_sub_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hw_nn θ)]
              have hb1 : ‖S (Real.toNNReal (t ^ α * θ - η)) x‖ ≤ M' * ‖x‖ :=
                ((S _).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right ((hM _).trans (le_add_of_nonneg_right zero_le_one))
                    (norm_nonneg x))
              have hb2 : ‖S (Real.toNNReal (t₀ ^ α * θ - η)) x‖ ≤ M' * ‖x‖ :=
                ((S _).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right ((hM _).trans (le_add_of_nonneg_right zero_le_one))
                    (norm_nonneg x))
              nlinarith [hw_nn θ])
      _ = (2 * M' * ‖x‖) * ∫ θ in Ioi θ_min \ A N, w θ := integral_const_mul _ _
      _ ≤ (2 * M' * ‖x‖) * (ε / (4 * M')) := by gcongr
      _ = (ε / 2) * ‖x‖ := by field_simp [hM'_pos.ne']; ring
  exact (norm_add_le _ _).trans (by linarith [norm_nonneg x])

/-- Operator-norm continuity of $t \mapsto \mathcal{S}_\alpha(t)$ on $(0, \infty)$ for
$\alpha \in (0, 1]$ whenever $S$ is uniformly bounded and immediately norm-continuous. -/
theorem isImmediatelyNormContinuous_subordinatedResolvent {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcont : S.IsImmediatelyNormContinuous)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (subordinatedResolvent S α) (Ioi 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact hcont.continuousOn_Ioi.congr fun t ht ↦ by
      rw [subordinatedResolvent_one_eq S (mem_Ioi.mp ht).le, S.realOperator_def]
  · obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
    have hc := continuousOn_integral_weight_smul_orbit hM hcont
      (measurable_mainardiWrightDensity hα0 hlt) (mainardiWrightDensity_nonneg α) le_rfl
      (integrableOn_mainardiWrightDensity hα0 hlt) hα0 le_rfl isOpen_Ioi
      (fun _ ht ↦ mem_Ioi.mp ht)
      (fun _ ht _ hθ ↦ by simpa only [sub_zero] using mul_pos (Real.rpow_pos_of_pos ht α) hθ)
    refine hc.congr fun t ht ↦ ?_
    ext x
    rw [subordinatedResolvent_apply_of_lt_one hS hα0 hlt (mem_Ioi.mp ht).le x]
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]

/-- Operator-norm continuity of $t \mapsto \mathcal{K}_\alpha(t)$ on $(0, \infty)$ for
$\alpha \in (0, 1]$ whenever $S$ is uniformly bounded and immediately norm-continuous. -/
theorem isImmediatelyNormContinuous_subordinatedKernel {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcont : S.IsImmediatelyNormContinuous)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (subordinatedKernel S α) (Ioi 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact hcont.continuousOn_Ioi.congr fun t ht ↦ by
      rw [subordinatedKernel_one_eq S (mem_Ioi.mp ht).le, S.realOperator_def]
  · obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
    let w : ℝ → ℝ := fun θ ↦ if 0 < θ then α * (θ * mainardiWrightDensity α θ) else 0
    have hw_meas : Measurable w :=
      (measurable_const.mul
        (measurable_id.mul (measurable_mainardiWrightDensity hα0 hlt))).indicator
        measurableSet_Ioi
    have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun θ ↦ by
      dsimp only [w]; split_ifs with hθ
      · exact mul_nonneg hα0.le (mul_nonneg hθ.le (mainardiWrightDensity_nonneg α θ))
      · exact le_rfl
    have hw_int0 : IntegrableOn (fun θ : ℝ ↦ α * (θ * mainardiWrightDensity α θ)) (Ioi 0) :=
      (integrableOn_id_mul_mainardiWrightDensity hα0 hlt).const_mul α
    have hw_int : IntegrableOn w (Ioi 0) :=
      hw_int0.congr_fun
        (fun θ hθ ↦ by dsimp only [w]; rw [ite_eq_left (mem_Ioi.mp hθ)]) measurableSet_Ioi
    have hc := continuousOn_integral_weight_smul_orbit hM hcont hw_meas hw_nn le_rfl hw_int
      hα0 le_rfl isOpen_Ioi (fun _ ht ↦ mem_Ioi.mp ht)
      (fun _ ht _ hθ ↦ by simpa only [sub_zero] using mul_pos (Real.rpow_pos_of_pos ht α) hθ)
    refine hc.congr fun t ht ↦ ?_
    ext x
    rw [subordinatedKernel_apply_of_lt_one hS hα0 hlt (mem_Ioi.mp ht).le x, ← integral_smul]
    simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, sub_zero]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    dsimp only [w]; rw [ite_eq_left (mem_Ioi.mp hθ), smul_smul]

/-- Operator-norm continuity of $t \mapsto \mathcal{P}_\alpha(t)$ on $(0, \infty)$ for
$\alpha \in (0, 1]$ whenever $S$ is uniformly bounded and immediately norm-continuous. -/
theorem isImmediatelyNormContinuous_rlPropagator {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcont : S.IsImmediatelyNormContinuous)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ContinuousOn (rlPropagator S α) (Ioi 0) := by
  have hc : ContinuousOn (fun t : ℝ ↦ (t ^ (α - 1)) • subordinatedKernel S α t) (Ioi 0) :=
    (ContinuousOn.rpow_const (p := α - 1) continuousOn_id
      fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne').smul
      (isImmediatelyNormContinuous_subordinatedKernel hS hcont hα0 hα1)
  exact hc.congr fun t ht ↦ rlPropagator_of_pos S hα0 hα1 (mem_Ioi.mp ht)

end IdentityAndNormContinuity

section ImmediateCompactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma tendsto_setIntegral_Ioc_inv {w : ℝ → ℝ} (hw_int : IntegrableOn w (Ioi 0)) :
    Tendsto (fun n : ℕ ↦ ∫ θ in Ioc 0 ((n + 1 : ℝ)⁻¹), w θ) atTop (𝓝 0) := by
  let B_n : ℕ → Set ℝ := fun n ↦ Ioc 0 ((n + 1 : ℝ)⁻¹)
  have hB_anti : Antitone B_n := fun m n hmn θ hθ ↦ by
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hle : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨hθ.1, hθ.2.trans (inv_anti₀ hm1 hle)⟩
  have hB_inter : (⋂ n : ℕ, B_n n) = ∅ := by
    ext θ; simp only [mem_iInter, B_n, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
    by_cases hθ0 : 0 < θ
    · obtain ⟨n, hn⟩ := exists_nat_gt θ⁻¹
      have hlt1 : (n + 1 : ℝ)⁻¹ < θ := by
        rw [inv_lt_comm₀ (by positivity : (0 : ℝ) < n + 1) hθ0]
        linarith
      exact ⟨n, fun h ↦ not_lt.mpr h.2 hlt1⟩
    · exact ⟨0, fun h ↦ hθ0 h.1⟩
  have htend := MeasureTheory.tendsto_setIntegral_of_antitone
    (fun _ ↦ measurableSet_Ioc) hB_anti ⟨0, hw_int.mono_set fun _ hθ ↦ hθ.1⟩
  rwa [hB_inter, setIntegral_empty] at htend

private lemma isCompactOperator_integral_weight_smul_orbit
    {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hcomp : S.IsImmediatelyCompact)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nn : ∀ θ : ℝ, 0 ≤ w θ)
    (hw_int : IntegrableOn w (Ioi 0)) {α t : ℝ} (ht : 0 < t)
    (T : X →L[ℝ] X)
    (hT : ∀ x : X, T x = ∫ θ in Ioi (0 : ℝ), w θ • S (Real.toNNReal (t ^ α * θ)) x) :
    IsCompactOperator (T : X → X) := by
  change IsCompactOperator (T.toLinearMap : X → X)
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one,
    isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_closure.isComplete⟩
  rw [totallyBounded_closure, Metric.totallyBounded_iff]
  intro r hr
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  let M' : ℝ := M + 1
  have hM'_pos : 0 < M' := by linarith
  let W : ℝ := (∫ θ in Ioi (0 : ℝ), w θ) + 1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_Ioc_inv hw_int))
    (r / (2 * M')) (by positivity)
  specialize hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hw_nn _)] at hN
  let δ : ℝ := (N + 1 : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
  let η : ℝ := t ^ α * δ
  have hη_pos : 0 < η := mul_pos (Real.rpow_pos_of_pos ht α) hδ_pos
  have hc_eta : IsCompactOperator (S.realOperator η : X → X) :=
    (S.isImmediatelyCompact_iff_forall_pos.mp hcomp) η hη_pos
  have htb_eta : TotallyBounded ((S.realOperator η) '' Metric.closedBall 0 (M' * W)) :=
    (hc_eta.isCompact_closure_image_closedBall (M' * W)).totallyBounded.subset subset_closure
  obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp htb_eta (r / 2) (half_pos hr)
  refine ⟨F, hF_fin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  let y : X := ∫ θ in Ioi δ, w θ • S (Real.toNNReal (t ^ α * θ - η)) x
  have hint_full := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) 0 x
  simp only [sub_zero] at hint_full
  have hint_tail := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) η x
  have hy_mem : y ∈ Metric.closedBall 0 (M' * W) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ ≤ ∫ θ in Ioi δ, (M' * ‖x‖) * w θ :=
          norm_integral_le_of_norm_le ((hw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hw_nn θ), mul_comm (M' * ‖x‖)]
              exact mul_le_mul_of_nonneg_left
                (((S _).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right ((hM _).trans (le_add_of_nonneg_right zero_le_one))
                    (norm_nonneg x))) (hw_nn θ))
      _ = (M' * ‖x‖) * ∫ θ in Ioi δ, w θ := integral_const_mul _ _
      _ ≤ (M' * 1) * W := by
          gcongr
          · exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hw_nn _
          · calc ∫ θ in Ioi δ, w θ ≤ ∫ θ in Ioi (0 : ℝ), w θ :=
                setIntegral_mono_set hw_int (ae_of_all _ hw_nn)
                  (Filter.EventuallySubset.of_subset (Ioi_subset_Ioi hδ_pos.le))
              _ ≤ W := le_add_of_nonneg_right zero_le_one
      _ = M' * W := by ring
  obtain ⟨z, hzF, hzy⟩ := mem_iUnion₂.mp (hF_cov (mem_image_of_mem _ hy_mem))
  refine mem_iUnion₂.mpr ⟨z, hzF, ?_⟩
  have hSeta_y : S.realOperator η y =
      ∫ θ in Ioi δ, w θ • S (Real.toNNReal (t ^ α * θ)) x := by
    dsimp only [y]
    rw [← (S.realOperator η).integral_comp_comm (hint_tail.mono_set (Ioi_subset_Ioi hδ_pos.le))]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
    have hθ_gt : δ < θ := mem_Ioi.mp hθ
    have hdiff_nn : 0 ≤ t ^ α * θ - η := by
      dsimp [η]; nlinarith [Real.rpow_pos_of_pos ht α]
    have hnn_eq : Real.toNNReal (t ^ α * θ) =
        Real.toNNReal η + Real.toNNReal (t ^ α * θ - η) := by
      rw [← Real.toNNReal_add hη_pos.le hdiff_nn, add_sub_cancel]
    rw [ContinuousLinearMap.map_smul, S.realOperator_def, hnn_eq, S.map_add,
      ContinuousLinearMap.comp_apply]
  have hsplit : T x - S.realOperator η y =
      ∫ θ in Ioc 0 δ, w θ • S (Real.toNNReal (t ^ α * θ)) x := by
    rw [hT x, hSeta_y, ← Ioc_union_Ioi_eq_Ioi hδ_pos.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi hδ_pos.le)),
      add_sub_cancel_right]
  have hdiff_lt : dist (T x) (S.realOperator η y) < r / 2 := by
    rw [dist_eq_norm, hsplit]
    calc ‖∫ θ in Ioc 0 δ, w θ • S (Real.toNNReal (t ^ α * θ)) x‖
        ≤ ∫ θ in Ioc 0 δ, (M' * ‖x‖) * w θ :=
          norm_integral_le_of_norm_le ((hw_int.mono_set Ioc_subset_Ioi_self).const_mul _)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hw_nn θ), mul_comm (M' * ‖x‖)]
              exact mul_le_mul_of_nonneg_left
                (((S _).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right ((hM _).trans (le_add_of_nonneg_right zero_le_one))
                    (norm_nonneg x))) (hw_nn θ))
      _ = (M' * ‖x‖) * ∫ θ in Ioc 0 δ, w θ := integral_const_mul _ _
      _ ≤ (M' * 1) * ∫ θ in Ioc 0 δ, w θ := by
          gcongr
          exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hw_nn _
      _ < (M' * 1) * (r / (2 * M')) := by gcongr
      _ = r / 2 := by field_simp [hM'_pos.ne']
  exact (dist_triangle (T x) (S.realOperator η y) z).trans_lt (by linarith [Metric.mem_ball.mp hzy])

/-- Compactness of $\mathcal{S}_\alpha(t)$ for $\alpha \in (0, 1]$ and $t > 0$ whenever $S$ is
uniformly bounded and immediately compact. -/
theorem isCompactOperator_subordinatedResolvent {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsCompactOperator (subordinatedResolvent S α t : X → X) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedResolvent_one_eq S ht.le, ← S.realOperator_def]
    exact (S.isImmediatelyCompact_iff_forall_pos.mp hcomp) t ht
  · obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
    exact isCompactOperator_integral_weight_smul_orbit hM hcomp
      (measurable_mainardiWrightDensity hα0 hlt) (mainardiWrightDensity_nonneg α)
      (integrableOn_mainardiWrightDensity hα0 hlt) ht _
      (subordinatedResolvent_apply_of_lt_one hS hα0 hlt ht.le)

/-- Compactness of $\mathcal{K}_\alpha(t)$ for $\alpha \in (0, 1]$ and $t > 0$ whenever $S$ is
uniformly bounded and immediately compact. -/
theorem isCompactOperator_subordinatedKernel {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsCompactOperator (subordinatedKernel S α t : X → X) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · rw [subordinatedKernel_one_eq S ht.le, ← S.realOperator_def]
    exact (S.isImmediatelyCompact_iff_forall_pos.mp hcomp) t ht
  · obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
    let w : ℝ → ℝ := fun θ ↦ if 0 < θ then α * (θ * mainardiWrightDensity α θ) else 0
    have hw_meas : Measurable w :=
      (measurable_const.mul
        (measurable_id.mul (measurable_mainardiWrightDensity hα0 hlt))).indicator
        measurableSet_Ioi
    have hw_nn : ∀ θ : ℝ, 0 ≤ w θ := fun θ ↦ by
      dsimp only [w]; split_ifs with hθ
      · exact mul_nonneg hα0.le (mul_nonneg hθ.le (mainardiWrightDensity_nonneg α θ))
      · exact le_rfl
    have hw_int0 : IntegrableOn (fun θ : ℝ ↦ α * (θ * mainardiWrightDensity α θ)) (Ioi 0) :=
      (integrableOn_id_mul_mainardiWrightDensity hα0 hlt).const_mul α
    have hw_int : IntegrableOn w (Ioi 0) :=
      hw_int0.congr_fun
        (fun θ hθ ↦ by dsimp only [w]; rw [ite_eq_left (mem_Ioi.mp hθ)]) measurableSet_Ioi
    exact isCompactOperator_integral_weight_smul_orbit hM hcomp hw_meas hw_nn hw_int ht _
      fun x ↦ by
        rw [subordinatedKernel_apply_of_lt_one hS hα0 hlt ht.le x, ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
        dsimp only [w]; rw [ite_eq_left (mem_Ioi.mp hθ), smul_smul]

/-- Compactness of $\mathcal{P}_\alpha(t)$ for $\alpha \in (0, 1]$ and $t > 0$ whenever $S$ is
uniformly bounded and immediately compact. -/
theorem isCompactOperator_rlPropagator {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    IsCompactOperator (rlPropagator S α t : X → X) := by
  rw [rlPropagator_of_pos S hα0 hα1 ht]
  exact (isCompactOperator_subordinatedKernel hS hcomp hα0 hα1 ht).smul (t ^ (α - 1))

/-- Sharpness without immediate compactness: on an infinite-dimensional Banach space $X$,
$\mathcal{S}_\alpha(t)$ for the identity semigroup is not compact for $\alpha \in (0, 1]$ and
$t > 0$. -/
theorem not_isCompactOperator_subordinatedResolvent_id (hX : ¬ FiniteDimensional ℝ X)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    ¬ IsCompactOperator
      (subordinatedResolvent (StronglyContinuousSemigroup.id X) α t : X → X) := by
  rw [subordinatedResolvent_id_eq hα0 hα1 ht.le]
  exact fun h ↦ hX ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := X)).mp h)

/-- Sharpness without immediate compactness: on an infinite-dimensional Banach space $X$,
$\mathcal{K}_\alpha(t)$ for the identity semigroup is not compact for $\alpha \in (0, 1]$ and
$t > 0$. -/
theorem not_isCompactOperator_subordinatedKernel_id (hX : ¬ FiniteDimensional ℝ X)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    ¬ IsCompactOperator (subordinatedKernel (StronglyContinuousSemigroup.id X) α t : X → X) := by
  rw [subordinatedKernel_id_eq hα0 hα1 ht.le, FunLike.coe_smul]
  have hc : (Real.Gamma α)⁻¹ ≠ 0 := inv_ne_zero (Real.Gamma_pos_of_pos hα0).ne'
  rw [IsCompactOperator.smul_iff₀ hc]
  exact fun h ↦ hX ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := X)).mp h)

/-- Sharpness without immediate compactness: on an infinite-dimensional Banach space $X$,
$\mathcal{P}_\alpha(t)$ for the identity semigroup is not compact for $\alpha \in (0, 1]$ and
$t > 0$. -/
theorem not_isCompactOperator_rlPropagator_id (hX : ¬ FiniteDimensional ℝ X)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 0 < t) :
    ¬ IsCompactOperator (rlPropagator (StronglyContinuousSemigroup.id X) α t : X → X) := by
  rw [rlPropagator_id_eq hα0 hα1 ht, FunLike.coe_smul]
  have hc : t ^ (α - 1) * (Real.Gamma α)⁻¹ ≠ 0 :=
    mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' (inv_ne_zero (Real.Gamma_pos_of_pos hα0).ne')
  rw [IsCompactOperator.smul_iff₀ hc]
  exact fun h ↦ hX ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := X)).mp h)

end ImmediateCompactness

end StronglyContinuousSemigroup

end PaperLib.Semigroups
