module

public import PaperLib.Analysis.Semigroups.FractionalSemigroup.Subordination
public import PaperLib.Analysis.OperatorSemigroup.Regularity

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import PaperLib.Analysis.Semigroups.FractionalSemigroup.OperatorCompactness

/-!
# Power-Weighted Fractional Duhamel Compactness

Establishes Bochner integrability, Beta-Euler norm bounds, fixed-time compactness, and joint
space-time compactness on $[0, T]$ for the power-weighted Riemann–Liouville fractional Duhamel
operator $g \mapsto \int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s$ associated
with an immediately compact uniformly bounded $C_0$-semigroup $S$ on a real Banach space $X$
(without separability hypotheses on $X$):

1. **Integrability and Beta-Euler norm bound**: proves Bochner integrability on $(0, t)$ and the
   Beta-Euler norm bound
   $\|\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s\| \le
   \frac{M C \Gamma(\beta)}{\Gamma(\alpha + \beta)} t^{\alpha + \beta - 1}$
   whenever $\|g(s)\| \le C s^{\beta - 1}$ a.e. on $(0, t)$.
2. **Fixed-time fractional Duhamel compactness**: proves total boundedness (hence compact closure
   in $X$) of
   $\{\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s : g \in \mathcal{F}\}$ at
   any $t > 0$ for any family $\mathcal{F}$ bounded by $C s^{\beta - 1}$.
3. **Joint space-time fractional Duhamel compactness on $[0, T]$**: proves equicontinuity in
   $t \in [0, T]$ when $\alpha + \beta - 1 > 0$ and deduces total boundedness (hence compact
   closure in $X$) of the joint image
   $\{\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s :
   g \in \mathcal{F},\, t \in [0, T]\}$.

## Main results

(All declarations below lie in `PaperLib.Semigroups`.)

* `PaperLib.Semigroups.StronglyContinuousSemigroup.integrableOn_rlPropagator_smul_of_norm_le`:
  Bochner integrability of $s \mapsto \mathcal{P}_\alpha(t - s) g(s)$ on $(0, t)$ under a
  power-weight bound.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.norm_integral_rlPropagator_smul_le`:
  Beta-Euler norm bound for the fractional Duhamel integral.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.totallyBounded_rlDuhamel_image`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.isCompact_closure_rlDuhamel_image`:
  fixed-time total boundedness and compact closure of the power-weighted fractional Duhamel image.
* `PaperLib.Semigroups.StronglyContinuousSemigroup.totallyBounded_rlDuhamel_image_Icc`,
  `PaperLib.Semigroups.StronglyContinuousSemigroup.isCompact_closure_rlDuhamel_image_Icc`:
  joint space-time total boundedness and compact closure on $[0, T]$ for
  $\alpha + \beta - 1 > 0$.

## References

* A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*,
  Springer, 1983, `doi:10.1007/978-1-4612-5561-1`.
* W. Arendt, C. J. K. Batty, M. Hieber, and F. Neubrander, *Vector-valued Laplace Transforms and
  Cauchy Problems*, Birkhäuser, 2011, `doi:10.1007/978-3-0348-0087-7`.
* Y. Zhou and F. Jiao, *Nonlocal Cauchy problem for fractional evolution equations*,
  Nonlinear Anal. Real World Appl. 11 (2010), 4465–4475, `doi:10.1016/j.nonrwa.2010.05.029`.
* F. Mainardi and R. Gorenflo, *On Mittag-Leffler-type functions in fractional evolution
  processes*, J. Comput. Appl. Math. 118 (2000), 283–299, `doi:10.1016/s0377-0427(00)00294-6`.

## Tags

C0-semigroups, subordination, Riemann-Liouville propagator, Duhamel operator, immediate compactness
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Semigroups PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Real Topology

namespace PaperLib.Semigroups

namespace StronglyContinuousSemigroup

section DuhamelCompactness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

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

private lemma continuousOn_integral_weight_smul_orbit {S : StronglyContinuousSemigroup X} {M : ℝ}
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
    have htend2 : Tendsto (fun n : ℕ ↦ (∫ θ in Ioi θ_min, w θ) - ∫ θ in A n, w θ) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ θ in Ioi θ_min, w θ)).sub htend_in
    exact htend2.congr fun n ↦ (hsub n).symm
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_tail) (ε / (4 * M')) (by positivity)
  specialize hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg
      (measurableSet_Ioi.diff measurableSet_Icc) fun _ _ ↦ hw_nn _)] at hN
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
  rw [neg_add_eq_sub, sub_apply, LinearMap.mkContinuous_apply,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    AddHom.coe_mk, norm_sub_rev]
  have hint_t := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t ^ α) η x
  have hint_t₀ := integrableOn_shifted_weight_smul_orbit hM hw_meas hw_nn hw_int (t₀ ^ α) η x
  rw [← integral_sub hint_t hint_t₀]
  have hsub_int : IntegrableOn (fun θ ↦ w θ • S (Real.toNNReal (t ^ α * θ - η)) x -
      w θ • S (Real.toNNReal (t₀ ^ α * θ - η)) x) (Ioi θ_min) := hint_t.sub hint_t₀
  have hunion : A N ∪ (Ioi θ_min \ A N) = Ioi θ_min := union_sdiff_cancel (hA_sub N)
  rw [← hunion, setIntegral_union disjoint_sdiff_self_right
    (measurableSet_Ioi.diff measurableSet_Icc)
    (hsub_int.mono_set (hA_sub N)) (hsub_int.mono_set sdiff_subset)]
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
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hw_nn θ), ← sub_apply]
              calc w θ * ‖(S (Real.toNNReal (t ^ α * θ - η)) -
                      S (Real.toNNReal (t₀ ^ α * θ - η))) x‖
                  ≤ w θ * (‖S (Real.toNNReal (t ^ α * θ - η)) -
                      S (Real.toNNReal (t₀ ^ α * θ - η))‖ * ‖x‖) :=
                    mul_le_mul_of_nonneg_left
                      (ContinuousLinearMap.le_opNorm _ x) (hw_nn θ)
                _ ≤ w θ * ((ε / (4 * W)) * ‖x‖) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hop (norm_nonneg x)) (hw_nn θ)
                _ = (ε / (4 * W) * ‖x‖) * w θ := by ring)
      _ = (ε / (4 * W) * ‖x‖) * ∫ θ in A N, w θ := integral_const_mul _ _
      _ ≤ (ε / (4 * W) * ‖x‖) * W := by
          gcongr
          calc ∫ θ in A N, w θ ≤ ∫ θ in Ioi θ_min, w θ :=
                setIntegral_mono_set hw_int (ae_of_all _ hw_nn) (hA_sub N).eventuallySubset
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
                  (mul_le_mul_of_nonneg_right
                    ((hM _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg x))
              have hb2 : ‖S (Real.toNNReal (t₀ ^ α * θ - η)) x‖ ≤ M' * ‖x‖ :=
                ((S _).le_opNorm x).trans
                  (mul_le_mul_of_nonneg_right
                    ((hM _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg x))
              calc w θ * ‖S (Real.toNNReal (t ^ α * θ - η)) x‖ +
                    w θ * ‖S (Real.toNNReal (t₀ ^ α * θ - η)) x‖
                  ≤ w θ * (M' * ‖x‖) + w θ * (M' * ‖x‖) :=
                    add_le_add (mul_le_mul_of_nonneg_left hb1 (hw_nn θ))
                      (mul_le_mul_of_nonneg_left hb2 (hw_nn θ))
                _ = (2 * M' * ‖x‖) * w θ := by ring)
      _ = (2 * M' * ‖x‖) * ∫ θ in Ioi θ_min \ A N, w θ := integral_const_mul _ _
      _ ≤ (2 * M' * ‖x‖) * (ε / (4 * M')) :=
          mul_le_mul_of_nonneg_left hN.le (by positivity)
      _ = (ε / 2) * ‖x‖ := by field_simp [hM'_pos.ne']; ring
  exact (norm_add_le _ _).trans ((add_le_add hmain_bound htail_bound).trans_eq (by ring))

section ImmediateCompactness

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
      have h2 : ((n + 1 : ℝ)⁻¹) < θ :=
        inv_lt_of_inv_lt₀ hθ0 (hn.trans (lt_add_of_pos_right _ zero_lt_one))
      exact ⟨n, fun h ↦ h2.not_ge h.2⟩
    · exact ⟨0, fun h ↦ hθ0 h.1⟩
  have htend := MeasureTheory.tendsto_setIntegral_of_antitone
    (fun _ ↦ measurableSet_Ioc) hB_anti ⟨0, hw_int.mono_set Ioc_subset_Ioi_self⟩
  rwa [hB_inter, setIntegral_empty] at htend

private lemma integrableOn_beta_kernel {α β t : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (_ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) (Ioo 0 t) := by
  simpa only [MeasureTheory.riemannLiouvilleIntegrable_iff, sub_zero, smul_eq_mul] using
    MeasureTheory.riemannLiouvilleIntegrable_sub_rpow hα0 (by linarith : -1 < β - 1) 0 t

private lemma integral_beta_kernel {α β t : ℝ} (hα0 : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) =
      (Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
  have hrl :=
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow hα0 (by linarith : -1 < β - 1) (a := 0) ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have heq : (∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) =
      ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) • (s - 0) ^ (β - 1) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [sub_zero, smul_eq_mul]
  rw [heq, hrl, sub_zero, show (β - 1) + 1 = β by ring,
    show α + (β - 1) + 1 = α + β by ring, show α + (β - 1) = α + β - 1 by ring]

omit [CompleteSpace X] in
private lemma split_setIntegral_Ioo {φ : ℝ → X} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hφ : IntegrableOn φ (Ioo a c)) :
    (∫ s in Ioo a c, φ s) = (∫ s in Ioo a b, φ s) + ∫ s in Ioo b c, φ s := by
  rcases hbc.eq_or_lt with rfl | hbc_lt
  · simp
  · have hun : Ioo a c = Ioc a b ∪ Ioo b c := by
      ext s; simp only [mem_Ioo, mem_union, mem_Ioc]
      refine ⟨fun ⟨ha, hc⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases le_or_gt s b with hle | hgt
        · exact Or.inl ⟨ha, hle⟩
        · exact Or.inr ⟨hgt, hc⟩
      · rcases h with ⟨ha, hle⟩ | ⟨hgt, hc⟩
        · exact ⟨ha, lt_of_le_of_lt hle hbc_lt⟩
        · exact ⟨lt_of_le_of_lt hab hgt, hc⟩
    have hdisj : Disjoint (Ioc a b) (Ioo b c) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    rw [hun, setIntegral_union hdisj measurableSet_Ioo
      (hφ.mono_set (Ioc_subset_Ioo_right hbc_lt))
      (hφ.mono_set (Ioo_subset_Ioo_left hab)), integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_sub_rpow_Ioo {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ (b - s) ^ (α - 1)) (Ioo a b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (b - s) ^ (α - 1)) volume a b := by
    have hcomp := h0.comp_sub_left b (by rw [min_eq_left (sub_nonneg.mpr hab)]; simp)
    rw [sub_zero, sub_sub_cancel] at hcomp
    exact hcomp.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h1

private lemma setIntegral_sub_rpow_Ioo {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    (∫ s in Ioo a b, (b - s) ^ (α - 1)) = (b - a) ^ α / α := by
  have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) b (a := a) (b := b)
  rw [sub_self, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h1
  rw [h1, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hab),
    integral_rpow (Or.inl (by linarith : -1 < α - 1))]
  simp [sub_add_cancel, Real.zero_rpow hα.ne']

private lemma integrableOn_rpow_Ioo_zero {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) :
    IntegrableOn (fun s : ℝ ↦ s ^ (β - 1)) (Ioo 0 T) :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < β - 1))

private lemma setIntegral_rpow_Ioo_zero {β T : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) :
    (∫ s in Ioo 0 T, s ^ (β - 1)) = T ^ β / β := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    integral_rpow (Or.inl (by linarith : -1 < β - 1))]
  simp [sub_add_cancel, Real.zero_rpow hβ.ne']

private lemma tendsto_setIntegral_Ioo_sub_inv {w : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hw_int : IntegrableOn w (Ioo 0 t)) :
    Tendsto (fun n : ℕ ↦ ∫ s in Ioo (t - min (t / 2) ((n + 1 : ℝ)⁻¹)) t, w s) atTop (𝓝 0) := by
  let E_n : ℕ → Set ℝ := fun n ↦ Ioo (t - min (t / 2) ((n + 1 : ℝ)⁻¹)) t
  have hE_sub : ∀ n : ℕ, E_n n ⊆ Ioo 0 t := fun n s hs ↦
    ⟨by linarith [hs.1, min_le_left (t / 2) ((n + 1 : ℝ)⁻¹)], hs.2⟩
  have hE_anti : Antitone E_n := fun m n hmn s hs ↦ by
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have hle : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact ⟨by linarith [hs.1, min_le_min_left (t / 2) (inv_anti₀ hm1 hle)], hs.2⟩
  have hE_inter : (⋂ n : ℕ, E_n n) = ∅ := by
    ext s; simp only [mem_iInter, E_n, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
    by_cases hst : s < t
    · obtain ⟨n, hn⟩ := exists_nat_gt (t - s)⁻¹
      have h2 : ((n + 1 : ℝ)⁻¹) < t - s :=
        inv_lt_of_inv_lt₀ (sub_pos.mpr hst) (hn.trans (lt_add_of_pos_right _ zero_lt_one))
      exact ⟨n, fun h ↦ by linarith [h.1, min_le_right (t / 2) ((n + 1 : ℝ)⁻¹)]⟩
    · exact ⟨0, fun h ↦ hst h.2⟩
  have htend := MeasureTheory.tendsto_setIntegral_of_antitone
    (fun _ ↦ measurableSet_Ioo) hE_anti ⟨0, hw_int.mono_set (hE_sub 0)⟩
  rwa [hE_inter, setIntegral_empty] at htend

private lemma aestronglyMeasurable_rlPropagator_smul {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcont : S.IsImmediatelyNormContinuous)
    {α t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {g : ℝ → X} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t))) :
    AEStronglyMeasurable (fun s ↦ rlPropagator S α (t - s) (g s)) (volume.restrict (Ioo 0 t)) := by
  have hop_cont : ContinuousOn (fun s : ℝ ↦ rlPropagator S α (t - s)) (Ioo 0 t) :=
    (isImmediatelyNormContinuous_rlPropagator hS hcont hα0 hα1).comp
      (continuousOn_const.sub continuousOn_id) (fun _ hs ↦ sub_pos.mpr hs.2)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)
    ).continuous.comp_aestronglyMeasurable
      ((hop_cont.aestronglyMeasurable measurableSet_Ioo).prodMk hg_meas)

/-- Bochner integrability on $(0, t)$ of $s \mapsto \mathcal{P}_\alpha(t - s) g(s)$ when
$\|g(s)\| \le C s^{\beta - 1}$ a.e. on $(0, t)$. -/
theorem integrableOn_rlPropagator_smul_of_norm_le {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcont : S.IsImmediatelyNormContinuous)
    {α β C t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (ht : 0 < t)
    {g : ℝ → X} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hg_le : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C * s ^ (β - 1)) :
    IntegrableOn (fun s ↦ rlPropagator S α (t - s) (g s)) (Ioo 0 t) := by
  obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  refine ((integrableOn_beta_kernel hα0 hβ ht).const_mul (M * max C 0)).mono'
    (aestronglyMeasurable_rlPropagator_smul hS hcont hα0 hα1 hg_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_le] with s hs hgs
  have hts : 0 < t - s := sub_pos.mpr hs.2
  calc ‖rlPropagator S α (t - s) (g s)‖
      ≤ ‖rlPropagator S α (t - s)‖ * ‖g s‖ := (rlPropagator S α (t - s)).le_opNorm (g s)
    _ ≤ (M / Real.Gamma α * (t - s) ^ (α - 1)) * (max C 0 * s ^ (β - 1)) :=
        mul_le_mul (norm_rlPropagator_le hM hα0 hα1 hts)
          (hgs.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg hs.1.le _)))
          (norm_nonneg _)
          (mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos hα0).le)
            (Real.rpow_nonneg hts.le _))
    _ = M * max C 0 * (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) := by ring

/-- Beta-Euler norm bound
$\|\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s\| \le
\frac{M C \Gamma(\beta)}{\Gamma(\alpha + \beta)} t^{\alpha + \beta - 1}$. -/
theorem norm_integral_rlPropagator_smul_le {S : StronglyContinuousSemigroup X} {M : ℝ}
    (hM : ∀ s : ℝ≥0, ‖S s‖ ≤ M) (hcont : S.IsImmediatelyNormContinuous)
    {α β C t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hC : 0 ≤ C) (ht : 0 < t)
    {g : ℝ → X} (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hg_le : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C * s ^ (β - 1)) :
    ‖∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)‖ ≤
      (M * C * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
  have hM_nn : 0 ≤ M := (norm_nonneg (S 0)).trans (hM 0)
  have _ := hcont
  have _ := hC
  have _ := hg_meas
  calc ‖∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)‖
      ≤ ∫ s in Ioo 0 t, (M * C) * (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) :=
        norm_integral_le_of_norm_le ((integrableOn_beta_kernel hα0 hβ ht).const_mul (M * C))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_le] with s hs hgs
            have hts : 0 < t - s := sub_pos.mpr hs.2
            calc ‖rlPropagator S α (t - s) (g s)‖
                ≤ ‖rlPropagator S α (t - s)‖ * ‖g s‖ := (rlPropagator S α (t - s)).le_opNorm (g s)
              _ ≤ (M / Real.Gamma α * (t - s) ^ (α - 1)) * (C * s ^ (β - 1)) :=
                  mul_le_mul (norm_rlPropagator_le hM hα0 hα1 hts) hgs (norm_nonneg _)
                    (mul_nonneg (div_nonneg hM_nn (Real.Gamma_pos_of_pos hα0).le)
                      (Real.rpow_nonneg hts.le _))
              _ = (M * C) * (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)) := by ring)
    _ = (M * C) * ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1) :=
        integral_const_mul _ _
    _ = (M * C * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
        rw [integral_beta_kernel hα0 hβ ht]; ring

/-- Fixed-time power-weighted fractional Duhamel compactness: for an immediately compact uniformly
bounded $C_0$-semigroup $S$ and any family $\mathcal{F}$ of measurable functions bounded by
$C s^{\beta - 1}$ a.e. on $(0, t)$, the Duhamel image set
$\{\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s : g \in \mathcal{F}\}$ is totally
bounded in $X$. -/
theorem totallyBounded_rlDuhamel_image {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α β C t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hC : 0 ≤ C) (ht : 0 < t)
    (ℱ : Set (ℝ → X))
    (hℱ_meas : ∀ g ∈ ℱ, AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hℱ_le : ∀ g ∈ ℱ, ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C * s ^ (β - 1)) :
    TotallyBounded
      {x : X | ∃ g ∈ ℱ, x = ∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)} := by
  obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
  have _ := hC
  have hcont : S.IsImmediatelyNormContinuous := hcomp.isImmediatelyNormContinuous
  let M' : ℝ := M + 1
  let C' : ℝ := C + 1
  have hM'_pos : 0 < M' := by linarith [(norm_nonneg (S 0)).trans (hM 0)]
  have hC'_pos : 0 < C' := by linarith
  have hMC'_pos : 0 < M' * C' := mul_pos hM'_pos hC'_pos
  have hM'_fn : ∀ s : ℝ≥0, ‖S s‖ ≤ M' := fun s ↦
    (hM s).trans (le_add_of_nonneg_right zero_le_one)
  let w_b : ℝ → ℝ :=
    (Ioo 0 t).indicator fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1)
  have hw_b_nn : ∀ s : ℝ, 0 ≤ w_b s := fun s ↦ by
    dsimp only [w_b]; rw [indicator]; split_ifs with hs
    · exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
        (Real.Gamma_pos_of_pos hα0).le) (Real.rpow_pos_of_pos hs.1 _).le
    · exact le_rfl
  have hw_b_int0 : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (β - 1))
      (Ioo 0 t) := integrableOn_beta_kernel hα0 hβ ht
  have hw_b_int : IntegrableOn w_b (Ioo 0 t) :=
    hw_b_int0.congr_fun (fun s hs ↦ by dsimp only [w_b]; rw [indicator_of_mem hs]) measurableSet_Ioo
  have hw_b_eval :
      (∫ s in Ioo 0 t, w_b s) = (Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) :=
    (setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ indicator_of_mem hs _).trans
      (integral_beta_kernel hα0 hβ ht)
  let R_b : ℝ := (M' * C' * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) + 1
  have hR_b_pos : 0 < R_b := by
    have : 0 ≤ (M' * C' * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by positivity
    linarith
  rw [Metric.totallyBounded_iff]
  intro r hr
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_Ioo_sub_inv ht hw_b_int))
    (r / (3 * (M' * C'))) (by positivity)
  specialize hN₁ N₁ le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hw_b_nn _)] at hN₁
  let ε : ℝ := min (t / 2) ((N₁ + 1 : ℝ)⁻¹)
  have hε_pos : 0 < ε := lt_min (half_pos ht) (inv_pos.mpr (by positivity))
  have hε_lt : ε < t := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht)
  have hts_eps : 0 < t - ε := sub_pos.mpr hε_lt
  have htail_s : (M' * C') * ∫ s in Ioo (t - ε) t, w_b s < r / 3 := by
    calc (M' * C') * ∫ s in Ioo (t - ε) t, w_b s
        < (M' * C') * (r / (3 * (M' * C'))) := mul_lt_mul_of_pos_left hN₁ hMC'_pos
      _ = r / 3 := by field_simp [hMC'_pos.ne']
  rcases hα1.eq_or_lt with rfl | hlt
  · have hc_eps : IsCompactOperator (S.realOperator ε : X → X) :=
      (S.isImmediatelyCompact_iff_forall_pos.mp hcomp) ε hε_pos
    have htb_eps : TotallyBounded ((S.realOperator ε) '' Metric.closedBall 0 R_b) :=
      (hc_eps.isCompact_closure_image_closedBall R_b).totallyBounded.subset subset_closure
    obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp htb_eps (r / 3) (by positivity)
    refine ⟨F, hF_fin, ?_⟩
    rintro _ ⟨g, hgℱ, rfl⟩
    have hg_le' : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C' * s ^ (β - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hℱ_le g hgℱ] with s hs hgs
      exact hgs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hs.1.le _))
    have hint_g := integrableOn_rlPropagator_smul_of_norm_le hS hcont zero_lt_one le_rfl hβ ht
      (hℱ_meas g hgℱ) hg_le'
    let v : X := ∫ s in Ioo 0 (t - ε), S (Real.toNNReal (t - s - ε)) (g s)
    have hv_meas : AEStronglyMeasurable (fun s ↦ S (Real.toNNReal (t - s - ε)) (g s))
        (volume.restrict (Ioo 0 (t - ε))) := by
      have hop : ContinuousOn (fun s : ℝ ↦ S.realOperator (t - s - ε)) (Ioo 0 (t - ε)) :=
        (hcont.continuousOn_Ioi.comp
          ((continuousOn_const.sub continuousOn_id).sub continuousOn_const)
          (fun _ hs ↦ Set.mem_Ioi.mpr (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2]))).congr
          fun _ _ ↦ rfl
      simpa only [S.realOperator_def] using (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)
        ).continuous.comp_aestronglyMeasurable
          ((hop.aestronglyMeasurable measurableSet_Ioo).prodMk
            ((hℱ_meas g hgℱ).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right
              (sub_lt_self t hε_pos).le) le_rfl)))
    have hv_bound : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - ε)),
        ‖S (Real.toNNReal (t - s - ε)) (g s)‖ ≤ (M' * C') * w_b s := by
      have hsub : Ioo 0 (t - ε) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le
      have hg_sub := ae_restrict_of_ae_restrict_of_subset hsub hg_le'
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
      dsimp only [w_b]; rw [indicator_of_mem (hsub hs), sub_self, Real.rpow_zero, Real.Gamma_one,
        div_one, one_mul]
      calc ‖S (Real.toNNReal (t - s - ε)) (g s)‖
          ≤ ‖S (Real.toNNReal (t - s - ε))‖ * ‖g s‖ := (S _).le_opNorm _
        _ ≤ M' * (C' * s ^ (β - 1)) :=
            mul_le_mul (hM'_fn _) hgs (norm_nonneg _) hM'_pos.le
        _ = M' * C' * s ^ (β - 1) := by ring
    have hv_int : IntegrableOn (fun s ↦ S (Real.toNNReal (t - s - ε)) (g s)) (Ioo 0 (t - ε)) :=
      ((hw_b_int.mono_set (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le)).const_mul
        (M' * C')).mono' hv_meas hv_bound
    have hv_mem : v ∈ Metric.closedBall 0 R_b := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖v‖ ≤ ∫ s in Ioo 0 (t - ε), (M' * C') * w_b s :=
            norm_integral_le_of_norm_le
              ((hw_b_int.mono_set (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le)).const_mul
                (M' * C')) hv_bound
        _ = (M' * C') * ∫ s in Ioo 0 (t - ε), w_b s := integral_const_mul _ _
        _ ≤ (M' * C') * ∫ s in Ioo 0 t, w_b s :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hw_b_int (ae_of_all _ hw_b_nn)
                (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le).eventuallySubset)
              hMC'_pos.le
        _ ≤ R_b := by rw [hw_b_eval]; dsimp [R_b]; ring_nf; linarith
    obtain ⟨z, hzF, hzv⟩ := mem_iUnion₂.mp (hF_cov (mem_image_of_mem _ hv_mem))
    refine mem_iUnion₂.mpr ⟨z, hzF, ?_⟩
    have hSeps_v : S.realOperator ε v = ∫ s in Ioo 0 (t - ε), rlPropagator S 1 (t - s) (g s) := by
      dsimp only [v]
      rw [← (S.realOperator ε).integral_comp_comm hv_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hts_nn : 0 ≤ t - s := by linarith [hs.2, hε_pos]
      have hdiff_nn : 0 ≤ t - s - ε := by linarith [hs.2]
      have hnn_eq : Real.toNNReal (t - s) = Real.toNNReal ε + Real.toNNReal (t - s - ε) := by
        rw [← Real.toNNReal_add hε_pos.le hdiff_nn, add_sub_cancel]
      rw [rlPropagator_one_eq S hts_nn, S.realOperator_def, hnn_eq, S.map_add,
        ContinuousLinearMap.comp_apply]
    have hrem :
        ‖(∫ s in Ioo 0 t, rlPropagator S 1 (t - s) (g s)) - S.realOperator ε v‖ < r / 3 := by
      rw [split_setIntegral_Ioo hts_eps.le (sub_le_self t hε_pos.le) hint_g, hSeps_v,
        add_sub_cancel_left]
      have hsub_r : Ioo (t - ε) t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hts_eps.le
      have hg_sub_r : ∀ᵐ s ∂volume.restrict (Ioo (t - ε) t), ‖g s‖ ≤ C' * s ^ (β - 1) :=
        ae_restrict_of_ae_restrict_of_subset hsub_r hg_le'
      have hpt_r : ∀ᵐ s ∂volume.restrict (Ioo (t - ε) t),
          ‖rlPropagator S 1 (t - s) (g s)‖ ≤ (M' * C') * w_b s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub_r] with s hs hgs
        dsimp only [w_b]; rw [indicator_of_mem (hsub_r hs), sub_self, Real.rpow_zero,
          Real.Gamma_one, div_one, one_mul]
        calc ‖rlPropagator S 1 (t - s) (g s)‖
            ≤ ‖rlPropagator S 1 (t - s)‖ * ‖g s‖ := (rlPropagator S 1 (t - s)).le_opNorm _
          _ ≤ (M' / Real.Gamma 1 * (t - s) ^ ((1 : ℝ) - 1)) * (C' * s ^ (β - 1)) :=
              mul_le_mul (norm_rlPropagator_le hM'_fn zero_lt_one le_rfl (sub_pos.mpr hs.2))
                hgs (norm_nonneg _)
                (mul_nonneg (div_nonneg hM'_pos.le (Real.Gamma_pos_of_pos zero_lt_one).le)
                  (Real.rpow_nonneg (sub_pos.mpr hs.2).le _))
          _ = M' * C' * s ^ (β - 1) := by
              rw [sub_self, Real.rpow_zero, Real.Gamma_one, div_one, mul_one]; ring
      calc ‖∫ s in Ioo (t - ε) t, rlPropagator S 1 (t - s) (g s)‖
          ≤ ∫ s in Ioo (t - ε) t, (M' * C') * w_b s :=
            norm_integral_le_of_norm_le
              ((hw_b_int.mono_set hsub_r).const_mul (M' * C')) hpt_r
        _ = (M' * C') * ∫ s in Ioo (t - ε) t, w_b s := integral_const_mul _ _
        _ < r / 3 := htail_s
    exact (dist_triangle _ (S.realOperator ε v) z).trans_lt
      (by rw [dist_eq_norm]; linarith [Metric.mem_ball.mp hzv])
  · let w_mw : ℝ → ℝ := fun θ ↦ if 0 < θ then α * (θ * mainardiWrightDensity α θ) else 0
    have hw_mw_meas : Measurable w_mw :=
      (measurable_const.mul
        (measurable_id.mul (measurable_mainardiWrightDensity hα0 hlt))).indicator
        measurableSet_Ioi
    have hw_mw_nn : ∀ θ : ℝ, 0 ≤ w_mw θ := fun θ ↦ by
      dsimp only [w_mw]; split_ifs with hθ
      · exact mul_nonneg hα0.le (mul_nonneg hθ.le (mainardiWrightDensity_nonneg α θ))
      · exact le_rfl
    have hw_mw_int0 : IntegrableOn (fun θ : ℝ ↦ α * (θ * mainardiWrightDensity α θ)) (Ioi 0) :=
      (integrableOn_id_mul_mainardiWrightDensity hα0 hlt).const_mul α
    have hw_mw_int : IntegrableOn w_mw (Ioi 0) :=
      hw_mw_int0.congr_fun
        (fun θ hθ ↦ by
          dsimp only [w_mw]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hθ) h).symm)
        measurableSet_Ioi
    let C_theta : ℝ := M' * C' * (∫ s in Ioo 0 t, w_b s) * Real.Gamma α + 1
    have hC_theta_pos : 0 < C_theta := by
      have : 0 ≤ M' * C' * (∫ s in Ioo 0 t, w_b s) * Real.Gamma α :=
        mul_nonneg (mul_nonneg hMC'_pos.le
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hw_b_nn _))
          (Real.Gamma_pos_of_pos hα0).le
      linarith
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_setIntegral_Ioc_inv hw_mw_int))
      (r / (3 * C_theta)) (by positivity)
    specialize hN₂ N₂ le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hw_mw_nn _)] at hN₂
    let δ : ℝ := (N₂ + 1 : ℝ)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    let η : ℝ := ε ^ α * δ
    have hη_pos : 0 < η := mul_pos (Real.rpow_pos_of_pos hε_pos α) hδ_pos
    have hc_eta : IsCompactOperator (S.realOperator η : X → X) :=
      (S.isImmediatelyCompact_iff_forall_pos.mp hcomp) η hη_pos
    have htb_eta : TotallyBounded ((S.realOperator η) '' Metric.closedBall 0 R_b) :=
      (hc_eta.isCompact_closure_image_closedBall R_b).totallyBounded.subset subset_closure
    obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp htb_eta (r / 3) (by positivity)
    refine ⟨F, hF_fin, ?_⟩
    let K_op : ℝ → X →L[ℝ] X := fun u ↦
      (⟨⟨fun x ↦ ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal (u ^ α * θ - η)) x,
        fun x y ↦ by
          have hadd : (fun θ : ℝ ↦ w_mw θ • S (Real.toNNReal (u ^ α * θ - η)) (x + y)) =
              (fun θ ↦ w_mw θ • S (Real.toNNReal (u ^ α * θ - η)) x) +
                (fun θ ↦ w_mw θ • S (Real.toNNReal (u ^ α * θ - η)) y) :=
            funext fun _ ↦ by rw [ContinuousLinearMap.map_add, smul_add]; rfl
          rw [hadd]
          exact integral_add
            (integrableOn_shifted_weight_smul_orbit hM'_fn hw_mw_meas hw_mw_nn
              (hw_mw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)) (u ^ α) η x)
            (integrableOn_shifted_weight_smul_orbit hM'_fn hw_mw_meas hw_mw_nn
              (hw_mw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)) (u ^ α) η y)⟩,
        fun c x ↦ by
          dsimp only [RingHom.id_apply]; rw [← integral_smul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            rw [ContinuousLinearMap.map_smul, smul_comm]⟩ : X →ₗ[ℝ] X).mkContinuous
        (M' * ∫ θ in Ioi δ, w_mw θ)
        (fun x ↦ by
          calc ‖∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal (u ^ α * θ - η)) x‖
              ≤ ∫ θ in Ioi δ, (M' * ‖x‖) * w_mw θ :=
                norm_integral_le_of_norm_le
                  ((hw_mw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)).const_mul (M' * ‖x‖))
                  (ae_restrict_of_forall_mem measurableSet_Ioi fun θ _ ↦ by
                    rw [norm_smul, Real.norm_of_nonneg (hw_mw_nn θ), mul_comm (M' * ‖x‖)]
                    exact mul_le_mul_of_nonneg_left
                      (((S _).le_opNorm x).trans
                        (mul_le_mul_of_nonneg_right (hM'_fn _) (norm_nonneg x)))
                      (hw_mw_nn θ))
            _ = M' * (∫ θ in Ioi δ, w_mw θ) * ‖x‖ := by rw [integral_const_mul]; ring)
    have hK_op_cont : ContinuousOn K_op (Ioi ε) :=
      continuousOn_integral_weight_smul_orbit hM'_fn hcont hw_mw_meas hw_mw_nn hδ_pos.le
        (hw_mw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)) hα0 hη_pos.le isOpen_Ioi
        (fun _ hu ↦ lt_trans hε_pos (mem_Ioi.mp hu))
        (fun u hu θ hθ ↦ by
          have hpow : ε ^ α < u ^ α := Real.rpow_lt_rpow hε_pos.le (mem_Ioi.mp hu) hα0
          have hmul : ε ^ α * δ < u ^ α * θ :=
            mul_lt_mul hpow hθ.le hδ_pos (Real.rpow_nonneg (lt_trans hε_pos (mem_Ioi.mp hu)).le α)
          dsimp [η]; linarith)
    have hw_mw_Ioi_delta : (∫ θ in Ioi δ, w_mw θ) ≤ (Real.Gamma α)⁻¹ := by
      calc (∫ θ in Ioi δ, w_mw θ) ≤ ∫ θ in Ioi (0 : ℝ), w_mw θ :=
            setIntegral_mono_set hw_mw_int (ae_of_all _ hw_mw_nn)
              (Ioi_subset_Ioi hδ_pos.le).eventuallySubset
        _ = α * ∫ θ in Ioi (0 : ℝ), θ * mainardiWrightDensity α θ := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ by
              dsimp only [w_mw]
              exact ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hθ) h
        _ = (Real.Gamma α)⁻¹ := alpha_mul_integral_id_mul_mainardiWrightDensity hα0 hlt
    rintro _ ⟨g, hgℱ, rfl⟩
    have hg_le' : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C' * s ^ (β - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hℱ_le g hgℱ] with s hs hgs
      exact hgs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg hs.1.le _))
    have hint_g := integrableOn_rlPropagator_smul_of_norm_le hS hcont hα0 hlt.le hβ ht
      (hℱ_meas g hgℱ) hg_le'
    let v : X := ∫ s in Ioo 0 (t - ε), (t - s) ^ (α - 1) • K_op (t - s) (g s)
    have hv_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1) • K_op (t - s) (g s))
        (volume.restrict (Ioo 0 (t - ε))) := by
      have hop : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (α - 1) • K_op (t - s)) (Ioo 0 (t - ε)) :=
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ hs ↦ Or.inl (by dsimp only [Pi.sub_apply, id_eq]; linarith [hs.2, hε_pos])).smul
          (hK_op_cont.comp (continuousOn_const.sub continuousOn_id)
            fun _ hs ↦ Set.mem_Ioi.mpr (by linarith [hs.2]))
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := X) (F := X)
        ).continuous.comp_aestronglyMeasurable
          ((hop.aestronglyMeasurable measurableSet_Ioo).prodMk
            ((hℱ_meas g hgℱ).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right
              (sub_lt_self t hε_pos).le) le_rfl)))
    have hv_bound : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - ε)),
        ‖(t - s) ^ (α - 1) • K_op (t - s) (g s)‖ ≤ (M' * C') * w_b s := by
      have hsub : Ioo 0 (t - ε) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le
      have hg_sub := ae_restrict_of_ae_restrict_of_subset hsub hg_le'
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
      have hts : 0 < t - s := by linarith [hs.2, hε_pos]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hts _).le]
      have hKop_le : ‖K_op (t - s) (g s)‖ ≤ (M' / Real.Gamma α) * (C' * s ^ (β - 1)) := by
        calc ‖K_op (t - s) (g s)‖
            ≤ ‖K_op (t - s)‖ * ‖g s‖ := (K_op (t - s)).le_opNorm _
          _ ≤ (M' * ∫ θ in Ioi δ, w_mw θ) * (C' * s ^ (β - 1)) :=
              mul_le_mul (LinearMap.mkContinuous_norm_le _
                (mul_nonneg hM'_pos.le
                  (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hw_mw_nn _)) _)
                hgs (norm_nonneg _)
                (mul_nonneg hM'_pos.le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hw_mw_nn _))
          _ ≤ (M' * (Real.Gamma α)⁻¹) * (C' * s ^ (β - 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_mw_Ioi_delta hM'_pos.le)
                (mul_nonneg hC'_pos.le (Real.rpow_nonneg hs.1.le _))
          _ = (M' / Real.Gamma α) * (C' * s ^ (β - 1)) := by rw [div_eq_mul_inv]
      calc (t - s) ^ (α - 1) * ‖K_op (t - s) (g s)‖
          ≤ (t - s) ^ (α - 1) * ((M' / Real.Gamma α) * (C' * s ^ (β - 1))) :=
            mul_le_mul_of_nonneg_left hKop_le (Real.rpow_pos_of_pos hts _).le
        _ = (M' * C') * w_b s := by dsimp [w_b]; rw [indicator_of_mem (hsub hs)]; ring
    have hv_int : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • K_op (t - s) (g s))
        (Ioo 0 (t - ε)) :=
      ((hw_b_int.mono_set (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le)).const_mul
        (M' * C')).mono' hv_meas hv_bound
    have hv_mem : v ∈ Metric.closedBall 0 R_b := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖v‖ ≤ ∫ s in Ioo 0 (t - ε), (M' * C') * w_b s :=
            norm_integral_le_of_norm_le
              ((hw_b_int.mono_set (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le)).const_mul
                (M' * C')) hv_bound
        _ = (M' * C') * ∫ s in Ioo 0 (t - ε), w_b s := integral_const_mul _ _
        _ ≤ (M' * C') * ∫ s in Ioo 0 t, w_b s :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hw_b_int (ae_of_all _ hw_b_nn)
                (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le).eventuallySubset)
              hMC'_pos.le
        _ ≤ R_b := by rw [hw_b_eval]; dsimp [R_b]; ring_nf; linarith
    obtain ⟨z, hzF, hzv⟩ := mem_iUnion₂.mp (hF_cov (mem_image_of_mem _ hv_mem))
    refine mem_iUnion₂.mpr ⟨z, hzF, ?_⟩
    have hSeta_step : ∀ s ∈ Ioo 0 (t - ε),
        S.realOperator η ((t - s) ^ (α - 1) • K_op (t - s) (g s)) =
          (t - s) ^ (α - 1) • ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s) := by
      intro s hs
      have hts_gt : ε < t - s := by linarith [hs.2]
      rw [ContinuousLinearMap.map_smul]; congr 1
      dsimp only [K_op, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hint_s := integrableOn_shifted_weight_smul_orbit hM'_fn hw_mw_meas hw_mw_nn
        (hw_mw_int.mono_set (Ioi_subset_Ioi hδ_pos.le)) ((t - s) ^ α) η (g s)
      rw [← (S.realOperator η).integral_comp_comm hint_s]
      refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
      have hdiff_nn : 0 ≤ (t - s) ^ α * θ - η := by
        have hpow : ε ^ α ≤ (t - s) ^ α := Real.rpow_le_rpow hε_pos.le hts_gt.le hα0.le
        dsimp [η]; exact sub_nonneg.mpr
          (mul_le_mul hpow (mem_Ioi.mp hθ).le hδ_pos.le
            (Real.rpow_nonneg (lt_trans hε_pos hts_gt).le α))
      have hnn_eq : Real.toNNReal ((t - s) ^ α * θ) =
          Real.toNNReal η + Real.toNNReal ((t - s) ^ α * θ - η) := by
        rw [← Real.toNNReal_add hη_pos.le hdiff_nn, add_sub_cancel]
      rw [ContinuousLinearMap.map_smul, S.realOperator_def, hnn_eq, S.map_add,
        ContinuousLinearMap.comp_apply]
    have hSeta_v : S.realOperator η v =
        ∫ s in Ioo 0 (t - ε),
          (t - s) ^ (α - 1) • ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s) := by
      dsimp only [v]
      rw [← (S.realOperator η).integral_comp_comm hv_int]
      exact setIntegral_congr_fun measurableSet_Ioo hSeta_step
    have hpt_split : ∀ s ∈ Ioo 0 (t - ε),
        rlPropagator S α (t - s) (g s) -
          (t - s) ^ (α - 1) • ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s) =
        (t - s) ^ (α - 1) • ∫ θ in Ioc 0 δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s) := by
      intro s hs
      have hts_pos : 0 < t - s := by linarith [hs.2, hε_pos]
      rw [rlPropagator_of_pos S hα0 hlt.le hts_pos, smul_apply,
        subordinatedKernel_apply_of_lt_one hS hα0 hlt hts_pos.le (g s)]
      have hint_all : IntegrableOn
          (fun θ : ℝ ↦ w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)) (Ioi 0) := by
        simpa only [sub_zero] using
          integrableOn_shifted_weight_smul_orbit hM'_fn hw_mw_meas hw_mw_nn hw_mw_int
            ((t - s) ^ α) 0 (g s)
      have heq_all : (α • ∫ θ in Ioi (0 : ℝ),
            (θ * mainardiWrightDensity α θ) • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)) =
          ∫ θ in Ioi (0 : ℝ), w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s) := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ ?_
        dsimp only [w_mw]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_Ioi.mp hθ) h, smul_smul]
      rw [heq_all, ← Ioc_union_Ioi_eq_Ioi hδ_pos.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hδ_pos.le)),
        smul_add, add_sub_cancel_right]
    have hrem_theta : ‖(∫ s in Ioo 0 (t - ε), rlPropagator S α (t - s) (g s)) -
        S.realOperator η v‖ < r / 3 := by
      have hint_sub1 : IntegrableOn (fun s ↦ rlPropagator S α (t - s) (g s)) (Ioo 0 (t - ε)) :=
        hint_g.mono_set (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le)
      have hint_sub2_0 : IntegrableOn
          (fun s ↦ S.realOperator η ((t - s) ^ (α - 1) • K_op (t - s) (g s)))
          (Ioo 0 (t - ε)) :=
        (S.realOperator η).integrable_comp hv_int
      have hint_sub2 : IntegrableOn
          (fun s ↦ (t - s) ^ (α - 1) •
            ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s))
          (Ioo 0 (t - ε)) :=
        hint_sub2_0.congr_fun hSeta_step measurableSet_Ioo
      rw [hSeta_v, ← integral_sub hint_sub1 hint_sub2]
      let J_δ : ℝ := ∫ θ in Ioc 0 δ, w_mw θ
      have hJδ_nn : 0 ≤ J_δ := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hw_mw_nn _
      have hsub_t : Ioo 0 (t - ε) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le
      have hg_sub_t := ae_restrict_of_ae_restrict_of_subset hsub_t hg_le'
      have hpt_t : ∀ᵐ s ∂volume.restrict (Ioo 0 (t - ε)),
          ‖rlPropagator S α (t - s) (g s) -
            (t - s) ^ (α - 1) •
              ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)‖ ≤
          (M' * C' * Real.Gamma α * J_δ) * w_b s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub_t] with s hs hgs
        rw [hpt_split s hs]
        have hts : 0 < t - s := by linarith [hs.2, hε_pos]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hts _).le]
        have h_inner :
            ‖∫ θ in Ioc 0 δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)‖ ≤
            (M' * ‖g s‖) * J_δ := by
          calc ‖∫ θ in Ioc 0 δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)‖
              ≤ ∫ θ in Ioc 0 δ, (M' * ‖g s‖) * w_mw θ :=
                norm_integral_le_of_norm_le
                  ((hw_mw_int.mono_set Ioc_subset_Ioi_self).const_mul (M' * ‖g s‖))
                  (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by
                    rw [norm_smul, Real.norm_of_nonneg (hw_mw_nn θ), mul_comm (M' * ‖g s‖)]
                    exact mul_le_mul_of_nonneg_left
                      (((S _).le_opNorm _).trans
                        (mul_le_mul_of_nonneg_right (hM'_fn _) (norm_nonneg _)))
                      (hw_mw_nn θ))
            _ = (M' * ‖g s‖) * J_δ := integral_const_mul _ _
        calc (t - s) ^ (α - 1) *
                ‖∫ θ in Ioc 0 δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s)‖
            ≤ (t - s) ^ (α - 1) * ((M' * (C' * s ^ (β - 1))) * J_δ) :=
              mul_le_mul_of_nonneg_left
                (h_inner.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hgs hM'_pos.le) hJδ_nn))
                (Real.rpow_pos_of_pos hts _).le
          _ = (M' * C' * Real.Gamma α * J_δ) * w_b s := by
              dsimp only [w_b]
              rw [indicator_of_mem (hsub_t hs)]
              field_simp [(Real.Gamma_pos_of_pos hα0).ne']
      calc ‖∫ s in Ioo 0 (t - ε), (rlPropagator S α (t - s) (g s) -
              (t - s) ^ (α - 1) •
                ∫ θ in Ioi δ, w_mw θ • S (Real.toNNReal ((t - s) ^ α * θ)) (g s))‖
          ≤ ∫ s in Ioo 0 (t - ε), (M' * C' * Real.Gamma α * J_δ) * w_b s :=
            norm_integral_le_of_norm_le
              ((hw_b_int.mono_set hsub_t).const_mul (M' * C' * Real.Gamma α * J_δ)) hpt_t
        _ = (M' * C' * Real.Gamma α * J_δ) * ∫ s in Ioo 0 (t - ε), w_b s := integral_const_mul _ _
        _ ≤ C_theta * J_δ := by
            have h1 : (∫ s in Ioo 0 (t - ε), w_b s) ≤ ∫ s in Ioo 0 t, w_b s :=
              setIntegral_mono_set hw_b_int (ae_of_all _ hw_b_nn)
                (Ioo_subset_Ioo_right (sub_lt_self t hε_pos).le).eventuallySubset
            have hnonneg : 0 ≤ M' * C' * Real.Gamma α * J_δ := by
              have : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
              positivity
            calc (M' * C' * Real.Gamma α * J_δ) * ∫ s in Ioo 0 (t - ε), w_b s
                ≤ (M' * C' * (∫ s in Ioo 0 t, w_b s) * Real.Gamma α) * J_δ := by
                  calc (M' * C' * Real.Gamma α * J_δ) * ∫ s in Ioo 0 (t - ε), w_b s
                      ≤ (M' * C' * Real.Gamma α * J_δ) * ∫ s in Ioo 0 t, w_b s :=
                        mul_le_mul_of_nonneg_left h1 hnonneg
                    _ = (M' * C' * (∫ s in Ioo 0 t, w_b s) * Real.Gamma α) * J_δ := by ring
              _ ≤ C_theta * J_δ :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hJδ_nn
        _ < C_theta * (r / (3 * C_theta)) := mul_lt_mul_of_pos_left hN₂ hC_theta_pos
        _ = r / 3 := by field_simp [hC_theta_pos.ne']
    have hrem_s : ‖∫ s in Ioo (t - ε) t, rlPropagator S α (t - s) (g s)‖ < r / 3 := by
      have hsub_s : Ioo (t - ε) t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hts_eps.le
      have hg_sub_s := ae_restrict_of_ae_restrict_of_subset hsub_s hg_le'
      have hpt_s : ∀ᵐ s ∂volume.restrict (Ioo (t - ε) t),
          ‖rlPropagator S α (t - s) (g s)‖ ≤ (M' * C') * w_b s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub_s] with s hs hgs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hnonneg : 0 ≤ M' / Real.Gamma α * (t - s) ^ (α - 1) :=
          mul_nonneg (div_nonneg hM'_pos.le (Real.Gamma_pos_of_pos hα0).le)
            (Real.rpow_pos_of_pos hts _).le
        calc ‖rlPropagator S α (t - s) (g s)‖
            ≤ ‖rlPropagator S α (t - s)‖ * ‖g s‖ := (rlPropagator S α (t - s)).le_opNorm _
          _ ≤ (M' / Real.Gamma α * (t - s) ^ (α - 1)) * (C' * s ^ (β - 1)) :=
              mul_le_mul (norm_rlPropagator_le hM'_fn hα0 hlt.le hts) hgs
                (norm_nonneg _) hnonneg
          _ = (M' * C') * w_b s := by
              dsimp only [w_b]; rw [indicator_of_mem (hsub_s hs)]; ring
      calc ‖∫ s in Ioo (t - ε) t, rlPropagator S α (t - s) (g s)‖
          ≤ ∫ s in Ioo (t - ε) t, (M' * C') * w_b s :=
            norm_integral_le_of_norm_le ((hw_b_int.mono_set hsub_s).const_mul (M' * C')) hpt_s
        _ = (M' * C') * ∫ s in Ioo (t - ε) t, w_b s := integral_const_mul _ _
        _ < r / 3 := htail_s
    have htot_diff : (∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)) - S.realOperator η v =
        ((∫ s in Ioo 0 (t - ε), rlPropagator S α (t - s) (g s)) - S.realOperator η v) +
          ∫ s in Ioo (t - ε) t, rlPropagator S α (t - s) (g s) := by
      rw [split_setIntegral_Ioo hts_eps.le (sub_le_self t hε_pos.le) hint_g]; abel
    have h1 : ‖(∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)) - S.realOperator η v‖ <
        2 * r / 3 := by
      rw [htot_diff]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact (dist_triangle _ (S.realOperator η v) z).trans_lt
      (by rw [dist_eq_norm]; linarith [Metric.mem_ball.mp hzv])

/-- Compact closure of the fixed-time power-weighted fractional Duhamel image in the Banach space
$X$. -/
theorem isCompact_closure_rlDuhamel_image {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α β C t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hC : 0 ≤ C) (ht : 0 < t)
    (ℱ : Set (ℝ → X))
    (hℱ_meas : ∀ g ∈ ℱ, AEStronglyMeasurable g (volume.restrict (Ioo 0 t)))
    (hℱ_le : ∀ g ∈ ℱ, ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C * s ^ (β - 1)) :
    IsCompact (closure
      {x : X | ∃ g ∈ ℱ, x = ∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)}) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_rlDuhamel_image hS hcomp hα0 hα1 hβ hC ht ℱ hℱ_meas hℱ_le).closure,
      isClosed_closure.isComplete⟩

/-- Joint space-time power-weighted fractional Duhamel compactness on $[0, T]$: when
$\alpha + \beta - 1 > 0$, the joint image set
$\{\int_{(0, t)} \mathcal{P}_\alpha(t - s) g(s)\,\mathrm{d}s : g \in \mathcal{F},\, t \in [0, T]\}$
is totally bounded in $X$. -/
theorem totallyBounded_rlDuhamel_image_Icc {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α β C T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ℱ : Set (ℝ → X))
    (hℱ_meas : ∀ g ∈ ℱ, AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hℱ_le : ∀ g ∈ ℱ, ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖g s‖ ≤ C * s ^ (β - 1)) :
    TotallyBounded
      {x : X | ∃ g ∈ ℱ, ∃ t ∈ Icc 0 T, x = ∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)} := by
  classical
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine (finite_singleton (0 : X)).totallyBounded.subset ?_
    rintro _ ⟨_, _, t, ht, rfl⟩
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  · obtain ⟨M, hM⟩ := isUniformlyBounded_iff.mp hS
    have hcont : S.IsImmediatelyNormContinuous := hcomp.isImmediatelyNormContinuous
    let M' : ℝ := M + 1
    let C' : ℝ := C + 1
    have hM'_pos : 0 < M' := by linarith [(norm_nonneg (S 0)).trans (hM 0)]
    have hC'_pos : 0 < C' := by linarith
    have hM'_fn : ∀ s : ℝ≥0, ‖S s‖ ≤ M' := fun s ↦
      (hM s).trans (le_add_of_nonneg_right zero_le_one)
    let E : (ℝ → X) → ℝ → X := fun g t ↦ ∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)
    have hE_norm : ∀ g ∈ ℱ, ∀ t ∈ Ioc 0 T,
        ‖E g t‖ ≤ (M' * C' * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) := by
      intro g hgℱ t ht
      have hg_m := (hℱ_meas g hgℱ).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl)
      have hg_l : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖g s‖ ≤ C' * s ^ (β - 1) := by
        have hsub := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (hℱ_le g hgℱ)
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hsub] with s hs hgs
        exact hgs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (Real.rpow_nonneg hs.1.le _))
      exact norm_integral_rlPropagator_smul_le hM'_fn hcont hα0 hα1 hβ hC'_pos.le ht.1 hg_m hg_l
    have hE_equi : ∀ ε > 0, ∃ δ > 0, ∀ g ∈ ℱ, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        dist t₁ t₂ < δ → dist (E g t₁) (E g t₂) < ε := by
      intro ε hε
      let B_0 : ℝ := M' * C' * Real.Gamma β / Real.Gamma (α + β) + 1
      have hc0 : ContinuousAt (fun t : ℝ ↦ B_0 * t ^ (α + β - 1)) 0 :=
        continuousAt_const.mul (Real.continuous_rpow_const (by linarith)).continuousAt
      obtain ⟨δ_0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp hc0 (ε / 4) (by positivity)
      let t_star : ℝ := min (T / 2) (δ_0 / 3)
      have ht_star_pos : 0 < t_star := lt_min (half_pos hT_pos) (by positivity)
      let K_β : ℝ := max ((t_star / 2) ^ (β - 1)) (T ^ (β - 1)) + 1
      have hKβ_ge : ∀ s ∈ Icc (t_star / 2) T, s ^ (β - 1) ≤ K_β := by
        intro s hs
        rcases le_or_gt 1 β with hβ1 | hβ1
        · calc s ^ (β - 1) ≤ T ^ (β - 1) :=
                Real.rpow_le_rpow (by linarith [hs.1]) hs.2 (by linarith)
            _ ≤ K_β := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
        · calc s ^ (β - 1) ≤ (t_star / 2) ^ (β - 1) :=
                Real.rpow_le_rpow_of_nonpos (half_pos ht_star_pos) hs.1 (by linarith)
            _ ≤ K_β := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
      let K_1 : ℝ := (M' * C' * K_β) / Real.Gamma (α + 1) + 1
      have hc1 : ContinuousAt (fun u : ℝ ↦ K_1 * u ^ α) 0 :=
        continuousAt_const.mul (Real.continuous_rpow_const hα0.le).continuousAt
      obtain ⟨δ_1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp hc1 (ε / 8) (by positivity)
      let η : ℝ := min (t_star / 2) (δ_1 / 2)
      have hη_pos : 0 < η := lt_min (half_pos ht_star_pos) (half_pos hδ1_pos)
      have huc_P : UniformContinuousOn (rlPropagator S α) (Icc η T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          ((isImmediatelyNormContinuous_rlPropagator hS hcont hα0 hα1).mono
            fun _ hu ↦ lt_of_lt_of_le hη_pos hu.1)
      let B_g : ℝ := C' * (T ^ β / β) + 1
      have hBg_pos : 0 < B_g := by positivity
      obtain ⟨δ_2, hδ2_pos, hδ2⟩ := Metric.uniformContinuousOn_iff.mp huc_P (ε / (4 * B_g))
        (by positivity)
      let δ : ℝ := min t_star (min δ_1 δ_2)
      have hδ_pos : 0 < δ := lt_min ht_star_pos (lt_min hδ1_pos hδ2_pos)
      have horder : ∀ g ∈ ℱ, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
          t₁ ≤ t₂ → t₂ - t₁ < δ → dist (E g t₁) (E g t₂) < ε := by
        intro g hgℱ t₁ ht₁ t₂ ht₂ ht₁₂ hdiff
        rcases le_or_gt t₂ (2 * t_star) with hsmall | hlarge
        · have hbnd : ∀ t ∈ Icc 0 T, t ≤ 2 * t_star → ‖E g t‖ < ε / 4 := by
            intro t ht ht_sm
            rcases ht.1.eq_or_lt with rfl | ht_pos
            · dsimp [E]; simp [hε]
            · have hdist0 : dist t 0 < δ_0 := by
                rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
                linarith [min_le_right (T / 2) (δ_0 / 3)]
              have h0 := hδ0 hdist0
              rw [Real.dist_eq, Real.zero_rpow (by linarith), mul_zero, sub_zero,
                abs_of_nonneg (by positivity)] at h0
              calc ‖E g t‖ ≤ (M' * C' * Real.Gamma β / Real.Gamma (α + β)) * t ^ (α + β - 1) :=
                    hE_norm g hgℱ t ⟨ht_pos, ht.2⟩
                _ ≤ B_0 * t ^ (α + β - 1) :=
                    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                      (Real.rpow_nonneg ht_pos.le _)
                _ < ε / 4 := h0
          rw [dist_eq_norm]
          calc ‖E g t₁ - E g t₂‖ ≤ ‖E g t₁‖ + ‖E g t₂‖ := norm_sub_le _ _
            _ < ε / 4 + ε / 4 := add_lt_add (hbnd t₁ ht₁ (ht₁₂.trans hsmall)) (hbnd t₂ ht₂ hsmall)
            _ < ε := by linarith
        · have ht₁_gt : t_star < t₁ := by
            have : t₂ - t₁ < t_star := lt_of_lt_of_le hdiff (min_le_left _ _)
            linarith
          have ht₁_pos : 0 < t₁ := lt_trans ht_star_pos ht₁_gt
          have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos ht₁₂
          have hg_le_T : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖g s‖ ≤ C' * s ^ (β - 1) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo, hℱ_le g hgℱ] with s hs hgs
            exact hgs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
              (Real.rpow_nonneg hs.1.le _))
          have hint₁ : IntegrableOn (fun s ↦ rlPropagator S α (t₁ - s) (g s)) (Ioo 0 t₁) :=
            integrableOn_rlPropagator_smul_of_norm_le hS hcont hα0 hα1 hβ ht₁_pos
              ((hℱ_meas g hgℱ).mono_measure
                (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁.2) le_rfl))
              (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₁.2) hg_le_T)
          have hint₂ : IntegrableOn (fun s ↦ rlPropagator S α (t₂ - s) (g s)) (Ioo 0 t₂) :=
            integrableOn_rlPropagator_smul_of_norm_le hS hcont hα0 hα1 hβ ht₂_pos
              ((hℱ_meas g hgℱ).mono_measure
                (Measure.restrict_mono (Ioo_subset_Ioo_right ht₂.2) le_rfl))
              (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht₂.2) hg_le_T)
          have hpieceA : ‖∫ s in Ioo t₁ t₂, rlPropagator S α (t₂ - s) (g s)‖ < ε / 4 := by
            rcases ht₁₂.eq_or_lt with rfl | ht₁₂_lt
            · simp [hε]
            · have hsub_T : Ioo t₁ t₂ ⊆ Ioo 0 T := fun _ hs ↦
                ⟨lt_trans ht₁_pos hs.1, lt_of_lt_of_le hs.2 ht₂.2⟩
              have hdist_d1 : dist (t₂ - t₁) 0 < δ_1 := by
                rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht₁₂_lt)]
                exact lt_of_lt_of_le hdiff ((min_le_right _ _).trans (min_le_left _ _))
              have h1 := hδ1 hdist_d1
              rw [Real.dist_eq, Real.zero_rpow hα0.ne', mul_zero, sub_zero,
                abs_of_nonneg (by positivity)] at h1
              calc ‖∫ s in Ioo t₁ t₂, rlPropagator S α (t₂ - s) (g s)‖
                  ≤ ∫ s in Ioo t₁ t₂, (M' * C' * K_β / Real.Gamma α) * (t₂ - s) ^ (α - 1) :=
                    norm_integral_le_of_norm_le ((integrableOn_sub_rpow_Ioo hα0 ht₁₂).const_mul _)
                      (by
                        have hg_sub := ae_restrict_of_ae_restrict_of_subset hsub_T hg_le_T
                        filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
                        have hs_mem : s ∈ Icc (t_star / 2) T :=
                          ⟨by linarith [hs.1], hs.2.le.trans ht₂.2⟩
                        have hnonneg : 0 ≤ M' / Real.Gamma α * (t₂ - s) ^ (α - 1) :=
                          mul_nonneg (div_nonneg hM'_pos.le (Real.Gamma_pos_of_pos hα0).le)
                            (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
                        calc ‖rlPropagator S α (t₂ - s) (g s)‖
                            ≤ ‖rlPropagator S α (t₂ - s)‖ * ‖g s‖ :=
                              (rlPropagator S α (t₂ - s)).le_opNorm _
                          _ ≤ (M' / Real.Gamma α * (t₂ - s) ^ (α - 1)) * (C' * K_β) :=
                              mul_le_mul (norm_rlPropagator_le hM'_fn hα0 hα1 (sub_pos.mpr hs.2))
                                (hgs.trans (mul_le_mul_of_nonneg_left (hKβ_ge s hs_mem)
                                  hC'_pos.le))
                                (norm_nonneg _) hnonneg
                          _ = (M' * C' * K_β / Real.Gamma α) * (t₂ - s) ^ (α - 1) := by ring)
                _ = (M' * C' * K_β / Real.Gamma α) * ∫ s in Ioo t₁ t₂, (t₂ - s) ^ (α - 1) :=
                    integral_const_mul _ _
                _ = ((M' * C' * K_β) / Real.Gamma (α + 1)) * (t₂ - t₁) ^ α := by
                    rw [setIntegral_sub_rpow_Ioo hα0 ht₁₂, Real.Gamma_add_one hα0.ne']; ring
                _ ≤ K_1 * (t₂ - t₁) ^ α :=
                    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                      (Real.rpow_nonneg (sub_nonneg.mpr ht₁₂) α)
                _ < ε / 8 := h1
                _ < ε / 4 := by linarith
          have ht₁_sub_η_pos : 0 < t₁ - η := by
            linarith [min_le_left (t_star / 2) (δ_1 / 2)]
          have hpieceB : ‖∫ s in Ioo (t₁ - η) t₁, (rlPropagator S α (t₂ - s) (g s) -
              rlPropagator S α (t₁ - s) (g s))‖ < ε / 4 := by
            have hsub_T : Ioo (t₁ - η) t₁ ⊆ Ioo 0 T := fun _ hs ↦
              ⟨lt_trans ht₁_sub_η_pos hs.1, lt_of_lt_of_le hs.2 ht₁.2⟩
            have hdist_η : dist η 0 < δ_1 := by
              rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
              linarith [min_le_right (t_star / 2) (δ_1 / 2)]
            have h1 := hδ1 hdist_η
            rw [Real.dist_eq, Real.zero_rpow hα0.ne', mul_zero, sub_zero,
              abs_of_nonneg (by positivity)] at h1
            calc ‖∫ s in Ioo (t₁ - η) t₁, (rlPropagator S α (t₂ - s) (g s) -
                    rlPropagator S α (t₁ - s) (g s))‖
                ≤ ∫ s in Ioo (t₁ - η) t₁,
                    (2 * M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) :=
                  norm_integral_le_of_norm_le
                    ((integrableOn_sub_rpow_Ioo hα0 (sub_le_self t₁ hη_pos.le)).const_mul _)
                    (by
                      have hg_sub := ae_restrict_of_ae_restrict_of_subset hsub_T hg_le_T
                      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
                      have hts₁ : 0 < t₁ - s := sub_pos.mpr hs.2
                      have hts₂ : 0 < t₂ - s := lt_of_lt_of_le hts₁ (by linarith)
                      have hrpow_le : (t₂ - s) ^ (α - 1) ≤ (t₁ - s) ^ (α - 1) :=
                        Real.rpow_le_rpow_of_nonpos hts₁ (by linarith) (by linarith)
                      have hs_mem : s ∈ Icc (t_star / 2) T :=
                        ⟨by linarith [hs.1, min_le_left (t_star / 2) (δ_1 / 2)],
                          hs.2.le.trans ht₁.2⟩
                      have hg_b : ‖g s‖ ≤ C' * K_β :=
                        hgs.trans (mul_le_mul_of_nonneg_left (hKβ_ge s hs_mem) hC'_pos.le)
                      have hb1 : ‖rlPropagator S α (t₁ - s) (g s)‖ ≤
                          (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) := by
                        calc ‖rlPropagator S α (t₁ - s) (g s)‖
                            ≤ ‖rlPropagator S α (t₁ - s)‖ * ‖g s‖ :=
                              (rlPropagator S α (t₁ - s)).le_opNorm _
                          _ ≤ (M' / Real.Gamma α * (t₁ - s) ^ (α - 1)) * (C' * K_β) :=
                              mul_le_mul (norm_rlPropagator_le hM'_fn hα0 hα1 hts₁) hg_b
                                (norm_nonneg _) (by positivity)
                          _ = (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) := by ring
                      have hb2 : ‖rlPropagator S α (t₂ - s) (g s)‖ ≤
                          (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) := by
                        calc ‖rlPropagator S α (t₂ - s) (g s)‖
                            ≤ ‖rlPropagator S α (t₂ - s)‖ * ‖g s‖ :=
                              (rlPropagator S α (t₂ - s)).le_opNorm _
                          _ ≤ (M' / Real.Gamma α * (t₂ - s) ^ (α - 1)) * (C' * K_β) :=
                              mul_le_mul (norm_rlPropagator_le hM'_fn hα0 hα1 hts₂) hg_b
                                (norm_nonneg _) (by positivity)
                          _ ≤ (M' / Real.Gamma α * (t₁ - s) ^ (α - 1)) * (C' * K_β) := by
                              gcongr
                          _ = (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) := by ring
                      calc ‖rlPropagator S α (t₂ - s) (g s) - rlPropagator S α (t₁ - s) (g s)‖
                          ≤ ‖rlPropagator S α (t₂ - s) (g s)‖ +
                              ‖rlPropagator S α (t₁ - s) (g s)‖ := norm_sub_le _ _
                        _ ≤ (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) +
                              (M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) :=
                            add_le_add hb2 hb1
                        _ = (2 * M' * C' * K_β / Real.Gamma α) * (t₁ - s) ^ (α - 1) := by ring)
              _ = (2 * M' * C' * K_β / Real.Gamma α) * ∫ s in Ioo (t₁ - η) t₁, (t₁ - s) ^ (α - 1) :=
                  integral_const_mul _ _
              _ = 2 * (((M' * C' * K_β) / Real.Gamma (α + 1)) * η ^ α) := by
                  rw [setIntegral_sub_rpow_Ioo hα0 (sub_le_self t₁ hη_pos.le),
                    sub_sub_cancel, Real.Gamma_add_one hα0.ne']; ring
              _ ≤ 2 * (K_1 * η ^ α) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                      (Real.rpow_nonneg hη_pos.le α)) zero_le_two
              _ < 2 * (ε / 8) := by linarith
              _ = ε / 4 := by ring
          have hpieceC : ‖∫ s in Ioo 0 (t₁ - η), (rlPropagator S α (t₂ - s) (g s) -
              rlPropagator S α (t₁ - s) (g s))‖ < ε / 4 := by
            have hsub_T : Ioo 0 (t₁ - η) ⊆ Ioo 0 T :=
              Ioo_subset_Ioo_right (by linarith [ht₁.2, hη_pos])
            let w_sβ : ℝ → ℝ := (Ioo 0 T).indicator fun s : ℝ ↦ s ^ (β - 1)
            have hw_sβ_nn : ∀ s : ℝ, 0 ≤ w_sβ s := fun s ↦ by
              dsimp only [w_sβ]; rw [indicator]; split_ifs with hs
              · exact Real.rpow_nonneg hs.1.le _
              · exact le_rfl
            have hint_sβ0 : IntegrableOn (fun s : ℝ ↦ s ^ (β - 1)) (Ioo 0 T) :=
              integrableOn_rpow_Ioo_zero hβ hT_pos.le
            have hint_sβ : IntegrableOn w_sβ (Ioo 0 T) :=
              hint_sβ0.congr_fun
                (fun s hs ↦ by dsimp only [w_sβ]; rw [indicator_of_mem hs]) measurableSet_Ioo
            calc ‖∫ s in Ioo 0 (t₁ - η), (rlPropagator S α (t₂ - s) (g s) -
                    rlPropagator S α (t₁ - s) (g s))‖
                ≤ ∫ s in Ioo 0 (t₁ - η), ((ε / (4 * B_g)) * C') * w_sβ s :=
                  norm_integral_le_of_norm_le ((hint_sβ.mono_set hsub_T).const_mul _)
                    (by
                      have hg_sub := ae_restrict_of_ae_restrict_of_subset hsub_T hg_le_T
                      filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_sub] with s hs hgs
                      dsimp only [w_sβ]
                      rw [indicator_of_mem (hsub_T hs)]
                      have hu₁ : t₁ - s ∈ Icc η T :=
                        ⟨by linarith [hs.2], by linarith [hs.1, ht₁.2]⟩
                      have hu₂ : t₂ - s ∈ Icc η T :=
                        ⟨by linarith [hs.2, ht₁₂], by linarith [hs.1, ht₂.2]⟩
                      have hdist_u : dist (t₂ - s) (t₁ - s) < δ_2 := by
                        rw [Real.dist_eq, show (t₂ - s) - (t₁ - s) = t₂ - t₁ by ring,
                          abs_of_nonneg (sub_nonneg.mpr ht₁₂)]
                        exact lt_of_lt_of_le hdiff
                          ((min_le_right _ _).trans (min_le_right _ _))
                      have hop := hδ2 _ hu₂ _ hu₁ hdist_u
                      rw [dist_eq_norm] at hop
                      rw [← sub_apply]
                      calc ‖(rlPropagator S α (t₂ - s) - rlPropagator S α (t₁ - s)) (g s)‖
                          ≤ ‖rlPropagator S α (t₂ - s) - rlPropagator S α (t₁ - s)‖ * ‖g s‖ :=
                            (rlPropagator S α (t₂ - s) - rlPropagator S α (t₁ - s)).le_opNorm _
                        _ ≤ (ε / (4 * B_g)) * (C' * s ^ (β - 1)) :=
                            mul_le_mul hop.le hgs (norm_nonneg _) (by positivity)
                        _ = ((ε / (4 * B_g)) * C') * s ^ (β - 1) := by ring)
              _ = ((ε / (4 * B_g)) * C') * ∫ s in Ioo 0 (t₁ - η), w_sβ s :=
                  integral_const_mul _ _
              _ ≤ ((ε / (4 * B_g)) * C') * ∫ s in Ioo 0 T, w_sβ s := by
                  gcongr
                  exact ae_of_all _ hw_sβ_nn
              _ = (ε / (4 * B_g)) * (C' * (T ^ β / β)) := by
                  have heq : (∫ s in Ioo 0 T, w_sβ s) = ∫ s in Ioo 0 T, s ^ (β - 1) :=
                    setIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ indicator_of_mem hs _
                  rw [heq, setIntegral_rpow_Ioo_zero hβ hT_pos.le]; ring
              _ < (ε / (4 * B_g)) * B_g := by
                  gcongr
                  exact lt_add_of_pos_right _ zero_lt_one
              _ = ε / 4 := by field_simp [hBg_pos.ne']
          have hdiff_eq : E g t₂ - E g t₁ =
              ((∫ s in Ioo 0 (t₁ - η), (rlPropagator S α (t₂ - s) (g s) -
                rlPropagator S α (t₁ - s) (g s))) +
              ∫ s in Ioo (t₁ - η) t₁, (rlPropagator S α (t₂ - s) (g s) -
                rlPropagator S α (t₁ - s) (g s))) +
              ∫ s in Ioo t₁ t₂, rlPropagator S α (t₂ - s) (g s) := by
            have hsp1 := split_setIntegral_Ioo ht₁_pos.le ht₁₂ hint₂
            have hsp2 : (∫ s in Ioo 0 t₁, (rlPropagator S α (t₂ - s) (g s) -
                  rlPropagator S α (t₁ - s) (g s))) =
                (∫ s in Ioo 0 (t₁ - η), (rlPropagator S α (t₂ - s) (g s) -
                  rlPropagator S α (t₁ - s) (g s))) +
                ∫ s in Ioo (t₁ - η) t₁, (rlPropagator S α (t₂ - s) (g s) -
                  rlPropagator S α (t₁ - s) (g s)) :=
              split_setIntegral_Ioo ht₁_sub_η_pos.le (sub_le_self t₁ hη_pos.le)
                ((hint₂.mono_set (Ioo_subset_Ioo_right ht₁₂)).sub hint₁)
            dsimp only [E]
            rw [hsp1, add_sub_right_comm, ← integral_sub
              (hint₂.mono_set (Ioo_subset_Ioo_right ht₁₂)) hint₁, hsp2]
          rw [dist_eq_norm, norm_sub_rev, hdiff_eq]
          exact (norm_add_le _ _).trans_lt (add_lt_add
            ((norm_add_le _ _).trans_lt (add_lt_add hpieceC hpieceB)) hpieceA) |>.trans_le
            (by linarith)
      refine ⟨δ, hδ_pos, fun g hgℱ t₁ ht₁ t₂ ht₂ hdist ↦ ?_⟩
      rcases le_total t₁ t₂ with hle | hle
      · refine horder g hgℱ t₁ ht₁ t₂ ht₂ hle ?_
        rwa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hdist
      · rw [dist_comm]
        refine horder g hgℱ t₂ ht₂ t₁ ht₁ hle ?_
        rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
    rw [Metric.totallyBounded_iff]
    intro r hr
    obtain ⟨δ, hδ_pos, hδ_equi⟩ := hE_equi (r / 2) (half_pos hr)
    obtain ⟨G₀, hG₀_fin, hG₀_cov⟩ :=
      Metric.totallyBounded_iff.mp (isCompact_Icc (a := (0 : ℝ)) (b := T)).totallyBounded
        (δ / 2) (half_pos hδ_pos)
    let G_act : Set ℝ := {τ₀ ∈ G₀ | (Icc 0 T ∩ Metric.ball τ₀ (δ / 2)).Nonempty}
    have hG_act_fin : G_act.Finite := hG₀_fin.subset fun _ h ↦ h.1
    let pick : ℝ → ℝ := fun τ₀ ↦
      if h : (Icc 0 T ∩ Metric.ball τ₀ (δ / 2)).Nonempty then h.choose else 0
    have hpick_mem : ∀ τ₀ ∈ G_act, pick τ₀ ∈ Icc 0 T ∩ Metric.ball τ₀ (δ / 2) := by
      intro τ₀ hτ₀; dsimp only [pick]; split_ifs with hne
      · exact hne.choose_spec
      · exact absurd hτ₀.2 hne
    let G : Set ℝ := pick '' G_act
    have hG_fin : G.Finite := hG_act_fin.image pick
    have hG_sub : G ⊆ Icc 0 T := by
      rintro _ ⟨τ₀, hτ₀, rfl⟩; exact (hpick_mem τ₀ hτ₀).1
    have hG_cov : Icc 0 T ⊆ ⋃ τ ∈ G, Metric.ball τ δ := by
      intro t ht
      obtain ⟨τ₀, hτ₀G, htτ₀⟩ := mem_iUnion₂.mp (hG₀_cov ht)
      have hne : (Icc 0 T ∩ Metric.ball τ₀ (δ / 2)).Nonempty := ⟨t, ht, htτ₀⟩
      refine mem_iUnion₂.mpr ⟨pick τ₀, ⟨τ₀, ⟨hτ₀G, hne⟩, rfl⟩, ?_⟩
      have hp := (hpick_mem τ₀ ⟨hτ₀G, hne⟩).2
      rw [Metric.mem_ball] at htτ₀ hp ⊢
      exact (dist_triangle t τ₀ (pick τ₀)).trans_lt (by rw [dist_comm τ₀ (pick τ₀)]; linarith)
    have hslice_tb : ∀ τ ∈ G, TotallyBounded {x : X | ∃ g ∈ ℱ, x = E g τ} := by
      intro τ hτ
      have hτ_cc : τ ∈ Icc 0 T := hG_sub hτ
      rcases hτ_cc.1.eq_or_lt with rfl | hτ_pos
      · refine (finite_singleton (0 : X)).totallyBounded.subset ?_
        rintro _ ⟨_, _, rfl⟩; dsimp [E]; simp
      · exact totallyBounded_rlDuhamel_image hS hcomp hα0 hα1 hβ hC hτ_pos ℱ
          (fun g hgℱ ↦ (hℱ_meas g hgℱ).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right hτ_cc.2) le_rfl))
          (fun g hgℱ ↦ ae_restrict_of_ae_restrict_of_subset
            (Ioo_subset_Ioo_right hτ_cc.2) (hℱ_le g hgℱ))
    have hunion_tb : TotallyBounded (⋃ τ ∈ G, {x : X | ∃ g ∈ ℱ, x = E g τ}) := by
      rw [totallyBounded_biUnion hG_fin]; exact hslice_tb
    obtain ⟨F, hF_fin, hF_cov⟩ := Metric.totallyBounded_iff.mp hunion_tb (r / 2) (half_pos hr)
    refine ⟨F, hF_fin, ?_⟩
    rintro _ ⟨g, hgℱ, t, ht, rfl⟩
    obtain ⟨τ, hτG, htτ⟩ := mem_iUnion₂.mp (hG_cov ht)
    have hslice_mem : E g τ ∈ ⋃ τ' ∈ G, {x : X | ∃ g' ∈ ℱ, x = E g' τ'} :=
      mem_iUnion₂.mpr ⟨τ, hτG, ⟨g, hgℱ, rfl⟩⟩
    obtain ⟨z, hzF, hEz⟩ := mem_iUnion₂.mp (hF_cov hslice_mem)
    refine mem_iUnion₂.mpr ⟨z, hzF, ?_⟩
    have h1 := hδ_equi g hgℱ t ht τ (hG_sub hτG) htτ
    have h2 := Metric.mem_ball.mp hEz
    exact (dist_triangle (E g t) (E g τ) z).trans_lt (by linarith)

/-- Compact closure of the joint space-time power-weighted fractional Duhamel image on $[0, T]$ in
the Banach space $X$. -/
theorem isCompact_closure_rlDuhamel_image_Icc {S : StronglyContinuousSemigroup X}
    (hS : IsUniformlyBounded S) (hcomp : S.IsImmediatelyCompact)
    {α β C T : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hαβ : 1 < α + β)
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (ℱ : Set (ℝ → X))
    (hℱ_meas : ∀ g ∈ ℱ, AEStronglyMeasurable g (volume.restrict (Ioo 0 T)))
    (hℱ_le : ∀ g ∈ ℱ, ∀ᵐ s ∂volume.restrict (Ioo 0 T), ‖g s‖ ≤ C * s ^ (β - 1)) :
    IsCompact (closure
      {x : X | ∃ g ∈ ℱ, ∃ t ∈ Icc 0 T, x = ∫ s in Ioo 0 t, rlPropagator S α (t - s) (g s)}) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_rlDuhamel_image_Icc hS hcomp hα0 hα1 hβ hαβ hC hT ℱ hℱ_meas hℱ_le).closure,
      isClosed_closure.isComplete⟩

end ImmediateCompactness

end DuhamelCompactness

end StronglyContinuousSemigroup

end PaperLib.Semigroups
