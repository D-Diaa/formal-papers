module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovContraction
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovScheme

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Global Existence of Multidimensional Kružkov Entropy Solutions

Constructs global Kružkov entropy solutions for $\partial_t u + \mathrm{div}_x F(u) = 0$ with
$F \in C^1(\mathbb{R}; \mathbb{R}^d)$ ($d \ge 1$) and arbitrary initial data
$u_0 \in L^\infty(\mathbb{R}^d)$:
1. For Lipschitz compactly supported data, extracts a strongly $L^1_{\mathrm{loc}}$-convergent
   subsequence of multidimensional Lax–Friedrichs approximations (`exists_diag_subseq_l1_cauchy`,
   `seqLimsup_l1_limit`) and passes to the limit in the discrete Kružkov entropy inequality
   (`lfApprox_limit_entropy_ineq`).
2. For general $u_0 \in L^\infty(\mathbb{R}^d)$, approximates $u_0$ in $L^1_{\mathrm{loc}}$ by
   uniformly bounded smooth compactly supported mollifications and passes to the limit via
   finite-speed Kato cone contraction (`kruzkov_cone_contraction_of_ae_bound`).

## Main declarations

- `kruzkov_exists_of_lipschitz_compactSupport`: global existence for Lipschitz compactly supported
  initial data with Borel-measurable space-time representative and uniform $L^\infty$ bound.
- `kruzkov_exists_entropySolution_proof`: global existence for arbitrary
  $u_0 \in L^\infty(\mathbb{R}^d)$.
-/

@[expose] public section

open scoped ContDiff ENNReal

namespace MeasureTheory

section ExistenceHelpers

variable {d : ℕ}

private lemma integrableOn_abs_sub_of_bdd {B : ℝ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_lt : volume S < (∞ : ℝ≥0∞)) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ x, |f x| ≤ B) (hg_bdd : ∀ x, |g x| ≤ B) :
    IntegrableOn (fun x ↦ |f x - g x|) S volume :=
  Integrable.mono' (integrableOn_const (C := 2 * B) hS_lt.ne)
    (continuous_abs.measurable.comp (hf_meas.sub hg_meas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [hf_bdd x, hg_bdd x]))

private lemma ae_eq_of_ball_l1_zero {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ K : ℕ, IntegrableOn (fun x ↦ |f x - g x|)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)) volume)
    (h0 : ∀ K : ℕ, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
      |f x - g x| = 0) : f =ᵐ[volume] g := by
  have hball : ∀ K : ℕ, ∀ᵐ x ∂volume,
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ) → f x = g x := fun K ↦ by
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) (hint K)).mp (h0 K)
    filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp hae] with x hx hmem
    exact sub_eq_zero.mp (abs_eq_zero.mp (hx hmem))
  filter_upwards [ae_all_iff.mpr hball] with x hx
  refine hx ⌈‖x‖⌉₊ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith [Nat.le_ceil ‖x‖]

private lemma tendsto_eLpNorm_one_of_integral_abs_tendsto {B : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : ∀ t ≥ 0, Measurable (u t)) (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (htend : Filter.Tendsto (fun t ↦ ∫ x in K, |u t x - u t₀ x|)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) :
    Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
  have h0 : Filter.Tendsto (fun t ↦ ENNReal.ofReal (∫ x in K, |u t x - u t₀ x|))
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp htend
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  refine h0.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  dsimp only
  have hint : IntegrableOn (fun x ↦ u t x - u t₀ x) K volume :=
    Integrable.mono' (integrableOn_const (C := 2 * B) hK.measure_lt_top.ne)
      ((hu_meas t ht).sub (hu_meas t₀ ht₀)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hu_bdd t ht x, hu_bdd t₀ ht₀ x]))
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint]
  simp only [Real.norm_eq_abs]

private lemma tendsto_zpow_two_neg_atTop :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
  have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℤ))) = fun m : ℕ ↦ ((1 : ℝ) / 2) ^ m :=
    funext fun m ↦ by simp [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private lemma tendsto_cyl_l1_of_seqLimsup_bound {B C : ℝ}
    {w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : ∀ m, Measurable (Function.uncurry (w m)))
    (hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B)
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd : ∀ t ≥ 0, ∀ x, |u t x| ≤ B)
    (hl1 : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |w m t x - u t x| ≤ 2 * C * (2 : ℝ) ^ (-(m : ℤ)))
    (K : ℕ) :
    Filter.Tendsto
      (fun m ↦ ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ),
          |w m t x - u t x|)
      Filter.atTop (nhds 0) := by
  have hI_lt : volume (Set.Icc (0 : ℝ) (K + 1 : ℝ)) < (∞ : ℝ≥0∞) := by simp
  have hS_lt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)) <
      (∞ : ℝ≥0∞) := (ProperSpace.isCompact_closedBall (0 : _) _).measure_lt_top
  have hnn : ∀ m : ℕ, 0 ≤ ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ), |w m t x - u t x| :=
    fun m ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hbound : ∀ᶠ m : ℕ in Filter.atTop,
      (∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ), |w m t x - u t x|) ≤
        (K + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) := by
    refine Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ ?_⟩
    have hm_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hprod_int : Integrable (Function.uncurry fun t x ↦ |w m t x - u t x|)
        ((volume.restrict (Set.Icc (0 : ℝ) (K + 1 : ℝ))).prod
          (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcyl_lt : volume (Set.Icc (0 : ℝ) (K + 1 : ℝ) ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)) < (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hI_lt hS_lt
      refine Integrable.mono' (integrableOn_const (C := 2 * B) hcyl_lt.ne)
        (continuous_abs.measurable.comp ((hw_meas m).sub hu_meas)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall)] with p hp
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith [hw_bdd m p.1 p.2 hp.1.1, hu_bdd p.1 hp.1.1 p.2])
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (K + 1 : ℝ),
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ), |w m t x - u t x| ≤
          2 * C * (2 : ℝ) ^ (-(m : ℤ)) := fun t ht ↦ by
      have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ) ⊆
          Metric.closedBall 0 (m + 1 : ℝ) :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hint_big := integrableOn_abs_sub_of_bdd
        (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
        ((hw_meas m).comp (measurable_const.prodMk measurable_id))
        (hu_meas.comp (measurable_const.prodMk measurable_id))
        (fun x ↦ hw_bdd m t x ht.1) (fun x ↦ hu_bdd t ht.1 x)
      exact (setIntegral_mono_set hint_big (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hsub)).trans (hl1 m t ⟨ht.1, ht.2.trans (by linarith)⟩)
    calc
      ∫ t in Set.Icc (0 : ℝ) (K + 1 : ℝ),
          ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ), |w m t x - u t x|
          ≤ ∫ _t in Set.Icc (0 : ℝ) (K + 1 : ℝ), 2 * C * (2 : ℝ) ^ (-(m : ℤ)) :=
        setIntegral_mono_on hprod_int.integral_prod_left (integrableOn_const hI_lt.ne)
          measurableSet_Icc hpt
      _ = (K + 1 : ℝ) * (2 * C * (2 : ℝ) ^ (-(m : ℤ))) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (by positivity)]
  refine squeeze_zero' (Filter.Eventually.of_forall hnn) hbound ?_
  have hlim := (tendsto_zpow_two_neg_atTop.const_mul (2 * C)).const_mul (K + 1 : ℝ)
  simpa only [mul_zero] using hlim

private lemma locallyIntegrableOn_u_and_flux {F : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) {B : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable (Function.uncurry u))
    (hu_bdd_all : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), |u p.1 p.2| ≤ B) :
    LocallyIntegrableOn (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
      LocallyIntegrableOn (F ∘ Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume := by
  have hu_mem : MemLp (Function.uncurry u) ∞ volume :=
    memLp_top_of_bound hu_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  have hFu_mem : MemLp (F ∘ Function.uncurry u) ∞ volume :=
    memLp_top_of_bound (hF.continuous.measurable.comp hu_meas).aestronglyMeasurable (max M₀ 0)
      (Filter.Eventually.of_forall fun p ↦
        (hM₀ (u p.1 p.2) (abs_le.mp (hu_bdd_all p))).trans (le_max_left _ _))
  exact ⟨(hu_mem.locallyIntegrable le_top).locallyIntegrableOn _,
    (hFu_mem.locallyIntegrable le_top).locallyIntegrableOn _⟩

private lemma exists_mollified_approx {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀ : MemLp u₀ ∞ volume) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let B := (eLpNorm u₀ ∞ volume).toReal
    ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (L : NNReal),
      LipschitzWith L v ∧ HasCompactSupport v ∧ (∀ x, |v x| ≤ B) ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |v x - u₀ x| ≤ ε := by
  intro B
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ max (-B) (min B (hu₀.aestronglyMeasurable.mk u₀ x))
  have hg₀_meas : Measurable g₀ :=
    measurable_const.max
      (measurable_const.min hu₀.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
  have hg₀_bdd : ∀ x, |g₀ x| ≤ B := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have haeb : ∀ᵐ x ∂volume, |u₀ x| ≤ B := by
    filter_upwards [ae_le_eLpNormEssSup (f := u₀) (μ := volume)] with x hx
    rw [← Real.norm_eq_abs, show B = (eLpNorm u₀ ∞ volume).toReal from rfl,
      eLpNorm_exponent_top hu₀.aestronglyMeasurable]
    exact ENNReal.toReal_mono
      (eLpNorm_exponent_top hu₀.aestronglyMeasurable ▸ hu₀.eLpNorm_lt_top.ne)
      (by simpa [eNorm_eq_nnNorm] using hx)
  have hg₀_ae : g₀ =ᵐ[volume] u₀ := by
    filter_upwards [haeb, hu₀.aestronglyMeasurable.ae_eq_mk] with x hxb hxeq
    have hmk : |hu₀.aestronglyMeasurable.mk u₀ x| ≤ B := hxeq ▸ hxb
    dsimp only [g₀]
    rw [min_eq_right (abs_le.mp hmk).2, max_eq_right (abs_le.mp hmk).1, ← hxeq]
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1)).indicator g₀
  have hg_meas : Measurable g := hg₀_meas.indicator measurableSet_ball
  have hg_bdd : ∀ x, |g x| ≤ B := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1)
    · rw [Set.indicator_of_mem hx]; exact hg₀_bdd x
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hB
  have hg_int : Integrable g volume :=
    IntegrableOn.integrable_indicator
      (Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne)
        hg₀_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg₀_bdd x))
      measurableSet_ball
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhds_nhds.mp (tendsto_integral_norm_comp_sub hg_int) ε hε
  let r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right _ _
  have hr_ltδ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  obtain ⟨ρ, hρ_cd, hρ_cs, hρ_nn, hρ_ts, hρ_one⟩ :=
    exists_unit_mollifier (E := EuclideanSpace ℝ (Fin d)) hr_pos
  have hρ_int : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
  have hρ1 : ContDiff ℝ 1 ρ := hρ_cd.of_le (by simp)
  obtain ⟨M_ρ0, hM_ρ0⟩ := hρ_cs.isCompact.exists_bound_of_continuousOn hρ_cd.continuous.continuousOn
  let M_ρ : ℝ := max M_ρ0 0
  have hM_ρ_nn : 0 ≤ M_ρ := le_max_right _ _
  have hρ_bdd : ∀ y, |ρ y| ≤ M_ρ := fun y ↦ by
    by_cases hy : y ∈ tsupport ρ
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM_ρ0 y hy) (le_max_left _ _)
    · rw [eq_zero_of_notMem_tsupport hy, abs_zero]; exact hM_ρ_nn
  obtain ⟨C_ρ0, hC_ρ0⟩ := (hρ_cs.fderiv ℝ).isCompact.exists_bound_of_continuousOn
    (hρ1.continuous_fderiv one_ne_zero).continuousOn
  let C_ρ : ℝ := max C_ρ0 0
  have hC_ρ_nn : 0 ≤ C_ρ := le_max_right _ _
  have hρ_fderiv : ∀ y, ‖fderiv ℝ ρ y‖ ≤ C_ρ := fun y ↦ by
    by_cases hy : y ∈ tsupport (fderiv ℝ ρ)
    · exact (hC_ρ0 y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hC_ρ_nn
  have hρ_lip : ∀ a b, |ρ a - ρ b| ≤ C_ρ * ‖a - b‖ := fun a b ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hρ1.differentiable one_ne_zero z) (fun z _ ↦ hρ_fderiv z)
      convex_univ trivial trivial
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, ρ y * g (x - y)
  have hv_eq : ∀ x, v x = ∫ z, ρ (x - z) * g z := fun x ↦ by
    simpa [v, sub_sub_cancel] using
      integral_sub_left_eq_self (μ := volume) (fun z ↦ ρ (x - z) * g z) x
  have hint_z : ∀ x, Integrable (fun z ↦ ρ (x - z) * g z) volume := fun x ↦ by
    refine Integrable.mono' (hg_int.norm.const_mul M_ρ)
      (((hρ_cd.continuous.measurable.comp (measurable_const.sub measurable_id)).mul
        hg_meas).aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hρ_bdd (x - z)) (norm_nonneg _)
  let L_real : ℝ := C_ρ * ∫ z, |g z|
  have hL_nn : 0 ≤ L_real := mul_nonneg hC_ρ_nn (integral_nonneg fun _ ↦ abs_nonneg _)
  let L : NNReal := Real.toNNReal L_real
  have hv_lip : LipschitzWith L v := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, hv_eq x₁, hv_eq x₂, ← integral_sub (hint_z x₁) (hint_z x₂)]
    have hsub_eq : (fun z ↦ ρ (x₁ - z) * g z - ρ (x₂ - z) * g z) =
        fun z ↦ (ρ (x₁ - z) - ρ (x₂ - z)) * g z := funext fun z ↦ by ring
    rw [hsub_eq]
    calc
      |∫ z, (ρ (x₁ - z) - ρ (x₂ - z)) * g z|
          ≤ ∫ z, |(ρ (x₁ - z) - ρ (x₂ - z)) * g z| := abs_integral_le_integral_abs
      _ ≤ ∫ z, (C_ρ * ‖x₁ - x₂‖) * |g z| := by
        have hint_sub : Integrable (fun z ↦ |(ρ (x₁ - z) - ρ (x₂ - z)) * g z|) volume :=
          (((hint_z x₁).sub (hint_z x₂)).congr (Filter.Eventually.of_forall fun z ↦ by
            dsimp only [Pi.sub_apply]; ring)).abs
        refine integral_mono hint_sub (hg_int.abs.const_mul (C_ρ * ‖x₁ - x₂‖)) fun z ↦ ?_
        rw [abs_mul]
        have h1 := hρ_lip (x₁ - z) (x₂ - z)
        rw [sub_sub_sub_cancel_right] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (C_ρ * ‖x₁ - x₂‖) * ∫ z, |g z| := integral_const_mul _ _
      _ = (L : ℝ) * ‖x₁ - x₂‖ := by
        rw [Real.coe_toNNReal L_real hL_nn]; dsimp only [L_real]; ring
  have hv_cs : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 2)) fun x hx ↦ ?_
    by_contra hnot
    apply hx
    have hzero : ∀ y, ρ y * g (x - y) = 0 := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r
      · have hxy : x - y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) := by
          intro hmem
          apply hnot
          rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
          rw [Metric.mem_ball, dist_zero_right] at hmem
          have htr := norm_add_le (x - y) y
          rw [sub_add_cancel] at htr
          linarith
        simp [g, Set.indicator_of_notMem hxy]
      · simp [eq_zero_of_notMem_tsupport fun hm ↦ hy (hρ_ts hm)]
    dsimp only [v]
    simp [hzero]
  have hv_bdd : ∀ x, |v x| ≤ B := fun x ↦ by
    have hint_y : Integrable (fun y ↦ ρ y * g (x - y)) volume :=
      Integrable.mono' (hρ_int.const_mul B)
        ((hρ_cd.continuous.measurable.mul
          (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn y)]
          have h1 := mul_le_mul_of_nonneg_left (hg_bdd (x - y)) (hρ_nn y)
          linarith)
    calc
      |∫ y, ρ y * g (x - y)| ≤ ∫ y, |ρ y * g (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, ρ y * B := by
        refine integral_mono hint_y.abs (hρ_int.mul_const B) fun y ↦ ?_
        rw [abs_mul, abs_of_nonneg (hρ_nn y)]
        exact mul_le_mul_of_nonneg_left (hg_bdd (x - y)) (hρ_nn y)
      _ = (∫ y, ρ y) * B := integral_mul_const B ρ
      _ = B := by rw [hρ_one, one_mul]
  have hv_l1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, |v x - u₀ x| ≤ ε := by
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
    let Q : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 r
    have hS_lt : volume S < (∞ : ℝ≥0∞) := measure_ball_lt_top
    have hQ_lt : volume Q < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) r).measure_lt_top
    have hgu_ae : (fun x ↦ |v x - u₀ x|) =ᵐ[volume.restrict S] fun x ↦ |v x - g x| := by
      filter_upwards [ae_restrict_of_ae hg₀_ae, ae_restrict_mem measurableSet_ball] with x hxg hxs
      have hxs1 : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R + 1) :=
        Metric.ball_subset_ball (by linarith) hxs
      rw [show g x = g₀ x from Set.indicator_of_mem hxs1 g₀, hxg]
    rw [integral_congr_ae hgu_ae]
    have hρ_Q : ∫ y in Q, ρ y = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy ↦ eq_zero_of_notMem_tsupport fun hm ↦ hy (hρ_ts hm)), hρ_one]
    have hpt : ∀ x, |v x - g x| ≤ ∫ y in Q, ρ y * |g (x - y) - g x| := fun x ↦ by
      have hv_Q : v x = ∫ y in Q, ρ y * g (x - y) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro y hy
        rw [eq_zero_of_notMem_tsupport fun hm ↦ hy (hρ_ts hm), zero_mul]
      have h1_int : IntegrableOn (fun y ↦ ρ y * g (x - y)) Q volume :=
        Integrable.mono' (integrableOn_const (C := M_ρ * B) hQ_lt.ne)
          ((hρ_cd.continuous.measurable.mul
            (hg_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hρ_bdd y) (hg_bdd (x - y)) (abs_nonneg _) hM_ρ_nn)
      have h2_int : IntegrableOn (fun y ↦ ρ y * g x) Q volume :=
        (hρ_int.mul_const (g x)).integrableOn
      have hsub : v x - g x = ∫ y in Q, ρ y * (g (x - y) - g x) := by
        have hgx : g x = ∫ y in Q, ρ y * g x := by rw [integral_mul_const, hρ_Q, one_mul]
        conv_lhs => rw [hv_Q, hgx]
        rw [← integral_sub h1_int h2_int]
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ by ring
      rw [hsub]
      refine abs_integral_le_integral_abs.trans_eq ?_
      refine setIntegral_congr_fun measurableSet_closedBall fun y _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hρ_nn y)]
    have hprod_int : Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
        ρ y * |g (x - y) - g x|) ((volume.restrict S).prod (volume.restrict Q)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hSQ_lt : volume (S ×ˢ Q) < (∞ : ℝ≥0∞) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top hS_lt hQ_lt
      have hm : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
          ρ y * |g (x - y) - g x|) :=
        (hρ_cd.continuous.measurable.comp measurable_snd).mul
          (continuous_abs.measurable.comp
            ((hg_meas.comp (measurable_fst.sub measurable_snd)).sub
              (hg_meas.comp measurable_fst)))
      refine Integrable.mono' (integrableOn_const (C := M_ρ * (2 * B)) hSQ_lt.ne)
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      exact mul_le_mul (hρ_bdd p.2)
        ((abs_sub _ _).trans (by linarith [hg_bdd (p.1 - p.2), hg_bdd p.1]))
        (abs_nonneg _) hM_ρ_nn
    have hinner : ∀ y ∈ Q, ∫ x in S, ρ y * |g (x - y) - g x| ≤ ρ y * ε := fun y hy ↦ by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hρ_nn y)
      have hint_y : Integrable (fun x ↦ |g (x - y) - g x|) volume :=
        ((hg_int.comp_sub_right y).sub hg_int).abs
      have h1 : ∫ x in S, |g (x - y) - g x| ≤ ∫ x, |g (x - y) - g x| :=
        setIntegral_le_integral hint_y (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      have hy_lt : dist y 0 < δ := by
        rw [Metric.mem_closedBall] at hy; exact hy.trans_lt hr_ltδ
      have h2 := hδ hy_lt
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
      simpa only [Real.norm_eq_abs] using h1.trans h2.le
    calc
      ∫ x in S, |v x - g x| ≤ ∫ x in S, ∫ y in Q, ρ y * |g (x - y) - g x| :=
        setIntegral_mono (integrableOn_abs_sub_of_bdd hS_lt hv_lip.continuous.measurable
          hg_meas hv_bdd hg_bdd) hprod_int.integral_prod_left hpt
      _ = ∫ y in Q, ∫ x in S, ρ y * |g (x - y) - g x| := integral_integral_swap hprod_int
      _ ≤ ∫ y in Q, ρ y * ε :=
        setIntegral_mono_on hprod_int.integral_prod_right (hρ_int.mul_const ε).integrableOn
          measurableSet_closedBall hinner
      _ = (∫ y in Q, ρ y) * ε := integral_mul_const ε ρ
      _ = ε := by rw [hρ_Q, one_mul]
  exact ⟨v, L, hv_lip, hv_cs, hv_bdd, hv_l1⟩

end ExistenceHelpers

section GlobalExistence

variable {d : ℕ}

/-- Global existence of a Borel-measurable Kružkov entropy solution bounded in $[-B, B]$ on
$[0, \infty) \times \mathbb{R}^d$ for $d \ge 1$, $C^1$ flux $F : \mathbb{R} \to \mathbb{R}^d$,
and Lipschitz compactly supported initial datum $u_0$ with $|u_0| \le B$ ($B \ge 0$). -/
theorem kruzkov_exists_of_lipschitz_compactSupport (hd : 1 ≤ d)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {B : ℝ} (hB : 0 ≤ B) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : NNReal} (hLip : LipschitzWith L u₀) (hcs : HasCompactSupport u₀)
    (hu₀_b : ∀ x, |u₀ x| ≤ B) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsKruzkovEntropySolution F u₀ u ∧
        Measurable (Function.uncurry u) ∧ (∀ t ≥ 0, ∀ x, |u t x| ≤ B) := by
  obtain ⟨R₀, hR₀⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hsupp : ∀ x ∉ Metric.closedBall 0 R, u₀ x = 0 := fun x hx ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      hx (Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ hm))
  set M := lfMaxSpeed F B
  have hM : 0 < M := lfMaxSpeed_pos F B
  have hlam : 0 < lfLam d M := lfLam_pos hd hM
  let h₀ : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hh₀_pos : ∀ n, 0 < h₀ n := fun n ↦ by dsimp only [h₀]; positivity
  have hh₀_le1 : ∀ n, h₀ n ≤ 1 := fun n ↦
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hh₀_lim : Filter.Tendsto h₀ Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let useq : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ lfApprox F M u₀ (h₀ n)
  let C₁ : ℝ := (2 * R + 8) ^ d * (L : ℝ)
  let C_t : ℝ := 3 * (d : ℝ) * M * (2 * R + 8) ^ d * (L : ℝ)
  let C₂ : ℝ := C_t * max 1 (lfLam d M)
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hu_int : ∀ n t, Integrable (useq n t) volume := fun n t ↦ by
    let h := h₀ n
    have hh : 0 < h := hh₀_pos n
    let nt := ⌊t / (lfLam d M * h)⌋₊
    let N₀ := ⌈R / h⌉₊ + 1
    have hU₀_0 : ∀ k ∉ gridBox N₀, u₀ (gridPt h k) = 0 := fun k hk ↦
      hsupp _ (gridPt_notMem_closedBall hh (by simpa [N₀, max_eq_left hR] using hk))
    exact (integral_comp_gridIndex hh (lfIter_eq_zero_outside hd F M hU₀_0 nt)).1
  have hu_time : ∀ n t s, 0 ≤ t → 0 ≤ s →
      ∫ x, |useq n t x - useq n s x| ≤ C₂ * (|t - s| + h₀ n) := fun n t s ht hs ↦ by
    have h1 := lfApprox_time_diff_le hd hF hB hLip hR hsupp hu₀_b (hh₀_pos n) (hh₀_le1 n) ht hs
    refine h1.trans ?_
    have h2 : |t - s| + lfLam d M * h₀ n ≤ max 1 (lfLam d M) * (|t - s| + h₀ n) := by
      have ha : |t - s| ≤ max 1 (lfLam d M) * |t - s| :=
        le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
      have hb : lfLam d M * h₀ n ≤ max 1 (lfLam d M) * h₀ n :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hh₀_pos n).le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_t by positivity)
    dsimp only [C₂, C_t] at h3 ⊢; linarith
  obtain ⟨diag, hdiag_mono, hdiag_cauchy⟩ := exists_diag_subseq_l1_cauchy hC₁ hC₂ hh₀_pos hh₀_lim
    (fun n t ↦ lfApprox_measurable_slice F M u₀ (h₀ n) t)
    (fun n t x ↦ lfApprox_abs_le hd hF hB hu₀_b (h₀ n) t x)
    hu_int
    (fun n t y ↦ lfApprox_spatial_shift_le hd hF hB hLip hR hsupp hu₀_b
      (hh₀_pos n) (hh₀_le1 n) t y)
    hu_time
  let hseq : ℕ → ℝ := fun m ↦ h₀ (diag m)
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ lfApprox F M u₀ (hseq m)
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := seqLimsup B w
  have hh_pos : ∀ m, 0 < hseq m := fun m ↦ hh₀_pos (diag m)
  have hh_le1 : ∀ m, hseq m ≤ 1 := fun m ↦ hh₀_le1 (diag m)
  have hh_lim : Filter.Tendsto hseq Filter.atTop (nhds 0) := hh₀_lim.comp hdiag_mono.tendsto_atTop
  have hw_meas : ∀ m, Measurable (Function.uncurry (w m)) := fun m ↦
    lfApprox_measurable F M u₀ (hseq m)
  have hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B := fun m t x _ ↦
    lfApprox_abs_le hd hF hB hu₀_b (hseq m) t x
  obtain ⟨hu_meas, hu_bdd, _, hl1⟩ :=
    seqLimsup_l1_limit hB zero_le_one hw_meas hw_bdd (by simpa [w, hseq] using hdiag_cauchy)
  have hu_bdd_all : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), |u p.1 p.2| ≤ B := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hu_bdd p.1 hp p.2
    · dsimp only [u]; rw [seqLimsup_of_neg B w (lt_of_not_ge hp) p.2, abs_zero]; exact hB
  have hu_slice_meas : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hu_zero : u 0 =ᵐ[volume] u₀ := by
    refine ae_eq_of_ball_l1_zero
      (fun K ↦ integrableOn_abs_sub_of_bdd
        (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top
        (hu_slice_meas 0) hLip.continuous.measurable (hu_bdd 0 le_rfl) hu₀_b)
      fun K ↦ ?_
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (K + 1 : ℝ)
    have hS_lt : volume S < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top
    have hle : ∀ m ≥ K, ∫ x in S, |u 0 x - u₀ x| ≤
        2 * (2 : ℝ) ^ (-(m : ℤ)) +
          ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d) * hseq m := fun m hm ↦ by
      have hm_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hsub : S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ) :=
        Metric.closedBall_subset_closedBall (by linarith)
      have hint1 := integrableOn_abs_sub_of_bdd hS_lt (hu_slice_meas 0)
        (lfApprox_measurable_slice F M u₀ (hseq m) 0) (hu_bdd 0 le_rfl) (hw_bdd m 0 · le_rfl)
      have hint2 := integrableOn_abs_sub_of_bdd hS_lt
        (lfApprox_measurable_slice F M u₀ (hseq m) 0) hLip.continuous.measurable
        (hw_bdd m 0 · le_rfl) hu₀_b
      have htri : ∫ x in S, |u 0 x - u₀ x| ≤
          (∫ x in S, |u 0 x - w m 0 x|) + ∫ x in S, |w m 0 x - u₀ x| := by
        rw [← integral_add hint1 hint2]
        exact setIntegral_mono (integrableOn_abs_sub_of_bdd hS_lt (hu_slice_meas 0)
          hLip.continuous.measurable (hu_bdd 0 le_rfl) hu₀_b) (hint1.add hint2)
          fun x ↦ abs_sub_le (u 0 x) (w m 0 x) (u₀ x)
      have hpart1 : ∫ x in S, |u 0 x - w m 0 x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig := integrableOn_abs_sub_of_bdd
          (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
          (lfApprox_measurable_slice F M u₀ (hseq m) 0) (hu_slice_meas 0)
          (hw_bdd m 0 · le_rfl) (hu_bdd 0 le_rfl)
        simp_rw [abs_sub_comm (u 0 _)]
        have h1 := (setIntegral_mono_set hbig (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hsub)).trans
          (hl1 m 0 ⟨le_rfl, by positivity⟩)
        simpa only [mul_one] using h1
      have hpart2 : ∫ x in S, |w m 0 x - u₀ x| ≤
          ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d) * hseq m := by
        have hint_all : Integrable (fun x ↦ |w m 0 x - u₀ x|) volume :=
          ((hu_int (diag m) 0).sub (hLip.continuous.integrable_of_hasCompactSupport hcs)).abs
        exact (setIntegral_le_integral hint_all (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ).trans (lfApprox_zero_l1_le M hLip hR hsupp (hh_pos m) (hh_le1 m))
      linarith
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-(m : ℤ)) +
        ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d) * hseq m) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_zpow_two_neg_atTop.const_mul 2).add
          (hh_lim.const_mul ((2 * R + 6) ^ d * (L : ℝ) * Real.sqrt d))
    have hle0 : ∫ x in S, |u 0 x - u₀ x| ≤ 0 := by
      have hge := ge_of_tendsto (hlim.sub tendsto_const_nhds)
        (Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ sub_nonneg.mpr (hle m hm)⟩)
      linarith
    exact le_antisymm hle0 (integral_nonneg fun _ ↦ abs_nonneg _)
  have hu_tendsto : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    intro K hK t₀ ht₀
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let K₀ : ℕ := ⌈max R_K 0⌉₊
    have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K₀ + 1 : ℝ) :=
      hRK.trans (Metric.closedBall_subset_closedBall
        ((le_max_left R_K 0).trans ((Nat.le_ceil _).trans (by linarith))))
    have hlip_t : ∀ t ≥ 0, ∫ x in K, |u t x - u t₀ x| ≤ C_t * |t - t₀| := fun t ht ↦ by
      let N := max K₀ ⌈max t t₀⌉₊
      have hstep : ∀ m ≥ N, ∫ x in K, |u t x - u t₀ x| ≤
          4 * (2 : ℝ) ^ (-(m : ℤ)) + C_t * (|t - t₀| + lfLam d M * hseq m) := fun m hm ↦ by
        have hmK : (K₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans hm)
        have hmt : t ≤ (m + 1 : ℝ) :=
          (le_max_left t t₀).trans ((Nat.le_ceil _).trans
            ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
        have hmt₀ : t₀ ≤ (m + 1 : ℝ) :=
          (le_max_right t t₀).trans ((Nat.le_ceil _).trans
            ((Nat.cast_le.mpr ((le_max_right _ _).trans hm)).trans (by linarith)))
        have hKm : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ) :=
          hK_sub.trans (Metric.closedBall_subset_closedBall (by linarith))
        have hi1 := integrableOn_abs_sub_of_bdd hK.measure_lt_top (hu_slice_meas t)
          (lfApprox_measurable_slice F M u₀ (hseq m) t) (hu_bdd t ht) (hw_bdd m t · ht)
        have hi2 := integrableOn_abs_sub_of_bdd hK.measure_lt_top
          (lfApprox_measurable_slice F M u₀ (hseq m) t)
          (lfApprox_measurable_slice F M u₀ (hseq m) t₀) (hw_bdd m t · ht) (hw_bdd m t₀ · ht₀)
        have hi3 := integrableOn_abs_sub_of_bdd hK.measure_lt_top
          (lfApprox_measurable_slice F M u₀ (hseq m) t₀) (hu_slice_meas t₀)
          (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
        have htri : ∫ x in K, |u t x - u t₀ x| ≤
            (∫ x in K, |u t x - w m t x|) + (∫ x in K, |w m t x - w m t₀ x|) +
              ∫ x in K, |w m t₀ x - u t₀ x| := by
          have hi12 : IntegrableOn (fun x ↦ |u t x - w m t x| + |w m t x - w m t₀ x|) K volume :=
            hi1.add hi2
          rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
          refine setIntegral_mono (integrableOn_abs_sub_of_bdd hK.measure_lt_top
            (hu_slice_meas t) (hu_slice_meas t₀) (hu_bdd t ht) (hu_bdd t₀ ht₀))
            (hi12.add hi3) fun x ↦ ?_
          dsimp only [Pi.add_apply]
          linarith [abs_sub_le (u t x) (w m t x) (u t₀ x), abs_sub_le (w m t x) (w m t₀ x) (u t₀ x)]
        have hp1 : ∫ x in K, |u t x - w m t x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
          have hbig := integrableOn_abs_sub_of_bdd
            (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
            (lfApprox_measurable_slice F M u₀ (hseq m) t) (hu_slice_meas t)
            (hw_bdd m t · ht) (hu_bdd t ht)
          simp_rw [abs_sub_comm (u t _)]
          simpa only [mul_one] using (setIntegral_mono_set hbig
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hKm)).trans (hl1 m t ⟨ht, hmt⟩)
        have hp3 : ∫ x in K, |w m t₀ x - u t₀ x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
          have hbig := integrableOn_abs_sub_of_bdd
            (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
            (lfApprox_measurable_slice F M u₀ (hseq m) t₀) (hu_slice_meas t₀)
            (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
          simpa only [mul_one] using (setIntegral_mono_set hbig
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall hKm)).trans (hl1 m t₀ ⟨ht₀, hmt₀⟩)
        have hp2 : ∫ x in K, |w m t x - w m t₀ x| ≤
            C_t * (|t - t₀| + lfLam d M * hseq m) :=
          (setIntegral_le_integral ((hu_int (diag m) t).sub (hu_int (diag m) t₀)).abs
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
            (lfApprox_time_diff_le hd hF hB hLip hR hsupp hu₀_b (hh_pos m) (hh_le1 m) ht ht₀)
        linarith
      have hlim : Filter.Tendsto (fun m : ℕ ↦ 4 * (2 : ℝ) ^ (-(m : ℤ)) +
          C_t * (|t - t₀| + lfLam d M * hseq m)) Filter.atTop (nhds (C_t * |t - t₀|)) := by
        have h1 := (tendsto_zpow_two_neg_atTop.const_mul 4).add
          (((tendsto_const_nhds (x := |t - t₀|)).add
            (hh_lim.const_mul (lfLam d M))).const_mul C_t)
        simpa only [mul_zero, add_zero, zero_add] using h1
      exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, hstep⟩)
    refine tendsto_eLpNorm_one_of_integral_abs_tendsto (fun t _ ↦ hu_slice_meas t) hu_bdd hK ht₀ ?_
    refine squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hlip_t t ht) ?_
    have hcont : Continuous (fun t : ℝ ↦ C_t * |t - t₀|) :=
      continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
    simpa only [sub_self, abs_zero, mul_zero] using
      (hcont.continuousWithinAt (s := Set.Ici 0) (x := t₀)).tendsto
  have hl1_conv := tendsto_cyl_l1_of_seqLimsup_bound hw_meas hw_bdd hu_meas hu_bdd hl1
  obtain ⟨hloc_u, hloc_Fu⟩ := locallyIntegrableOn_u_and_flux hF hu_meas hu_bdd_all
  refine ⟨u, ⟨?_, ?_, hu_zero, hu_tendsto, hloc_u, hloc_Fu, fun k φ hφ ↦ ?_⟩, hu_meas, hu_bdd⟩
  · exact memLp_top_of_bound hu_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  · intro t ht
    exact (memLp_top_of_bound (hu_slice_meas t).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd t ht x)
      ).locallyIntegrable le_top
  · exact lfApprox_limit_entropy_ineq hd hF hB hLip hR hsupp hu₀_b hh_pos hh_le1 hh_lim
      hu_meas hu_bdd hl1_conv k hφ

/-- Global existence of a Kružkov scalar entropy solution for every dimension $d \ge 1$,
$C^1$ flux $F : \mathbb{R} \to \mathbb{R}^d$, and initial datum $u_0 \in L^\infty(\mathbb{R}^d)$. -/
theorem kruzkov_exists_entropySolution_proof (hd : 1 ≤ d)
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContDiff ℝ 1 F)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : MemLp u₀ ∞ volume) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsKruzkovEntropySolution F u₀ u := by
  let B : ℝ := (eLpNorm u₀ ∞ volume).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let M : ℝ := sSup ((fun s : ℝ ↦ ‖deriv F s‖) '' Set.Icc (-B) B)
  have hM_nn : 0 ≤ M := by
    have hbdd := (isCompact_Icc (a := -B) (b := B)).bddAbove_image
      (hF.continuous_deriv le_rfl).norm.continuousOn
    exact (norm_nonneg (deriv F 0)).trans (le_csSup hbdd ⟨0, ⟨by linarith, hB⟩, rfl⟩)
  let Rm : ℕ → ℝ := fun m ↦ (m + 2 : ℝ) + M * (m + 2 : ℝ) + 1
  let εm : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ))
  have hεm_pos : ∀ m, 0 < εm m := fun m ↦ zpow_pos zero_lt_two _
  have happrox : ∀ m : ℕ, ∃ (v : EuclideanSpace ℝ (Fin d) → ℝ) (L : NNReal),
      LipschitzWith L v ∧ HasCompactSupport v ∧ (∀ x, |v x| ≤ B) ∧
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m), |v x - u₀ x| ≤ εm m :=
    fun m ↦ exists_mollified_approx hu₀ (Rm m) (hεm_pos m)
  let u₀m : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ Classical.choose (happrox m)
  have hu₀m_spec : ∀ m, ∃ L : NNReal, LipschitzWith L (u₀m m) ∧ HasCompactSupport (u₀m m) ∧
      (∀ x, |u₀m m x| ≤ B) ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m), |u₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ Classical.choose_spec (happrox m)
  have hu₀m_bdd : ∀ m x, |u₀m m x| ≤ B := fun m ↦ (hu₀m_spec m).choose_spec.2.2.1
  have hu₀m_cont : ∀ m, Continuous (u₀m m) := fun m ↦ (hu₀m_spec m).choose_spec.1.continuous
  have hu₀m_l1 : ∀ m,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m), |u₀m m x - u₀ x| ≤ εm m :=
    fun m ↦ (hu₀m_spec m).choose_spec.2.2.2
  have hsol_ex : ∀ m : ℕ, ∃ w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsKruzkovEntropySolution F (u₀m m) w ∧ Measurable (Function.uncurry w) ∧
        (∀ t ≥ 0, ∀ x, |w t x| ≤ B) := fun m ↦ by
    obtain ⟨L, hLip, hcs, hbdd, _⟩ := hu₀m_spec m
    exact kruzkov_exists_of_lipschitz_compactSupport hd hF hB hLip hcs hbdd
  let w : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun m ↦ Classical.choose (hsol_ex m)
  have hw_sol : ∀ m, IsKruzkovEntropySolution F (u₀m m) (w m) :=
    fun m ↦ (Classical.choose_spec (hsol_ex m)).1
  have hw_meas : ∀ m, Measurable (Function.uncurry (w m)) :=
    fun m ↦ (Classical.choose_spec (hsol_ex m)).2.1
  have hw_bdd : ∀ m t x, 0 ≤ t → |w m t x| ≤ B :=
    fun m t x ht ↦ (Classical.choose_spec (hsol_ex m)).2.2 t ht x
  have hw_slice_meas : ∀ m t, Measurable (w m t) := fun m t ↦
    (hw_meas m).comp (measurable_const.prodMk measurable_id)
  have habs_max : ∀ a b : ℝ, max (a - b) 0 + max (b - a) 0 = |a - b| := fun a b ↦ by
    rcases le_total (a - b) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h, zero_add, max_eq_left (by linarith), neg_sub]
    · rw [max_eq_left h, abs_of_nonneg h, max_eq_right (by linarith), add_zero]
  have hw_cauchy : ∀ m : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) (m + 1 : ℝ),
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |w (m + 1) t x - w m t x| ≤ 1 * (2 : ℝ) ^ (-(m : ℤ)) := fun m t ht ↦ by
    have hae_b : ∀ k, ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |w k p.1 p.2| ≤ B :=
      fun k ↦ by
        filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
        exact hw_bdd k p.1 p.2 hp.1.le
    have hcone1 := kruzkov_cone_contraction_of_ae_bound hF (hw_sol (m + 1)) (hw_sol m) hB
      (hae_b (m + 1)) (hae_b m) 0 (R := (m + 2 : ℝ)) (T := t) (by positivity) ht.1
    have hcone2 := kruzkov_cone_contraction_of_ae_bound hF (hw_sol m) (hw_sol (m + 1)) hB
      (hae_b m) (hae_b (m + 1)) 0 (R := (m + 2 : ℝ)) (T := t) (by positivity) ht.1
    let R_t : ℝ := (m + 2 : ℝ) + M * t
    have hRt_le : R_t ≤ Rm m := by
      dsimp only [R_t, Rm]
      have h1 : M * t ≤ M * (m + 2 : ℝ) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM_nn
      linarith
    have hRm_le : Rm m ≤ Rm (m + 1) := by
      dsimp only [Rm]; push_cast
      have : M * ((m : ℝ) + 2) ≤ M * ((m : ℝ) + 1 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hM_nn
      linarith
    have hi_sub_b : ∀ f g : EuclideanSpace ℝ (Fin d) → ℝ, ∀ rad : ℝ,
        Measurable f → Measurable g → (∀ x, |f x| ≤ B) → (∀ x, |g x| ≤ B) →
        IntegrableOn (fun x ↦ max (f x - g x) 0)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rad) volume := fun f g rad hf hg hfb hgb ↦
      Integrable.sup
        ((Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne)
            hf.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)).sub
          (Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne)
            hg.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hgb x)))
        (integrableOn_const measure_ball_lt_top.ne)
    have hlhs : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 2 : ℝ),
          |w (m + 1) t x - w m t x| =
        (∫ x in Metric.ball 0 (m + 2 : ℝ), max (w (m + 1) t x - w m t x) 0) +
          ∫ x in Metric.ball 0 (m + 2 : ℝ), max (w m t x - w (m + 1) t x) 0 := by
      simp_rw [← habs_max]
      exact integral_add
        (hi_sub_b _ _ _ (hw_slice_meas (m + 1) t) (hw_slice_meas m t)
          (hw_bdd (m + 1) t · ht.1) (hw_bdd m t · ht.1))
        (hi_sub_b _ _ _ (hw_slice_meas m t) (hw_slice_meas (m + 1) t)
          (hw_bdd m t · ht.1) (hw_bdd (m + 1) t · ht.1))
    have hrhs : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_t, |u₀m (m + 1) x - u₀m m x| =
        (∫ x in Metric.ball 0 R_t, max (u₀m (m + 1) x - u₀m m x) 0) +
          ∫ x in Metric.ball 0 R_t, max (u₀m m x - u₀m (m + 1) x) 0 := by
      simp_rw [← habs_max]
      exact integral_add
        (hi_sub_b _ _ _ (hu₀m_cont (m + 1)).measurable (hu₀m_cont m).measurable
          (hu₀m_bdd (m + 1)) (hu₀m_bdd m))
        (hi_sub_b _ _ _ (hu₀m_cont m).measurable (hu₀m_cont (m + 1)).measurable
          (hu₀m_bdd m) (hu₀m_bdd (m + 1)))
    have hstep1 : ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ),
          |w (m + 1) t x - w m t x| ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (m + 2 : ℝ),
          |w (m + 1) t x - w m t x| :=
      setIntegral_mono_set
        (integrableOn_abs_sub_of_bdd measure_ball_lt_top (hw_slice_meas (m + 1) t)
          (hw_slice_meas m t) (hw_bdd (m + 1) t · ht.1) (hw_bdd m t · ht.1))
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall (Metric.closedBall_subset_ball (by linarith)))
    have hstep2 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R_t,
          |u₀m (m + 1) x - u₀m m x| ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m), |u₀m (m + 1) x - u₀m m x| :=
      setIntegral_mono_set
        (integrableOn_abs_sub_of_bdd measure_ball_lt_top (hu₀m_cont (m + 1)).measurable
          (hu₀m_cont m).measurable (hu₀m_bdd (m + 1)) (hu₀m_bdd m))
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall (Metric.ball_subset_ball hRt_le))
    have hi_u₀ : ∀ rad : ℝ, IntegrableOn u₀
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rad) volume := fun rad ↦
      ((hu₀.locallyIntegrable le_top).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall 0 rad)).mono_set Metric.ball_subset_closedBall
    have hi_u₀m : ∀ k rad, IntegrableOn (u₀m k)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rad) volume := fun k rad ↦
      Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne)
        (hu₀m_cont k).measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu₀m_bdd k x)
    have htri : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m),
          |u₀m (m + 1) x - u₀m m x| ≤
        (∫ x in Metric.ball 0 (Rm m), |u₀m (m + 1) x - u₀ x|) +
          ∫ x in Metric.ball 0 (Rm m), |u₀m m x - u₀ x| := by
      have ha : IntegrableOn (fun x ↦ |u₀m (m + 1) x - u₀ x|)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m)) volume :=
        ((hi_u₀m (m + 1) (Rm m)).sub (hi_u₀ (Rm m))).abs
      have hb : IntegrableOn (fun x ↦ |u₀m m x - u₀ x|)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m)) volume :=
        ((hi_u₀m m (Rm m)).sub (hi_u₀ (Rm m))).abs
      rw [← integral_add ha hb]
      refine setIntegral_mono ((hi_u₀m (m + 1) (Rm m)).sub (hi_u₀m m (Rm m))).abs (ha.add hb)
        fun x ↦ ?_
      dsimp only [Pi.add_apply]
      have h := abs_sub_le (u₀m (m + 1) x) (u₀ x) (u₀m m x)
      rwa [abs_sub_comm (u₀ x) (u₀m m x)] at h
    have hmon1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m), |u₀m (m + 1) x - u₀ x| ≤
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm (m + 1)), |u₀m (m + 1) x - u₀ x| :=
      setIntegral_mono_set (((hi_u₀m (m + 1) (Rm (m + 1))).sub (hi_u₀ (Rm (m + 1)))).abs)
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall (Metric.ball_subset_ball hRm_le))
    have heps_sum : εm (m + 1) + εm m ≤ 1 * (2 : ℝ) ^ (-(m : ℤ)) := by
      dsimp only [εm]
      have h1 : (2 : ℝ) ^ (-((m + 1 + 3 : ℕ) : ℤ)) = (1 / 16 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hcast : (-((m + 1 + 3 : ℕ) : ℤ)) = -(4 : ℤ) + -(m : ℤ) := by omega
        rw [hcast, zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num
      have h2 : (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) = (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hcast : (-((m + 3 : ℕ) : ℤ)) = -(3 : ℤ) + -(m : ℤ) := by omega
        rw [hcast, zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num
      rw [h1, h2]
      have hp : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)) := by positivity
      linarith
    have h12 := add_le_add hcone1 hcone2
    have h_l1_1 := hu₀m_l1 (m + 1)
    have h_l1_2 := hu₀m_l1 m
    linarith
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := seqLimsup B w
  obtain ⟨hu_meas, hu_bdd, _, hl1⟩ := seqLimsup_l1_limit hB zero_le_one hw_meas hw_bdd hw_cauchy
  have hu_bdd_all : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), |u p.1 p.2| ≤ B := fun p ↦ by
    by_cases hp : 0 ≤ p.1
    · exact hu_bdd p.1 hp p.2
    · dsimp only [u]; rw [seqLimsup_of_neg B w (lt_of_not_ge hp) p.2, abs_zero]; exact hB
  have hu_slice_meas : ∀ t, Measurable (u t) := fun t ↦
    hu_meas.comp (measurable_const.prodMk measurable_id)
  have hu_zero : u 0 =ᵐ[volume] u₀ := by
    have hi_u₀_cb : ∀ K : ℕ, IntegrableOn u₀
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)) volume := fun K ↦
      (hu₀.locallyIntegrable le_top).integrableOn_isCompact
        (ProperSpace.isCompact_closedBall 0 (K + 1 : ℝ))
    have hi_u0_cb : ∀ K : ℕ, IntegrableOn (u 0)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K + 1 : ℝ)) volume := fun K ↦
      Integrable.mono' (integrableOn_const (C := B)
        (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top.ne)
        (hu_slice_meas 0).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd 0 le_rfl x)
    refine ae_eq_of_ball_l1_zero (fun K ↦ ((hi_u0_cb K).sub (hi_u₀_cb K)).abs) fun K ↦ ?_
    let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (K + 1 : ℝ)
    have hS_lt : volume S < (∞ : ℝ≥0∞) :=
      (ProperSpace.isCompact_closedBall (0 : _) (K + 1 : ℝ)).measure_lt_top
    have hle : ∀ m ≥ K, ∫ x in S, |u 0 x - u₀ x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) + εm m := fun m hm ↦ by
      have hm_cast : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hi_wm : IntegrableOn (w m 0) S volume :=
        Integrable.mono' (integrableOn_const (C := B) hS_lt.ne)
          (hw_slice_meas m 0).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using hw_bdd m 0 x le_rfl)
      have ha : IntegrableOn (fun x ↦ |u 0 x - w m 0 x|) S volume :=
        ((hi_u0_cb K).sub hi_wm).abs
      have hb : IntegrableOn (fun x ↦ |w m 0 x - u₀ x|) S volume :=
        (hi_wm.sub (hi_u₀_cb K)).abs
      have htri : ∫ x in S, |u 0 x - u₀ x| ≤
          (∫ x in S, |u 0 x - w m 0 x|) + ∫ x in S, |w m 0 x - u₀ x| := by
        rw [← integral_add ha hb]
        exact setIntegral_mono ((hi_u0_cb K).sub (hi_u₀_cb K)).abs (ha.add hb)
          fun x ↦ abs_sub_le (u 0 x) (w m 0 x) (u₀ x)
      have hp1 : ∫ x in S, |u 0 x - w m 0 x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
        have hbig := integrableOn_abs_sub_of_bdd
          (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
          (hw_slice_meas m 0) (hu_slice_meas 0) (hw_bdd m 0 · le_rfl) (hu_bdd 0 le_rfl)
        simp_rw [abs_sub_comm (u 0 _)]
        simpa only [mul_one] using (setIntegral_mono_set hbig
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall (Metric.closedBall_subset_closedBall (by linarith)))).trans
          (hl1 m 0 ⟨le_rfl, by positivity⟩)
      have hp2 : ∫ x in S, |w m 0 x - u₀ x| ≤ εm m := by
        have hcongr : ∫ x in S, |w m 0 x - u₀ x| = ∫ x in S, |u₀m m x - u₀ x| :=
          integral_congr_ae (by
            filter_upwards [ae_restrict_of_ae (hw_sol m).ae_eq_zero] with x hx; rw [hx])
        rw [hcongr]
        have hsub : S ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Rm m) :=
          Metric.closedBall_subset_ball (by
            dsimp only [Rm]
            have : 0 ≤ M * (m + 2 : ℝ) := by positivity
            linarith)
        have hbig_u₀ := ((hu₀.locallyIntegrable le_top).integrableOn_isCompact
          (ProperSpace.isCompact_closedBall 0 (Rm m))).mono_set Metric.ball_subset_closedBall
        have hbig_u₀m : IntegrableOn (u₀m m) (Metric.ball 0 (Rm m)) volume :=
          Integrable.mono' (integrableOn_const (C := B) measure_ball_lt_top.ne)
            (hu₀m_cont m).measurable.aestronglyMeasurable
            (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu₀m_bdd m x)
        exact (setIntegral_mono_set (hbig_u₀m.sub hbig_u₀).abs
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall hsub)).trans (hu₀m_l1 m)
      linarith
    have hε_lim : Filter.Tendsto εm Filter.atTop (nhds 0) := by
      have heq : εm = fun m : ℕ ↦ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) := funext fun m ↦ by
        dsimp only [εm]
        have hcast : (-((m + 3 : ℕ) : ℤ)) = -(3 : ℤ) + -(m : ℤ) := by omega
        rw [hcast, zpow_add₀ (two_ne_zero (α := ℝ))]; norm_num
      rw [heq]
      simpa only [mul_zero] using tendsto_zpow_two_neg_atTop.const_mul (1 / 8 : ℝ)
    have hlim : Filter.Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-(m : ℤ)) + εm m)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using (tendsto_zpow_two_neg_atTop.const_mul 2).add hε_lim
    have hle0 : ∫ x in S, |u 0 x - u₀ x| ≤ 0 :=
      ge_of_tendsto (hlim.sub tendsto_const_nhds)
        (Filter.eventually_atTop.mpr ⟨K, fun m hm ↦ sub_nonneg.mpr (hle m hm)⟩) |>
        fun h ↦ by linarith
    exact le_antisymm hle0 (integral_nonneg fun _ ↦ abs_nonneg _)
  have hu_tendsto : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t₀ ≥ 0,
      Filter.Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 1 (volume.restrict K))
        (nhdsWithin t₀ (Set.Ici 0)) (nhds 0) := by
    intro K hK t₀ ht₀
    refine tendsto_eLpNorm_one_of_integral_abs_tendsto (fun t _ ↦ hu_slice_meas t) hu_bdd hK ht₀ ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R_K, hRK⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let K₀ : ℕ := ⌈max R_K 0⌉₊
    have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (K₀ + 1 : ℝ) :=
      hRK.trans (Metric.closedBall_subset_closedBall
        ((le_max_left R_K 0).trans ((Nat.le_ceil _).trans (by linarith))))
    have h2_lim : Filter.Tendsto (fun m : ℕ ↦ 2 * (2 : ℝ) ^ (-(m : ℤ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_zpow_two_neg_atTop.const_mul 2
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp h2_lim) (ε / 3) (by positivity))
    let m : ℕ := max (max K₀ (⌈t₀⌉₊ + 1)) M₀
    have hm_err : 2 * (2 : ℝ) ^ (-(m : ℤ)) < ε / 3 := by
      have h := hM₀ m (le_max_right _ _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hKm : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m + 1 : ℝ) :=
      hK_sub.trans (Metric.closedBall_subset_closedBall (by
        have : (K₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_left _ _))
        linarith))
    have ht₀_m : t₀ + 1 ≤ (m + 1 : ℝ) := by
      have h1 : t₀ ≤ (⌈t₀⌉₊ : ℝ) := Nat.le_ceil t₀
      have h2 : (⌈t₀⌉₊ + 1 : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (le_max_right K₀ (⌈t₀⌉₊ + 1)).trans (le_max_left _ M₀)
      linarith
    have hwm_ev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0),
        eLpNorm (fun x ↦ w m t x - w m t₀ x) 1 (volume.restrict K) < ENNReal.ofReal (ε / 3) :=
      ((hw_sol m).tendsto_l1 hK ht₀).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
    have hlt_ev : ∀ᶠ t in nhdsWithin t₀ (Set.Ici 0), t < t₀ + 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, hlt_ev, hwm_ev] with t ht ht_lt hwm_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hwm_int : IntegrableOn (fun x ↦ w m t x - w m t₀ x) K volume :=
      Integrable.mono' (integrableOn_const (C := 2 * B) hK.measure_lt_top.ne)
        ((hw_slice_meas m t).sub (hw_slice_meas m t₀)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_sub _ _).trans (by linarith [hw_bdd m t x ht, hw_bdd m t₀ x ht₀]))
    have hwm_real : ∫ x in K, |w m t x - w m t₀ x| < ε / 3 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hwm_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hwm_int] at hwm_lt
      have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hwm_lt
      simpa only [Real.norm_eq_abs] using hlt
    have hi1 := integrableOn_abs_sub_of_bdd hK.measure_lt_top (hu_slice_meas t)
      (hw_slice_meas m t) (hu_bdd t ht) (hw_bdd m t · ht)
    have hi2 := integrableOn_abs_sub_of_bdd hK.measure_lt_top (hw_slice_meas m t)
      (hw_slice_meas m t₀) (hw_bdd m t · ht) (hw_bdd m t₀ · ht₀)
    have hi3 := integrableOn_abs_sub_of_bdd hK.measure_lt_top (hw_slice_meas m t₀)
      (hu_slice_meas t₀) (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
    have htri : ∫ x in K, |u t x - u t₀ x| ≤
        (∫ x in K, |u t x - w m t x|) + (∫ x in K, |w m t x - w m t₀ x|) +
          ∫ x in K, |w m t₀ x - u t₀ x| := by
      have hi12 : IntegrableOn (fun x ↦ |u t x - w m t x| + |w m t x - w m t₀ x|) K volume :=
        hi1.add hi2
      rw [← integral_add hi1 hi2, ← integral_add hi12 hi3]
      refine setIntegral_mono (integrableOn_abs_sub_of_bdd hK.measure_lt_top
        (hu_slice_meas t) (hu_slice_meas t₀) (hu_bdd t ht) (hu_bdd t₀ ht₀))
        (hi12.add hi3) fun x ↦ ?_
      dsimp only [Pi.add_apply]
      linarith [abs_sub_le (u t x) (w m t x) (u t₀ x), abs_sub_le (w m t x) (w m t₀ x) (u t₀ x)]
    have hp1 : ∫ x in K, |u t x - w m t x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
      have hbig := integrableOn_abs_sub_of_bdd
        (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
        (hw_slice_meas m t) (hu_slice_meas t) (hw_bdd m t · ht) (hu_bdd t ht)
      simp_rw [abs_sub_comm (u t _)]
      simpa only [mul_one] using (setIntegral_mono_set hbig
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hKm)).trans (hl1 m t ⟨ht, by linarith⟩)
    have hp3 : ∫ x in K, |w m t₀ x - u t₀ x| ≤ 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
      have hbig := integrableOn_abs_sub_of_bdd
        (ProperSpace.isCompact_closedBall (0 : _) (m + 1 : ℝ)).measure_lt_top
        (hw_slice_meas m t₀) (hu_slice_meas t₀) (hw_bdd m t₀ · ht₀) (hu_bdd t₀ ht₀)
      simpa only [mul_one] using (setIntegral_mono_set hbig
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall hKm)).trans (hl1 m t₀ ⟨ht₀, by linarith⟩)
    linarith
  have hl1_conv := tendsto_cyl_l1_of_seqLimsup_bound hw_meas hw_bdd hu_meas hu_bdd hl1
  obtain ⟨hloc_u, hloc_Fu⟩ := locallyIntegrableOn_u_and_flux hF hu_meas hu_bdd_all
  refine ⟨u, ?_, ?_, hu_zero, hu_tendsto, hloc_u, hloc_Fu, fun k φ hφ ↦ ?_⟩
  · exact memLp_top_of_bound hu_meas.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun p ↦ by
        simpa [Function.uncurry, Real.norm_eq_abs] using hu_bdd_all p)
  · intro t ht
    exact (memLp_top_of_bound (hu_slice_meas t).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hu_bdd t ht x)
      ).locallyIntegrable le_top
  · exact ge_of_tendsto
      (tendsto_entropy_integral_of_l1_tendsto hF hB hw_meas
        (fun m t ht x ↦ hw_bdd m t x ht) hu_meas hu_bdd hl1_conv k hφ)
      (Filter.Eventually.of_forall fun m ↦ (hw_sol m).satisfiesKruzkovEntropyOn.entropy_ineq k hφ)

end GlobalExistence

end MeasureTheory
