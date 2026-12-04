module

public import PaperLib.Probability.SuperBrownianMotion.LogLaplacePDE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Semigroup, Scaling, Lipschitz Propagation, and $L^1$ Mass Evolution for Log-Laplace Solutions

This module establishes the Markovian semigroup law, spatial translation invariance, uniform
Lipschitz propagation on compact time intervals, parabolic scaling invariance, $L^1(\mathbb{R}^d)$
mass-evolution identities, and monotonicity of the rescaled total mass
$t \mapsto (1/\theta + t) \int_{\mathbb{R}^d} u_{\theta\psi}(t, x)\,\mathrm{d}x$ for the global
mild solution `ProbabilityTheory.logLaplaceSol` of the critical binary-branching log-Laplace
equation $\partial_t u = \frac{1}{2}\Delta u - u^2$.

## Main declarations

* `ProbabilityTheory.logLaplaceSol_add`, `ProbabilityTheory.logLaplaceSol_translate`,
  `ProbabilityTheory.exists_lipschitz_logLaplaceSol_of_lipschitz`,
  `ProbabilityTheory.logLaplaceSol_rescale`.
* `ProbabilityTheory.integrable_logLaplaceSol`,
  `ProbabilityTheory.integral_logLaplaceSol_add_eq`,
  `ProbabilityTheory.antitone_integral_logLaplaceSol`,
  `ProbabilityTheory.monotone_scaledMass_logLaplaceSol`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped ContDiff Interval NNReal

private lemma integral_mul_integral_triangle {a b M : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hφ_m : Measurable φ) (hφ_b : ∀ r ∈ Ioc a b, |φ r| ≤ M) :
    ∫ s in a..b, w s * ∫ r in a..s, φ r = ∫ r in a..b, (∫ s in r..b, w s) * φ r := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  set μab : Measure ℝ := volume.restrict (Ioc a b)
  set ψ : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then w p.1 * φ p.2 else 0
  have hw_ae : AEStronglyMeasurable w μab :=
    (hw.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hprod_ae : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ w p.1 * φ p.2) (μab.prod μab) :=
    (hw_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hφ_m.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hψ_ae : AEStronglyMeasurable ψ (μab.prod μab) :=
    (hprod_ae.indicator (measurableSet_le measurable_snd measurable_fst)).congr
      (ae_of_all _ fun p ↦ by by_cases h : p.2 ≤ p.1 <;> simp [ψ, h])
  have hψ_int : Integrable ψ (μab.prod μab) := by
    refine (integrable_const (max B 0 * max M 0)).mono' hψ_ae ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun p hp ↦ ?_
    simp only [ψ, Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul ((hB p.1 ⟨hp.1.1.le, hp.1.2⟩).trans (le_max_left _ _))
        ((hφ_b p.2 hp.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    · rw [abs_zero]; positivity
  have hL : ∫ p : ℝ × ℝ, ψ p ∂(μab.prod μab) = ∫ s in a..b, w s * ∫ r in a..s, φ r := by
    rw [integral_prod ψ hψ_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hset : Ioc a b ∩ Iic s = Ioc a s := by rw [Ioc_inter_Iic, min_eq_right hs.2]
    change ∫ r in Ioc a b, (if r ≤ s then w s * φ r else 0) = _
    rw [intervalIntegral.integral_of_le hs.1.le, ← integral_const_mul, ← hset,
      ← setIntegral_indicator measurableSet_Iic]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by by_cases h : r ≤ s <;> simp [h]
  have hR : ∫ p : ℝ × ℝ, ψ p ∂(μab.prod μab) = ∫ r in a..b, (∫ s in r..b, w s) * φ r := by
    rw [integral_prod_symm ψ hψ_int, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hset : Ioc a b ∩ Ici r = Icc r b := Set.ext fun s ↦
      ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_of_lt_of_le hr.1 h1, h2⟩, h1⟩⟩
    change ∫ s in Ioc a b, (if r ≤ s then w s * φ r else 0) = _
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hr.2]
    nth_rw 2 [← integral_Icc_eq_integral_Ioc]
    rw [← hset, ← setIntegral_indicator measurableSet_Ici]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by by_cases h : r ≤ s <;> simp [h]
  rw [← hL, hR]

/-! ### 1. Semigroup Law, Symmetries, and Lipschitz Propagation -/

section ScalingAndSymmetry

/-- **Semigroup property** of `logLaplaceSol`:
$u_\phi(t_1 + t_2, x) = u_{u_\phi(t_1, \cdot)}(t_2, x)$ for $t_1, t_2 \ge 0$. -/
theorem logLaplaceSol_add {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ (t₁ + t₂) x = logLaplaceSol (logLaplaceSol ϕ t₁) t₂ x := by
  set u := logLaplaceSol ϕ
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  have hu₁_m : Measurable (u t₁) := hu.1.comp (measurable_prodMk_left (x := t₁))
  have hu₁_nn : ∀ y, 0 ≤ u t₁ y := logLaplaceSol_nonneg hϕ_m hϕ_nn hϕ_b ht₁
  have hu₁_b : ∀ y, u t₁ y ≤ M := logLaplaceSol_le hϕ_m hϕ_nn hϕ_b ht₁
  set v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ u (t₁ + s) y
  have hv_sol : IsMildLogLaplaceSol (u t₁) v := by
    refine ⟨hu.1.comp ((measurable_const.add measurable_fst).prodMk measurable_snd),
      fun s hs y ↦ hu.2.1 (t₁ + s) (add_nonneg ht₁ hs) y,
      fun T _ ↦ ⟨M, fun s hs y ↦ logLaplaceSol_le hϕ_m hϕ_nn hϕ_b (add_nonneg ht₁ hs.1) y⟩,
      fun s hs y ↦ ?_⟩
    have husq_m : Measurable (Function.uncurry fun r z ↦ u r z ^ 2) := hu.1.pow_const 2
    have husq_b : ∀ r ∈ Icc 0 (t₁ + s), ∀ z, |u r z ^ 2| ≤ max M 0 ^ 2 := fun r hr z ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (hu.2.1 r hr.1 z)).trans_le
        ((logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hr.1 z).trans (le_max_left _ _))) 2
    have hcomp : ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ v r z ^ 2) y =
        ∫ q in t₁..(t₁ + s), sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y := by
      have heq := intervalIntegral.integral_comp_add_left
        (fun q ↦ sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y) t₁ (a := 0) (b := s)
      rw [add_zero] at heq
      refine (intervalIntegral.integral_congr fun r _ ↦ ?_).trans heq
      simp [v, show t₁ + s - (t₁ + r) = s - r from by ring]
    have hsplit : ∫ q in (0 : ℝ)..(t₁ + s), sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y =
        (∫ q in (0 : ℝ)..t₁, sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y) +
          ∫ q in t₁..(t₁ + s), sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (f := fun q ↦ sbmHeatSemigroup (t₁ + s - q) (fun z ↦ u q z ^ 2) y)
        ((intervalIntegrable_sbmHeatSemigroup (t := t₁ + s) husq_m husq_b
          ⟨add_nonneg ht₁ hs, le_rfl⟩ y).mono_set
          (by
            rw [uIcc_of_le ht₁, uIcc_of_le (by linarith)]
            exact Icc_subset_Icc_right (by linarith)))
        ((intervalIntegrable_sbmHeatSemigroup (t := t₁ + s) husq_m husq_b
          ⟨add_nonneg ht₁ hs, le_rfl⟩ y).mono_set
          (by
            rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
            exact Icc_subset_Icc_left ht₁))).symm
    have hI_m : Measurable (fun z ↦ ∫ q in (0 : ℝ)..t₁,
        sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z) := by
      have hsm : StronglyMeasurable (fun z ↦ ∫ q in (0 : ℝ)..t₁,
          sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z) := by
        classical
        have hm_pos : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × ℝ | 0 < q.2 ∧ q.2 ≤ t₁} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        have hh : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
            sbmHeatSemigroup (t₁ - q.2) (fun w ↦ u q.2 w ^ 2) q.1) :=
          stronglyMeasurable_sbmHeatSemigroup_comp husq_m
            (measurable_const.sub measurable_snd) measurable_snd measurable_fst
        have hfun : (fun z ↦ ∫ q in (0 : ℝ)..t₁,
            sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z) =
            (fun x ↦ ∫ y : ℝ, {q : EuclideanSpace ℝ (Fin d) × ℝ | 0 < q.2 ∧ q.2 ≤ t₁}.indicator
              (fun q ↦ sbmHeatSemigroup (t₁ - q.2) (fun w ↦ u q.2 w ^ 2) q.1) (x, y)) := by
          ext z
          rw [intervalIntegral.integral_of_le ht₁, ← integral_indicator measurableSet_Ioc]
          simp [Set.indicator, mem_Ioc]
        rw [hfun]
        exact (hh.indicator hm_pos).integral_prod_right' (ν := volume)
      exact hsm.measurable
    have hI_b : ∃ B, ∀ z, |∫ q in (0 : ℝ)..t₁,
        sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z| ≤ B :=
      ⟨t₁ * max M 0 ^ 2, fun z ↦ by
        have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t₁)
          (C := max M 0 ^ 2) (f := fun q ↦ sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z)
          fun q hq ↦ by
            rw [uIoc_of_le ht₁] at hq
            exact abs_sbmHeatSemigroup_le (husq_b q ⟨hq.1.le, hq.2.trans (by linarith)⟩) _ z
        simpa [Real.norm_eq_abs, abs_of_nonneg ht₁, mul_comm] using hn⟩
    have hPs : sbmHeatSemigroup s (u t₁) y +
        ∫ q in (0 : ℝ)..t₁, sbmHeatSemigroup (t₁ + s - q) (fun w ↦ u q w ^ 2) y =
        sbmHeatSemigroup (t₁ + s) ϕ y := by
      have hu1 : u t₁ = fun z ↦ sbmHeatSemigroup t₁ ϕ z -
          ∫ q in (0 : ℝ)..t₁, sbmHeatSemigroup (t₁ - q) (fun w ↦ u q w ^ 2) z :=
        funext fun z ↦ eq_sub_of_add_eq (hu.2.2.2 t₁ ht₁ z)
      have hP_m : Measurable (sbmHeatSemigroup t₁ ϕ) :=
        (stronglyMeasurable_sbmHeatSemigroup_comp (g := fun (_ : ℝ) w ↦ ϕ w)
          (hϕ_m.comp measurable_snd) (measurable_const (a := t₁))
          (measurable_const (a := (0 : ℝ))) measurable_id).measurable
      have hϕ_abs : ∀ z, |ϕ z| ≤ max M 0 := fun z ↦
        (abs_of_nonneg (hϕ_nn z)).trans_le ((hϕ_b z).trans (le_max_left _ _))
      rw [hu1, sbmHeatSemigroup_sub_fun hP_m ⟨max M 0, abs_sbmHeatSemigroup_le hϕ_abs t₁⟩
          hI_m hI_b s y,
        sbmHeatSemigroup_semigroup hs ht₁ hϕ_m ⟨max M 0, hϕ_abs⟩ y,
        sbmHeatSemigroup_integral_sbmHeatSemigroup ht₁ hs husq_m
          (fun q hq w ↦ husq_b q ⟨hq.1, hq.2.trans (by linarith)⟩ w) y]
      simp_rw [show ∀ q : ℝ, s + (t₁ - q) = t₁ + s - q from fun _ ↦ by ring, add_comm s t₁]
      ring
    linarith [hu.2.2.2 (t₁ + s) (add_nonneg ht₁ hs) y, hcomp, hsplit, hPs]
  exact logLaplaceSol_unique hu₁_m hu₁_nn hu₁_b hv_sol ht₂ x

/-- Spatial translation invariance of `logLaplaceSol`. -/
theorem logLaplaceSol_translate {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (t : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol (fun y ↦ ϕ (y + h)) t x = logLaplaceSol ϕ t (x + h) := by
  have h1 : Measurable (fun y ↦ ϕ (y + h)) := hϕ_m.comp (measurable_id.add_const h)
  by_cases ht : 0 ≤ t
  · have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
    have hv_sol : IsMildLogLaplaceSol (fun y ↦ ϕ (y + h))
        (fun s y ↦ logLaplaceSol ϕ s (y + h)) := by
      refine ⟨hu.1.comp (measurable_fst.prodMk (measurable_snd.add_const h)),
        fun s hs y ↦ hu.2.1 s hs (y + h), fun T hT ↦ hu.2.2.1 T hT |>.imp fun K hK s hs y ↦
          hK s hs (y + h), fun s hs y ↦ ?_⟩
      have hcongr : ∫ r in (0 : ℝ)..s,
          sbmHeatSemigroup (s - r) (fun z ↦ logLaplaceSol ϕ r (z + h) ^ 2) y =
          ∫ r in (0 : ℝ)..s,
            sbmHeatSemigroup (s - r) (fun z ↦ logLaplaceSol ϕ r z ^ 2) (y + h) :=
        intervalIntegral.integral_congr fun r _ ↦
          sbmHeatSemigroup_translate (s - r) (fun z ↦ logLaplaceSol ϕ r z ^ 2) y h
      rw [hcongr, sbmHeatSemigroup_translate]
      exact hu.2.2.2 s hs (y + h)
    exact (logLaplaceSol_unique h1 (fun y ↦ hϕ_nn (y + h)) (fun y ↦ hϕ_b (y + h))
      hv_sol ht x).symm
  · have ha : Measurable (fun y ↦ ϕ (y + h)) ∧ (∀ y, 0 ≤ ϕ (y + h)) ∧ ∃ M', ∀ y, ϕ (y + h) ≤ M' :=
      ⟨h1, fun y ↦ hϕ_nn (y + h), M, fun y ↦ hϕ_b (y + h)⟩
    have hb : Measurable ϕ ∧ (∀ y, 0 ≤ ϕ y) ∧ ∃ M', ∀ y, ϕ y ≤ M' := ⟨hϕ_m, hϕ_nn, M, hϕ_b⟩
    rw [logLaplaceSol_eq_choose ha, logLaplaceSol_eq_choose hb,
      (Classical.choose_spec (exists_mildLogLaplaceSol ha.1 ha.2.1 ha.2.2)).2 t (lt_of_not_ge ht) x,
      (Classical.choose_spec (exists_mildLogLaplaceSol hb.1 hb.2.1 hb.2.2)).2 t
        (lt_of_not_ge ht) (x + h)]

/-- Uniform spatial Lipschitz propagation for `logLaplaceSol` on compact time intervals $[0, T]$. -/
theorem exists_lipschitz_logLaplaceSol_of_lipschitz {d : ℕ} {M : ℝ} {L : ℝ≥0}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M) (hϕ_lip : LipschitzWith L ϕ) (T : ℝ) :
    ∃ L' : ℝ≥0, ∀ t ∈ Set.Icc 0 T, LipschitzWith L' (logLaplaceSol ϕ t) := by
  have hM : 0 ≤ M := (hϕ_nn 0).trans (hϕ_b 0)
  refine ⟨⟨Real.exp (2 * M * max T 0) * L, by positivity⟩, fun t ht ↦ ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hϕ_shift_m : Measurable (fun z ↦ ϕ (z + (y - x))) :=
    hϕ_lip.continuous.measurable.comp (measurable_id.add_const (y - x))
  have h1 := abs_logLaplaceSol_sub_le_sbmHeatSemigroup hϕ_lip.continuous.measurable hϕ_nn hϕ_b
    hϕ_shift_m (fun z ↦ hϕ_nn _) (fun z ↦ hϕ_b _) ht.1 x
  rw [logLaplaceSol_translate hϕ_lip.continuous.measurable hϕ_nn hϕ_b t x (y - x),
    add_sub_cancel] at h1
  have hP : sbmHeatSemigroup t (fun z ↦ |ϕ z - ϕ (z + (y - x))|) x ≤ (L : ℝ) * dist x y := by
    have hbd : ∀ z, |ϕ z - ϕ (z + (y - x))| ≤ (L : ℝ) * dist x y := fun z ↦ by
      rw [← Real.dist_eq]
      refine (hϕ_lip.dist_le_mul z (z + (y - x))).trans_eq ?_
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, ← dist_eq_norm, dist_comm]
    have hm := sbmHeatSemigroup_mono
      (continuous_abs.measurable.comp (hϕ_lip.continuous.measurable.sub hϕ_shift_m))
      ⟨(L : ℝ) * dist x y, fun z ↦ (abs_abs _).trans_le (hbd z)⟩
      measurable_const ⟨(L : ℝ) * dist x y, fun _ ↦ (abs_of_nonneg (by positivity)).le⟩
      hbd t x
    rwa [sbmHeatSemigroup_const] at hm
  rw [Real.dist_eq]
  calc |logLaplaceSol ϕ t x - logLaplaceSol ϕ t y|
      ≤ Real.exp (2 * M * t) * ((L : ℝ) * dist x y) := h1.trans (mul_le_mul_of_nonneg_left hP
        (Real.exp_pos _).le)
    _ = (Real.exp (2 * M * t) * (L : ℝ)) * dist x y := by ring
    _ ≤ (Real.exp (2 * M * max T 0) * (L : ℝ)) * dist x y := by
        gcongr
        exact ht.2.trans (le_max_left _ _)

/-- **Parabolic scaling invariance** of `logLaplaceSol`: for $\varepsilon > 0$ and $t \ge 0$,
$u_{\varepsilon^{-2}\phi(\varepsilon^{-1}\cdot)}(t, x) =
\varepsilon^{-2} u_\phi(\varepsilon^{-2} t, \varepsilon^{-1} x)$. -/
theorem logLaplaceSol_rescale {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol (fun y ↦ ε ^ (-2 : ℝ) * ϕ (ε⁻¹ • y)) t x =
      ε ^ (-2 : ℝ) * logLaplaceSol ϕ (ε ^ (-2 : ℝ) * t) (ε⁻¹ • x) := by
  set c : ℝ := ε ^ (-2 : ℝ)
  have hc : 0 < c := by positivity
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  set w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ c * logLaplaceSol ϕ (c * s) (ε⁻¹ • y)
  have hw_sol : IsMildLogLaplaceSol (fun y ↦ c * ϕ (ε⁻¹ • y)) w := by
    refine ⟨(hu.1.comp ((measurable_const.mul measurable_fst).prodMk
        ((measurable_const (a := ε⁻¹)).smul measurable_snd))).const_mul c,
      fun s hs y ↦ mul_nonneg hc.le (hu.2.1 (c * s) (mul_nonneg hc.le hs) _),
      fun T _ ↦ ⟨c * M, fun s hs y ↦ mul_le_mul_of_nonneg_left
        (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b (mul_nonneg hc.le hs.1) _) hc.le⟩,
      fun s hs y ↦ ?_⟩
    have hcongr : ∫ r in (0 : ℝ)..s, sbmHeatSemigroup (s - r) (fun z ↦ w r z ^ 2) y =
        c ^ 2 * ∫ r in (0 : ℝ)..s,
          sbmHeatSemigroup (c * s - c * r) (fun z ↦ logLaplaceSol ϕ (c * r) z ^ 2) (ε⁻¹ • y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [w]
      simp_rw [mul_pow]
      rw [sbmHeatSemigroup_smul (c ^ 2),
        sbmHeatSemigroup_rescale hε (f := fun z ↦ logLaplaceSol ϕ (c * r) z ^ 2)]
      simp only [c, mul_sub]
    have hcomp := intervalIntegral.integral_comp_mul_left (fun q ↦
      sbmHeatSemigroup (c * s - q) (fun z ↦ logLaplaceSol ϕ q z ^ 2) (ε⁻¹ • y)) hc.ne'
      (a := 0) (b := s)
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hinit : sbmHeatSemigroup s (fun z ↦ c * ϕ (ε⁻¹ • z)) y =
        c * sbmHeatSemigroup (c * s) ϕ (ε⁻¹ • y) := by
      rw [sbmHeatSemigroup_smul, sbmHeatSemigroup_rescale hε]
    have hcalc : c * ∫ r in (0 : ℝ)..(c * s),
        sbmHeatSemigroup (c * s - r) (fun z ↦ logLaplaceSol ϕ r z ^ 2) (ε⁻¹ • y) =
        c ^ 2 * ∫ r in (0 : ℝ)..s,
          sbmHeatSemigroup (c * s - c * r) (fun z ↦ logLaplaceSol ϕ (c * r) z ^ 2) (ε⁻¹ • y) := by
      rw [hcomp]; field_simp [hc.ne']
    rw [hcongr, ← hcalc, hinit, show w s y = c * logLaplaceSol ϕ (c * s) (ε⁻¹ • y) from rfl,
      ← mul_add, hu.2.2.2 (c * s) (mul_nonneg hc.le hs) (ε⁻¹ • y)]
  have hϕ_sc_m : Measurable (fun y ↦ c * ϕ (ε⁻¹ • y)) :=
    (hϕ_m.comp ((measurable_const (a := ε⁻¹)).smul measurable_id)).const_mul c
  exact (logLaplaceSol_unique hϕ_sc_m (fun y ↦ mul_nonneg hc.le (hϕ_nn _))
    (fun y ↦ mul_le_mul_of_nonneg_left (hϕ_b _) hc.le) hw_sol ht x).symm

end ScalingAndSymmetry

/-! ### 2. $L^1(\mathbb{R}^d)$ Mass Evolution and Rescaled-Mass Monotonicity -/

section MassEvolution

/-- $L^1(\mathbb{R}^d)$-integrability preservation for `logLaplaceSol ϕ t` when $t \ge 0$. -/
theorem integrable_logLaplaceSol {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hϕ_int : Integrable ϕ volume) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (logLaplaceSol ϕ t) volume := by
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  refine (integrable_sbmHeatSemigroup ht hϕ_int).mono'
    (hu.1.comp (measurable_prodMk_left (x := t))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
      sbmHeatSemigroup (t - s) (fun y ↦ logLaplaceSol ϕ s y ^ 2) x :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (hu.2.1 t ht x)]
  linarith [hu.2.2.2 t ht x]

private lemma integral_logLaplaceSol_eq {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hϕ_int : Integrable ϕ volume) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, logLaplaceSol ϕ t x =
      (∫ x, ϕ x) - ∫ s in (0 : ℝ)..t, ∫ x, logLaplaceSol ϕ s x ^ 2 := by
  set u := logLaplaceSol ϕ
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  set F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s x ↦ sbmHeatSemigroup (t - s) (fun y ↦ u s y ^ 2) x
  have hF_sm : StronglyMeasurable (Function.uncurry F) := by
    change StronglyMeasurable fun b : ℝ × EuclideanSpace ℝ (Fin d) ↦
      sbmHeatSemigroup (t - b.1) (fun y ↦ u b.1 y ^ 2) b.2
    have husq_m : Measurable (Function.uncurry fun r y ↦ u r y ^ 2) := hu.1.pow_const 2
    exact stronglyMeasurable_sbmHeatSemigroup_comp husq_m
      (measurable_const.sub measurable_fst) measurable_fst measurable_snd
  have husq_int : ∀ s, 0 ≤ s → Integrable (fun y ↦ u s y ^ 2) volume := fun s hs ↦
    ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hs).const_mul M).mono'
      ((hu.1.comp (measurable_prodMk_left (x := s))).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hu.2.1 s hs y), sq]
        exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hs y) (hu.2.1 s hs y))
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) := by
    rw [integrable_prod_iff hF_sm.aestronglyMeasurable]
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        integrable_sbmHeatSemigroup (sub_nonneg.mpr hs.2) (husq_int s hs.1.le), ?_⟩
    have hsm_int : StronglyMeasurable (fun s ↦ ∫ x, ‖F s x‖) :=
      hF_sm.norm.integral_prod_right
    refine (integrableOn_const (C := max M 0 * ∫ x, |ϕ x|) (hs := measure_Ioc_lt_top.ne)).mono'
      hsm_int.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have h1 : ∫ x, ‖F s x‖ = ∫ x, F s x :=
      integral_congr_ae (ae_of_all _ fun x ↦
        (Real.norm_eq_abs _).trans
          (abs_of_nonneg (sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) _ _)))
    change ‖∫ y, ‖F s y‖‖ ≤ _
    rw [h1, integral_sbmHeatSemigroup_eq (sub_nonneg.mpr hs.2) (husq_int s hs.1.le)]
    have hbd1 : ∫ x, u s x ^ 2 ≤ M * ∫ x, u s x := by
      rw [← integral_const_mul]
      exact integral_mono (husq_int s hs.1.le) ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int
        hs.1.le).const_mul M) fun x ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hs.1.le x)
            (hu.2.1 s hs.1.le x)
    have hbd2 : ∫ x, u s x ≤ ∫ x, ϕ x := by
      have hle : ∀ x, u s x ≤ sbmHeatSemigroup s ϕ x := fun x ↦ by
        have hnn : 0 ≤ ∫ r in (0 : ℝ)..s,
            sbmHeatSemigroup (s - r) (fun z ↦ u r z ^ 2) x :=
          intervalIntegral.integral_nonneg hs.1.le fun r _ ↦
            sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) (s - r) x
        linarith [hu.2.2.2 s hs.1.le x]
      exact (integral_mono (integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hs.1.le)
        (integrable_sbmHeatSemigroup hs.1.le hϕ_int) hle).trans_eq
        (integral_sbmHeatSemigroup_eq hs.1.le hϕ_int)
    have hM0 : 0 ≤ max M 0 := le_max_right _ _
    have hΦ_le : ∫ x, ϕ x ≤ ∫ x, |ϕ x| := integral_mono hϕ_int hϕ_int.abs fun x ↦ le_abs_self _
    have hpos : 0 ≤ ∫ x, u s x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc ∫ x, u s x ^ 2 ≤ M * ∫ x, u s x := hbd1
      _ ≤ max M 0 * ∫ x, u s x := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (integral_nonneg fun x ↦ hu.2.1 s hs.1.le x)
      _ ≤ max M 0 * ∫ x, |ϕ x| := mul_le_mul_of_nonneg_left (hbd2.trans hΦ_le) hM0
  have hI_int : Integrable (fun x ↦ ∫ s in (0 : ℝ)..t, F s x) volume := by
    have heq : (fun x ↦ ∫ s in (0 : ℝ)..t, F s x) =
        fun x ↦ ∫ s, F s x ∂volume.restrict (Ioc 0 t) :=
      funext fun _ ↦ intervalIntegral.integral_of_le ht
    rw [heq]; exact hF_int.integral_prod_right
  have hswap := intervalIntegral_integral_swap (a := 0) (b := t) (f := F)
    (by simpa [uIoc_of_le ht] using hF_int)
  have hint_eq : (∫ x, u t x) + ∫ x, (∫ s in (0 : ℝ)..t, F s x) = ∫ x, sbmHeatSemigroup t ϕ x := by
    rw [← integral_add (integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int ht) hI_int]
    exact integral_congr_ae (ae_of_all _ fun x ↦ hu.2.2.2 t ht x)
  have hF_swap : ∫ x, (∫ s in (0 : ℝ)..t, F s x) = ∫ s in (0 : ℝ)..t, ∫ x, u s x ^ 2 := by
    rw [← hswap]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    exact integral_sbmHeatSemigroup_eq (sub_nonneg.mpr hs.2) (husq_int s hs.1)
  rw [integral_sbmHeatSemigroup_eq ht hϕ_int] at hint_eq
  linarith [hint_eq, hF_swap]

private lemma intervalIntegrable_integral_logLaplaceSol_sq {d : ℕ} {M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hϕ_int : Integrable ϕ volume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ ∫ x, logLaplaceSol ϕ s x ^ 2) volume a b := by
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  have hsm : StronglyMeasurable (fun s ↦ ∫ x, logLaplaceSol ϕ s x ^ 2) :=
    (hu.1.pow_const 2).stronglyMeasurable.integral_prod_right
  refine (intervalIntegrable_const (c := max M 0 * ∫ x, |ϕ x|)).mono_fun'
    hsm.aestronglyMeasurable ?_
  rw [uIoc_of_le (a := a) (b := b) hab]
  refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
  have hs0 : 0 ≤ s := ha.trans hs.1.le
  have husq_int : Integrable (fun x ↦ logLaplaceSol ϕ s x ^ 2) volume :=
    ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hs0).const_mul M).mono'
      ((hu.1.comp (measurable_prodMk_left (x := s))).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hu.2.1 s hs0 x), sq]
        exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hs0 x) (hu.2.1 s hs0 x))
  have h1 : ∫ x, logLaplaceSol ϕ s x ^ 2 ≤ M * ∫ x, logLaplaceSol ϕ s x := by
    rw [← integral_const_mul]
    refine integral_mono (f := fun x ↦ logLaplaceSol ϕ s x ^ 2)
      (g := fun x ↦ M * logLaplaceSol ϕ s x) husq_int
      ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hs0).const_mul M) fun x ↦ ?_
    dsimp only
    rw [sq]
    exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hs0 x) (hu.2.1 s hs0 x)
  have h2 : ∫ x, logLaplaceSol ϕ s x ≤ ∫ x, |ϕ x| := by
    refine (integral_mono (integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hs0)
      (integrable_sbmHeatSemigroup hs0 hϕ_int) fun x ↦ ?_).trans
      ((integral_sbmHeatSemigroup_eq hs0 hϕ_int).symm ▸ integral_mono hϕ_int hϕ_int.abs
        fun x ↦ le_abs_self _)
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..s,
        sbmHeatSemigroup (s - r) (fun z ↦ logLaplaceSol ϕ r z ^ 2) x :=
      intervalIntegral.integral_nonneg hs0 fun r _ ↦
        sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) (s - r) x
    linarith [hu.2.2.2 s hs0 x]
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  calc ∫ x, logLaplaceSol ϕ s x ^ 2 ≤ M * ∫ x, logLaplaceSol ϕ s x := h1
    _ ≤ max M 0 * ∫ x, logLaplaceSol ϕ s x := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (integral_nonneg fun x ↦ hu.2.1 s hs0 x)
    _ ≤ max M 0 * ∫ x, |ϕ x| := mul_le_mul_of_nonneg_left h2 (le_max_right _ _)

/-- **$L^1(\mathbb{R}^d)$ mass-evolution identity** for `logLaplaceSol`: for $0 \le t_1 \le t_2$,
$\int u(t_2, x)\,\mathrm{d}x =
\int u(t_1, x)\,\mathrm{d}x - \int_{t_1}^{t_2}\int u(s, x)^2\,\mathrm{d}x\,\mathrm{d}s$. -/
theorem integral_logLaplaceSol_add_eq {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hϕ_int : Integrable ϕ volume) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ x, logLaplaceSol ϕ t₂ x =
      (∫ x, logLaplaceSol ϕ t₁ x) - ∫ s in t₁..t₂, ∫ x, logLaplaceSol ϕ s x ^ 2 := by
  have h1 := integral_logLaplaceSol_eq hϕ_m hϕ_nn hϕ_b hϕ_int ht₁
  have h2 := integral_logLaplaceSol_eq hϕ_m hϕ_nn hϕ_b hϕ_int (ht₁.trans h12)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_integral_logLaplaceSol_sq hϕ_m hϕ_nn hϕ_b hϕ_int le_rfl ht₁)
    (intervalIntegrable_integral_logLaplaceSol_sq hϕ_m hϕ_nn hϕ_b hϕ_int ht₁ h12)
  linarith

/-- Nonincreasing monotonicity of the total $L^1(\mathbb{R}^d)$ mass
$t \mapsto \int u_\phi(t, x)\,\mathrm{d}x$. -/
theorem antitone_integral_logLaplaceSol {d : ℕ} {M : ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_b : ∀ x, ϕ x ≤ M)
    (hϕ_int : Integrable ϕ volume) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    ∫ x, logLaplaceSol ϕ t₂ x ≤ ∫ x, logLaplaceSol ϕ t₁ x := by
  have hnn : 0 ≤ ∫ s in t₁..t₂, ∫ x, logLaplaceSol ϕ s x ^ 2 :=
    intervalIntegral.integral_nonneg h12 fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [integral_logLaplaceSol_add_eq hϕ_m hϕ_nn hϕ_b hϕ_int ht₁ h12]

/-- Monotonicity of the rescaled mass
$t \mapsto (1 / \theta + t) \int u_{\theta\psi}(t, x)\,\mathrm{d}x$
for $0 \le \psi \le 1$, $\psi \in L^1(\mathbb{R}^d)$, and $\theta > 0$. -/
theorem monotone_scaledMass_logLaplaceSol {d : ℕ} {θ : ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ : 0 < θ) (hψ_m : Measurable ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hψ_le : ∀ x, ψ x ≤ 1) (hψ_int : Integrable ψ volume)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    (1 / θ + t₁) * ∫ x, logLaplaceSol (fun y ↦ θ * ψ y) t₁ x ≤
      (1 / θ + t₂) * ∫ x, logLaplaceSol (fun y ↦ θ * ψ y) t₂ x := by
  set ϕ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ θ * ψ y
  have hϕ_m : Measurable ϕ := hψ_m.const_mul θ
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ mul_nonneg hθ.le (hψ_nn x)
  have hϕ_b : ∀ x, ϕ x ≤ θ := fun x ↦ by simpa [ϕ] using mul_le_mul_of_nonneg_left (hψ_le x) hθ.le
  have hϕ_int : Integrable ϕ volume := hψ_int.const_mul θ
  set u := logLaplaceSol ϕ
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  set I : ℝ → ℝ := fun s ↦ ∫ x, u s x
  set J : ℝ → ℝ := fun r ↦ ∫ x, u r x ^ 2
  have hJ_int : IntervalIntegrable J volume t₁ t₂ :=
    intervalIntegrable_integral_logLaplaceSol_sq hϕ_m hϕ_nn hϕ_b hϕ_int ht₁ h12
  have hI_eq : ∀ s ∈ Icc t₁ t₂, I s = I t₁ - ∫ r in t₁..s, J r := fun s hs ↦
    integral_logLaplaceSol_add_eq hϕ_m hϕ_nn hϕ_b hϕ_int ht₁ hs.1
  have hprim_cont : ContinuousOn (fun s ↦ ∫ r in t₁..s, J r) (Icc t₁ t₂) :=
    (intervalIntegral.continuousOn_primitive_interval' hJ_int left_mem_uIcc).mono
      (by rw [uIcc_of_le h12])
  have hI_cont : ContinuousOn I (Icc t₁ t₂) :=
    (continuousOn_const.sub hprim_cont).congr fun s hs ↦ hI_eq s hs
  have htri : ∫ s in t₁..t₂, I s = (t₂ - t₁) * I t₁ - ∫ r in t₁..t₂, (t₂ - r) * J r := by
    have heq : ∫ s in t₁..t₂, I s = ∫ s in t₁..t₂, (I t₁ - (1 : ℝ) * ∫ r in t₁..s, J r) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le h12] at hs; simp [hI_eq s hs]
    rw [heq, intervalIntegral.integral_sub (f := fun _ ↦ I t₁)
        (g := fun s ↦ (1 : ℝ) * ∫ r in t₁..s, J r) intervalIntegrable_const
        ((continuousOn_const.mul hprim_cont).intervalIntegrable_of_Icc h12),
      intervalIntegral.integral_const, smul_eq_mul,
      integral_mul_integral_triangle h12 continuousOn_const
        ((hu.1.pow_const 2).stronglyMeasurable.integral_prod_right).measurable
        (fun r hr ↦ by
          have hr0 : 0 ≤ r := ht₁.trans hr.1.le
          have husq_int : Integrable (fun x ↦ u r x ^ 2) volume :=
            ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hr0).const_mul θ).mono'
              ((hu.1.comp (measurable_prodMk_left (x := r))).pow_const 2).aestronglyMeasurable
              (ae_of_all _ fun x ↦ by
                rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hu.2.1 r hr0 x), sq]
                exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hr0 x)
                  (hu.2.1 r hr0 x))
          have h1 : J r ≤ θ * I r := by
            rw [← integral_const_mul]
            exact integral_mono husq_int ((integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hr0
              ).const_mul θ) fun x ↦ by
                rw [sq]; exact mul_le_mul_of_nonneg_right (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hr0 x)
                  (hu.2.1 r hr0 x)
          have h2 : I r ≤ ∫ x, |ϕ x| := by
            refine (integral_mono (integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hr0)
              (integrable_sbmHeatSemigroup hr0 hϕ_int) fun x ↦ ?_).trans
              ((integral_sbmHeatSemigroup_eq hr0 hϕ_int).symm ▸ integral_mono hϕ_int hϕ_int.abs
                fun x ↦ le_abs_self _)
            have hnn : 0 ≤ ∫ q in (0 : ℝ)..r,
                sbmHeatSemigroup (r - q) (fun z ↦ u q z ^ 2) x :=
              intervalIntegral.integral_nonneg hr0 fun q _ ↦
                sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) (r - q) x
            linarith [hu.2.2.2 r hr0 x]
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hθ.le))]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rfl
  have hI_int : IntervalIntegrable I volume t₁ t₂ := hI_cont.intervalIntegrable_of_Icc h12
  have hJr_int : IntervalIntegrable (fun r ↦ (1 / θ + r) * J r) volume t₁ t₂ :=
    hJ_int.continuousOn_mul (continuous_const.add continuous_id).continuousOn
  have hdiff : (1 / θ + t₂) * I t₂ - (1 / θ + t₁) * I t₁ =
      ∫ r in t₁..t₂, (I r - (1 / θ + r) * J r) := by
    have h0 : (1 / θ + t₂) * (I t₂ - I t₁) = -∫ r in t₁..t₂, (1 / θ + t₂) * J r := by
      rw [hI_eq t₂ ⟨h12, le_rfl⟩, intervalIntegral.integral_const_mul]; ring
    have hJsub : IntervalIntegrable (fun r ↦ (t₂ - r) * J r) volume t₁ t₂ :=
      hJ_int.continuousOn_mul (continuousOn_const.sub continuousOn_id)
    have hsplit : (∫ r in t₁..t₂, (1 / θ + t₂) * J r) - ∫ r in t₁..t₂, (t₂ - r) * J r =
        ∫ r in t₁..t₂, (1 / θ + r) * J r := by
      rw [← intervalIntegral.integral_sub (f := fun r ↦ (1 / θ + t₂) * J r)
        (g := fun r ↦ (t₂ - r) * J r) (hJ_int.const_mul (1 / θ + t₂)) hJsub]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsub : ∫ r in t₁..t₂, (I r - (1 / θ + r) * J r) =
        (∫ r in t₁..t₂, I r) - ∫ r in t₁..t₂, (1 / θ + r) * J r :=
      intervalIntegral.integral_sub hI_int hJr_int
    linarith
  have hint_nn : 0 ≤ ∫ r in t₁..t₂, (I r - (1 / θ + r) * J r) := by
    refine intervalIntegral.integral_nonneg h12 fun r hr ↦ ?_
    have hr0 : 0 ≤ r := ht₁.trans hr.1
    have hur_int : Integrable (u r) volume := integrable_logLaplaceSol hϕ_m hϕ_nn hϕ_b hϕ_int hr0
    have husq_int : Integrable (fun x ↦ u r x ^ 2) volume :=
      (hur_int.const_mul θ).mono'
        ((hu.1.comp (measurable_prodMk_left (x := r))).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg (hu.2.1 r hr0 x), sq]
          exact mul_le_mul_of_nonneg_right
            (logLaplaceSol_le hϕ_m hϕ_nn hϕ_b hr0 x) (hu.2.1 r hr0 x))
    have hrew : I r - (1 / θ + r) * J r = ∫ x, (u r x - (1 / θ + r) * u r x ^ 2) := by
      rw [integral_sub hur_int (husq_int.const_mul _), integral_const_mul]
    rw [hrew]
    refine integral_nonneg fun x ↦ ?_
    have hub : u r x ≤ θ / (1 + θ * r) :=
      logLaplaceSol_le_div hϕ_m hϕ_nn hϕ_b hr0 x
    have hfac : 0 ≤ 1 - (1 / θ + r) * u r x := by
      have h1 : (1 / θ + r) * u r x ≤ (1 / θ + r) * (θ / (1 + θ * r)) :=
        mul_le_mul_of_nonneg_left hub (by positivity)
      have h2 : (1 / θ + r) * (θ / (1 + θ * r)) = 1 := by field_simp [hθ.ne']
      linarith
    have heq : u r x - (1 / θ + r) * u r x ^ 2 = u r x * (1 - (1 / θ + r) * u r x) := by ring
    rw [heq]
    exact mul_nonneg (hu.2.1 r hr0 x) hfac
  exact sub_nonneg.mp (hdiff.trans_ge hint_nn)

end MassEvolution

end ProbabilityTheory
