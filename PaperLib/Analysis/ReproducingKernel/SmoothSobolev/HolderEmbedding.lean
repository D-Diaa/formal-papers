module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
public import PaperLib.NumericalAnalysis.NeuralNetwork.Approximation

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Kernel Feature Maps and the Cucker--Smale RKHS-to-Hölder Embedding

This module establishes higher-order Fréchet smoothness of Hilbert feature maps and the
Cucker--Smale embedding of smooth reproducing kernel Hilbert spaces into multivariate Hölder
spaces:

1. **Feature-map regularity (`RKHS.contDiffOn_of_inner_eq`)**:
   if a map `Φ : E → H` into a real Hilbert space satisfies `⟪Φ x, Φ y⟫_ℝ = K (x, y)` on
   `U ×ˢ U` for an open set `U` and a `C^{2n}` kernel `K`, then `Φ` is `C^n` on `U`.
   Specializes to `RKHS.contDiffOn_kolmogorovFeature` and `RKHS.contDiffOn_kerFun`.
2. **Compact derivative operator-norm bounds (`RKHS.exists_iteratedFDeriv_bound_of_isCompact`)**:
   uniform operator-norm bounds on `iteratedFDeriv ℝ k (fun y ↦ ⟪v, Φ y⟫_ℝ) x` for `k ≤ s + 1`
   and Lipschitz bounds on `iteratedFDeriv ℝ s` over any compact subset `𝓩 ⊆ U`.
3. **Cucker--Smale RKHS-to-Hölder embedding (`RKHS.inHolderClass_of_contDiffOn_kernel`)**:
   for `d ≥ 1`, `lam > 0`, and `K` of class `C^{2 * (⌊lam⌋₊ + 1)}` on an open neighborhood of
   `unitCube d ×ˢ unitCube d`, every `f : H` belongs to
   `NeuralNetwork.InHolderClass d lam (C * ‖f‖)`, with specialization
   `RKHS.inHolderClass_kolmogorovSpace`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace ContDiff
open MeasureTheory Filter Topology Metric

namespace RKHS

section SmoothFeatureAndHolder

private lemma second_diff_tendsto_of_contDiffAt {g : ℝ × ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (0, 0)) :
    Tendsto
      (fun p : ℝ × ℝ ↦ p.1⁻¹ * p.2⁻¹ * (g (p.1, p.2) - g (p.1, 0) - g (0, p.2) + g (0, 0)))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
      (𝓝 (fderiv ℝ (fun b ↦ fderiv ℝ g (0, b) (1, 0)) 0 1)) := by
  obtain ⟨u, hu, hgu⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (by simp)).mp hg
  rw [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hu
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hu
  let D1 : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ g q (1, 0)
  let D12 : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fun b ↦ D1 (q.1, b)) q.2 1
  have hball_cd : ContDiffOn ℝ 2 g (Metric.ball (0, 0) δ) := hgu.mono hδ_sub
  have hD1_cd : ContDiffOn ℝ 1 D1 (Metric.ball (0, 0) δ) := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ g) (Metric.ball (0, 0) δ) :=
      hball_cd.fderiv_of_isOpen Metric.isOpen_ball le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn hfd
  have hD12_eq : ∀ q ∈ Metric.ball (0, 0) δ,
      D12 q = fderiv ℝ D1 q (0, 1) := by
    intro q hq
    have hdiff : DifferentiableAt ℝ D1 q :=
      (hD1_cd.differentiableOn one_ne_zero q hq).differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)
    have hcomp : HasDerivAt (fun b ↦ D1 (q.1, b)) (fderiv ℝ D1 q (0, 1)) q.2 := by
      have hp : HasDerivAt (fun b : ℝ ↦ (q.1, b)) (0, 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact hdiff.hasFDerivAt.comp_hasDerivAt q.2 hp
    have h1 : D12 q = deriv (fun b ↦ D1 (q.1, b)) q.2 := by
      change (fderiv ℝ (fun b ↦ D1 (q.1, b)) q.2) 1 = _
      rw [fderiv_eq_smul_deriv, one_smul]
    rw [h1, hcomp.deriv]
  have hD12_cont : ContinuousOn D12 (Metric.ball (0, 0) δ) := by
    have hfd1 : ContinuousOn (fderiv ℝ D1) (Metric.ball (0, 0) δ) :=
      hD1_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hclm : ContinuousOn (fun q ↦ fderiv ℝ D1 q (0, 1)) (Metric.ball (0, 0) δ) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn hfd1
    exact hclm.congr hD12_eq
  have hD12_cat : ContinuousAt D12 (0, 0) :=
    hD12_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  have hint_eq : ∀ t s : ℝ, |t| < δ → |s| < δ → t ≠ 0 → s ≠ 0 →
      t⁻¹ * s⁻¹ * (g (t, s) - g (t, 0) - g (0, s) + g (0, 0)) =
        ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, D12 (α * t, β * s) := by
    intro t s ht hs ht0 hs0
    have hmem : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
        (α * t, β * s) ∈ Metric.ball (0, 0) δ := by
      intro α hα β hβ
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
      have ha : |α * t| < δ := by
        rw [abs_mul, abs_of_nonneg hα.1]
        exact (mul_le_of_le_one_left (abs_nonneg t) hα.2).trans_lt ht
      have hb : |β * s| < δ := by
        rw [abs_mul, abs_of_nonneg hβ.1]
        exact (mul_le_of_le_one_left (abs_nonneg s) hβ.2).trans_lt hs
      exact max_lt ha hb
    have hftc1 : ∀ b : ℝ, |b| < δ →
        g (t, b) - g (0, b) = t * ∫ α in (0 : ℝ)..1, D1 (α * t, b) := by
      intro b hb
      have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x ↦ g (x * t, b)) (t * D1 (α * t, b)) α := by
        intro α hα
        rw [Set.uIcc_of_le zero_le_one] at hα
        have hpt : (α * t, b) ∈ Metric.ball (0, 0) δ := by
          simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
          have ha : |α * t| < δ := by
            rw [abs_mul, abs_of_nonneg hα.1]
            exact (mul_le_of_le_one_left (abs_nonneg t) hα.2).trans_lt ht
          exact max_lt ha hb
        have hgdiff : DifferentiableAt ℝ g (α * t, b) :=
          (hball_cd.differentiableOn (by simp) _ hpt).differentiableAt
            (Metric.isOpen_ball.mem_nhds hpt)
        have hlin : HasDerivAt (fun x : ℝ ↦ (x * t, b)) (t, 0) α := by
          have h1 : HasDerivAt (fun x : ℝ ↦ x * t) t α := by
            simpa using (hasDerivAt_id α).mul_const t
          exact h1.prodMk (hasDerivAt_const α b)
        have hcomp := hgdiff.hasFDerivAt.comp_hasDerivAt α hlin
        have hsmul : (fderiv ℝ g (α * t, b)) (t, 0) = t * D1 (α * t, b) := by
          have hpair : ((t, 0) : ℝ × ℝ) = t • (1, 0) := by ext <;> simp
          rw [hpair, map_smul, smul_eq_mul]
        rw [hsmul] at hcomp
        exact hcomp
      have hint : IntervalIntegrable (fun α ↦ t * D1 (α * t, b)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun α hα ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hα
        have hpt : (α * t, b) ∈ Metric.ball (0, 0) δ := by
          simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
          have ha : |α * t| < δ := by
            rw [abs_mul, abs_of_nonneg hα.1]
            exact (mul_le_of_le_one_left (abs_nonneg t) hα.2).trans_lt ht
          exact max_lt ha hb
        have hc : ContinuousAt (fun x ↦ t * D1 (x * t, b)) α := by
          let hmap : ℝ → ℝ × ℝ := fun x ↦ (x * t, b)
          have hmap_c : Continuous hmap := by fun_prop
          have hD1c : ContinuousAt D1 (hmap α) :=
            hD1_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt)
          exact continuousAt_const.mul (hD1c.comp hmap_c.continuousAt)
        exact hc.continuousWithinAt
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [one_mul, zero_mul] at heq
      rw [← intervalIntegral.integral_const_mul, heq]
    have hftc2 : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        D1 (α * t, s) - D1 (α * t, 0) = s * ∫ β in (0 : ℝ)..1, D12 (α * t, β * s) := by
      intro α hα
      have hderiv : ∀ β ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ D1 (α * t, y * s)) (s * D12 (α * t, β * s)) β := by
        intro β hβ
        rw [Set.uIcc_of_le zero_le_one] at hβ
        have hpt := hmem α hα β hβ
        have hD1diff : DifferentiableAt ℝ (fun y ↦ D1 (α * t, y)) (β * s) := by
          have h1 : DifferentiableAt ℝ D1 (α * t, β * s) :=
            (hD1_cd.differentiableOn one_ne_zero _ hpt).differentiableAt
              (Metric.isOpen_ball.mem_nhds hpt)
          exact h1.comp (β * s) ((differentiableAt_const _).prodMk differentiableAt_id)
        have hlin : HasDerivAt (fun y : ℝ ↦ y * s) s β := by
          simpa using (hasDerivAt_id β).mul_const s
        have hcomp := hD1diff.hasDerivAt.comp β hlin
        have hsmul : deriv (fun y ↦ D1 (α * t, y)) (β * s) * s = s * D12 (α * t, β * s) := by
          have h1 : D12 (α * t, β * s) = deriv (fun y ↦ D1 (α * t, y)) (β * s) := by
            change (fderiv ℝ (fun y ↦ D1 (α * t, y)) (β * s)) 1 = _
            rw [fderiv_eq_smul_deriv, one_smul]
          rw [h1, mul_comm]
        rw [hsmul] at hcomp
        exact hcomp
      have hint : IntervalIntegrable (fun β ↦ s * D12 (α * t, β * s)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable fun β hβ ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hβ
        have hpt := hmem α hα β hβ
        let hmap : ℝ → ℝ × ℝ := fun y ↦ (α * t, y * s)
        have hmap_c : Continuous hmap := by fun_prop
        have hD12c : ContinuousAt D12 (hmap β) :=
          hD12_cont.continuousAt (Metric.isOpen_ball.mem_nhds hpt)
        have hc : ContinuousAt (fun y ↦ s * D12 (α * t, y * s)) β :=
          continuousAt_const.mul (hD12c.comp hmap_c.continuousAt)
        exact hc.continuousWithinAt
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      simp only [one_mul, zero_mul] at heq
      rw [← intervalIntegral.integral_const_mul, heq]
    have h1 := hftc1 s hs
    have h0 := hftc1 0 (by simpa using hδ_pos)
    have hint_s : IntervalIntegrable (fun α ↦ D1 (α * t, s)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun α hα ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hα
      have hpt := hmem α hα 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul] at hpt
      let hmap : ℝ → ℝ × ℝ := fun x ↦ (x * t, s)
      have hmap_c : Continuous hmap := by fun_prop
      have hc : ContinuousAt D1 (hmap α) :=
        hD1_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt)
      exact (hc.comp hmap_c.continuousAt).continuousWithinAt
    have hint_0 : IntervalIntegrable (fun α ↦ D1 (α * t, 0)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun α hα ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hα
      have hpt := hmem α hα 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_mul] at hpt
      let hmap : ℝ → ℝ × ℝ := fun x ↦ (x * t, 0)
      have hmap_c : Continuous hmap := by fun_prop
      have hc : ContinuousAt D1 (hmap α) :=
        hD1_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt)
      exact (hc.comp hmap_c.continuousAt).continuousWithinAt
    have hsub_int : (∫ α in (0 : ℝ)..1, D1 (α * t, s)) - ∫ α in (0 : ℝ)..1, D1 (α * t, 0) =
        s * ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, D12 (α * t, β * s) := by
      rw [← intervalIntegral.integral_sub hint_s hint_0]
      have hcongr : Set.EqOn (fun α ↦ D1 (α * t, s) - D1 (α * t, 0))
          (fun α ↦ s * ∫ β in (0 : ℝ)..1, D12 (α * t, β * s)) (Set.uIcc 0 1) := by
        intro α hα
        rw [Set.uIcc_of_le zero_le_one] at hα
        exact hftc2 α hα
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have htot : g (t, s) - g (t, 0) - g (0, s) + g (0, 0) =
        (g (t, s) - g (0, s)) - (g (t, 0) - g (0, 0)) := by ring
    rw [htot, h1, h0, ← mul_sub, hsub_int]
    field_simp [ht0, hs0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ :=
    Metric.mem_nhds_iff.mp (hD12_cat (Metric.closedBall_mem_nhds _ (half_pos hε)))
  refine ⟨min δ δ', lt_min hδ_pos hδ'_pos, fun p hp_mem hp_dist ↦ ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero] at hp_dist
  have hpt_δ : |p.1| < δ ∧ |p.2| < δ :=
    ⟨(max_lt_iff.mp hp_dist).1.trans_le (min_le_left _ _),
     (max_lt_iff.mp hp_dist).2.trans_le (min_le_left _ _)⟩
  have hpt_δ' : |p.1| < δ' ∧ |p.2| < δ' :=
    ⟨(max_lt_iff.mp hp_dist).1.trans_le (min_le_right _ _),
     (max_lt_iff.mp hp_dist).2.trans_le (min_le_right _ _)⟩
  rw [hint_eq p.1 p.2 hpt_δ.1 hpt_δ.2 hp_mem.1 hp_mem.2]
  have hmem0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      (α * p.1, β * p.2) ∈ Metric.ball (0, 0) δ := by
    intro α hα β hβ
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt
      (by rw [abs_mul, abs_of_nonneg hα.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans_lt hpt_δ.1)
      (by rw [abs_mul, abs_of_nonneg hβ.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans_lt hpt_δ.2)
  have hpt_le : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ β ∈ Set.Icc (0 : ℝ) 1,
      ‖D12 (α * p.1, β * p.2) - D12 (0, 0)‖ ≤ ε / 2 := by
    intro α hα β hβ
    have hmem' : (α * p.1, β * p.2) ∈ Metric.ball (0, 0) δ' := by
      simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt
        (by rw [abs_mul, abs_of_nonneg hα.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans_lt hpt_δ'.1)
        (by rw [abs_mul, abs_of_nonneg hβ.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hβ.2).trans_lt hpt_δ'.2)
    simpa [Real.dist_eq] using hδ'_ball hmem'
  have hint_β : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun β ↦ D12 (α * p.1, β * p.2)) volume 0 1 := by
    intro α hα
    refine ContinuousOn.intervalIntegrable fun β hβ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hβ
    let hmap : ℝ → ℝ × ℝ := fun y ↦ (α * p.1, y * p.2)
    have hmap_c : Continuous hmap := by fun_prop
    have hc : ContinuousAt D12 (hmap β) :=
      hD12_cont.continuousAt (Metric.isOpen_ball.mem_nhds (hmem0 α hα β hβ))
    exact (hc.comp hmap_c.continuousAt).continuousWithinAt
  have houter : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ‖(∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0)‖ ≤ ε / 2 := by
    intro α hα
    have hsub : (∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0) =
        ∫ β in (0 : ℝ)..1, (D12 (α * p.1, β * p.2) - D12 (0, 0)) := by
      rw [intervalIntegral.integral_sub (hint_β α hα) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 2) (f := fun β ↦ D12 (α * p.1, β * p.2) - D12 (0, 0)) fun β hβ ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hβ
      exact hpt_le α hα β (Set.Ioc_subset_Icc_self hβ)
    simpa using hbd
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ ↦ D12 (q.1 * p.1, q.2 * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine hD12_cont.comp ((continuous_fst.mul continuous_const).prodMk
      (continuous_snd.mul continuous_const)).continuousOn fun q hq ↦ hmem0 q.1 hq.1 q.2 hq.2
  have hH_uc : UniformContinuousOn (fun q : ℝ × ℝ ↦ D12 (q.1 * p.1, q.2 * p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  have hint_α : IntervalIntegrable
      (fun α ↦ ∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun α₀ hα₀ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hα₀
    rw [Metric.continuousWithinAt_iff]
    intro ε₁ hε₁
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hH_uc (ε₁ / 2) (half_pos hε₁)
    refine ⟨η, hη_pos, fun α hα hdist ↦ ?_⟩
    rw [Set.uIcc_of_le zero_le_one] at hα
    have hsub : (∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) -
        (∫ β in (0 : ℝ)..1, D12 (α₀ * p.1, β * p.2)) =
        ∫ β in (0 : ℝ)..1, (D12 (α * p.1, β * p.2) - D12 (α₀ * p.1, β * p.2)) :=
      (intervalIntegral.integral_sub (hint_β α hα) (hint_β α₀ hα₀)).symm
    rw [Real.dist_eq, ← Real.norm_eq_abs, hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε₁ / 2) (f := fun β ↦ D12 (α * p.1, β * p.2) - D12 (α₀ * p.1, β * p.2))
      fun β hβ ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hβ
        have hβ_icc := Set.Ioc_subset_Icc_self hβ
        have hpair_dist : dist (α, β) (α₀, β) < η := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hdist hη_pos
        exact (hη (α, β) ⟨hα, hβ_icc⟩ (α₀, β) ⟨hα₀, hβ_icc⟩ hpair_dist).le
    have hbd' : ‖∫ β in (0 : ℝ)..1,
        (D12 (α * p.1, β * p.2) - D12 (α₀ * p.1, β * p.2))‖ ≤ ε₁ / 2 := by
      simpa using hbd
    exact hbd'.trans_lt (half_lt_self hε₁)
  have hsub_outer : (∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0) =
      ∫ α in (0 : ℝ)..1, ((∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0)) := by
    rw [intervalIntegral.integral_sub hint_α intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  rw [Real.dist_eq, ← Real.norm_eq_abs, hsub_outer]
  have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ε / 2) (f := fun α ↦ (∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0))
    fun α hα ↦ by
      rw [Set.uIoc_of_le zero_le_one] at hα
      exact houter α (Set.Ioc_subset_Icc_self hα)
  have hfinal' : ‖∫ α in (0 : ℝ)..1,
      ((∫ β in (0 : ℝ)..1, D12 (α * p.1, β * p.2)) - D12 (0, 0))‖ ≤ ε / 2 := by
    simpa using hfinal
  exact hfinal'.trans_lt (half_lt_self hε)

private noncomputable def kernelBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : E × E → ℝ) (x y : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (fun q ↦ (fderiv ℝ K (x, q)).comp (ContinuousLinearMap.inl ℝ E E)) y

private lemma contDiffOn_kernelBilin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E × E → ℝ} {U : Set E} (hU : IsOpen U) {m : ℕ}
    (hK : ContDiffOn ℝ ((m + 2 : ℕ) : ℕ∞ω) K (U ×ˢ U)) :
    ContDiffOn ℝ (m : ℕ) (fun p : E × E ↦ kernelBilin K p.1 p.2) (U ×ˢ U) := by
  let G1 : E → E → (E →L[ℝ] ℝ) :=
    fun x y ↦ (fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ E E)
  have hG1 : ContDiffOn ℝ (((m : ℕ) : ℕ∞ω) + 1) (Function.uncurry G1) (U ×ˢ U) := by
    have hfd : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) (fderiv ℝ K) (U ×ˢ U) :=
      hK.fderiv_of_isOpen (hU.prod hU) (by norm_cast)
    let postInl : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
    have heq : postInl ∘ fderiv ℝ K = Function.uncurry G1 := by
      ext p u
      rfl
    rw [← heq]
    simpa [Nat.cast_succ] using postInl.contDiff.comp_contDiffOn hfd
  exact hG1.fderiv_right hU

private lemma tendsto_inner_diffQuot {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {U : Set E} (hU : IsOpen U)
    {K : E × E → ℝ} (hK : ContDiffOn ℝ 2 K (U ×ˢ U)) {Φ : E → H}
    (hΦ : ∀ x ∈ U, ∀ y ∈ U, ⟪Φ x, Φ y⟫_ℝ = K (x, y))
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (u v : E) :
    Tendsto
      (fun p : ℝ × ℝ ↦ ⟪p.1⁻¹ • (Φ (x + p.1 • u) - Φ x), p.2⁻¹ • (Φ (y + p.2 • v) - Φ y)⟫_ℝ)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
      (𝓝 (kernelBilin K x y v u)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ K (x + p.1 • u, y + p.2 • v)
  have hg_cd : ContDiffAt ℝ 2 g (0, 0) := by
    have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (x + p.1 • u, y + p.2 • v)) :=
      (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
        (contDiff_const.add (contDiff_snd.smul contDiff_const))
    have hKat : ContDiffAt ℝ 2 K (x + (0 : ℝ) • u, y + (0 : ℝ) • v) := by
      have h00 : (x + (0 : ℝ) • u, y + (0 : ℝ) • v) = (x, y) := by simp
      rw [h00]
      exact hK.contDiffAt ((hU.prod hU).mem_nhds ⟨hx, hy⟩)
    change ContDiffAt ℝ 2 (K ∘ fun p : ℝ × ℝ ↦ (x + p.1 • u, y + p.2 • v)) (0, 0)
    exact ContDiffAt.comp (0, 0) hKat hmap.contDiffAt
  have hderiv_eq : fderiv ℝ (fun b ↦ fderiv ℝ g (0, b) (1, 0)) 0 1 = kernelBilin K x y v u := by
    let G1 : E × E → (E →L[ℝ] ℝ) := fun p ↦ (fderiv ℝ K p).comp (ContinuousLinearMap.inl ℝ E E)
    have hG1_cd : ContDiffOn ℝ 1 G1 (U ×ˢ U) := by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ K) (U ×ˢ U) :=
        hK.fderiv_of_isOpen (hU.prod hU) (by norm_cast)
      let postInl : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
      exact postInl.contDiff.comp_contDiffOn hfd
    have hG1_diff : DifferentiableAt ℝ (fun q ↦ G1 (x, q)) y := by
      have h1 : DifferentiableAt ℝ G1 (x, y) :=
        (hG1_cd.differentiableOn one_ne_zero _ ⟨hx, hy⟩).differentiableAt
          ((hU.prod hU).mem_nhds ⟨hx, hy⟩)
      exact h1.comp y (differentiableAt_const x |>.prodMk differentiableAt_id)
    have hcurve : HasDerivAt (fun b : ℝ ↦ y + b • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hcomp1 : HasDerivAt (fun b : ℝ ↦ G1 (x, y + b • v))
        (fderiv ℝ (fun q ↦ G1 (x, q)) y v) 0 := by
      have hy0 : y + (0 : ℝ) • v = y := by simp
      have h1 : HasFDerivAt (fun q ↦ G1 (x, q))
          (fderiv ℝ (fun q ↦ G1 (x, q)) (y + (0 : ℝ) • v)) (y + (0 : ℝ) • v) := by
        rw [hy0]
        exact hG1_diff.hasFDerivAt
      have hres := h1.comp_hasDerivAt 0 hcurve
      rw [hy0] at hres
      exact hres
    have hcomp2 : HasDerivAt (fun b : ℝ ↦ G1 (x, y + b • v) u)
        (kernelBilin K x y v u) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt 0 hcomp1
    have hev : (fun b ↦ fderiv ℝ g (0, b) (1, 0)) =ᶠ[𝓝 (0 : ℝ)]
        (fun b ↦ G1 (x, y + b • v) u) := by
      have hmem : ∀ᶠ b in 𝓝 (0 : ℝ), y + b • v ∈ U := by
        have hc : ContinuousAt (fun b : ℝ ↦ y + b • v) 0 := by fun_prop
        exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
      refine hmem.mono fun b hb ↦ ?_
      have hKdiff : DifferentiableAt ℝ K (x, y + b • v) :=
        (hK.differentiableOn (by simp) _ ⟨hx, hb⟩).differentiableAt
          ((hU.prod hU).mem_nhds ⟨hx, hb⟩)
      have ha : HasDerivAt (fun a : ℝ ↦ (x + a • u, y + b • v)) (u, 0) 0 := by
        have h1 : HasDerivAt (fun a : ℝ ↦ x + a • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
        exact h1.prodMk (hasDerivAt_const 0 (y + b • v))
      have hga : HasDerivAt (fun a : ℝ ↦ g (a, b)) (fderiv ℝ K (x, y + b • v) (u, 0)) 0 := by
        have h00 : (x + (0 : ℝ) • u, y + b • v) = (x, y + b • v) := by simp
        have h1 : HasFDerivAt K (fderiv ℝ K (x, y + b • v))
            (x + (0 : ℝ) • u, y + b • v) := by
          rw [h00]
          exact hKdiff.hasFDerivAt
        exact h1.comp_hasDerivAt 0 ha
      have hga' : HasDerivAt (fun a : ℝ ↦ g (a, b)) (fderiv ℝ g (0, b) (1, 0)) 0 := by
        have hpt_at : ContDiffAt ℝ 2 g (0, b) := by
          have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (x + p.1 • u, y + p.2 • v)) :=
            (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk
              (contDiff_const.add (contDiff_snd.smul contDiff_const))
          have hKat : ContDiffAt ℝ 2 K (x + (0 : ℝ) • u, y + b • v) := by
            have h0b : (x + (0 : ℝ) • u, y + b • v) = (x, y + b • v) := by simp
            rw [h0b]
            exact hK.contDiffAt ((hU.prod hU).mem_nhds ⟨hx, hb⟩)
          change ContDiffAt ℝ 2 (K ∘ fun p : ℝ × ℝ ↦ (x + p.1 • u, y + p.2 • v)) (0, b)
          exact ContDiffAt.comp (0, b) hKat hmap.contDiffAt
        have hgdiff : DifferentiableAt ℝ g (0, b) := hpt_at.differentiableAt (by simp)
        have ha' : HasDerivAt (fun a : ℝ ↦ (a, b)) (1, 0) (0 : ℝ) :=
          (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) b)
        exact hgdiff.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha'
      exact hga'.unique hga
    rw [fderiv_eq_smul_deriv, one_smul, hev.deriv_eq]
    exact hcomp2.deriv
  have htend := second_diff_tendsto_of_contDiffAt hg_cd
  rw [hderiv_eq] at htend
  refine htend.congr' ?_
  have hmem1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), x + p.1 • u ∈ U := by
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ x + p.1 • u) (0, 0) := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  have hmem2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), y + p.2 • v ∈ U := by
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ y + p.2 • v) (0, 0) := by fun_prop
    exact hc.preimage_mem_nhds (by simpa using hU.mem_nhds hy)
  have hboth : ∀ᶠ p : ℝ × ℝ in nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0},
      x + p.1 • u ∈ U ∧ y + p.2 • v ∈ U :=
    nhdsWithin_le_nhds (hmem1.and hmem2)
  refine hboth.mono fun p ⟨hxu, hyv⟩ ↦ ?_
  have hstar : (starRingEnd ℝ) p.1⁻¹ = p.1⁻¹ := rfl
  simp only [g, zero_smul, add_zero, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, hΦ (x + p.1 • u) hxu (y + p.2 • v) hyv,
    hΦ (x + p.1 • u) hxu y hy, hΦ x hx (y + p.2 • v) hyv, hΦ x hx y hy]
  rw [hstar]
  ring

private lemma exists_directionalDeriv_of_inner_eq {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Set E} (hU : IsOpen U) {K : E × E → ℝ} (hK : ContDiffOn ℝ 2 K (U ×ˢ U))
    {Φ : E → H} (hΦ : ∀ x ∈ U, ∀ y ∈ U, ⟪Φ x, Φ y⟫_ℝ = K (x, y)) :
    ∃ dΦ : E → E → H,
      (∀ x ∈ U, ∀ u : E,
        Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (x + t • u) - Φ x))
          (nhdsWithin 0 {0}ᶜ) (𝓝 (dΦ x u))) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ u v : E,
        ⟪dΦ x u, dΦ y v⟫_ℝ = kernelBilin K x y v u) := by
  have hex : ∀ (x : E) (u : E), ∃ L : H,
      x ∈ U → Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (x + t • u) - Φ x))
        (nhdsWithin 0 {0}ᶜ) (𝓝 L) := by
    intro x u
    by_cases hx : x ∈ U
    · let F : Filter ℝ := nhdsWithin 0 {0}ᶜ
      have hF_ne : F.NeBot := inferInstance
      let Δ : ℝ → H := fun t ↦ t⁻¹ • (Φ (x + t • u) - Φ x)
      have htend : Tendsto (fun p : ℝ × ℝ ↦ ⟪Δ p.1, Δ p.2⟫_ℝ)
          (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
          (𝓝 (kernelBilin K x x u u)) :=
        tendsto_inner_diffQuot hU hK hΦ hx hx u u
      have hset : ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) = {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
        ext p; simp
      have hprod : F ×ˢ F = nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0} := by
        rw [← hset, ← nhdsWithin_prod_eq]
      have hdiag1 : Tendsto (fun p : ℝ × ℝ ↦ (p.1, p.1))
          (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
          (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_fst.prodMk continuous_fst).continuousAt.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact ⟨hp.1, hp.1⟩
      have hdiag2 : Tendsto (fun p : ℝ × ℝ ↦ (p.2, p.2))
          (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
          (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_snd.prodMk continuous_snd).continuousAt.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact ⟨hp.2, hp.2⟩
      have hnorm_sq : Tendsto (fun p : ℝ × ℝ ↦ ‖Δ p.1 - Δ p.2‖ ^ 2) (F ×ˢ F) (𝓝 0) := by
        rw [hprod]
        have h1 : Tendsto (fun p : ℝ × ℝ ↦ ⟪Δ p.1, Δ p.1⟫_ℝ)
            (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
            (𝓝 (kernelBilin K x x u u)) := htend.comp hdiag1
        have h2 : Tendsto (fun p : ℝ × ℝ ↦ ⟪Δ p.2, Δ p.2⟫_ℝ)
            (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
            (𝓝 (kernelBilin K x x u u)) := htend.comp hdiag2
        have hcomb : Tendsto
            (fun p : ℝ × ℝ ↦ ⟪Δ p.1, Δ p.1⟫_ℝ - 2 * ⟪Δ p.1, Δ p.2⟫_ℝ + ⟪Δ p.2, Δ p.2⟫_ℝ)
            (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0})
            (𝓝 (kernelBilin K x x u u - 2 * kernelBilin K x x u u + kernelBilin K x x u u)) :=
          (h1.sub (tendsto_const_nhds.mul htend)).add h2
        have hzero :
            kernelBilin K x x u u - 2 * kernelBilin K x x u u + kernelBilin K x x u u = 0 := by
          ring
        rw [hzero] at hcomb
        refine hcomb.congr fun p ↦ ?_
        rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self]
      have hcauchy : Cauchy (Filter.map Δ F) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
        have hball : ∀ᶠ p : ℝ × ℝ in F ×ˢ F, ‖Δ p.1 - Δ p.2‖ ^ 2 < ε ^ 2 :=
          hnorm_sq (Iio_mem_nhds (sq_pos_of_pos hε))
        obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_prod_iff.mp hball
        refine ⟨Δ '' (s ∩ t), Filter.image_mem_map (Filter.inter_mem hs ht), ?_⟩
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [dist_eq_norm]
        exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) (hst (Set.mk_mem_prod ha.1 hb.2))
      obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
      exact ⟨L, fun _ ↦ hL⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose dΦ hdΦ using hex
  refine ⟨dΦ, fun x hx u ↦ hdΦ x u hx, fun x hx y hy u v ↦ ?_⟩
  have h1 : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (Φ (x + t • u) - Φ x), t⁻¹ • (Φ (y + t • v) - Φ y)⟫_ℝ)
      (nhdsWithin 0 {0}ᶜ) (𝓝 ⟪dΦ x u, dΦ y v⟫_ℝ) :=
    (hdΦ x u hx).inner (hdΦ y v hy)
  have h2 : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (Φ (x + t • u) - Φ x), t⁻¹ • (Φ (y + t • v) - Φ y)⟫_ℝ)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (kernelBilin K x y v u)) := by
    have hdiag : Tendsto (fun t : ℝ ↦ (t, t))
        (nhdsWithin 0 {0}ᶜ) (nhdsWithin (0, 0) {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0}) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨ht, ht⟩
    exact (tendsto_inner_diffQuot hU hK hΦ hx hy u v).comp hdiag
  exact tendsto_nhds_unique h1 h2

private lemma hasFDerivAt_of_inner_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Set E} (hU : IsOpen U) {K : E × E → ℝ} (hK : ContDiffOn ℝ 2 K (U ×ˢ U))
    {Φ : E → H} (hΦ : ∀ x ∈ U, ∀ y ∈ U, ⟪Φ x, Φ y⟫_ℝ = K (x, y)) :
    ∃ DΦ : E → (E →L[ℝ] H),
      (∀ x ∈ U, HasFDerivAt Φ (DΦ x) x) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ u v : E, ⟪DΦ x u, DΦ y v⟫_ℝ = kernelBilin K x y v u) := by
  classical
  obtain ⟨dΦ, hdΦ, hinner⟩ := exists_directionalDeriv_of_inner_eq hU hK hΦ
  have hlin : ∀ x ∈ U, IsLinearMap ℝ (dΦ x) := by
    intro x hx
    refine ⟨fun u v ↦ ?_, fun c u ↦ ?_⟩
    · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        hinner x hx x hx]
      simp only [map_add, add_apply]
      ring
    · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hinner x hx x hx]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
  let DΦ : E → (E →L[ℝ] H) := fun x ↦
    if hx : x ∈ U then
      (hlin x hx).mk' (dΦ x) |>.mkContinuous √‖kernelBilin K x x‖ fun u ↦ by
        have hsq : ‖dΦ x u‖ ^ 2 ≤ (√‖kernelBilin K x x‖ * ‖u‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, hinner x hx x hx, mul_pow,
            Real.sq_sqrt (norm_nonneg (kernelBilin K x x))]
          calc kernelBilin K x x u u
              ≤ ‖kernelBilin K x x u u‖ := Real.le_norm_self _
            _ ≤ ‖kernelBilin K x x u‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖kernelBilin K x x‖ * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖kernelBilin K x x‖ * ‖u‖ ^ 2 := by ring
        exact le_of_sq_le_sq hsq (by positivity)
    else 0
  have hDΦ_eq : ∀ x ∈ U, ∀ u : E, DΦ x u = dΦ x u := fun x hx u ↦ by
    simp [DΦ, hx]
  have hB_cont : ContinuousOn (fun p : E × E ↦ kernelBilin K p.1 p.2) (U ×ˢ U) :=
    (contDiffOn_kernelBilin (m := 0) hU hK).continuousOn
  have hDΦ_cont : ContinuousOn DΦ U := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hB_cat : ContinuousAt (fun p : E × E ↦ kernelBilin K p.1 p.2) (x, x) :=
      hB_cont.continuousAt ((hU.prod hU).mem_nhds ⟨hx, hx⟩)
    have hball_ev : ∀ᶠ p : E × E in 𝓝 (x, x),
        ‖kernelBilin K p.1 p.2 - kernelBilin K x x‖ < (ε / 2) ^ 2 / 3 := by
      have hmem : (fun p : E × E ↦ kernelBilin K p.1 p.2) ⁻¹'
          Metric.ball (kernelBilin K x x) ((ε / 2) ^ 2 / 3) ∈ 𝓝 (x, x) :=
        hB_cat.tendsto (Metric.ball_mem_nhds (kernelBilin K x x) (by positivity))
      refine Filter.Eventually.mono hmem fun p hp ↦
        (dist_eq_norm (kernelBilin K p.1 p.2) (kernelBilin K x x)) ▸ Metric.mem_ball.mp hp
    have hyy_ev : ∀ᶠ y in 𝓝 x, ‖kernelBilin K y y - kernelBilin K x x‖ < (ε / 2) ^ 2 / 3 :=
      (continuous_id.prodMk continuous_id).continuousAt.eventually hball_ev
    have hyx_ev : ∀ᶠ y in 𝓝 x, ‖kernelBilin K y x - kernelBilin K x x‖ < (ε / 2) ^ 2 / 3 :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually hball_ev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hyy_ev.and hyx_ev)
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖DΦ y - DΦ x‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      have hsq : ‖(DΦ y - DΦ x) u‖ ^ 2 ≤ ((ε / 2) * ‖u‖) ^ 2 := by
        rw [sub_apply, hDΦ_eq y hy u, hDΦ_eq x hx u,
          ← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
          hinner y hy y hy u u, hinner y hy x hx u u, hinner x hx x hx u u]
        obtain ⟨hyy_norm, hyx_norm⟩ := hδ_ball hdist
        have h1 : (kernelBilin K y y - kernelBilin K x x) u u ≤
            ((ε / 2) ^ 2 / 3) * ‖u‖ ^ 2 := by
          calc (kernelBilin K y y - kernelBilin K x x) u u
              ≤ ‖(kernelBilin K y y - kernelBilin K x x) u u‖ := Real.le_norm_self _
            _ ≤ ‖(kernelBilin K y y - kernelBilin K x x) u‖ * ‖u‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖kernelBilin K y y - kernelBilin K x x‖ * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ((ε / 2) ^ 2 / 3) * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hyy_norm.le (norm_nonneg _)) (norm_nonneg _)
            _ = ((ε / 2) ^ 2 / 3) * ‖u‖ ^ 2 := by ring
        have h2 : -((kernelBilin K y x - kernelBilin K x x) u u) ≤
            ((ε / 2) ^ 2 / 3) * ‖u‖ ^ 2 := by
          calc -((kernelBilin K y x - kernelBilin K x x) u u)
              ≤ ‖(kernelBilin K y x - kernelBilin K x x) u u‖ := neg_le_abs _
            _ ≤ ‖(kernelBilin K y x - kernelBilin K x x) u‖ * ‖u‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ‖kernelBilin K y x - kernelBilin K x x‖ * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ((ε / 2) ^ 2 / 3) * ‖u‖ * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hyx_norm.le (norm_nonneg _)) (norm_nonneg _)
            _ = ((ε / 2) ^ 2 / 3) * ‖u‖ ^ 2 := by ring
        have hid : kernelBilin K y y u u - 2 * kernelBilin K y x u u + kernelBilin K x x u u =
            (kernelBilin K y y - kernelBilin K x x) u u +
              2 * (-((kernelBilin K y x - kernelBilin K x x) u u)) := by
          simp only [sub_apply]
          ring
        rw [hid]
        linarith
      exact le_of_sq_le_sq hsq (mul_nonneg (by positivity) (norm_nonneg _))
    linarith
  refine ⟨DΦ, fun x hx ↦ ?_, fun x hx y hy u v ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_at : ContinuousWithinAt DΦ U x := hDΦ_cont x hx
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hcont_at ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hU x hx
    refine Metric.mem_nhds_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hh
    let ψ : ℝ → H := fun t ↦ Φ (x + t • h) - t • DΦ x h
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ψ (DΦ (x + t • h) h - DΦ x h) t := by
      intro t ht
      have hmem : x + t • h ∈ U := by
        apply hδ₂
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
          (hh.trans_le (min_le_right _ _))
      rw [hasDerivAt_iff_tendsto_slope]
      have hslope : ∀ s : ℝ, s ≠ t →
          slope ψ t s = (s - t)⁻¹ • (Φ ((x + t • h) + (s - t) • h) - Φ (x + t • h)) - DΦ x h := by
        intro s hst
        have hst0 : s - t ≠ 0 := sub_ne_zero.mpr hst
        simp only [ψ, slope, vsub_eq_sub]
        have hpt : x + s • h = (x + t • h) + (s - t) • h := by
          rw [sub_smul]
          abel
        have hst1 : (s - t)⁻¹ * s - (s - t)⁻¹ * t = 1 := by
          rw [← mul_sub, inv_mul_cancel₀ hst0]
        have hs1 : (s - t)⁻¹ • (s • (DΦ x) h) = ((s - t)⁻¹ * s) • (DΦ x) h := smul_smul _ _ _
        have hsub_t : (s - t)⁻¹ • (Φ (x + t • h) - t • (DΦ x) h) =
            (s - t)⁻¹ • Φ (x + t • h) - ((s - t)⁻¹ * t) • (DΦ x) h := by
          rw [smul_sub, smul_smul]
        rw [hpt, smul_sub, smul_sub, hs1, hsub_t]
        calc (s - t)⁻¹ • Φ (x + t • h + (s - t) • h) - ((s - t)⁻¹ * s) • (DΦ x) h -
              ((s - t)⁻¹ • Φ (x + t • h) - ((s - t)⁻¹ * t) • (DΦ x) h)
            = (s - t)⁻¹ • Φ (x + t • h + (s - t) • h) - (s - t)⁻¹ • Φ (x + t • h) -
                (((s - t)⁻¹ * s) • (DΦ x) h - ((s - t)⁻¹ * t) • (DΦ x) h) := by abel
          _ = (s - t)⁻¹ • (Φ (x + t • h + (s - t) • h) - Φ (x + t • h)) -
                ((s - t)⁻¹ * s - (s - t)⁻¹ * t) • (DΦ x) h := by
                  rw [← smul_sub, ← sub_smul]
          _ = (s - t)⁻¹ • (Φ (x + t • h + (s - t) • h) - Φ (x + t • h)) - (DΦ x) h := by
                  rw [hst1, one_smul]
      have htend_sub : Tendsto (fun s : ℝ ↦ s - t) (nhdsWithin t {t}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hsub0 : t - t = 0 := sub_self t
          exact hsub0 ▸ ((continuous_id.sub continuous_const).tendsto t).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hst
          exact sub_ne_zero.mpr hst
      have hlim := ((hdΦ (x + t • h) hmem h).comp htend_sub).sub_const (DΦ x h)
      rw [← hDΦ_eq (x + t • h) hmem h] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hst
      exact (hslope s hst).symm
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖DΦ (x + t • h) h - DΦ x h‖ ≤ ε * ‖h‖ := by
      intro t ht
      have hdist : dist (x + t • h) x < δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
          (hh.trans_le (min_le_left _ _))
      have hmem : x + t • h ∈ U := by
        apply hδ₂
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt
          (hh.trans_le (min_le_right _ _))
      have hop : ‖DΦ (x + t • h) - DΦ x‖ ≤ ε := by
        rw [← dist_eq_norm]
        exact (hδ₁ hmem hdist).le
      calc ‖DΦ (x + t • h) h - DΦ x h‖
          = ‖(DΦ (x + t • h) - DΦ x) h‖ := rfl
        _ ≤ ‖DΦ (x + t • h) - DΦ x‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg h)
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hbd (by simp : (0 : ℝ) ∈ Set.Icc 0 1)
      (by simp : (1 : ℝ) ∈ Set.Icc 0 1)
    rw [sub_right_comm] at hmvt
    simpa [ψ] using hmvt
  · rw [hDΦ_eq x hx u, hDΦ_eq y hy v]
    exact hinner x hx y hy u v

/-- Higher-order Fréchet differentiability of a Hilbert feature map `Φ : E → H` on an open set `U`
whenever `⟪Φ x, Φ y⟫_ℝ = K (x, y)` and `K` is `C^{2n}` on `U ×ˢ U`. -/
theorem contDiffOn_of_inner_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {n : ℕ} {U : Set E} (hU : IsOpen U) {K : E × E → ℝ}
    (hK : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω) K (U ×ˢ U))
    {Φ : E → H} (hΦ : ∀ x ∈ U, ∀ y ∈ U, ⟪Φ x, Φ y⟫_ℝ = K (x, y)) :
    ContDiffOn ℝ (n : ℕ) Φ U := by
  induction n generalizing E U with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    have hKc : ContinuousOn K (U ×ˢ U) := by simpa using hK.continuousOn
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hKxx : ContinuousAt K (x, x) := hKc.continuousAt ((hU.prod hU).mem_nhds ⟨hx, hx⟩)
    have htend : Tendsto (fun y : E ↦ K (y, y) - 2 * K (y, x) + K (x, x)) (𝓝 x) (𝓝 0) := by
      have hyy : Tendsto (fun y : E ↦ K (y, y)) (𝓝 x) (𝓝 (K (x, x))) :=
        hKxx.tendsto.comp (continuous_id.prodMk continuous_id).continuousAt
      have hyx : Tendsto (fun y : E ↦ K (y, x)) (𝓝 x) (𝓝 (K (x, x))) :=
        hKxx.tendsto.comp (continuous_id.prodMk continuous_const).continuousAt
      have ht := (hyy.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hyx)).add
        (tendsto_const_nhds (x := K (x, x)))
      have hzero : K (x, x) - 2 * K (x, x) + K (x, x) = 0 := by ring
      rwa [hzero] at ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (htend (Iio_mem_nhds (sq_pos_of_pos hε)))
    refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖Φ y - Φ x‖ ^ 2 < ε ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self,
        hΦ y hy y hy, hΦ y hy x hx, hΦ x hx x hx]
      exact hδ hdist
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) hsq
  | succ n ih =>
    have hK2 : ContDiffOn ℝ 2 K (U ×ˢ U) := by
      refine hK.of_le ?_
      norm_cast
      omega
    obtain ⟨DΦ, hDΦ, hinner⟩ := hasFDerivAt_of_inner_eq hU hK2 hΦ
    let U' : Set (E × E) := U ×ˢ Set.univ
    have hU' : IsOpen U' := hU.prod isOpen_univ
    let K₁ : (E × E) × (E × E) → ℝ := fun p ↦ kernelBilin K p.1.1 p.2.1 p.2.2 p.1.2
    let Φ₁ : E × E → H := fun p ↦ DΦ p.1 p.2
    have hK₁_cd : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω) K₁ (U' ×ˢ U') := by
      have hB : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω)
          (fun q : E × E ↦ kernelBilin K q.1 q.2) (U ×ˢ U) := by
        refine contDiffOn_kernelBilin hU ?_
        have heq : 2 * n + 2 = 2 * (n + 1) := by ring
        rwa [heq]
      have hmap : ContDiff ℝ ((2 * n : ℕ) : ℕ∞ω)
          (fun p : (E × E) × (E × E) ↦ (p.1.1, p.2.1)) :=
        (contDiff_fst.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
      have hproj : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω)
          (fun p : (E × E) × (E × E) ↦ kernelBilin K p.1.1 p.2.1) (U' ×ˢ U') :=
        hB.comp hmap.contDiffOn fun p hp ↦ ⟨hp.1.1, hp.2.1⟩
      exact (hproj.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn).clm_apply
        (contDiff_snd.comp contDiff_fst).contDiffOn
    have hΦ₁_cd : ContDiffOn ℝ (n : ℕ) Φ₁ (U ×ˢ Set.univ) :=
      ih hU' hK₁_cd fun p hp q hq ↦ hinner p.1 hp.1 q.1 hq.1 p.2 q.2
    have hdiff : DifferentiableOn ℝ Φ U :=
      fun x hx ↦ (hDΦ x hx).differentiableAt.differentiableWithinAt
    have hderiv_apply : ∀ u : E, ContDiffOn ℝ (n : ℕ) (fun x ↦ fderivWithin ℝ Φ U x u) U := by
      intro u
      have hcomp : ContDiffOn ℝ (n : ℕ) (fun x ↦ Φ₁ (x, u)) U :=
        hΦ₁_cd.comp (contDiffOn_id.prodMk contDiffOn_const) fun x hx ↦ ⟨hx, Set.mem_univ u⟩
      refine hcomp.congr fun x hx ↦ ?_
      exact DFunLike.congr_fun
        ((hDΦ x hx).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffWithinAt hx)) u
    exact contDiffOn_succ_of_fderiv_apply hdiff (by simp) hderiv_apply

/-- Smoothness of the canonical Kolmogorov feature map `hK.kolmogorovFeature` on an open set `U`
when `Function.uncurry K` is `C^{2n}` on `U ×ˢ U`. -/
theorem contDiffOn_kolmogorovFeature {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Matrix.PosSemidef K) {n : ℕ}
    (hKcd : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U)) :
    ContDiffOn ℝ (n : ℕ) hK.kolmogorovFeature U :=
  contDiffOn_of_inner_eq hU hKcd fun x _ y _ ↦ hK.inner_kolmogorovFeature x y

/-- Smoothness of the reproducing kernel map `x ↦ RKHS.kerFun H x 1` on an open set `U` when the
scalar kernel `K` is `C^{2n}` on `U ×ˢ U`. -/
theorem contDiffOn_kerFun {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, RKHS.kernel H x y 1 = K x y) {n : ℕ}
    (hKcd : ContDiffOn ℝ ((2 * n : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U)) :
    ContDiffOn ℝ (n : ℕ) (fun x ↦ RKHS.kerFun H x 1) U :=
  contDiffOn_of_inner_eq hU hKcd fun x _ y _ ↦ by
    have h1 : ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_ℝ = ⟪RKHS.kernel H x y 1, (1 : ℝ)⟫_ℝ := by
      rw [real_inner_comm]
      exact (RKHS.kernel_inner H x y 1 1).symm
    rw [h1, hK x y]
    simp [Function.uncurry]

/-- Higher-order smoothness of `iteratedFDeriv ℝ k Φ` on an open set `U` for `k ≤ n` when `Φ` is
`C^n` on `U`. -/
theorem contDiffOn_iteratedFDeriv {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n k : ℕ} {U : Set E} (hU : IsOpen U) {Φ : E → H}
    (hΦ : ContDiffOn ℝ (n : ℕ) Φ U) (hk : k ≤ n) :
    ContDiffOn ℝ ((n - k : ℕ) : ℕ∞ω) (iteratedFDeriv ℝ k Φ) U := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E H).symm.contDiff.comp_contDiffOn hΦ
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ih' := ih hk_le
    have hle : (((n - (k + 1) : ℕ) : ℕ∞ω) + 1) ≤ ((n - k : ℕ) : ℕ∞ω) := by
      norm_cast
      omega
    have hfd : ContDiffOn ℝ ((n - (k + 1) : ℕ) : ℕ∞ω) (fderiv ℝ (iteratedFDeriv ℝ k Φ)) U :=
      ih'.fderiv_of_isOpen hU hle
    rw [iteratedFDeriv_succ_eq_comp_left]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) H).symm
    exact e.contDiff.comp_contDiffOn hfd

/-- Continuity of `iteratedFDeriv ℝ k Φ` on an open set `U` for `k ≤ n` when `Φ` is `C^n` on
`U`. -/
theorem continuousOn_iteratedFDeriv_of_contDiffOn {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n k : ℕ} {U : Set E} (hU : IsOpen U) {Φ : E → H}
    (hΦ : ContDiffOn ℝ (n : ℕ) Φ U) (hk : k ≤ n) :
    ContinuousOn (iteratedFDeriv ℝ k Φ) U :=
  (contDiffOn_iteratedFDeriv hU hΦ hk).continuousOn

/-- Operator-norm bound on `iteratedFDeriv ℝ k (fun y ↦ ⟪v, Φ y⟫_ℝ) x` in terms of `Φ` and `‖v‖`
at any point `x` of an open set `U` on which `Φ` is `C^n` (`k ≤ n`). -/
theorem norm_iteratedFDeriv_inner_le {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n k : ℕ} {U : Set E} (hU : IsOpen U)
    {Φ : E → H} (hΦ : ContDiffOn ℝ (n : ℕ) Φ U) (hk : k ≤ n) {x : E} (hx : x ∈ U) (v : H) :
    ‖iteratedFDeriv ℝ k (fun y ↦ ⟪v, Φ y⟫_ℝ) x‖ ≤ ‖iteratedFDeriv ℝ k Φ x‖ * ‖v‖ := by
  let L : H →L[ℝ] ℝ := innerSL ℝ v
  have hΦat : ContDiffAt ℝ (k : ℕ) Φ x :=
    (hΦ.of_le (Nat.cast_le.mpr hk)).contDiffAt (hU.mem_nhds hx)
  have hcomp : iteratedFDeriv ℝ k (L ∘ Φ) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k Φ x) :=
    L.iteratedFDeriv_comp_left hΦat (by simp)
  change ‖iteratedFDeriv ℝ k (L ∘ Φ) x‖ ≤ ‖iteratedFDeriv ℝ k Φ x‖ * ‖v‖
  rw [hcomp]
  apply ContinuousMultilinearMap.opNorm_le_bound
  · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro m
    calc ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ k Φ x)) m‖
        = |⟪v, iteratedFDeriv ℝ k Φ x m⟫_ℝ| := by simp [L]
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ k Φ x m‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖iteratedFDeriv ℝ k Φ x‖ * ∏ i, ‖m i‖) :=
          mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg v)
      _ = ‖iteratedFDeriv ℝ k Φ x‖ * ‖v‖ * ∏ i, ‖m i‖ := by ring

/-- Uniform derivative operator-norm bounds and Lipschitz bound for `iteratedFDeriv ℝ s` on any
compact subset `𝓩` of an open set `U` when `Φ` is `C^{s+1}` on `U`. -/
theorem exists_iteratedFDeriv_bound_of_isCompact {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s : ℕ} {U : Set E} (hU : IsOpen U) {Φ : E → H}
    (hΦ : ContDiffOn ℝ ((s + 1 : ℕ) : ℕ∞ω) Φ U) {𝓩 : Set E} (h𝓩 : IsCompact 𝓩)
    (h𝓩U : 𝓩 ⊆ U) :
    ∃ M > 0,
      (∀ k ≤ s + 1, ∀ (v : H), ∀ x ∈ 𝓩,
        ‖iteratedFDeriv ℝ k (fun y ↦ ⟪v, Φ y⟫_ℝ) x‖ ≤ M * ‖v‖) ∧
      (∀ (v : H), ∀ x ∈ 𝓩, ∀ y ∈ 𝓩,
        ‖iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) x -
          iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) y‖ ≤ M * ‖x - y‖ * ‖v‖) := by
  have hk_bd : ∀ k : ℕ, k ≤ s + 1 → ∃ C_k : ℝ, ∀ x ∈ 𝓩, ‖iteratedFDeriv ℝ k Φ x‖ ≤ C_k := by
    intro k hk
    have hcont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ k Φ x‖) U :=
      (continuousOn_iteratedFDeriv_of_contDiffOn hU hΦ hk).norm
    obtain ⟨C_k, hC_k⟩ := h𝓩.exists_bound_of_continuousOn (hcont.mono h𝓩U)
    exact ⟨C_k, fun x hx ↦ by simpa using hC_k x hx⟩
  choose C_k hC_k using hk_bd
  let M₀ : ℝ := max 1 (∑ k ∈ (Finset.range (s + 2)).attach,
    max (C_k k.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp k.2))) 0)
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hΦ_le : ∀ k ≤ s + 1, ∀ x ∈ 𝓩, ‖iteratedFDeriv ℝ k Φ x‖ ≤ M₀ := by
    intro k hk x hx
    have hk_mem : k ∈ Finset.range (s + 2) := Finset.mem_range.mpr (by omega)
    have h1 : ‖iteratedFDeriv ℝ k Φ x‖ ≤ max (C_k k hk) 0 :=
      (hC_k k hk x hx).trans (le_max_left _ _)
    have h2 : max (C_k k hk) 0 ≤ ∑ j ∈ (Finset.range (s + 2)).attach,
        max (C_k j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) 0 :=
      Finset.single_le_sum
        (f := fun j : {x // x ∈ Finset.range (s + 2)} ↦
          max (C_k j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2))) 0)
        (fun _ _ ↦ le_max_right _ _) (Finset.mem_attach _ ⟨k, hk_mem⟩)
    exact h1.trans (h2.trans (le_max_right _ _))
  obtain ⟨r', hr'_pos, hr'_sub⟩ := h𝓩.exists_cthickening_subset_open hU h𝓩U
  have hcont_s1 : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ (s + 1) Φ x‖) U :=
    (continuousOn_iteratedFDeriv_of_contDiffOn hU hΦ le_rfl).norm
  obtain ⟨L₁, hL₁⟩ := h𝓩.cthickening.exists_bound_of_continuousOn (hcont_s1.mono hr'_sub)
  let L_lip : ℝ := max (max L₁ 0) (2 * M₀ / r')
  let M : ℝ := max M₀ L_lip
  have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos (le_max_left _ _)
  refine ⟨M, hM_pos, fun k hk v x hx ↦ ?_, fun v x hx y hy ↦ ?_⟩
  · have h1 := norm_iteratedFDeriv_inner_le hU hΦ hk (h𝓩U hx) v
    have h2 : ‖iteratedFDeriv ℝ k Φ x‖ ≤ M := (hΦ_le k hk x hx).trans (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  · let L : H →L[ℝ] ℝ := innerSL ℝ v
    have hfx : ContDiffAt ℝ (s : ℕ) Φ x :=
      (hΦ.of_le (by norm_cast; omega)).contDiffAt (hU.mem_nhds (h𝓩U hx))
    have hfy : ContDiffAt ℝ (s : ℕ) Φ y :=
      (hΦ.of_le (by norm_cast; omega)).contDiffAt (hU.mem_nhds (h𝓩U hy))
    have hsub : iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) x -
        iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) y =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y) := by
      change iteratedFDeriv ℝ s (L ∘ Φ) x - iteratedFDeriv ℝ s (L ∘ Φ) y = _
      rw [L.iteratedFDeriv_comp_left hfx (by simp), L.iteratedFDeriv_comp_left hfy (by simp)]
      ext m
      simp
    have hnorm_diff : ‖iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) x -
        iteratedFDeriv ℝ s (fun z ↦ ⟪v, Φ z⟫_ℝ) y‖ ≤
        ‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖ * ‖v‖ := by
      rw [hsub]
      apply ContinuousMultilinearMap.opNorm_le_bound
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · intro m
        calc ‖(L.compContinuousMultilinearMap (iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y)) m‖
            = |⟪v, (iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y) m⟫_ℝ| := by simp [L]
          _ ≤ ‖v‖ * ‖(iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y) m‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖ * ∏ i, ‖m i‖) :=
              mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg v)
          _ = ‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖ * ‖v‖ * ∏ i, ‖m i‖ := by ring
    have hΦ_lip : ‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖ ≤ L_lip * ‖x - y‖ := by
      by_cases hxy : ‖x - y‖ ≤ r'
      · have hball_sub : Metric.closedBall y r' ⊆ Metric.cthickening r' 𝓩 :=
          Metric.closedBall_subset_cthickening hy r'
        have hfderiv : ∀ z ∈ Metric.closedBall y r',
            HasFDerivAt (iteratedFDeriv ℝ s Φ)
              ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) ↦ E) H)
                (iteratedFDeriv ℝ (s + 1) Φ z)) z := by
          intro z hz
          have hzU : z ∈ U := hr'_sub (hball_sub hz)
          have hcd : ContDiffAt ℝ ((s + 1 : ℕ) : ℕ∞ω) Φ z := hΦ.contDiffAt (hU.mem_nhds hzU)
          have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ s Φ) z :=
            hcd.differentiableAt_iteratedFDeriv (by norm_cast; omega)
          have hfd_eq : fderiv ℝ (iteratedFDeriv ℝ s Φ) z =
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) ↦ E) H)
                (iteratedFDeriv ℝ (s + 1) Φ z) :=
            congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (n := s) (f := Φ)) z
          rw [← hfd_eq]
          exact hdiff.hasFDerivAt
        have hderiv_le : ∀ z ∈ Metric.closedBall y r',
            ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (s + 1) ↦ E) H)
              (iteratedFDeriv ℝ (s + 1) Φ z)‖ ≤ L_lip := by
          intro z hz
          rw [LinearIsometryEquiv.norm_map]
          have h1 : ‖iteratedFDeriv ℝ (s + 1) Φ z‖ ≤ L₁ := by
            simpa using hL₁ z (hball_sub hz)
          exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
        exact (convex_closedBall y r').norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz ↦ (hfderiv z hz).hasFDerivWithinAt) hderiv_le
          (Metric.mem_closedBall_self hr'_pos.le)
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxy)
      · push Not at hxy
        have htri : ‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖ ≤ 2 * M₀ := by
          calc ‖iteratedFDeriv ℝ s Φ x - iteratedFDeriv ℝ s Φ y‖
              ≤ ‖iteratedFDeriv ℝ s Φ x‖ + ‖iteratedFDeriv ℝ s Φ y‖ := norm_sub_le _ _
            _ ≤ M₀ + M₀ := add_le_add (hΦ_le s (Nat.le_succ s) x hx)
                (hΦ_le s (Nat.le_succ s) y hy)
            _ = 2 * M₀ := by ring
        have hmul : 2 * M₀ ≤ (2 * M₀ / r') * ‖x - y‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hr'_pos]
          exact mul_le_mul_of_nonneg_left hxy.le (by positivity)
        exact htri.trans
          (hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    have hL_le : L_lip ≤ M := le_max_right _ _
    exact hnorm_diff.trans (mul_le_mul_of_nonneg_right
      (hΦ_lip.trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))) (norm_nonneg v))

/-- Cucker--Smale RKHS-to-Hölder embedding: if `d ≥ 1`, `lam > 0` with `s := ⌊lam⌋₊`, and `K` is
`C^{2*(s+1)}` on an open neighborhood `U ×ˢ U` of `unitCube d ×ˢ unitCube d`, then there exists
`C > 0` such that every `f : H` belongs to `NeuralNetwork.InHolderClass d lam (C * ‖f‖)`. -/
theorem inHolderClass_of_contDiffOn_kernel {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcube : NeuralNetwork.unitCube d ⊆ U)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x y, RKHS.kernel H x y 1 = K x y)
    (hKcd : ContDiffOn ℝ ((2 * (⌊lam⌋₊ + 1) : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U)) :
    ∃ C > 0, ∀ f : H, NeuralNetwork.InHolderClass d lam (C * ‖f‖) (fun x ↦ f x) := by
  let s : ℕ := ⌊lam⌋₊
  have hΦ : ContDiffOn ℝ ((s + 1 : ℕ) : ℕ∞ω) (fun x ↦ RKHS.kerFun H x 1) U :=
    contDiffOn_kerFun hU hK hKcd
  have hcube_comp : IsCompact (NeuralNetwork.unitCube d) := by
    have heq : NeuralNetwork.unitCube d =
        (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
          (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [NeuralNetwork.mem_unitCube_iff, Set.mem_preimage, Set.mem_univ_pi,
        Set.mem_Icc]
      rfl
    rw [heq]
    exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  obtain ⟨M, hM_pos, hbd, hlip⟩ :=
    exists_iteratedFDeriv_bound_of_isCompact hU hΦ hcube_comp hcube
  let C : ℝ := M * Real.sqrt (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hd
  have hsqrt_ge : 1 ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hC_pos : 0 < C := mul_pos hM_pos (Real.sqrt_pos.mpr hd_pos)
  refine ⟨C, hC_pos, fun f ↦ ?_⟩
  have hfeq : (fun x ↦ f x) = (fun x ↦ ⟪f, RKHS.kerFun H x 1⟫_ℝ) := by
    ext x; simp
  rw [hfeq]
  refine ⟨fun x hx ↦ ?_, fun k hk x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have hΦat : ContDiffAt ℝ ((s + 1 : ℕ) : ℕ∞ω) (fun z ↦ RKHS.kerFun H z 1) x :=
      hΦ.contDiffAt (hU.mem_nhds (hcube hx))
    have hfat : ContDiffAt ℝ ((s + 1 : ℕ) : ℕ∞ω) (fun z ↦ ⟪f, RKHS.kerFun H z 1⟫_ℝ) x :=
      (innerSL ℝ f).contDiff.contDiffAt.comp x hΦat
    exact hfat.of_le (by norm_cast; exact Nat.le_succ s)
  · have h1 := hbd k (hk.trans (Nat.le_succ s)) f x hx
    have hMC : M ≤ C := le_mul_of_one_le_right hM_pos.le hsqrt_ge
    exact h1.trans (mul_le_mul_of_nonneg_right hMC (norm_nonneg f))
  · have h1 := hlip f x hx y hy
    by_cases hxy : x = y
    · subst hxy
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ (lam - (s : ℝ)) := Real.rpow_nonneg (le_refl 0) _
      simpa using mul_nonneg (mul_nonneg hC_pos.le (norm_nonneg f)) h0
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hdist_le : ‖x - y‖ ≤ Real.sqrt (d : ℝ) := by
        have hsq : ‖x - y‖ ^ 2 ≤ (Real.sqrt (d : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt hd_pos.le]
          calc ∑ i : Fin d, ‖x i - y i‖ ^ 2
              ≤ ∑ _i : Fin d, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [Real.norm_eq_abs, sq_abs]
                have hxi0 : 0 ≤ x i := (hx i).1
                have hxi1 : x i ≤ 1 := (hx i).2
                have hyi0 : 0 ≤ y i := (hy i).1
                have hyi1 : y i ≤ 1 := (hy i).2
                have habs : |x i - y i| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                rw [← sq_abs]
                nlinarith [abs_nonneg (x i - y i)]
            _ = d := by simp
        exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
      have hexp_nonneg : 0 ≤ 1 - (lam - (s : ℝ)) := by
        have hlt : lam - (s : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one lam)
        linarith
      have hexp_le : 1 - (lam - (s : ℝ)) ≤ 1 := by
        have hge : 0 ≤ lam - (s : ℝ) := sub_nonneg.mpr (Nat.floor_le hlam.le)
        linarith
      have hrpow1 : ‖x - y‖ ^ (1 - (lam - (s : ℝ))) ≤ Real.sqrt (d : ℝ) := by
        calc ‖x - y‖ ^ (1 - (lam - (s : ℝ)))
            ≤ (Real.sqrt (d : ℝ)) ^ (1 - (lam - (s : ℝ))) :=
              Real.rpow_le_rpow hpos.le hdist_le hexp_nonneg
          _ ≤ (Real.sqrt (d : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hsqrt_ge hexp_le
          _ = Real.sqrt (d : ℝ) := Real.rpow_one _
      have hdecomp : ‖x - y‖ = ‖x - y‖ ^ (1 - (lam - (s : ℝ))) * ‖x - y‖ ^ (lam - (s : ℝ)) := by
        rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
      calc ‖iteratedFDeriv ℝ s (fun z ↦ ⟪f, RKHS.kerFun H z 1⟫_ℝ) x -
              iteratedFDeriv ℝ s (fun z ↦ ⟪f, RKHS.kerFun H z 1⟫_ℝ) y‖
          ≤ M * ‖x - y‖ * ‖f‖ := h1
        _ = M * (‖x - y‖ ^ (1 - (lam - (s : ℝ))) * ‖x - y‖ ^ (lam - (s : ℝ))) * ‖f‖ := by
            conv_lhs => rw [hdecomp]
        _ ≤ M * (Real.sqrt (d : ℝ) * ‖x - y‖ ^ (lam - (s : ℝ))) * ‖f‖ := by
            gcongr
        _ = (C * ‖f‖) * ‖x - y‖ ^ (lam - (s : ℝ)) := by
            dsimp [C]; ring

/-- Specialization of the Cucker--Smale RKHS-to-Hölder embedding to `hK.KolmogorovSpace`. -/
theorem inHolderClass_kolmogorovSpace {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hcube : NeuralNetwork.unitCube d ⊆ U)
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Matrix.PosSemidef K)
    (hKcd : ContDiffOn ℝ ((2 * (⌊lam⌋₊ + 1) : ℕ) : ℕ∞ω) (Function.uncurry K) (U ×ˢ U)) :
    ∃ C > 0, ∀ f : hK.KolmogorovSpace,
      NeuralNetwork.InHolderClass d lam (C * ‖f‖) (fun x ↦ f x) := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  refine inHolderClass_of_contDiffOn_kernel hd hlam hU hcube (fun x y ↦ ?_) hKcd
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
  simp

end SmoothFeatureAndHolder

end RKHS
