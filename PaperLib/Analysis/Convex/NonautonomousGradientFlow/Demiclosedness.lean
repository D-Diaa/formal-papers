/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GradientFlow.Nonautonomous.Defs

import PaperLib.Analysis.Convex.NonautonomousGradientFlow.MoreauRegularity
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Cauchy
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hilbert-Space Compactness and Nonautonomous Subdifferential Demiclosedness

Four foundational compactness and limit-identification results on arbitrary (not necessarily
separable) real Hilbert spaces `H`, proved unconditionally under standard Lean axioms:

## Main results

* `PaperLib.GradientFlow.exists_subseq_tendsto_toWeakSpace_Lp`: weak sequential compactness of
  norm-bounded sequences in `L²(a, b; H)` with weak lower semicontinuity of the norm bound.
* `PaperLib.GradientFlow.absolutelyContinuousOnInterval_of_tendsto_weak_deriv`: identification of
  the weak `L²` limit of derivatives of pointwise convergent absolutely continuous curves on
  `[a, b]`.
* `PaperLib.GradientFlow.IsYotsutaniPotentialFamily.ae_mem_subdifferential_of_strong_weak_limit`:
  Minty-trick demiclosedness of the nonautonomous subdifferential `∂φ_t` in `L²(a, b; H)` via the
  proximal map at `τ = 1` and Fatou's lemma, without any separability assumption on `H`.
* `PaperLib.GradientFlow.exists_subseq_tendstoUniformlyOn_of_holder_compact_sdiff`: Arzelà–Ascoli
  uniform subsequence extraction on `[0, T]` for uniformly `1/2`-Hölder sequences with relatively
  compact pointwise trajectories outside a Lebesgue-null set `Z`.

## References

* S. Yotsutani, *Evolution equations associated with the subdifferentials*, J. Math. Soc. Japan
  31 (1979), 623–646.
* S. Guillaume and A. Syam, *On nonlinear evolution equations with time-dependent
  subdifferentials*, Electron. J. Qual. Theory Differ. Equ. 2005 (2005), no. 22, 1–16.
-/

public section

noncomputable section

open Filter GradientFlow MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib.GradientFlow

/-! ### Weak sequential compactness in `L²(a, b; H)` -/

section WeakCompactness

/-- **Weak sequential compactness in `L²(a, b; H)`.** Every norm-bounded sequence in
`L²(a, b; H)` (for an arbitrary real Hilbert space `H`) admits a weakly convergent subsequence
whose limit satisfies the same norm bound. -/
theorem exists_subseq_tendsto_toWeakSpace_Lp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} {fₙ : ℕ → Lp H 2 (volume.restrict (Ioo a b))} {M : ℝ}
    (hM : ∀ n, ‖fₙ n‖ ≤ M) :
    ∃ f : Lp H 2 (volume.restrict (Ioo a b)), ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ ‖f‖ ≤ M ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (fₙ (σ k)))
        atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) f)) := by
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp H 2 (volume.restrict (Ioo a b)))) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual (by norm_num) (by norm_num)
  have hcomp : IsCompact (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) ''
      Metric.closedBall (0 : Lp H 2 (volume.restrict (Ioo a b))) M) :=
    TauCeti.isCompact_toWeakSpace_closedBall hsurj 0 M
  have hseq : IsSeqCompact (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) ''
      Metric.closedBall (0 : Lp H 2 (volume.restrict (Ioo a b))) M) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  have hmem : ∀ n, toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (fₙ n) ∈
      toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) ''
        Metric.closedBall (0 : Lp H 2 (volume.restrict (Ioo a b))) M := fun n ↦
    ⟨fₙ n, by simpa [Metric.mem_closedBall, dist_zero_right] using hM n, rfl⟩
  obtain ⟨w, ⟨f, hf_ball, rfl⟩, σ, hσ, hlim⟩ := hseq hmem
  exact ⟨f, σ, hσ, by simpa [Metric.mem_closedBall, dist_zero_right] using hf_ball, hlim⟩

end WeakCompactness

/-! ### Weak `L²` derivative identification on `[a, b]` -/

section WeakDerivative

private lemma restrict_Ioo_restrict_Ioc {a b s t : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    (volume.restrict (Ioo a b)).restrict (Ioc s t) = volume.restrict (Ioc s t) := by
  rw [Measure.restrict_restrict measurableSet_Ioc]
  refine Measure.restrict_congr_set ?_
  have hsub1 : Ioo s t ⊆ Ioc s t ∩ Ioo a b := fun r hr ↦
    ⟨⟨hr.1, hr.2.le⟩, has.trans_lt hr.1, hr.2.trans_le htb⟩
  have hsub2 : Ioc s t ∩ Ioo a b ⊆ Ioc s t := inter_subset_left
  exact ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr hsub2],
    measure_mono_null (fun r ⟨hr1, hr2⟩ ↦
      le_antisymm hr1.2 (not_lt.mp fun hlt ↦ hr2 (hsub1 ⟨hr1.1, hlt⟩))) (measure_singleton t)⟩

private lemma inner_indicatorConstLp_Ioc_toLp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioo a b))) (y : H) :
    ⟪indicatorConstLp (μ := volume.restrict (Ioo a b)) (s := Ioc s t) 2 measurableSet_Ioc
        (by
          have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
          exact measure_ne_top _ _) y,
      hg.toLp g⟫_ℝ = ⟪y, ∫ r in s..t, g r⟫_ℝ := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  rw [MeasureTheory.L2.inner_toLp]
  have hcongr : (fun r ↦ ⟪(indicatorConstLp (s := Ioc s t) 2 measurableSet_Ioc
      (measure_ne_top μ _) y) r, g r⟫_ℝ) =ᵐ[μ] (Ioc s t).indicator (fun r ↦ ⟪y, g r⟫_ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Ioc s t)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top μ _) (c := y)] with r hr
    rw [hr]
    by_cases hrm : r ∈ Ioc s t
    · simp [Set.indicator_of_mem hrm]
    · simp [Set.indicator_of_notMem hrm]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc,
    restrict_Ioo_restrict_Ioc has htb]
  have hg_int : IntegrableOn g (Ioc s t) volume := by
    rw [IntegrableOn, ← restrict_Ioo_restrict_Ioc has htb]
    exact (hg.integrable one_le_two).restrict
  rw [integral_inner hg_int y, intervalIntegral.integral_of_le hst]

/-- **Weak `L²` derivative identification on `[a, b]`.** If curves `vₙ` converge pointwise on
`[a, b]` to `v`, satisfy the fundamental theorem of calculus with `L²(a, b; H)` derivatives `vₙ'`,
and `vₙ' ⇀ v'` weakly in `L²(a, b; H)`, then `v` satisfies the fundamental theorem of calculus with
derivative `v'`, is absolutely continuous on `[a, b]`, and satisfies `HasDerivAt v (v' t) t` for
almost every `t ∈ (a, b)`. -/
theorem absolutelyContinuousOnInterval_of_tendsto_weak_deriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b : ℝ} (hab : a < b)
    {vₙ : ℕ → ℝ → H} {v : ℝ → H} {vₙ' : ℕ → ℝ → H} {v' : ℝ → H}
    (hvₙ_pt : ∀ t ∈ Icc a b, Tendsto (fun n ↦ vₙ n t) atTop (𝓝 (v t)))
    (hvₙ'_lp : ∀ n, MemLp (vₙ' n) 2 (volume.restrict (Ioo a b)))
    (hv'_lp : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hvₙ_int : ∀ n, ∀ s t, a ≤ s → s ≤ t → t ≤ b → vₙ n t - vₙ n s = ∫ r in s..t, vₙ' n r)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b)))
        ((hvₙ'_lp n).toLp (vₙ' n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (hv'_lp.toLp v')))) :
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → v t - v s = ∫ r in s..t, v' r) ∧
    AbsolutelyContinuousOnInterval v a b ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (v' t) t) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  have hftc : ∀ s t, a ≤ s → s ≤ t → t ≤ b → v t - v s = ∫ r in s..t, v' r := by
    intro s t has hst htb
    apply ext_inner_left ℝ
    intro y
    have hw_eval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
      (InnerProductSpace.toDual ℝ (Lp H 2 (volume.restrict (Ioo a b)))
        (indicatorConstLp (s := Ioc s t) 2 measurableSet_Ioc
          (measure_ne_top (volume.restrict (Ioo a b)) _) y))
    have hlim1 : Tendsto (fun n ↦ ⟪y, vₙ n t - vₙ n s⟫_ℝ) atTop
        (𝓝 ⟪y, ∫ r in s..t, v' r⟫_ℝ) := by
      simpa only [InnerProductSpace.toDual_apply_apply,
        inner_indicatorConstLp_Ioc_toLp has hst htb (hvₙ'_lp _) y,
        inner_indicatorConstLp_Ioc_toLp has hst htb hv'_lp y, ← hvₙ_int _ s t has hst htb]
        using hw_eval
    have hlim2 : Tendsto (fun n ↦ ⟪y, vₙ n t - vₙ n s⟫_ℝ) atTop (𝓝 ⟪y, v t - v s⟫_ℝ) :=
      tendsto_const_nhds.inner
        ((hvₙ_pt t ⟨has.trans hst, htb⟩).sub (hvₙ_pt s ⟨has, hst.trans htb⟩))
    exact tendsto_nhds_unique hlim2 hlim1
  have hv'_int : IntervalIntegrable v' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    exact hv'_lp.integrable one_le_two
  have hac_prim : AbsolutelyContinuousOnInterval (fun t ↦ v a + ∫ r in a..t, v' r) a b :=
    (LipschitzWith.const (v a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
      (hv'_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have heq_on : EqOn (fun t ↦ v a + ∫ r in a..t, v' r) v (uIcc a b) := fun t ht ↦ by
    rw [uIcc_of_le hab.le] at ht; dsimp only
    rw [← hftc a t le_rfl ht.1 ht.2, add_sub_cancel]
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt v (v' t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hv'_int.ae_hasDerivAt_integral (s := Ioo a b)] with t ht hdt
    have ht_u : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht
    have hdp : HasDerivAt (fun x ↦ v a + ∫ r in a..x, v' r) (v' t) t := by
      simpa only [zero_add] using (hasDerivAt_const t (v a)).fun_add (hdt ht_u a left_mem_uIcc)
    refine hdp.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (heq_on (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)).symm
  exact ⟨hftc, hac_prim.congr heq_on, hae_deriv⟩

end WeakDerivative

/-! ### Minty-trick demiclosedness of the nonautonomous subdifferential in `L²(a, b; H)` -/

section Demiclosedness

private lemma lowerSemicontinuous_shifted_ofReal
    {H : Type*} [NormedAddCommGroup H]
    {f : H → EReal} {C₁ C₂ : ℝ}
    (hne_bot : ∀ w : H, f w ≠ ⊥) (hlsc : LowerSemicontinuous f)
    (haff : ∀ w : H, f w ≠ ⊤ → -C₁ * ‖w‖ - C₂ ≤ (f w).toReal) :
    LowerSemicontinuous (fun z : H ↦
      if f z = ⊤ then (⊤ : ℝ≥0∞) else ENNReal.ofReal ((f z).toReal + C₁ * ‖z‖ + C₂)) := by
  intro z₀ y hy
  have hy_ne_top : y ≠ ⊤ := ne_top_of_lt hy
  set r : ℝ := y.toReal
  have hr_eq : ENNReal.ofReal r = y := ENNReal.ofReal_toReal hy_ne_top
  set c : ℝ := r - C₁ * ‖z₀‖ - C₂
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ((c + ε : ℝ) : EReal) < f z₀ := by
    by_cases htop : f z₀ = ⊤
    · exact ⟨1, zero_lt_one, htop ▸ EReal.coe_lt_top _⟩
    · simp only [htop, ↓reduceIte, ← hr_eq] at hy
      have hlt : r < (f z₀).toReal + C₁ * ‖z₀‖ + C₂ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        ENNReal.toReal_nonneg).1 hy
      set v₀ : ℝ := (f z₀).toReal
      refine ⟨(v₀ - c) / 2, by simp only [c, v₀]; linarith, ?_⟩
      have hfz₀ : (v₀ : EReal) = f z₀ := EReal.coe_toReal htop (hne_bot z₀)
      rw [← hfz₀, EReal.coe_lt_coe_iff]
      simp only [c, v₀]; linarith
  obtain ⟨ε, hε_pos, hf_gt⟩ := hε_ex
  have h1 : ∀ᶠ z in 𝓝 z₀, ((c + ε : ℝ) : EReal) < f z := hlsc z₀ _ hf_gt
  have h2 : ∀ᶠ z in 𝓝 z₀, C₁ * ‖z₀‖ - ε < C₁ * ‖z‖ :=
    ((continuous_const.mul continuous_norm).tendsto z₀).eventually
      (Ioi_mem_nhds (show C₁ * ‖z₀‖ - ε < C₁ * ‖z₀‖ by linarith))
  filter_upwards [h1, h2] with z hfz hnz
  by_cases htop : f z = ⊤
  · simp only [htop, ↓reduceIte]
    exact lt_top_iff_ne_top.2 hy_ne_top
  · simp only [htop, ↓reduceIte, ← hr_eq]
    rw [← EReal.coe_toReal htop (hne_bot z), EReal.coe_lt_coe_iff] at hfz
    have hpos : 0 < (f z).toReal + C₁ * ‖z‖ + C₂ := by
      have := haff z htop
      have : 0 ≤ r := ENNReal.toReal_nonneg
      simp only [c] at hfz
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (by simp only [c] at hfz; linarith)

private lemma aemeasurable_shifted_ofReal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) {C₁ C₂ : ℝ} {u : ℝ → H}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEMeasurable (fun t ↦ if φ t (u t) = ⊤ then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal ((φ t (u t)).toReal + C₁ * ‖u t‖ + C₂))
      (volume.restrict (Ioo a b)) := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  have h1 : AEMeasurable (fun t ↦ φ t (u t)) μ :=
    IsYotsutaniPotentialFamily.aemeasurable_apply_comp hφ ha hb hu
  have h2 : AEMeasurable (fun t ↦ (φ t (u t)).toReal) μ :=
    IsYotsutaniPotentialFamily.aemeasurable_toReal_apply_comp hφ ha hb hu
  have h3 : AEMeasurable (fun t ↦ ENNReal.ofReal ((φ t (u t)).toReal + C₁ * ‖u t‖ + C₂)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((h2.add (hu.norm.aemeasurable.const_mul C₁)).add aemeasurable_const)
  set S : Set ℝ := {t : ℝ | h1.mk (fun s ↦ φ s (u s)) t = ⊤}
  have hS : MeasurableSet S := h1.measurable_mk (measurableSet_singleton (⊤ : EReal))
  have hsum : AEMeasurable
      (fun t ↦ S.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) t +
        Sᶜ.indicator (fun s ↦ ENNReal.ofReal ((φ s (u s)).toReal + C₁ * ‖u s‖ + C₂)) t) μ :=
    (aemeasurable_const.indicator hS).add (h3.indicator hS.compl)
  refine hsum.congr ?_
  filter_upwards [h1.ae_eq_mk] with t ht
  by_cases htop : φ t (u t) = ⊤
  · have hm : t ∈ S := by simp only [S, Set.mem_ofPred_eq, ← ht, htop]
    simp [hm, htop]
  · have hm : t ∉ S := by simp only [S, Set.mem_ofPred_eq, ← ht]; exact htop
    simp [hm, htop]

private lemma tendsto_integral_norm_of_tendsto_L2
    {H : Type*} [NormedAddCommGroup H]
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {xₙ : ℕ → ℝ → H} {x : ℝ → H}
    (hxₙ : ∀ n, MemLp (xₙ n) 2 μ) (hx : MemLp x 2 μ)
    (hstrong : Tendsto (fun n ↦ ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ t, ‖xₙ n t‖ ∂μ) atTop (𝓝 (∫ t, ‖x t‖ ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let oneLp : Lp ℝ 2 μ := indicatorConstLp (s := univ) 2 MeasurableSet.univ (measure_ne_top μ _) 1
  have hconst_mul : Tendsto (fun n ↦ ‖oneLp‖ * ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hstrong.const_mul ‖oneLp‖
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hconst_mul
  rw [Real.norm_eq_abs, ← integral_sub ((hxₙ n).norm.integrable one_le_two)
    (hx.norm.integrable one_le_two)]
  have hle1 : |∫ t, (‖xₙ n t‖ - ‖x t‖) ∂μ| ≤ ∫ t, ‖xₙ n t - x t‖ ∂μ := by
    calc |∫ t, (‖xₙ n t‖ - ‖x t‖) ∂μ|
        ≤ ∫ t, |‖xₙ n t‖ - ‖x t‖| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ t, ‖xₙ n t - x t‖ ∂μ :=
          integral_mono_ae (((hxₙ n).norm.integrable one_le_two).sub
            (hx.norm.integrable one_le_two)).abs
            (((hxₙ n).sub hx).norm.integrable one_le_two)
            (Eventually.of_forall fun t ↦ abs_norm_sub_norm_le _ _)
  have hle2 : ∫ t, ‖xₙ n t - x t‖ ∂μ ≤ ‖oneLp‖ * ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖ := by
    have hd : MemLp (fun t ↦ ‖xₙ n t - x t‖) 2 μ := ((hxₙ n).sub hx).norm
    have hinner : ∫ t, ‖xₙ n t - x t‖ ∂μ = ⟪oneLp, hd.toLp _⟫_ℝ := by
      rw [MeasureTheory.L2.inner_toLp]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := univ)
        (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with t ht
      simp only [oneLp, ht, Set.indicator_univ, RCLike.inner_apply, conj_trivial, mul_one]
    have hnorm_eq : ‖hd.toLp (fun t ↦ ‖xₙ n t - x t‖)‖ = ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖ := by
      rw [Lp.norm_toLp, ← (hxₙ n).toLp_sub hx, Lp.norm_toLp]
      exact congrArg ENNReal.toReal (eLpNorm_norm (xₙ n - x) ((hxₙ n).sub hx).aestronglyMeasurable)
    rw [hinner, ← hnorm_eq]
    exact real_inner_le_norm _ _
  exact hle1.trans hle2

private lemma tendsto_integral_inner_of_strong_weak
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure ℝ}
    {xₙ ξₙ : ℕ → ℝ → H} {x ξ p : ℝ → H}
    (hxₙ : ∀ n, MemLp (xₙ n) 2 μ) (hx : MemLp x 2 μ)
    (hξₙ : ∀ n, MemLp (ξₙ n) 2 μ) (hξ : MemLp ξ 2 μ) (hp : MemLp p 2 μ)
    (hstrong : Tendsto (fun n ↦ ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖) atTop (𝓝 0))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 μ) ((hξₙ n).toLp (ξₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 μ) (hξ.toLp ξ)))) :
    Tendsto (fun n ↦ ∫ t, ⟪ξₙ n t, xₙ n t - p t⟫_ℝ ∂μ) atTop
      (𝓝 (∫ t, ⟪ξ t, x t - p t⟫_ℝ ∂μ)) := by
  have heq_n : ∀ n, ∫ t, ⟪ξₙ n t, xₙ n t - p t⟫_ℝ ∂μ =
      ⟪(hξₙ n).toLp (ξₙ n), (hxₙ n).toLp (xₙ n) - hp.toLp p⟫_ℝ := fun n ↦ by
    rw [← (hxₙ n).toLp_sub hp, MeasureTheory.L2.inner_toLp]
    refine integral_congr_ae ?_
    filter_upwards [(hξₙ n).coeFn_toLp] with t ht
    rw [ht]; rfl
  have heq_lim : ∫ t, ⟪ξ t, x t - p t⟫_ℝ ∂μ =
      ⟪hξ.toLp ξ, hx.toLp x - hp.toLp p⟫_ℝ := by
    rw [← hx.toLp_sub hp, MeasureTheory.L2.inner_toLp]
    refine integral_congr_ae ?_
    filter_upwards [hξ.coeFn_toLp] with t ht
    rw [ht]; rfl
  simp_rw [heq_n, heq_lim]
  have hdecomp : ∀ n, ⟪(hξₙ n).toLp (ξₙ n), (hxₙ n).toLp (xₙ n) - hp.toLp p⟫_ℝ =
      ⟪(hξₙ n).toLp (ξₙ n), (hxₙ n).toLp (xₙ n) - hx.toLp x⟫_ℝ +
      ⟪hx.toLp x - hp.toLp p, (hξₙ n).toLp (ξₙ n)⟫_ℝ := fun n ↦ by
    rw [real_inner_comm ((hξₙ n).toLp (ξₙ n)) (hx.toLp x - hp.toLp p), ← inner_add_right]
    congr 1; abel
  simp_rw [hdecomp]
  have hterm1 : Tendsto (fun n ↦ ⟪(hξₙ n).toLp (ξₙ n), (hxₙ n).toLp (xₙ n) - hx.toLp x⟫_ℝ)
      atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := (hweak.isBounded_range_of_toWeakSpace).subset_closedBall 0
    have hB_le : ∀ n, ‖(hξₙ n).toLp (ξₙ n)‖ ≤ max B 0 := fun n ↦ by
      have hn : (hξₙ n).toLp (ξₙ n) ∈ Metric.closedBall 0 B := hB ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hn
      exact hn.trans (le_max_left _ _)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hmul : Tendsto (fun n ↦ max B 0 * ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hstrong.const_mul (max B 0)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul
    rw [sub_zero, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB_le n) (norm_nonneg _))
  have hterm2 : Tendsto (fun n ↦ ⟪hx.toLp x - hp.toLp p, (hξₙ n).toLp (ξₙ n)⟫_ℝ)
      atTop (𝓝 ⟪hξ.toLp ξ, hx.toLp x - hp.toLp p⟫_ℝ) := by
    have hw := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak
      (InnerProductSpace.toDual ℝ (Lp H 2 μ) (hx.toLp x - hp.toLp p))
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm (hξ.toLp ξ)] using hw
  simpa only [zero_add] using hterm1.add hterm2

/-- **Minty-trick demiclosedness of the nonautonomous subdifferential in `L²(a, b; H)`.** If
`xₙ → x` strongly in `L²(a, b; H)`, `ξₙ ⇀ ξ` weakly in `L²(a, b; H)`, and `ξₙ(t) ∈ ∂φ_t(xₙ(t))`
for a.e. `t ∈ (a, b)`, then `x(t) ∈ dom(φ_t)`, `φ_t(x(t)) ≠ ⊥`, and `ξ(t) ∈ ∂φ_t(x(t))` for
a.e. `t ∈ (a, b)`. Valid on any real Hilbert space `H` without separability assumptions. -/
theorem IsYotsutaniPotentialFamily.ae_mem_subdifferential_of_strong_weak_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {Z : Set ℝ} {α : ℝ} {φ : ℝ → H → EReal}
    (hφ : IsYotsutaniPotentialFamily T Z α φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    {xₙ ξₙ : ℕ → ℝ → H} {x ξ : ℝ → H}
    (hxₙ : ∀ n, MemLp (xₙ n) 2 (volume.restrict (Ioo a b)))
    (hx : MemLp x 2 (volume.restrict (Ioo a b)))
    (hξₙ : ∀ n, MemLp (ξₙ n) 2 (volume.restrict (Ioo a b)))
    (hξ : MemLp ξ 2 (volume.restrict (Ioo a b)))
    (hstrong : Tendsto (fun n ↦ ‖(hxₙ n).toLp (xₙ n) - hx.toLp x‖) atTop (𝓝 0))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b)))
        ((hξₙ n).toLp (ξₙ n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp H 2 (volume.restrict (Ioo a b))) (hξ.toLp ξ))))
    (hmem : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
      ξₙ n t ∈ subdifferential (innerₗ H) (φ t) (xₙ n t)) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      φ t (x t) ≠ ⊤ ∧ φ t (x t) ≠ ⊥ ∧ ξ t ∈ subdifferential (innerₗ H) (φ t) (x t) := by
  set μ : Measure ℝ := volume.restrict (Ioo a b)
  let : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hle_meas : μ ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl
  have hμ_sdiff : ∀ᵐ t ∂μ, t ∈ Icc 0 T \ Z := ae_mono hle_meas hφ.ae_mem_sdiff
  -- Step 1: Extract a.e.-convergent subsequence σ of xₙ.
  have htim : TendstoInMeasure μ (fun n ↦ ⇑((hxₙ n).toLp (xₙ n))) atTop ⇑(hx.toLp x) :=
    tendstoInMeasure_of_tendsto_Lp (tendsto_iff_norm_sub_tendsto_zero.2 hstrong)
  obtain ⟨σ, hσ_mono, hσ_ae_lp⟩ := htim.exists_seq_tendsto_ae
  have hσ_ae : ∀ᵐ t ∂μ, Tendsto (fun k ↦ xₙ (σ k) t) atTop (𝓝 (x t)) := by
    filter_upwards [hσ_ae_lp, hx.coeFn_toLp,
      ae_all_iff.2 fun k ↦ (hxₙ (σ k)).coeFn_toLp] with t ht htx htxn
    simpa only [htx, funext htxn] using ht
  -- Step 2: Construct p(t) = J_{t,1}(x(t) + ξ(t)) and verify L² and φ_t(p(t)) ∈ L¹.
  set p : ℝ → H := fun t ↦ proximalMap (φ t) 1 (x t + ξ t)
  have hp_meas : AEStronglyMeasurable p μ :=
    IsYotsutaniPotentialFamily.aestronglyMeasurable_proximalMap_comp hφ zero_lt_one le_rfl ha hb
      (hx.aestronglyMeasurable.add hξ.aestronglyMeasurable)
  obtain ⟨_, _, C₃, M₀, R₀, _, _, hC₃, hR₀, hmbdd⟩ :=
    IsYotsutaniPotentialFamily.exists_uniform_moreau_bounds hφ
  obtain ⟨C₁, C₂, hC₁, hC₂, haff⟩ := IsYotsutaniPotentialFamily.exists_uniform_affine_lower_bound hφ
  have hp_lp : MemLp p 2 μ := by
    refine MemLp.mono' (((hx.add hξ).norm.add (memLp_const 1)).const_mul C₃) hp_meas ?_
    filter_upwards [hμ_sdiff] with t ht
    exact (hmbdd t ht 1 zero_lt_one le_rfl (x t + ξ t)).2.2
  have hφp_int : Integrable (fun t ↦ (φ t (p t)).toReal) μ := by
    have hdom_int : Integrable (fun t ↦ C₁ * ‖p t‖ + C₂ + |M₀| + (‖x t + ξ t‖ + R₀) ^ 2 / 2) μ := by
      have hsq : Integrable (fun t ↦ (‖x t + ξ t‖ + R₀) ^ 2 / 2) μ :=
        (((hx.add hξ).norm.add (memLp_const R₀)).integrable_sq).div_const 2
      exact (((hp_lp.norm.integrable one_le_two).const_mul C₁).add
        (integrable_const C₂)).add (integrable_const |M₀|) |>.add hsq
    refine hdom_int.mono'
      (IsYotsutaniPotentialFamily.aemeasurable_toReal_apply_comp
        hφ ha hb hp_meas).aestronglyMeasurable ?_
    filter_upwards [hμ_sdiff] with t ht
    have hp_top : φ t (p t) ≠ ⊤ :=
      TauCeti.apply_proximalMap_ne_top (IsYotsutaniPotentialFamily.isProper hφ ht)
      (hφ.convex_epigraph t ht) (hφ.lsc t ht) zero_lt_one (x t + ξ t)
    have hlow : -C₁ * ‖p t‖ - C₂ ≤ (φ t (p t)).toReal := haff t ht (p t) hp_top
    have hme := TauCeti.moreauEnvelope_eq_toReal_add_div (IsYotsutaniPotentialFamily.isProper hφ ht)
      (hφ.convex_epigraph t ht) (hφ.lsc t ht) zero_lt_one (x t + ξ t)
    have hup_me := (hmbdd t ht 1 zero_lt_one le_rfl (x t + ξ t)).2.1
    simp only [NNReal.coe_one, mul_one] at hme hup_me
    have hup : (φ t (p t)).toReal ≤ M₀ + (‖x t + ξ t‖ + R₀) ^ 2 / 2 := by
      have hnn : 0 ≤ ‖x t + ξ t - p t‖ ^ 2 / 2 := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_le]
    have hsq_nn : 0 ≤ (‖x t + ξ t‖ + R₀) ^ 2 / 2 := by positivity
    exact ⟨by linarith [abs_nonneg M₀],
      by linarith [le_abs_self M₀, mul_nonneg hC₁ (norm_nonneg (p t))]⟩
  -- Step 3: Fatou's lemma for the nonnegative lower semicontinuous shifted potential ψ.
  set ψ : ℝ → H → ℝ≥0∞ := fun t z ↦
    if φ t z = ⊤ then ⊤ else ENNReal.ofReal ((φ t z).toReal + C₁ * ‖z‖ + C₂)
  have hψ_meas_n : ∀ k, AEMeasurable (fun t ↦ ψ t (xₙ (σ k) t)) μ := fun k ↦
    aemeasurable_shifted_ofReal hφ ha hb (hxₙ (σ k)).aestronglyMeasurable
  have hψ_meas_x : AEMeasurable (fun t ↦ ψ t (x t)) μ :=
    aemeasurable_shifted_ofReal hφ ha hb hx.aestronglyMeasurable
  have hfatou : ∫⁻ t, ψ t (x t) ∂μ ≤ liminf (fun k ↦ ∫⁻ t, ψ t (xₙ (σ k) t) ∂μ) atTop := by
    have hae_lsc : ∀ᵐ t ∂μ, ψ t (x t) ≤ liminf (fun k ↦ ψ t (xₙ (σ k) t)) atTop := by
      filter_upwards [hμ_sdiff, hσ_ae] with t ht hlim
      have hlsc_ψ := lowerSemicontinuous_shifted_ofReal (hφ.ne_bot t ht) (hφ.lsc t ht)
        (haff t ht)
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le (by isBoundedDefault) ?_
      exact (hlim.eventually (hlsc_ψ (x t) b hb)).mono fun _ h ↦ h.le
    exact (lintegral_mono_ae hae_lsc).trans (lintegral_liminf_le' hψ_meas_n)
  -- Step 4: Upper bound on ∫⁻ ψ_t(xₙ(σ k)(t)) via subdifferential inequality tested at p(t).
  set G : ℕ → ℝ → ℝ := fun k t ↦
    (φ t (p t)).toReal + C₁ * ‖xₙ (σ k) t‖ + C₂ + ⟪ξₙ (σ k) t, xₙ (σ k) t - p t⟫_ℝ
  set G_lim : ℝ → ℝ := fun t ↦
    (φ t (p t)).toReal + C₁ * ‖x t‖ + C₂ + ⟪ξ t, x t - p t⟫_ℝ
  have hG_int : ∀ k, Integrable (G k) μ := fun k ↦
    ((hφp_int.add (((hxₙ (σ k)).norm.integrable one_le_two).const_mul C₁)).add
      (integrable_const C₂)).add ((hξₙ (σ k)).integrable_inner ((hxₙ (σ k)).sub hp_lp))
  have hG_bound : ∀ k, (∀ᵐ t ∂μ, 0 ≤ G k t) ∧
      ∫⁻ t, ψ t (xₙ (σ k) t) ∂μ ≤ ENNReal.ofReal (∫ t, G k t ∂μ) := fun k ↦ by
    have hpt : ∀ᵐ t ∂μ, 0 ≤ G k t ∧ ψ t (xₙ (σ k) t) ≤ ENNReal.ofReal (G k t) := by
      filter_upwards [hμ_sdiff, hmem (σ k)] with t ht hmt
      have hp_top : φ t (p t) ≠ ⊤ :=
        TauCeti.apply_proximalMap_ne_top (IsYotsutaniPotentialFamily.isProper hφ ht)
        (hφ.convex_epigraph t ht) (hφ.lsc t ht) zero_lt_one (x t + ξ t)
      have hx_top : φ t (xₙ (σ k) t) ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ H) hmt
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hmt hp_top
      simp only [innerₗ_apply_apply] at hsub
      have hsub' : (φ t (xₙ (σ k) t)).toReal ≤
          (φ t (p t)).toReal + ⟪ξₙ (σ k) t, xₙ (σ k) t - p t⟫_ℝ := by
        have hid : ⟪p t - xₙ (σ k) t, ξₙ (σ k) t⟫_ℝ = -⟪ξₙ (σ k) t, xₙ (σ k) t - p t⟫_ℝ := by
          rw [real_inner_comm, ← neg_sub (xₙ (σ k) t) (p t), inner_neg_right]
        linarith
      have hnn_x : 0 ≤ (φ t (xₙ (σ k) t)).toReal + C₁ * ‖xₙ (σ k) t‖ + C₂ := by
        linarith [haff t ht (xₙ (σ k) t) hx_top]
      have hle_G : (φ t (xₙ (σ k) t)).toReal + C₁ * ‖xₙ (σ k) t‖ + C₂ ≤ G k t := by
        simp only [G]; linarith
      refine ⟨hnn_x.trans hle_G, ?_⟩
      simp only [ψ, hx_top, ↓reduceIte]
      exact ENNReal.ofReal_le_ofReal hle_G
    have hnn : 0 ≤ᵐ[μ] G k := hpt.mono fun _ h ↦ h.1
    refine ⟨hnn, (lintegral_mono_ae (hpt.mono fun _ h ↦ h.2)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal (hG_int k) hnn).symm⟩
  have hC₂_int : (∫ _ : ℝ, C₂ ∂μ) = (b - a) * C₂ := by
    rw [integral_const, smul_eq_mul]
    simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le)]
  have hG_tendsto : Tendsto (fun k ↦ ∫ t, G k t ∂μ) atTop (𝓝 (∫ t, G_lim t ∂μ)) := by
    have hsplit : ∀ {y ζ : ℝ → H}, MemLp y 2 μ → MemLp ζ 2 μ →
        ∫ t, ((φ t (p t)).toReal + C₁ * ‖y t‖ + C₂ + ⟪ζ t, y t - p t⟫_ℝ) ∂μ =
        (∫ t, (φ t (p t)).toReal ∂μ) + C₁ * (∫ t, ‖y t‖ ∂μ) +
        (b - a) * C₂ + (∫ t, ⟪ζ t, y t - p t⟫_ℝ ∂μ) := fun {y ζ} hy hζ ↦ by
      have hi2 : Integrable (fun t ↦ C₁ * ‖y t‖) μ := (hy.norm.integrable one_le_two).const_mul C₁
      have hi3 : Integrable (fun _ : ℝ ↦ C₂) μ := integrable_const C₂
      have hi4 : Integrable (fun t ↦ ⟪ζ t, y t - p t⟫_ℝ) μ := hζ.integrable_inner (hy.sub hp_lp)
      have h12 : Integrable (fun t ↦ (φ t (p t)).toReal + C₁ * ‖y t‖) μ := hφp_int.add hi2
      have h123 : Integrable (fun t ↦ (φ t (p t)).toReal + C₁ * ‖y t‖ + C₂) μ := h12.add hi3
      rw [integral_add h123 hi4, integral_add h12 hi3, integral_add hφp_int hi2,
        integral_const_mul, hC₂_int]
    have hsplit_k : ∀ k, ∫ t, G k t ∂μ = (∫ t, (φ t (p t)).toReal ∂μ) +
        C₁ * (∫ t, ‖xₙ (σ k) t‖ ∂μ) + (b - a) * C₂ +
        (∫ t, ⟪ξₙ (σ k) t, xₙ (σ k) t - p t⟫_ℝ ∂μ) := fun k ↦ hsplit (hxₙ (σ k)) (hξₙ (σ k))
    have hsplit_lim : ∫ t, G_lim t ∂μ = (∫ t, (φ t (p t)).toReal ∂μ) +
        C₁ * (∫ t, ‖x t‖ ∂μ) + (b - a) * C₂ + (∫ t, ⟪ξ t, x t - p t⟫_ℝ ∂μ) := hsplit hx hξ
    simp_rw [hsplit_k, hsplit_lim]
    have h1 := (tendsto_integral_norm_of_tendsto_L2 hxₙ hx hstrong).comp hσ_mono.tendsto_atTop
    have h2 := (tendsto_integral_inner_of_strong_weak hxₙ hx hξₙ hξ hp_lp hstrong hweak).comp
      hσ_mono.tendsto_atTop
    exact ((tendsto_const_nhds.add (h1.const_mul C₁)).add tendsto_const_nhds).add h2
  have hGlim_nn : 0 ≤ ∫ t, G_lim t ∂μ :=
    ge_of_tendsto' hG_tendsto fun k ↦ integral_nonneg_of_ae (hG_bound k).1
  have hlint_le : ∫⁻ t, ψ t (x t) ∂μ ≤ ENNReal.ofReal (∫ t, G_lim t ∂μ) := by
    calc ∫⁻ t, ψ t (x t) ∂μ
        ≤ liminf (fun k ↦ ∫⁻ t, ψ t (xₙ (σ k) t) ∂μ) atTop := hfatou
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (∫ t, G k t ∂μ)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦ (hG_bound k).2)
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal (∫ t, G_lim t ∂μ) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp hG_tendsto).liminf_eq
  -- Step 5: Convert back to Bochner integrals and deduce φ_t(x(t)) < ⊤ a.e.
  have hψx_fin : ∀ᵐ t ∂μ, ψ t (x t) < ⊤ :=
    ae_lt_top' hψ_meas_x (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlint_le)
  have hx_dom : ∀ᵐ t ∂μ, φ t (x t) ≠ ⊤ := by
    filter_upwards [hψx_fin] with t ht htop
    simp only [ψ, htop, ↓reduceIte, lt_self_iff_false] at ht
  set F : ℝ → ℝ := fun t ↦ (φ t (x t)).toReal + C₁ * ‖x t‖ + C₂
  have hF_nn : 0 ≤ᵐ[μ] F := by
    filter_upwards [hμ_sdiff, hx_dom] with t ht htop
    simp only [Pi.zero_apply, F]; linarith [haff t ht (x t) htop]
  have hF_eq_ψ : (fun t ↦ ENNReal.ofReal (F t)) =ᵐ[μ] (fun t ↦ ψ t (x t)) := by
    filter_upwards [hx_dom] with t htop
    simp only [ψ, F, htop, ↓reduceIte]
  have hF_int : Integrable F μ := by
    refine ⟨((IsYotsutaniPotentialFamily.aemeasurable_toReal_apply_comp
        hφ ha hb hx.aestronglyMeasurable).aestronglyMeasurable
      |>.add (hx.norm.aestronglyMeasurable.const_mul C₁)).add aestronglyMeasurable_const, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun t ↦ ‖F t‖ₑ) =ᵐ[μ] (fun t ↦ ψ t (x t)) := by
      filter_upwards [hF_nn, hF_eq_ψ] with t hnn heq
      rw [← heq, Real.eNorm_eq_ofReal hnn]
    rw [lintegral_congr_ae hcongr]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  have hF_le_Glim : ∫ t, F t ∂μ ≤ ∫ t, G_lim t ∂μ := by
    have h1 : ENNReal.ofReal (∫ t, F t ∂μ) ≤ ENNReal.ofReal (∫ t, G_lim t ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int hF_nn, lintegral_congr_ae hF_eq_ψ]
      exact hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff hGlim_nn).1 h1
  have hφx_int : Integrable (fun t ↦ (φ t (x t)).toReal) μ := by
    have heq : (fun t ↦ (φ t (x t)).toReal) = fun t ↦ F t - (C₁ * ‖x t‖ + C₂) := by
      ext t; simp only [F]; ring
    rw [heq]
    exact hF_int.sub (((hx.norm.integrable one_le_two).const_mul C₁).add (integrable_const C₂))
  have hint_φx_le : ∫ t, (φ t (x t)).toReal ∂μ ≤
      ∫ t, ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ) ∂μ := by
    have hshift_int : Integrable (fun t ↦ C₁ * ‖x t‖ + C₂) μ :=
      ((hx.norm.integrable one_le_two).const_mul C₁).add (integrable_const C₂)
    have hmain_int : Integrable (fun t ↦ (φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ) μ :=
      hφp_int.add (hξ.integrable_inner (hx.sub hp_lp))
    have hF_split : ∫ t, F t ∂μ =
        (∫ t, (φ t (x t)).toReal ∂μ) + (∫ t, (C₁ * ‖x t‖ + C₂) ∂μ) := by
      rw [← integral_add hφx_int hshift_int]
      congr 1; ext t; simp only [F]; ring
    have hG_split : ∫ t, G_lim t ∂μ =
        (∫ t, ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ) ∂μ) +
        (∫ t, (C₁ * ‖x t‖ + C₂) ∂μ) := by
      rw [← integral_add hmain_int hshift_int]
      congr 1; ext t; simp only [G_lim]; ring
    linarith
  -- Step 6 & 7: Proximal subdifferential inequality at τ = 1 forces x = p a.e.
  have hprox_sub : ∀ᵐ t ∂μ, x t + ξ t - p t ∈ subdifferential (innerₗ H) (φ t) (p t) := by
    filter_upwards [hμ_sdiff] with t ht
    simpa only [NNReal.coe_one, inv_one, one_smul] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential (IsYotsutaniPotentialFamily.isProper hφ ht)
        (hφ.convex_epigraph t ht) (hφ.lsc t ht) zero_lt_one (x t + ξ t)
  have hsq_le : ∀ᵐ t ∂μ, ‖x t - p t‖ ^ 2 ≤
      (φ t (x t)).toReal - ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ) := by
    filter_upwards [hμ_sdiff, hx_dom, hprox_sub] with t ht hx_top hpsub
    have htest := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hpsub hx_top
    simp only [innerₗ_apply_apply] at htest
    have hid : ⟪x t - p t, x t + ξ t - p t⟫_ℝ = ‖x t - p t‖ ^ 2 + ⟪ξ t, x t - p t⟫_ℝ := by
      have hre : x t + ξ t - p t = (x t - p t) + ξ t := by abel
      rw [hre, inner_add_right, real_inner_self_eq_norm_sq, real_inner_comm (x t - p t)]
    linarith
  have hsq_int : Integrable (fun t ↦ ‖x t - p t‖ ^ 2) μ := (hx.sub hp_lp).norm.integrable_sq
  have hrhs_int : Integrable (fun t ↦ (φ t (x t)).toReal -
      ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ)) μ :=
    hφx_int.sub (hφp_int.add (hξ.integrable_inner (hx.sub hp_lp)))
  have hint_sq_le : ∫ t, ‖x t - p t‖ ^ 2 ∂μ ≤ 0 := by
    calc ∫ t, ‖x t - p t‖ ^ 2 ∂μ
        ≤ ∫ t, ((φ t (x t)).toReal - ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ)) ∂μ :=
          integral_mono_ae hsq_int hrhs_int hsq_le
      _ = (∫ t, (φ t (x t)).toReal ∂μ) -
          (∫ t, ((φ t (p t)).toReal + ⟪ξ t, x t - p t⟫_ℝ) ∂μ) :=
          integral_sub hφx_int (hφp_int.add (hξ.integrable_inner (hx.sub hp_lp)))
      _ ≤ 0 := by linarith
  have hint_sq_zero : ∫ t, ‖x t - p t‖ ^ 2 ∂μ = 0 :=
    le_antisymm hint_sq_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_eq : ∀ᵐ t ∂μ, x t = p t := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).1 hint_sq_zero
    filter_upwards [h0] with t ht
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ht))
  filter_upwards [hμ_sdiff, hx_dom, hprox_sub, hae_eq] with t ht hx_top hpsub heq
  refine ⟨hx_top, hφ.ne_bot t ht (x t), ?_⟩
  rw [heq]
  have hξ_eq : p t + ξ t - p t = ξ t := by abel
  rwa [heq, hξ_eq] at hpsub

end Demiclosedness

/-! ### Equicontinuous pointwise-compact-off-`Z` Arzelà–Ascoli extraction -/

section EquicontinuousCompactness

private lemma exists_mem_Ioo_sdiff_of_null {a b : ℝ} (hab : a < b) {Z : Set ℝ}
    (hZ : volume Z = 0) : ∃ t : ℝ, t ∈ Ioo a b \ Z := by
  by_contra h
  push Not at h
  have hsub : Ioo a b ⊆ Z := fun t ht ↦ by
    by_contra htz
    exact h t ⟨ht, htz⟩
  have h0 : volume (Ioo a b) = 0 := measure_mono_null hsub hZ
  rw [Real.volume_Ioo] at h0
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  exact hpos.ne' h0

private lemma continuousOn_of_holder_sqrt {H : Type*} [NormedAddCommGroup H]
    {T C : ℝ} {f : ℝ → H}
    (hf : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * Real.sqrt |t - s|) :
    ContinuousOn f (Icc 0 T) := by
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt : Tendsto (fun t ↦ C * Real.sqrt |t - s|) (𝓝[Icc 0 T] s) (𝓝 0) := by
    have h0 : Continuous (fun t : ℝ ↦ |t - s|) := (continuous_id.sub continuous_const).abs
    have h1 : Tendsto (fun t ↦ |t - s|) (𝓝[Icc 0 T] s) (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (h0.tendsto s).mono_left (nhdsWithin_le_nhds (s :=
        Icc 0 T))
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsqrt
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hf s hs t ht

/-- **Arzelà–Ascoli extraction with pointwise compactness off a null set.** Let `vₙ : ℝ → H` be a
sequence of uniformly `1/2`-Hölder continuous curves on `[0, T]` taking values in a complete normed
space `H`, such that for every `t ∈ [0, T] \ Z` (with `volume Z = 0`), the trajectory
`{vₙ n t | n : ℕ}` is contained in a compact subset of `H`. Then there exist a continuous curve
`v : ℝ → H` on `[0, T]` and a strictly monotone subsequence `σ` such that `vₙ (σ k) → v` uniformly
on `[0, T]`. -/
theorem exists_subseq_tendstoUniformlyOn_of_holder_compact_sdiff
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {T : ℝ} (hT : 0 < T) {Z : Set ℝ} (hZ : volume Z = 0)
    {vₙ : ℕ → ℝ → H} {C : ℝ} (hC : 0 ≤ C)
    (hholder : ∀ n, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖vₙ n t - vₙ n s‖ ≤ C * Real.sqrt |t - s|)
    (hcpt : ∀ t ∈ Icc 0 T \ Z, ∃ K : Set H, IsCompact K ∧ ∀ n, vₙ n t ∈ K) :
    ∃ v : ℝ → H, ∃ σ : ℕ → ℕ, StrictMono σ ∧ ContinuousOn v (Icc 0 T) ∧
      TendstoUniformlyOn (fun k ↦ vₙ (σ k)) v atTop (Icc 0 T) := by
  -- Step 1: Build a countable dense sequence d : ℕ → [0, T] \ Z.
  have hcell : ∀ m k : ℕ, ∃ t : ℝ,
      t ∈ Ioo ((k : ℝ) * T / ((m : ℝ) + 1)) (((k : ℝ) + 1) * T / ((m : ℝ) + 1)) \ Z :=
    fun m k ↦ exists_mem_Ioo_sdiff_of_null
      (div_lt_div_of_pos_right (by linarith) (by positivity : (0 : ℝ) < (m : ℝ) + 1)) hZ
  have hbase := exists_mem_Ioo_sdiff_of_null hT hZ
  let d : ℕ → ℝ := fun n ↦
    let p := Nat.unpair n
    if p.2 ≤ p.1 then (hcell p.1 p.2).choose else hbase.choose
  have hd_mem : ∀ n, d n ∈ Icc 0 T \ Z := fun n ↦ by
    dsimp only [d]
    split_ifs with hle
    · have hspec := (hcell (Nat.unpair n).1 (Nat.unpair n).2).choose_spec
      refine ⟨⟨(by positivity : (0 : ℝ) ≤ _).trans hspec.1.1.le, hspec.1.2.le.trans ?_⟩, hspec.2⟩
      have hle' : ((Nat.unpair n).2 : ℝ) + 1 ≤ ((Nat.unpair n).1 : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right hle 1
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((Nat.unpair n).1 : ℝ) + 1), mul_comm T]
      exact mul_le_mul_of_nonneg_right hle' hT.le
    · exact ⟨Ioo_subset_Icc_self hbase.choose_spec.1, hbase.choose_spec.2⟩
  have hd_net : ∀ m : ℕ, ∀ t ∈ Icc 0 T,
      ∃ j ∈ (Finset.range (m + 1)).image (fun k ↦ Nat.pair m k),
        |t - d j| ≤ T / ((m : ℝ) + 1) := fun m t ht ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    set q : ℕ := Nat.floor (t * ((m : ℝ) + 1) / T)
    set k : ℕ := min q m
    have hk_le : k ≤ m := min_le_right q m
    refine ⟨Nat.pair m k, Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk_le), rfl⟩,
      ?_⟩
    have hd_spec : d (Nat.pair m k) ∈
        Ioo ((k : ℝ) * T / ((m : ℝ) + 1)) (((k : ℝ) + 1) * T / ((m : ℝ) + 1)) \ Z := by
      dsimp only [d]
      rw [Nat.unpair_pair, ite_eq_left_iff.2 fun h ↦ absurd hk_le h]
      exact (hcell m k).choose_spec
    have ht_lo : (k : ℝ) * T / ((m : ℝ) + 1) ≤ t := by
      have hq_le : (q : ℝ) ≤ t * ((m : ℝ) + 1) / T :=
        Nat.floor_le (by have := ht.1; positivity)
      have hk_le_q : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast min_le_left q m
      rw [div_le_iff₀ hm]
      linarith [(le_div_iff₀ hT).1 (hk_le_q.trans hq_le)]
    have ht_hi : t ≤ ((k : ℝ) + 1) * T / ((m : ℝ) + 1) := by
      by_cases hqm : q ≤ m
      · simp only [k, min_eq_left hqm]
        rw [le_div_iff₀ hm]
        linarith [(div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t * ((m : ℝ) + 1) / T))]
      · simp only [k, min_eq_right (le_of_not_ge hqm)]
        rw [mul_div_cancel_left₀ T hm.ne']
        exact ht.2
    rw [abs_le]
    have hlen : ((k : ℝ) + 1) * T / ((m : ℝ) + 1) - (k : ℝ) * T / ((m : ℝ) + 1) =
        T / ((m : ℝ) + 1) := by rw [← sub_div]; ring
    exact ⟨by linarith [hd_spec.1.2], by linarith [hd_spec.1.1]⟩
  -- Step 2: Diagonal subsequence extraction across all d m.
  have hex_sub : ∀ (s : ℕ → ℕ) (m : ℕ), ∃ r : ℕ → ℕ, StrictMono r ∧
      ∃ y : H, Tendsto (fun k ↦ vₙ (s (r k)) (d m)) atTop (𝓝 y) := fun s m ↦ by
    obtain ⟨K, hK_cpt, hK_mem⟩ := hcpt (d m) (hd_mem m)
    obtain ⟨y, _, r, hr_mono, hr_lim⟩ := hK_cpt.tendsto_subseq fun k ↦ hK_mem (s k)
    exact ⟨r, hr_mono, y, hr_lim⟩
  let nextSub : (ℕ → ℕ) → ℕ → (ℕ → ℕ) := fun s m ↦ (hex_sub s m).choose
  have hnext_mono : ∀ s m, StrictMono (nextSub s m) := fun s m ↦ (hex_sub s m).choose_spec.1
  have hnext_conv : ∀ (s : ℕ → ℕ) (m : ℕ), ∃ y : H,
      Tendsto (fun k ↦ vₙ (s (nextSub s m k)) (d m)) atTop (𝓝 y) := fun s m ↦
    (hex_sub s m).choose_spec.2
  let τ : ℕ → ℕ → ℕ := Nat.rec (nextSub id 0) (fun m prev ↦ prev ∘ nextSub prev (m + 1))
  have hτ_mono : ∀ m, StrictMono (τ m) := fun m ↦ by
    induction m with
    | zero => exact hnext_mono id 0
    | succ m ih => exact ih.comp (hnext_mono (τ m) (m + 1))
  have hτ_conv : ∀ m, ∃ y : H, Tendsto (fun k ↦ vₙ (τ m k) (d m)) atTop (𝓝 y) := fun m ↦ by
    cases m with
    | zero => exact hnext_conv id 0
    | succ m => exact hnext_conv (τ m) (m + 1)
  have hτ_factor : ∀ m n, m ≤ n → ∃ r : ℕ → ℕ, StrictMono r ∧ τ n = τ m ∘ r := fun m n hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n hmn ih =>
      obtain ⟨r, hr_mono, hr_eq⟩ := ih
      refine ⟨r ∘ nextSub (τ n) (n + 1), hr_mono.comp (hnext_mono (τ n) (n + 1)), ?_⟩
      change τ n ∘ nextSub (τ n) (n + 1) = τ m ∘ (r ∘ nextSub (τ n) (n + 1))
      rw [hr_eq]; rfl
  let σ : ℕ → ℕ := fun k ↦ τ k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    change τ k k < τ k (nextSub (τ k) (k + 1) (k + 1))
    exact hτ_mono k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) ((hnext_mono (τ k) (k + 1)).id_le _))
  have hσ_conv : ∀ m, ∃ y : H, Tendsto (fun k ↦ vₙ (σ k) (d m)) atTop (𝓝 y) := fun m ↦ by
    obtain ⟨y, hy⟩ := hτ_conv m
    refine ⟨y, ?_⟩
    let idx : ℕ → ℕ := fun k ↦ if h : m ≤ k then (hτ_factor m k h).choose k else 0
    have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_atTop.2 fun N ↦
      ⟨max m N, fun k hk ↦ by
        have hmk : m ≤ k := (le_max_left m N).trans hk
        simp only [idx, hmk, ↓reduceDIte]
        exact ((le_max_right m N).trans hk).trans ((hτ_factor m k hmk).choose_spec.1.id_le k)⟩
    refine (hy.comp hidx_top).congr' ?_
    filter_upwards [eventually_ge_atTop m] with k hmk
    simp only [Function.comp_def, idx, hmk, ↓reduceDIte, σ]
    exact congrArg (fun j ↦ vₙ j (d m)) (congr_fun (hτ_factor m k hmk).choose_spec.2 k).symm
  -- Step 3: Uniform Cauchy property on [0, T].
  have huc : UniformCauchySeqOn (fun k ↦ vₙ (σ k)) atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (T * (3 * C / ε + 1) ^ 2)
    have hmesh : C * Real.sqrt (T / ((m : ℝ) + 1)) < ε / 3 := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hA : (0 : ℝ) < 3 * C / ε + 1 := by positivity
      have hdiv_lt : T / ((m : ℝ) + 1) < (1 / (3 * C / ε + 1)) ^ 2 := by
        rw [one_div, inv_pow, div_lt_iff₀ hm1, inv_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hA)]
        linarith
      have hsqrt_lt : Real.sqrt (T / ((m : ℝ) + 1)) < 1 / (3 * C / ε + 1) :=
        (Real.sqrt_lt_sqrt (by positivity) hdiv_lt).trans_eq (Real.sqrt_sq (by positivity))
      calc C * Real.sqrt (T / ((m : ℝ) + 1))
          ≤ C * (1 / (3 * C / ε + 1)) := mul_le_mul_of_nonneg_left hsqrt_lt.le hC
        _ < ε / 3 := by
            rw [mul_one_div, div_lt_iff₀ hA]
            have h1 : ε / 3 * (3 * C / ε + 1) = C + ε / 3 := by field_simp [hε.ne']
            linarith
    set S : Finset ℕ := (Finset.range (m + 1)).image (fun k ↦ Nat.pair m k)
    have hN_ex : ∀ j : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
        dist (vₙ (σ p) (d j)) (vₙ (σ q) (d j)) < ε / 3 := fun j ↦ by
      obtain ⟨y, hy⟩ := hσ_conv j
      exact Metric.cauchySeq_iff.1 hy.cauchySeq (ε / 3) (by positivity)
    choose N hN using hN_ex
    refine ⟨S.sup N, fun p hp q hq t ht ↦ ?_⟩
    obtain ⟨j, hjS, htd⟩ := hd_net m t ht
    have hmid := hN j p ((Finset.le_sup hjS).trans hp) q ((Finset.le_sup hjS).trans hq)
    have hside : ∀ k : ℕ, dist (vₙ (σ k) t) (vₙ (σ k) (d j)) < ε / 3 := fun k ↦ by
      rw [dist_eq_norm]
      calc ‖vₙ (σ k) t - vₙ (σ k) (d j)‖
          ≤ C * Real.sqrt |t - d j| := hholder (σ k) (d j) (hd_mem j).1 t ht
        _ ≤ C * Real.sqrt (T / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htd) hC
        _ < ε / 3 := hmesh
    have h1 := hside p
    have h2 : dist (vₙ (σ q) (d j)) (vₙ (σ q) t) < ε / 3 := by rw [dist_comm]; exact hside q
    exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)
  -- Step 4: Extract uniform limit v using completeness of H.
  have hpt_conv : ∀ t ∈ Icc 0 T, ∃ y : H, Tendsto (fun k ↦ vₙ (σ k) t) atTop (𝓝 y) := fun t ht ↦
    cauchySeq_tendsto_of_complete (huc.cauchySeq ht)
  let v : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then (hpt_conv t ht).choose else 0
  have htunif : TendstoUniformlyOn (fun k ↦ vₙ (σ k)) v atTop (Icc 0 T) :=
    huc.tendstoUniformlyOn_of_tendsto fun t ht ↦ by
      simp only [v, ht, ↓reduceDIte]
      exact (hpt_conv t ht).choose_spec
  exact ⟨v, σ, hσ_mono, htunif.continuousOn (Frequently.of_forall fun k ↦
    continuousOn_of_holder_sqrt (hholder (σ k))), htunif⟩

end EquicontinuousCompactness

end PaperLib.GradientFlow

end
