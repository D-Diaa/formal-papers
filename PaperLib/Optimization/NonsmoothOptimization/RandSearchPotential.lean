/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.GoldsteinRandSearch

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Potential Decay and Single-Epoch Markov Bound for `RandSearch`

Proves the expected squared-norm potential decay and single-epoch Markov probability bound for
Davis, Drusvyatskiy, Lee, Padmanabhan, and Ye (NeurIPS 2022, Algorithm 2 and Corollary 5) on top
of `PaperLib.Optimization.NonsmoothOptimization.GoldsteinRandSearch` under standard Lean axioms:

1. **Expected squared norm decay (`randSearchEpoch_potential_decay`)**:
   using `integral_inner_randSearchRay_le` and Jensen's inequality for `x ↦ x ^ 2`, the expected
   active squared norm potential satisfies `∫ V_t ≤ 16 * M ^ 2 / (t + 1)`.
2. **Single-epoch Markov bound (`randSearchEpoch_failSet_spec`, `randSearchEpoch_spec`)**:
   with evaluation budget `K = ⌈64 * M ^ 2 / ε ^ 2⌉` (`1 ≤ K`) executed via `K - 1` ray steps on
   `randSearchEpochMeasure z δ (K - 1)` (`1 + (K - 1) = K` evaluations), with probability at least
   `1 / 2` (via an explicit measurable failure set of measure at most `1 / 2`), the output belongs
   to `genGoldsteinSubdiff subdiff h δ z` (with explicit convex-combination witness) and satisfies
   `‖ζ‖ ≤ ε ∨ δ * ‖ζ‖ / 4 ≤ h z - h (z - δ • (‖ζ‖⁻¹ • ζ))`.

## References

- D. Davis, D. Drusvyatskiy, Y. T. Lee, S. Padmanabhan, and G. Ye, *A gradient sampling method
  with complexity guarantees for Lipschitz functions in high and low dimensions*, NeurIPS 2022.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open NonsmoothOptimization
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization.NonsmoothOptimization

private lemma measurableSet_randSearchStopped_quarter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℝ} (hh_cont : Continuous h) (z : E) (δ ε : ℝ) {α : Type*} [MeasurableSpace α]
    {f : α → E} (hf : Measurable f) :
    MeasurableSet
      {a : α | ‖f a‖ ≤ ε ∨ δ * ‖f a‖ / 4 ≤ h z - h (z - δ • ((‖f a‖)⁻¹ • f a))} := by
  have hs := measurableSet_randSearchStopped hh_cont z δ ε (1 / 4) hf
  simpa only [show ∀ x : ℝ, (1 / 4 : ℝ) * δ * x = δ * x / 4 from fun x ↦ by ring] using hs

/-! ### 1. Potential Decay Along Random Ray Steps -/

section RandSearchPotentialDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Expected squared norm potential decay for `randSearchEpochGo`: defining `V s p` to be `0`
once stopping (`‖dir‖ ≤ ε` or `h_ext(z) - h_ext(z - δ dir / ‖dir‖) ≥ δ ‖dir‖ / 4`) occurs and
`‖dir‖ ^ 2` otherwise, `∫ V t ∂randSearchEpochMeasure z δ t ≤ 16 * M ^ 2 / (t + 1)`. -/
theorem randSearchEpoch_potential_decay [Nontrivial E]
    {h : E → ℝ} {z : E} {δ ε M : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ)) :
    let hExt := (LipschitzOnWith.extend_finite_dimension hlip).choose
    let V : ∀ s : ℕ, E × (Fin s → E × ℝ) → ℝ := fun s p ↦
      let res := randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4) s p.1 p.2
      if ‖res.dir‖ ≤ ε ∨ δ * ‖res.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖res.dir‖)⁻¹ • res.dir))
      then 0 else ‖res.dir‖ ^ 2
    ∀ t : ℕ, Integrable (V t) (randSearchEpochMeasure z δ t) ∧
      ∫ p, V t p ∂randSearchEpochMeasure z δ t ≤ 16 * M ^ 2 / (t + 1 : ℝ) := by
  intro hExt V
  have hhExt_cont : Continuous hExt := continuousOn_extend_closedBall hM.le hlip
  have hhExt_eq : EqOn h hExt (closedBall z δ) :=
    (LipschitzOnWith.extend_finite_dimension hlip).choose_spec.2
  have hgrad_meas : Measurable (gradient h) := measurable_gradient h
  have hGrad_vol : ∀ᵐ w : E ∂volume, w ∈ ball z δ → HasGradientAt h (gradient h w) w := by
    filter_upwards [(hlip.mono ball_subset_closedBall).ae_differentiableWithinAt_of_mem
      (μ := volume)] with w hw hwb
    exact ((hw hwb).differentiableAt (isOpen_ball.mem_nhds hwb)).hasGradientAt
  have hhlip_ext : LipschitzOnWith ⟨M, hM.le⟩ hExt (closedBall z δ) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [← hhExt_eq hx, ← hhExt_eq hy]
      exact hlip.dist_le_mul x hx y hy
  have hGrad_ext : ∀ᵐ w : E ∂volume, w ∈ ball z δ → HasGradientAt hExt (gradient h w) w := by
    filter_upwards [hGrad_vol] with w hw hwb
    have hev : h =ᶠ[𝓝 w] hExt := by
      filter_upwards [isOpen_ball.mem_nhds hwb] with y hy
      exact hhExt_eq (ball_subset_closedBall hy)
    exact (hw hwb).congr_of_eventuallyEq hev.symm
  have hae_eq := ae_randSearchEpochGo_eq_gradient (randSearchRadius M) (h := h) (Gh := gradient h)
    (z := z) (ε := ε) (c := (1 / 4 : ℝ)) hδ hM.le hlip (measurable_randSearchRadius M)
    (fun _ hζ hζM ↦ randSearchRadius_lt_norm hM hζ hζM) hGrad_vol
  have hV_meas : ∀ s : ℕ, Measurable (V s) := fun s ↦ by
    have hd := measurable_randSearchEpochGo_dir hhExt_cont hgrad_meas
      (measurable_randSearchRadius M) z δ ε (1 / 4) s
    refine Measurable.ite (measurableSet_randSearchStopped_quarter hhExt_cont z δ ε hd)
      measurable_const (hd.norm.pow_const 2)
  have hV_nonneg : ∀ s p, 0 ≤ V s p := fun s p ↦ by
    dsimp only [V]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hV_le : ∀ s : ℕ, ∀ᵐ p ∂randSearchEpochMeasure z δ s, V s p ≤ M ^ 2 := fun s ↦ by
    filter_upwards [hae_eq s] with p hp
    have heq_ext :
        randSearchEpochGo h (gradient h) (randSearchRadius M) z δ ε (1 / 4) s p.1 p.2 =
          randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4) s p.1 p.2 :=
      randSearchEpochGo_eq_extend (gradient h) (randSearchRadius M) hδ.le hhExt_eq s p.1 p.2
        (fun i ↦ ball_subset_closedBall (hp.2.1 i).1)
    have hbd :
        ‖(randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
          s p.1 p.2).dir‖ ≤ M := by
      rw [← heq_ext]; exact hp.2.2
    dsimp only [V]; split_ifs
    · positivity
    · exact (sq_le_sq₀ (norm_nonneg _) hM.le).2 hbd
  have hV_int : ∀ s : ℕ, Integrable (V s) (randSearchEpochMeasure z δ s) := fun s ↦ by
    have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le s
    refine Integrable.of_bound (hV_meas s).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hV_le s] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hV_nonneg s p)]
    exact hp
  intro t
  refine ⟨hV_int t, ?_⟩
  induction t with
  | zero =>
    have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le 0
    have hle_M : ∫ p, V 0 p ∂randSearchEpochMeasure z δ 0 ≤ M ^ 2 := by
      rw [← show ∫ _ : E × (Fin 0 → E × ℝ), M ^ 2 ∂randSearchEpochMeasure z δ 0 = M ^ 2 by simp]
      exact integral_mono_ae (hV_int 0) (integrable_const _) (hV_le 0)
    have hM_le : M ^ 2 ≤ 16 * M ^ 2 / ((0 : ℕ) + 1 : ℝ) := by
      norm_num; nlinarith [sq_nonneg M]
    exact hle_M.trans hM_le
  | succ t ih =>
    have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le t
    have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le (t + 1)
    have := isProbabilityMeasure_randSearchStepMeasure (E := E)
    have mp := randSearchEpoch_measure_preimage_init (E := E) (z := z) hδ.le t
    let W : (E × (Fin t → E × ℝ)) × (E × ℝ) → ℝ := fun q ↦
      let prev := randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
        t q.1.1 q.1.2
      let st := q.2
      if ‖prev.dir‖ ≤ ε ∨ δ * ‖prev.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
      then 0
      else
        let pt := raySample z
          (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2
        ‖minNormSegment prev.dir (gradient h pt)‖ ^ 2
    have hW_meas : Measurable W := by
      have hp_meas : Measurable (fun q : (E × (Fin t → E × ℝ)) × (E × ℝ) ↦
          (randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
            t q.1.1 q.1.2).dir) :=
        (measurable_randSearchEpochGo_dir hhExt_cont hgrad_meas
          (measurable_randSearchRadius M) z δ ε (1 / 4) t).comp measurable_fst
      have hs_meas : Measurable (fun q : (E × (Fin t → E × ℝ)) × (E × ℝ) ↦
          raySample z (NormedSpace.normalize
            ((randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
                t q.1.1 q.1.2).dir +
              randSearchRadius M
                (randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
                  t q.1.1 q.1.2).dir • q.2.1))
            δ q.2.2) := by
        simp_rw [raySample_apply]
        exact measurable_const.sub (((measurable_snd.comp measurable_snd).mul
          measurable_const).smul (measurable_normalize.comp
            (hp_meas.add (((measurable_randSearchRadius M).comp hp_meas).smul
              (measurable_fst.comp measurable_snd)))))
      exact Measurable.ite (measurableSet_randSearchStopped_quarter hhExt_cont z δ ε hp_meas)
        measurable_const
        ((measurable_minNormSegment.comp (hp_meas.prodMk (hgrad_meas.comp hs_meas))).norm.pow_const
          2)
    have hV_eq_W : ∀ᵐ p : E × (Fin (t + 1) → E × ℝ) ∂randSearchEpochMeasure z δ (t + 1),
        V (t + 1) p ≤ W ((p.1, Fin.init p.2), p.2 (Fin.last t)) := by
      filter_upwards with p
      dsimp only [V, W]
      set prev := randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
        t p.1 (Fin.init p.2)
      set st := p.2 (Fin.last t)
      by_cases hc1 : ‖prev.dir‖ ≤ ε
      · have heq :
            randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
              (t + 1) p.1 p.2 = prev := by
          rw [randSearchEpochGo_succ]; dsimp only; exact ite_eq_left hc1
        rw [heq]; simp only [Or.inl hc1, ↓reduceIte, le_rfl]
      · by_cases hc2 : δ * ‖prev.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
        · have hc2' :
              (1 / 4 : ℝ) * δ * ‖prev.dir‖ ≤
                hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir)) := by
            linarith
          have heq :
              randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
                (t + 1) p.1 p.2 = prev := by
            rw [randSearchEpochGo_succ]; dsimp only; rw [ite_eq_right hc1, ite_eq_left hc2']
          rw [heq]; simp only [Or.inr hc2, ↓reduceIte, le_rfl]
        · set pt := raySample z
            (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2
          set g := gradient h pt
          let α : ℝ := minNormSegmentWeight prev.dir g
          let next : RandSearchResult E :=
            { dir := minNormSegment prev.dir g
              evals := prev.evals + 1
              numPts := prev.numPts + 1
              pts := Fin.snoc prev.pts pt
              weights := Fin.snoc (fun i ↦ (1 - α) * prev.weights i) α
              subgrads := Fin.snoc prev.subgrads g }
          have hc2' :
              ¬ (1 / 4 : ℝ) * δ * ‖prev.dir‖ ≤
                hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir)) := fun hle ↦
            hc2 (by linarith)
          have heq :
              randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
                (t + 1) p.1 p.2 = next := by
            rw [randSearchEpochGo_succ]; dsimp only; rw [ite_eq_right hc1, ite_eq_right hc2']
          have hnot : ¬ (‖prev.dir‖ ≤ ε ∨
              δ * ‖prev.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))) :=
            not_or.2 ⟨hc1, hc2⟩
          rw [heq, ite_eq_right hnot]
          dsimp only [next]
          split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    let minW : (E × (Fin t → E × ℝ)) × (E × ℝ) → ℝ := fun q ↦ min (M ^ 2) (W q)
    have hminW_meas : Measurable minW := measurable_const.min hW_meas
    have hminW_int : Integrable minW
        ((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))) := by
      refine Integrable.of_bound hminW_meas.aestronglyMeasurable (M ^ 2) ?_
      filter_upwards with q
      have hW0 : 0 ≤ W q := by
        dsimp only [W]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg M) hW0)]
      exact min_le_left _ _
    have hV_le_W_prod :
        ∫ p, V (t + 1) p ∂randSearchEpochMeasure z δ (t + 1) ≤
          ∫ q, minW q ∂((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))) := by
      have hcomp_int : Integrable
          (fun p : E × (Fin (t + 1) → E × ℝ) ↦ minW ((p.1, Fin.init p.2), p.2 (Fin.last t)))
          (randSearchEpochMeasure z δ (t + 1)) :=
        mp.integrable_comp_of_integrable hminW_int
      have hae_min : ∀ᵐ p : E × (Fin (t + 1) → E × ℝ) ∂randSearchEpochMeasure z δ (t + 1),
          V (t + 1) p ≤ minW ((p.1, Fin.init p.2), p.2 (Fin.last t)) := by
        filter_upwards [hV_le (t + 1), hV_eq_W] with p hpM hpW
        exact le_min hpM hpW
      calc ∫ p, V (t + 1) p ∂randSearchEpochMeasure z δ (t + 1)
          ≤ ∫ p, minW ((p.1, Fin.init p.2), p.2 (Fin.last t)) ∂randSearchEpochMeasure z δ (t + 1) :=
            integral_mono_ae (hV_int (t + 1)) hcomp_int hae_min
        _ = ∫ q, minW q
              ∂((randSearchEpochMeasure z δ t).prod (randSearchStepMeasure (E := E))) := by
            rw [← mp.map_eq, integral_map mp.aemeasurable
              (mp.map_eq ▸ hminW_meas.aestronglyMeasurable)]
    let D : E × (Fin t → E × ℝ) → ℝ := fun p1 ↦
      V t p1 - (V t p1) ^ 2 / (16 * M ^ 2)
    have hD_meas : Measurable D :=
      (hV_meas t).sub (((hV_meas t).pow_const 2).div_const _)
    have hD_int : Integrable D (randSearchEpochMeasure z δ t) := by
      refine Integrable.of_bound hD_meas.aestronglyMeasurable (M ^ 2) ?_
      filter_upwards [hV_le t] with p1 hp1
      have hV0 : 0 ≤ V t p1 := hV_nonneg t p1
      have hsq : (V t p1) ^ 2 / (16 * M ^ 2) ≤ V t p1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (V t p1), sq_nonneg M]
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hsq)]
      have hnn : 0 ≤ (V t p1) ^ 2 / (16 * M ^ 2) := by positivity
      linarith
    have hae_cond : ∀ᵐ p1 : E × (Fin t → E × ℝ) ∂randSearchEpochMeasure z δ t,
        (∫ st, minW (p1, st) ∂randSearchStepMeasure (E := E)) ≤ D p1 := by
      filter_upwards [hae_eq t, hminW_int.prod_right_ae] with p1 hp1 hst_int
      have heq_ext :
          randSearchEpochGo h (gradient h) (randSearchRadius M) z δ ε (1 / 4) t p1.1 p1.2 =
            randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4) t p1.1 p1.2 :=
        randSearchEpochGo_eq_extend (gradient h) (randSearchRadius M) hδ.le hhExt_eq t p1.1 p1.2
          (fun i ↦ ball_subset_closedBall (hp1.2.1 i).1)
      set prev := randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
        t p1.1 p1.2
      have hprev_bd : ‖prev.dir‖ ≤ M := by rw [← heq_ext]; exact hp1.2.2
      by_cases hstop : ‖prev.dir‖ ≤ ε ∨
          δ * ‖prev.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))
      · have h0 : ∀ st, minW (p1, st) = 0 := fun st ↦ by
          dsimp only [minW, W]
          change min (M ^ 2) (if ‖prev.dir‖ ≤ ε ∨ _ then 0 else _) = 0
          rw [ite_eq_left hstop, min_eq_right (sq_nonneg M)]
        simp_rw [h0, integral_zero]
        dsimp only [D, V]
        change 0 ≤ (if ‖prev.dir‖ ≤ ε ∨ _ then 0 else ‖prev.dir‖ ^ 2) - _
        rw [ite_eq_left hstop]; norm_num
      · have hnot : ¬ (‖prev.dir‖ ≤ ε ∨
            δ * ‖prev.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir))) := hstop
        push Not at hstop
        have hpos_prev : 0 < ‖prev.dir‖ := by
          by_contra hle
          have h0 : ‖prev.dir‖ = 0 := le_antisymm (not_lt.1 hle) (norm_nonneg _)
          have hnorm0 : prev.dir = 0 := norm_eq_zero.1 h0
          simp [hnorm0, sub_self] at hstop
        obtain ⟨hr_pos, hr_lt⟩ := randSearchRadius_pos_and_lt hM hpos_prev hprev_bd
        have hrζ : randSearchRadius M prev.dir < ‖prev.dir‖ := by
          have hc_lt : ‖prev.dir‖ ^ 2 / (128 * M ^ 2) < 1 :=
            (div_lt_one (by positivity)).2 (by nlinarith)
          have hsqrt_lt : Real.sqrt (1 - (1 - ‖prev.dir‖ ^ 2 / (128 * M ^ 2)) ^ 2) < 1 :=
            (Real.sqrt_lt' one_pos).2
              (by simpa using sub_lt_self 1 (sq_pos_of_pos (sub_pos.2 hc_lt)))
          exact hr_lt.trans (by nlinarith)
        have hdrop_ext : hExt z - hExt (z - δ • ((‖prev.dir‖)⁻¹ • prev.dir)) ≤ δ * ‖prev.dir‖ / 4 :=
          hstop.2.le
        have hint_ray := integrable_inner_randSearchRay (E := E) hδ hM.le hhlip_ext hr_pos hrζ
          hGrad_ext
        have hray_le := integral_inner_randSearchRay_le (E := E) hδ hM hhlip_ext hpos_prev hprev_bd
          hdrop_ext hr_pos hr_lt hGrad_ext
        let μS : Measure (E × ℝ) := randSearchStepMeasure (E := E)
        have hae_step_ok : ∀ᵐ st : E × ℝ ∂μS,
            let pt := raySample z
              (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2
            pt ∈ ball z δ ∧ HasGradientAt h (gradient h pt) pt ∧ ‖gradient h pt‖ ≤ M := by
          have hstep_ae : ∀ᵐ st : E × ℝ ∂μS,
              raySample z
                (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2 ∉
                {w ∈ ball z δ | ¬ DifferentiableAt ℝ h w} := by
            rw [show μS = (uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1) from
              randSearchStepMeasure_def]
            exact ae_raySample_normalize_prod_not_mem_of_volume_null hr_pos hδ hrζ z
              (show volume {w ∈ ball z δ | ¬ DifferentiableAt ℝ h w} = 0 by
                rw [measure_eq_zero_iff_ae_notMem]
                filter_upwards [hGrad_vol] with w hw ⟨hwb, hnd⟩
                exact hnd (hw hwb).differentiableAt)
          have hst_ioo : ∀ᵐ st : E × ℝ ∂μS, st.2 ∈ Ioo (0 : ℝ) 1 := by
            rw [show μS = (uniformBallMeasure (0 : E) 1).prod (uniformMeasure 0 1) from
              randSearchStepMeasure_def]
            have hle : uniformMeasure (0 : ℝ) 1 ≤ volume := by
              rw [uniformMeasure_eq_smul]
              simpa using (Measure.restrict_le_self : volume.restrict (Set.Ioc (0 : ℝ) 1) ≤ volume)
            have h1 : (uniformMeasure 0 1) ({1} : Set ℝ) = 0 := by
              rw [← nonpos_iff_eq_zero]; exact (hle {1}).trans_eq Real.volume_singleton
            have hae_ioo : ∀ᵐ s : ℝ ∂uniformMeasure 0 1, s ∈ Ioo (0 : ℝ) 1 := by
              filter_upwards [ae_mem_Ioc_uniformMeasure, show ∀ᵐ s : ℝ ∂uniformMeasure 0 1, s ≠ 1 by
                simpa [ae_iff] using h1] with s hs hne
              exact ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
            exact Measure.quasiMeasurePreserving_snd.ae hae_ioo
          filter_upwards [hst_ioo, hstep_ae] with st hst hnot
          have hmem : raySample z
              (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2 ∈
              ball z δ := by
            refine raySample_mem_ball hst.1.le hst.2 hδ ?_
            by_cases hz0 : prev.dir + randSearchRadius M prev.dir • st.1 = 0 <;>
              simp [NormedSpace.norm_normalize, hz0]
          have hdiff : DifferentiableAt ℝ h (raySample z
              (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2) :=
            not_not.1 fun hnd ↦ hnot ⟨hmem, hnd⟩
          have hgr := hdiff.hasGradientAt
          have hbd := norm_gradient_le_of_lipschitzOnWith hM.le
            (mem_nhds_iff.2 ⟨ball z δ, ball_subset_closedBall, isOpen_ball, hmem⟩) hlip hgr
          exact ⟨hmem, hgr, hbd⟩
        let α : ℝ := ‖prev.dir‖ ^ 2 / (8 * M ^ 2)
        have hα0 : 0 ≤ α := by positivity
        have hprev_sq_le : ‖prev.dir‖ ^ 2 ≤ M ^ 2 := (sq_le_sq₀ (norm_nonneg _) hM.le).2 hprev_bd
        have hα1 : α ≤ 1 := by
          dsimp only [α]
          rw [div_le_one (by positivity)]
          nlinarith [sq_nonneg M]
        let UB : E × ℝ → ℝ := fun st ↦
          let pt := raySample z
            (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2
          (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 +
            2 * α * (1 - α) * ⟪gradient h pt, prev.dir⟫ + α ^ 2 * M ^ 2
        have hY_int : Integrable (fun st : E × ℝ ↦
            ⟪gradient h (raySample z
              (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2),
              prev.dir⟫) μS := by
          simpa only [μS, randSearchStepMeasure_def] using hint_ray
        have hUB_int : Integrable UB μS :=
          ((integrable_const _).add (hY_int.const_mul (2 * α * (1 - α)))).add (integrable_const _)
        have hpt_bd : ∀ᵐ st : E × ℝ ∂μS, minW (p1, st) ≤ UB st := by
          filter_upwards [hae_step_ok] with st hok
          set pt := raySample z
            (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2
          have hmem_seg : (1 - α) • prev.dir + α • gradient h pt ∈
              segment ℝ prev.dir (gradient h pt) :=
            ⟨1 - α, α, sub_nonneg.2 hα1, hα0, by ring, rfl⟩
          have hW_le : W (p1, st) ≤ ‖(1 - α) • prev.dir + α • gradient h pt‖ ^ 2 := by
            dsimp only [W]
            change (if ‖prev.dir‖ ≤ ε ∨ _ then 0 else _) ≤ _
            rw [ite_eq_right hnot]
            exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_minNormSegment_le hmem_seg)
          have hcombo_eq : ‖(1 - α) • prev.dir + α • gradient h pt‖ ^ 2 =
              (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 +
                2 * α * (1 - α) * ⟪gradient h pt, prev.dir⟫ + α ^ 2 * ‖gradient h pt‖ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hα1),
              Real.norm_of_nonneg hα0, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm prev.dir (gradient h pt)]
            ring
          have hg_sq : ‖gradient h pt‖ ^ 2 ≤ M ^ 2 := (sq_le_sq₀ (norm_nonneg _) hM.le).2 hok.2.2
          have hsq_le_UB : ‖(1 - α) • prev.dir + α • gradient h pt‖ ^ 2 ≤ UB st := by
            dsimp only [UB]
            rw [hcombo_eq]
            nlinarith [sq_nonneg α]
          exact (min_le_right _ _).trans (hW_le.trans hsq_le_UB)
        have hint_le_UB : ∫ st, minW (p1, st) ∂μS ≤ ∫ st, UB st ∂μS :=
          integral_mono_ae hst_int hUB_int hpt_bd
        have hUB_eval : ∫ st, UB st ∂μS =
            (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 +
              2 * α * (1 - α) * (∫ st, ⟪gradient h (raySample z
                (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2),
                prev.dir⟫ ∂μS) + α ^ 2 * M ^ 2 := by
          dsimp only [UB]
          have hf12 : Integrable (fun st : E × ℝ ↦
              (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 + 2 * α * (1 - α) * ⟪gradient h (raySample z
                (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2),
                prev.dir⟫) μS :=
            (integrable_const _).add (hY_int.const_mul (2 * α * (1 - α)))
          have hprob_S : IsProbabilityMeasure μS := isProbabilityMeasure_randSearchStepMeasure
          rw [integral_add hf12 (integrable_const _),
            integral_add (integrable_const _) (hY_int.const_mul (2 * α * (1 - α))),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          have hc1' : ∫ _ : E × ℝ, ‖prev.dir‖ ^ 2 ∂μS = ‖prev.dir‖ ^ 2 := by
            rw [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
          have hc2 : ∫ _ : E × ℝ, α ^ 2 * M ^ 2 ∂μS = α ^ 2 * M ^ 2 := by
            rw [MeasureTheory.integral_const, probReal_univ, smul_eq_mul, one_mul]
          rw [hc1', hc2]
        have h2a_nonneg : 0 ≤ 2 * α * (1 - α) := mul_nonneg (by positivity) (sub_nonneg.2 hα1)
        have hray_le' : ∫ st, ⟪gradient h (raySample z
            (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2),
            prev.dir⟫ ∂μS ≤ (1 / 2) * ‖prev.dir‖ ^ 2 := by
          simpa only [μS, randSearchStepMeasure_def] using hray_le
        have hquad_le :
            (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 + 2 * α * (1 - α) * ((1 / 2) * ‖prev.dir‖ ^ 2) +
              α ^ 2 * M ^ 2 ≤
            ‖prev.dir‖ ^ 2 - ‖prev.dir‖ ^ 4 / (16 * M ^ 2) := by
          have hid :
              (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 + 2 * α * (1 - α) * ((1 / 2) * ‖prev.dir‖ ^ 2) +
                α ^ 2 * M ^ 2 =
              ‖prev.dir‖ ^ 2 - (α * ‖prev.dir‖ ^ 2 - α ^ 2 * M ^ 2) := by ring
          rw [hid]
          have hsub_eq : α * ‖prev.dir‖ ^ 2 - α ^ 2 * M ^ 2 =
              (7 : ℝ) / 64 * (‖prev.dir‖ ^ 4 / M ^ 2) := by
            dsimp only [α]
            field_simp [hM.ne']
            ring
          have h764 : ‖prev.dir‖ ^ 4 / (16 * M ^ 2) ≤ (7 : ℝ) / 64 * (‖prev.dir‖ ^ 4 / M ^ 2) := by
            have h4 : 0 ≤ ‖prev.dir‖ ^ 4 / M ^ 2 := by positivity
            calc ‖prev.dir‖ ^ 4 / (16 * M ^ 2)
                = (1 / 16 : ℝ) * (‖prev.dir‖ ^ 4 / M ^ 2) := by ring
              _ ≤ (7 / 64 : ℝ) * (‖prev.dir‖ ^ 4 / M ^ 2) := by linarith
          linarith
        have hD_eq : D p1 = ‖prev.dir‖ ^ 2 - ‖prev.dir‖ ^ 4 / (16 * M ^ 2) := by
          dsimp only [D, V]
          change (if ‖prev.dir‖ ≤ ε ∨ _ then 0 else ‖prev.dir‖ ^ 2) - _ = _
          rw [ite_eq_right hnot]
          ring
        rw [hD_eq]
        have hinner_add :
            (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 +
                2 * α * (1 - α) * ∫ st, ⟪gradient h (raySample z
                  (NormedSpace.normalize (prev.dir + randSearchRadius M prev.dir • st.1)) δ st.2),
                  prev.dir⟫ ∂μS +
              α ^ 2 * M ^ 2 ≤
            (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 + 2 * α * (1 - α) * ((1 / 2) * ‖prev.dir‖ ^ 2) +
              α ^ 2 * M ^ 2 := by
          nlinarith [hray_le', h2a_nonneg]
        calc ∫ st, minW (p1, st) ∂μS
            ≤ ∫ st, UB st ∂μS := hint_le_UB
          _ ≤ (1 - α) ^ 2 * ‖prev.dir‖ ^ 2 +
              2 * α * (1 - α) * ((1 / 2) * ‖prev.dir‖ ^ 2) + α ^ 2 * M ^ 2 :=
              hUB_eval ▸ hinner_add
          _ ≤ ‖prev.dir‖ ^ 2 - ‖prev.dir‖ ^ 4 / (16 * M ^ 2) := hquad_le
    have hD_mono : ∫ p1, ∫ st, minW (p1, st) ∂randSearchStepMeasure (E := E)
        ∂randSearchEpochMeasure z δ t ≤ ∫ p1, D p1 ∂randSearchEpochMeasure z δ t :=
      integral_mono_ae hminW_int.integral_prod_left hD_int hae_cond
    have hVsq_int : Integrable (fun p1 ↦ (V t p1) ^ 2) (randSearchEpochMeasure z δ t) := by
      refine Integrable.of_bound ((hV_meas t).pow_const 2).aestronglyMeasurable ((M ^ 2) ^ 2) ?_
      filter_upwards [hV_le t] with p1 hp1
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (hV_nonneg t p1) (sq_nonneg M)).2 hp1
    have hjensen :
        (∫ p1, V t p1 ∂randSearchEpochMeasure z δ t) ^ 2 ≤
          ∫ p1, (V t p1) ^ 2 ∂randSearchEpochMeasure z δ t :=
      (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
        (Eventually.of_forall fun p1 ↦ hV_nonneg t p1) (hV_int t) hVsq_int
    have hD_eval : ∫ p1, D p1 ∂randSearchEpochMeasure z δ t =
        (∫ p1, V t p1 ∂randSearchEpochMeasure z δ t) -
          (∫ p1, (V t p1) ^ 2 ∂randSearchEpochMeasure z δ t) / (16 * M ^ 2) := by
      dsimp only [D]
      rw [integral_sub (hV_int t) (hVsq_int.div_const _), integral_div]
    set a : ℝ := ∫ p1, V t p1 ∂randSearchEpochMeasure z δ t
    have ha_nonneg : 0 ≤ a := integral_nonneg fun p1 ↦ hV_nonneg t p1
    have hstep_rec : ∫ p, V (t + 1) p ∂randSearchEpochMeasure z δ (t + 1) ≤
        a - a ^ 2 / (16 * M ^ 2) := by
      have h1 : ∫ q, minW q ∂((randSearchEpochMeasure z δ t).prod
            (randSearchStepMeasure (E := E))) =
          ∫ p1, ∫ st, minW (p1, st) ∂randSearchStepMeasure (E := E)
            ∂randSearchEpochMeasure z δ t :=
        integral_prod minW hminW_int
      have h2 : (∫ p1, V t p1 ∂randSearchEpochMeasure z δ t) ^ 2 / (16 * M ^ 2) ≤
          (∫ p1, (V t p1) ^ 2 ∂randSearchEpochMeasure z δ t) / (16 * M ^ 2) :=
        div_le_div_of_nonneg_right hjensen (by positivity)
      linarith
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have ha_le_M2 : a ≤ M ^ 2 := by
        rw [← show ∫ _ : E × (Fin 0 → E × ℝ), M ^ 2 ∂randSearchEpochMeasure z δ 0 = M ^ 2 by simp]
        exact integral_mono_ae (hV_int 0) (integrable_const _) (hV_le 0)
      have hsub_nonneg : 0 ≤ a ^ 2 / (16 * M ^ 2) := by positivity
      have h8M2 : M ^ 2 ≤ 16 * M ^ 2 / ((0 + 1 : ℕ) + 1 : ℝ) := by
        norm_num; nlinarith [sq_nonneg M]
      linarith
    · have hquad_mono : a - a ^ 2 / (16 * M ^ 2) ≤
          16 * M ^ 2 / (t + 1 : ℝ) - (16 * M ^ 2 / (t + 1 : ℝ)) ^ 2 / (16 * M ^ 2) := by
        set B := 16 * M ^ 2 / (t + 1 : ℝ)
        have haB : a ≤ B := ih
        have ht2 : (2 : ℝ) ≤ (t : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
          linarith
        have hB_le : B ≤ 8 * M ^ 2 := by
          dsimp only [B]
          rw [div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg M]
        have hsum_le : a + B ≤ 16 * M ^ 2 := by linarith
        have hdiff_eq :
            (B - B ^ 2 / (16 * M ^ 2)) - (a - a ^ 2 / (16 * M ^ 2)) =
              (B - a) * (1 - (a + B) / (16 * M ^ 2)) := by ring
        have h1_ge : 0 ≤ 1 - (a + B) / (16 * M ^ 2) :=
          sub_nonneg.2 ((div_le_one (by positivity)).2 hsum_le)
        linarith [mul_nonneg (sub_nonneg.2 haB) h1_ge]
      have harmonic_step :
          16 * M ^ 2 / (t + 1 : ℝ) - (16 * M ^ 2 / (t + 1 : ℝ)) ^ 2 / (16 * M ^ 2) ≤
            16 * M ^ 2 / ((t + 1 : ℕ) + 1 : ℝ) := by
        push_cast
        have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have ht2 : (0 : ℝ) < (t : ℝ) + 1 + 1 := by positivity
        rw [← sub_nonneg]
        have hid :
            16 * M ^ 2 / ((t : ℝ) + 1 + 1) -
              (16 * M ^ 2 / ((t : ℝ) + 1) - (16 * M ^ 2 / ((t : ℝ) + 1)) ^ 2 / (16 * M ^ 2)) =
            16 * M ^ 2 / (((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 1 + 1)) := by
          field_simp [hM.ne', ht1.ne', ht2.ne']
          ring
        rw [hid]
        positivity
      exact hstep_rec.trans (hquad_mono.trans harmonic_step)

end RandSearchPotentialDecay

/-! ### 2. Single-Epoch Markov Bound -/

section RandSearchCert

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stopping certificate predicate for `RandSearch`: evaluation count within budget `T`,
convex-combination witness in `genGoldsteinSubdiff subdiff h δ z` with points in `closedBall z δ`
and oracle values `Gh`, and norm `≤ ε` or sufficient ray descent `h z - h (...) ≥ δ ‖dir‖ / 4`. -/
def IsRandSearchCert (subdiff : (E → ℝ) → E → Set E) (h : E → ℝ) (Gh : E → E)
    (z : E) (δ ε : ℝ) (T : ℕ) (res : RandSearchResult E) : Prop :=
  res.evals ≤ T ∧
    res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
    (∀ i, res.pts i ∈ closedBall z δ) ∧
    (∀ i, 0 ≤ res.weights i) ∧
    (∑ i, res.weights i = 1) ∧
    (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
    (‖res.dir‖ ≤ ε ∨ δ * ‖res.dir‖ / 4 ≤ h z - h (z - δ • ((‖res.dir‖)⁻¹ • res.dir)))

/-- Logical characterization of `IsRandSearchCert`. -/
@[grind =]
theorem isRandSearchCert_iff {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε : ℝ} {T : ℕ} {res : RandSearchResult E} :
    IsRandSearchCert subdiff h Gh z δ ε T res ↔
      res.evals ≤ T ∧
        res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        (∀ i, res.pts i ∈ closedBall z δ) ∧
        (∀ i, 0 ≤ res.weights i) ∧
        (∑ i, res.weights i = 1) ∧
        (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
        (‖res.dir‖ ≤ ε ∨
          δ * ‖res.dir‖ / 4 ≤ h z - h (z - δ • ((‖res.dir‖)⁻¹ • res.dir))) :=
  Iff.rfl

end RandSearchCert

section RandSearchTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma randSearchEpoch_failSet_general
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M)
    (hK_ge : 64 * M ^ 2 / ε ^ 2 ≤ (K : ℝ)) :
    ∃ S_fail : Set (E × (Fin (K - 1) → E × ℝ)),
      MeasurableSet S_fail ∧
      (randSearchEpochMeasure z δ (K - 1)) S_fail ≤ ENNReal.ofReal (1 / 2) ∧
      ∀ᵐ ω ∂randSearchEpochMeasure z δ (K - 1), ω ∉ S_fail →
        IsRandSearchCert subdiff h Gh z δ ε K
          (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω) := by
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hp : (0 : ℝ) < 64 * M ^ 2 / ε ^ 2 := by positivity
    rw [h0, Nat.cast_zero] at hK_ge
    linarith
  have hK_eq : (K - 1) + 1 = K := Nat.sub_add_cancel hK_pos
  have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le (K - 1)
  have hae_inv := randSearchEpoch_invariants_ae (subdiff := subdiff) (h := h) (Gh := Gh)
    (randSearchRadius M) (ε := ε) (c := (1 / 4 : ℝ)) hδ.le hGh_mem hGh_bd (K - 1)
  rcases subsingleton_or_nontrivial E with _ | _
  · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
    filter_upwards [hae_inv] with ω hinv _
    refine ⟨hinv.1.trans_eq hK_eq, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
      hinv.2.2.2.2.2.1, ?_⟩
    left
    have hzero :
        (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω).dir = 0 :=
      Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact hε.le
  · by_cases hMε : M ≤ ε
    · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
      filter_upwards [hae_inv] with ω hinv _
      exact ⟨hinv.1.trans_eq hK_eq, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, Or.inl (hinv.2.2.2.2.2.2.trans hMε)⟩
    · push Not at hMε
      let hExt := (LipschitzOnWith.extend_finite_dimension hlip).choose
      have hhExt_cont : Continuous hExt := continuousOn_extend_closedBall hM.le hlip
      have hhExt_eq : EqOn h hExt (closedBall z δ) :=
        (LipschitzOnWith.extend_finite_dimension hlip).choose_spec.2
      have hgrad_meas : Measurable (gradient h) := measurable_gradient h
      let V' : E × (Fin (K - 1) → E × ℝ) → ℝ := fun p ↦
        let res := randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
          (K - 1) p.1 p.2
        if ‖res.dir‖ ≤ ε ∨ δ * ‖res.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖res.dir‖)⁻¹ • res.dir))
        then 0 else ‖res.dir‖ ^ 2
      obtain ⟨hV'_int, hV'_exp⟩ := randSearchEpoch_potential_decay (h := h) (z := z)
        (ε := ε) hδ hM hlip (K - 1)
      have hK_cast : ((K - 1 : ℕ) + 1 : ℝ) = (K : ℝ) := by exact_mod_cast hK_eq
      have h16_le : 16 * M ^ 2 / ((K - 1 : ℕ) + 1 : ℝ) ≤ ε ^ 2 / 4 := by
        rw [hK_cast]
        have hposK : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
        rw [div_le_div_iff₀ hposK (by norm_num : (0 : ℝ) < 4)]
        have hmul : 64 * M ^ 2 ≤ (K : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).1 hK_ge
        linarith
      have hV'_le_eps : ∫ p, V' p ∂randSearchEpochMeasure z δ (K - 1) ≤ ε ^ 2 / 4 :=
        hV'_exp.trans h16_le
      let S_fail : Set (E × (Fin (K - 1) → E × ℝ)) := {p | ε ^ 2 ≤ V' p}
      have hS_meas : MeasurableSet S_fail := by
        have hd := measurable_randSearchEpochGo_dir hhExt_cont hgrad_meas
          (measurable_randSearchRadius M) z δ ε (1 / 4) (K - 1)
        have hV'_meas : Measurable V' := Measurable.ite
          (measurableSet_randSearchStopped_quarter hhExt_cont z δ ε hd) measurable_const
          (hd.norm.pow_const 2)
        exact measurableSet_le measurable_const hV'_meas
      have hmarkov : (randSearchEpochMeasure z δ (K - 1)) S_fail ≤ ENNReal.ofReal (1 / 4) := by
        have hmul := mul_meas_ge_le_integral_of_nonneg (μ := randSearchEpochMeasure z δ (K - 1))
          (Eventually.of_forall fun p ↦ by
            dsimp only [V']; split_ifs <;> [exact le_rfl; exact sq_nonneg _])
          hV'_int (ε ^ 2)
        have hreal : (randSearchEpochMeasure z δ (K - 1)).real S_fail ≤ 1 / 4 := by
          have h1 : ε ^ 2 * (randSearchEpochMeasure z δ (K - 1)).real S_fail ≤ ε ^ 2 / 4 :=
            hmul.trans hV'_le_eps
          have h2 : ε ^ 2 * (randSearchEpochMeasure z δ (K - 1)).real S_fail ≤ ε ^ 2 * (1 / 4) := by
            linarith
          exact le_of_mul_le_mul_left h2 (sq_pos_of_pos hε)
        have hne_top : (randSearchEpochMeasure z δ (K - 1)) S_fail ≠ ⊤ := measure_ne_top _ _
        have hle_of : ENNReal.ofReal ((randSearchEpochMeasure z δ (K - 1)).real S_fail) ≤
            ENNReal.ofReal (1 / 4) :=
          (ENNReal.ofReal_le_ofReal_iff (by norm_num)).2 hreal
        rwa [MeasureTheory.measureReal_def, ENNReal.ofReal_toReal hne_top] at hle_of
      have hae_grad_eq := ae_randSearchEpochGo_eq_gradient (randSearchRadius M) (h := h)
        (Gh := Gh) (z := z) (ε := ε) (c := (1 / 4 : ℝ)) hδ hM.le hlip
        (measurable_randSearchRadius M) (fun _ hζ hζM ↦ randSearchRadius_lt_norm hM hζ hζM)
        hGrad (K - 1)
      refine ⟨S_fail, hS_meas,
        hmarkov.trans ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).2 (by norm_num)), ?_⟩
      filter_upwards [hae_inv, hae_grad_eq] with ω hinv hp hnf
      refine ⟨hinv.1.trans_eq hK_eq, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
        hinv.2.2.2.2.2.1, ?_⟩
      have heq_Gh :
          randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω =
            randSearchEpochGo h (gradient h) (randSearchRadius M) z δ ε (1 / 4)
              (K - 1) ω.1 ω.2 := by
        rw [randSearchEpoch_def]; exact hp.1
      have heq_ext :
          randSearchEpochGo h (gradient h) (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω.1 ω.2 =
            randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
              (K - 1) ω.1 ω.2 :=
        randSearchEpochGo_eq_extend (gradient h) (randSearchRadius M) hδ.le hhExt_eq (K - 1)
          ω.1 ω.2 (fun i ↦ ball_subset_closedBall (hp.2.1 i).1)
      set res := randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω
      have hres_eq :
          res = randSearchEpochGo hExt (gradient h) (randSearchRadius M) z δ ε (1 / 4)
            (K - 1) ω.1 ω.2 :=
        heq_Gh.trans heq_ext
      have hlt_eps2 : V' ω < ε ^ 2 := not_le.1 hnf
      have hstop_ext : ‖res.dir‖ ≤ ε ∨
          δ * ‖res.dir‖ / 4 ≤ hExt z - hExt (z - δ • ((‖res.dir‖)⁻¹ • res.dir)) := by
        by_contra hnot
        dsimp only [V'] at hlt_eps2
        rw [← hres_eq, ite_eq_right hnot] at hlt_eps2
        have hle_norm : ‖res.dir‖ < ε := by nlinarith [norm_nonneg res.dir, hlt_eps2]
        exact hnot (Or.inl hle_norm.le)
      rcases hstop_ext with h1 | h2
      · exact Or.inl h1
      · right
        have hhz : h z = hExt z := hhExt_eq (mem_closedBall_self hδ.le)
        have hhstep : h (z - δ • ((‖res.dir‖)⁻¹ • res.dir)) =
            hExt (z - δ • ((‖res.dir‖)⁻¹ • res.dir)) := by
          by_cases h0 : res.dir = 0
          · simp [h0, hhz]
          · apply hhExt_eq
            rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
              norm_smul, Real.norm_of_nonneg hδ.le,
              Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg res.dir)),
              inv_mul_cancel₀ (norm_pos_iff.2 h0).ne', mul_one]
        rwa [hhz, hhstep]

/-- **Single-epoch Davis--Drusvyatskiy--Lee--Padmanabhan--Ye (NeurIPS 2022) `RandSearch`
guarantee with measurable failure superset**: given `δ > 0`, `ε > 0`, `M > 0`, `h : E → ℝ`
`M`-Lipschitz on `closedBall z δ`, an a.e. gradient oracle `Gh` bounded by `M` on `closedBall z δ`
(agreeing with `subdiff h` on `closedBall z δ`), let `K = ⌈64 * M ^ 2 / ε ^ 2⌉` (`1 ≤ K`). Then
there exists a measurable event `S_fail` of `randSearchEpochMeasure z δ (K - 1)`-measure at most
`1 / 2` outside which almost every sample satisfies
`IsRandSearchCert subdiff h Gh z δ ε K`. -/
theorem randSearchEpoch_failSet_spec
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) :
    let K := Nat.ceil (64 * M ^ 2 / ε ^ 2)
    ∃ S_fail : Set (E × (Fin (K - 1) → E × ℝ)),
      MeasurableSet S_fail ∧
      (randSearchEpochMeasure z δ (K - 1)) S_fail ≤ ENNReal.ofReal (1 / 2) ∧
      ∀ᵐ ω ∂randSearchEpochMeasure z δ (K - 1), ω ∉ S_fail →
        IsRandSearchCert subdiff h Gh z δ ε K
          (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω) :=
  randSearchEpoch_failSet_general hδ hε hM hlip hGrad hGh_mem hGh_bd (Nat.le_ceil _)

/-- **Single-epoch Davis--Drusvyatskiy--Lee--Padmanabhan--Ye (NeurIPS 2022) `RandSearch`
guarantee**: given `δ > 0`, `ε > 0`, `M > 0`, `h : E → ℝ` `M`-Lipschitz on `closedBall z δ`, an
a.e. gradient oracle `Gh` bounded by `M` on `closedBall z δ` (agreeing with `subdiff h` on
`closedBall z δ`), let `K = ⌈64 * M ^ 2 / ε ^ 2⌉`. Then over `randSearchEpochMeasure z δ (K - 1)`
(`K - 1` ray steps, at most `1 + (K - 1) = K` evaluations), with probability at least `1 / 2`:
- `res.evals ≤ K`,
- `res.dir ∈ genGoldsteinSubdiff subdiff h δ z` (explicitly witnessed by `(res.pts, res.weights)`),
- `‖res.dir‖ ≤ ε ∨ δ * ‖res.dir‖ / 4 ≤ h z - h (z - δ • (‖res.dir‖⁻¹ • res.dir))`. -/
theorem randSearchEpoch_spec
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M)
    (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) :
    let K := Nat.ceil (64 * M ^ 2 / ε ^ 2)
    (1 / 2 : ℝ≥0∞) ≤
      (randSearchEpochMeasure z δ (K - 1))
        {ω | IsRandSearchCert subdiff h Gh z δ ε K
          (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω)} := by
  intro K
  have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le (K - 1)
  obtain ⟨S_fail, _, hS_le, hae_ok⟩ :=
    randSearchEpoch_failSet_spec (subdiff := subdiff) hδ hε hM hlip hGrad hGh_mem hGh_bd
  let good : Set (E × (Fin (K - 1) → E × ℝ)) :=
    {ω | IsRandSearchCert subdiff h Gh z δ ε K
      (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω)}
  have hae_sub : ∀ᵐ ω ∂randSearchEpochMeasure z δ (K - 1), ω ∈ goodᶜ → ω ∈ S_fail := by
    filter_upwards [hae_ok] with ω hω hgc
    by_contra hnf
    exact hgc (hω hnf)
  have hdiff_null : (randSearchEpochMeasure z δ (K - 1)) (goodᶜ \ S_fail) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_sub] with ω hω ⟨h1, h2⟩
    exact h2 (hω h1)
  have hcompl_le : (randSearchEpochMeasure z δ (K - 1)) (goodᶜ) ≤ ENNReal.ofReal (1 / 2) :=
    calc (randSearchEpochMeasure z δ (K - 1)) (goodᶜ)
        ≤ (randSearchEpochMeasure z δ (K - 1)) (S_fail ∪ (goodᶜ \ S_fail)) :=
          measure_mono fun ω hω ↦ by
            by_cases hs : ω ∈ S_fail
            · exact Or.inl hs
            · exact Or.inr ⟨hω, hs⟩
      _ ≤ (randSearchEpochMeasure z δ (K - 1)) S_fail +
          (randSearchEpochMeasure z δ (K - 1)) (goodᶜ \ S_fail) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (1 / 2) + 0 := add_le_add hS_le hdiff_null.le
      _ = ENNReal.ofReal (1 / 2) := add_zero _
  have hprob_sum :
      (1 : ℝ≥0∞) ≤ (randSearchEpochMeasure z δ (K - 1)) good +
        (randSearchEpochMeasure z δ (K - 1)) (goodᶜ) :=
    calc (1 : ℝ≥0∞) = (randSearchEpochMeasure z δ (K - 1)) Set.univ := measure_univ.symm
      _ = (randSearchEpochMeasure z δ (K - 1)) (good ∪ goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ (randSearchEpochMeasure z δ (K - 1)) good +
          (randSearchEpochMeasure z δ (K - 1)) (goodᶜ) := measure_union_le _ _
  have h12 : (1 / 2 : ℝ≥0∞) = (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) := by
    have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 - 1 / 2) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by norm_num)]
    rw [hsub]
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf]
    norm_num
  change (1 / 2 : ℝ≥0∞) ≤ (randSearchEpochMeasure z δ (K - 1)) good
  rw [h12]
  exact tsub_le_iff_right.2 (hprob_sum.trans (add_le_add le_rfl hcompl_le))

end RandSearchTheorem

end PaperLib.Optimization.NonsmoothOptimization
