module

public import PaperLib.Analysis.MetricGraph.KirchhoffNLS

import PaperLib.Analysis.Sobolev.HalfLine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Morse-Index Stability Outside Compacts, Positivity, and Concrete NLS Witnesses

This module builds on `PaperLib.Analysis.MetricGraph.KirchhoffNLS` (which re-exports
`StarGraphH1`) to establish the core Morse-index variational theorems for Kirchhoff NLS solutions
on finite metric graphs and concrete nontrivial witnesses:

1. **Ray-cutoff approximation**: `exists_graphH1Compact_nlsQuadForm_neg_of_integrable` and
   `exists_graphH1Compact_nlsQuadForm_neg_of_isGraphH1` approximate any negative $H^1$ direction
   by a compactly supported $H^1$ test function.
2. **Outside stability under finite Morse index**: `exists_stable_outside_of_nlsMorseIndex_le`
   proves that finite Morse index `≤ k` forces the linearized quadratic form `nlsQuadForm` to be
   nonnegative outside some radius `R₀ > 0` from all vertices.
3. **Strict positivity of Morse index**: `one_le_nlsMorseIndex_of_isKirchhoffNLSSolution` proves
   that every nontrivial `IsGraphH1` classical $C^2$ Kirchhoff NLS solution (`2 < p`, `0 < rho`)
   has Morse index at least `1`.
4. **Nontrivial concrete witnesses**: `starGraphSoliton`, `exists_starGraph_nls_witnesses` on
   `starGraph 3` (including `IsGraphH1Loc` vs `IsGraphH1` separation), and
   `exists_segmentGraph_nls_witnesses` on `segmentGraph 1 zero_lt_one`.

## Main declarations

- `MetricGraph.exists_graphH1Compact_nlsQuadForm_neg_of_integrable`,
  `MetricGraph.exists_graphH1Compact_nlsQuadForm_neg_of_isGraphH1`
- `MetricGraph.exists_stable_outside_of_nlsMorseIndex_le`
- `MetricGraph.one_le_nlsMorseIndex_of_isKirchhoffNLSSolution`
- `MetricGraph.starGraphSoliton`, `MetricGraph.exists_starGraph_nls_witnesses`,
  `MetricGraph.exists_segmentGraph_nls_witnesses`

## Source correspondence

- Chang--Jeanjean--Soave, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 711--740:
  - `\label{lem: pos mi}`: `MetricGraph.one_le_nlsMorseIndex_of_isKirchhoffNLSSolution`,
    `MetricGraph.exists_graphH1Compact_nlsQuadForm_neg_of_isGraphH1`.
  - Outside stability under finite Morse index (`\label{sec: blow-up}`):
    `MetricGraph.exists_stable_outside_of_nlsMorseIndex_le`.
-/

@[expose] public section

namespace MetricGraph

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### 1. Ray-cutoff approximation, outside stability, and positive Morse index -/

section QuadFormMorse

variable {V BEdge Ray : Type*}

private noncomputable def rayCutoffFun (R t : ℝ) : ℝ := max 0 (min 1 (R + 1 - t))

private lemma rayCutoffFun_le_one (R t : ℝ) : rayCutoffFun R t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma rayCutoffFun_nonneg (R t : ℝ) : 0 ≤ rayCutoffFun R t := le_max_left _ _

private lemma rayCutoffFun_eq_one {R t : ℝ} (ht : t ≤ R) : rayCutoffFun R t = 1 := by
  simp only [rayCutoffFun, min_eq_left (by linarith : 1 ≤ R + 1 - t), max_eq_right zero_le_one]

private lemma rayCutoffFun_eq_zero {R t : ℝ} (ht : R + 1 ≤ t) : rayCutoffFun R t = 0 := by
  simp only [rayCutoffFun, min_eq_right (by linarith : R + 1 - t ≤ 1),
    max_eq_left (by linarith : R + 1 - t ≤ 0)]

private lemma rayCutoffFun_ftc {R : ℝ} (hR : 1 ≤ R) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    rayCutoffFun R b - rayCutoffFun R a =
      ∫ t in a..b, Set.indicator (Ioo R (R + 1)) (fun _ ↦ (-1 : ℝ)) t := by
  let g : ℝ → ℝ := Set.indicator (Ioo R (R + 1)) (fun _ ↦ -1)
  have hg_int_all : Integrable g volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo R (R + 1))) :=
      Real.isFiniteMeasure_restrict_Ioo R (R + 1)
    exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
  have hint : ∀ x y : ℝ, IntervalIntegrable g volume x y :=
    fun x y ↦ hg_int_all.intervalIntegrable
  have hval : ∀ t ≥ (0 : ℝ), rayCutoffFun R t = 1 + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    have hs1 : ∫ s in (0 : ℝ)..R, g s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ R), integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioo 0 R) ↦
        Set.indicator_of_notMem (fun (hmem : s ∈ Ioo R (R + 1)) ↦ hs.2.not_ge hmem.1.le) _
    rcases le_or_gt t R with htR | hRt
    · rw [rayCutoffFun_eq_one htR, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioo 0 t) ↦
          Set.indicator_of_notMem
            (fun (hmem : s ∈ Ioo R (R + 1)) ↦ (hs.2.trans_le htR).not_gt hmem.1) _,
        add_zero]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 R) (hint R t), hs1, zero_add]
      rcases le_or_gt t (R + 1) with htR1 | hR1t
      · have heq : Set.EqOn g (fun _ ↦ -1) (Ioo R t) := fun s (hs : s ∈ Ioo R t) ↦
          Set.indicator_of_mem (show s ∈ Ioo R (R + 1) from ⟨hs.1, hs.2.trans_le htR1⟩) _
        rw [intervalIntegral.integral_of_le hRt.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const,
          Real.volume_real_Ioo_of_le hRt.le, smul_eq_mul]
        simp only [rayCutoffFun, min_eq_right (by linarith : R + 1 - t ≤ 1),
          max_eq_right (by linarith : 0 ≤ R + 1 - t)]
        ring
      · have hs2 : ∫ s in R..(R + 1), g s = -1 := by
          have heq : Set.EqOn g (fun _ ↦ -1) (Ioo R (R + 1)) := fun s (hs : s ∈ Ioo R (R + 1)) ↦
            Set.indicator_of_mem hs _
          rw [intervalIntegral.integral_of_le (by linarith : R ≤ R + 1),
            integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo heq,
            setIntegral_const, Real.volume_real_Ioo_of_le (by linarith : R ≤ R + 1), smul_eq_mul]
          ring
        have hs3 : ∫ s in (R + 1)..t, g s = 0 := by
          rw [intervalIntegral.integral_of_le hR1t.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_eq_zero_of_forall_eq_zero fun s (hs : s ∈ Ioo (R + 1) t) ↦
            Set.indicator_of_notMem (fun (hmem : s ∈ Ioo R (R + 1)) ↦ hmem.2.not_ge hs.1.le) _
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint R (R + 1)) (hint (R + 1) t),
          hs2, hs3, rayCutoffFun_eq_zero hR1t.le]
        ring
  rw [hval b (ha.trans hab), hval a ha, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a)]

private lemma rayCutoff_graphH1Compact [Finite V] [Finite BEdge] [Finite Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {v : G.Point → ℝ} (hv : G.IsGraphH1 v) {R : ℝ} (hR : 1 ≤ R) :
    let χ : G.Point → ℝ := G.mkFun (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ t ↦ rayCutoffFun R t)
    (fun x ↦ χ x * v x) ∈ G.graphH1CompactSubmodule ∧
      (∀ e : BEdge, ∀ t ∈ Icc 0 (G.edgeLen e), χ (G.edgeMap e t) = 1) ∧
      (∀ r : Ray, ∀ t ≥ 0, χ (G.rayMap r t) = rayCutoffFun R t) ∧
      (∀ r : Ray, (fun t ↦ deriv (fun s ↦ (χ (G.rayMap r s) * v (G.rayMap r s))) t) =ᵐ[
          volume.restrict (Ioi 0)]
        fun t ↦ rayCutoffFun R t * deriv (fun s ↦ v (G.rayMap r s)) t +
          Set.indicator (Ioo R (R + 1)) (fun _ ↦ (-1 : ℝ)) t * v (G.rayMap r t)) := by
  intro χ
  have hχE : ∀ e : BEdge, ∀ t ∈ Icc 0 (G.edgeLen e), χ (G.edgeMap e t) = 1 :=
    fun e t ht ↦ G.mkFun_edgeMap _ _ _ e rfl rfl ht
  have hχR : ∀ r : Ray, ∀ t ≥ 0, χ (G.rayMap r t) = rayCutoffFun R t :=
    fun r t ht ↦ G.mkFun_rayMap _ _ _ r (rayCutoffFun_eq_one (by linarith)) ht
  have hcut_cont : Continuous (rayCutoffFun R) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have hχ_cont : Continuous χ := continuous_of_continuousOn_edge_ray G
    (fun e ↦ continuousOn_const.congr fun t ht ↦ hχE e t ht)
    (fun r ↦ hcut_cont.continuousOn.congr fun t ht ↦ hχR r t ht)
  have hw_lp : MemLp (rayCutoffFun R) 2 (volume.restrict (Ioi 0)) :=
    memLp_two_of_continuousOn_vanish_Ioi (R := R + 1) hcut_cont.continuousOn fun t ht ↦
      rayCutoffFun_eq_zero ht
  have hg_lp : MemLp (Set.indicator (Ioo R (R + 1)) fun _ ↦ (-1 : ℝ)) 2
      (volume.restrict (Ioi 0)) := by
    have hmeas : AEStronglyMeasurable (Set.indicator (Ioo R (R + 1)) fun _ ↦ (-1 : ℝ))
        (volume.restrict (Ioi 0)) :=
      (aestronglyMeasurable_const.indicator measurableSet_Ioo)
    have hsq_eq : (fun t ↦ (Set.indicator (Ioo R (R + 1)) (fun _ ↦ (-1 : ℝ)) t) ^ 2) =
        Set.indicator (Ioo R (R + 1)) (fun _ ↦ (1 : ℝ)) := by
      ext t; by_cases h : t ∈ Ioo R (R + 1)
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    have : IsFiniteMeasure (volume.restrict (Ioo R (R + 1))) :=
      Real.isFiniteMeasure_restrict_Ioo R (R + 1)
    have hsq_int : Integrable (Set.indicator (Ioo R (R + 1)) fun _ ↦ (1 : ℝ)) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))
    exact (memLp_two_iff_integrable_sq hmeas).mpr (by
      rw [hsq_eq]; exact hsq_int.mono_measure Measure.restrict_le_self)
  have hχ_H1 : G.IsGraphH1 (fun x ↦ χ x * v x) := by
    refine ⟨hχ_cont.mul hv.1, fun e ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨g, hg_lp', hg_ftc⟩ := hv.2.1 e
      refine ⟨g, hg_lp', fun x hx y hy ↦ ?_⟩
      simp only [hχE e x hx, hχE e y hy, one_mul, hg_ftc x hx y hy]
    · obtain ⟨hv_lp, g, hg_lp', hg_ftc⟩ := hv.2.2 r
      have hv_cont : ContinuousOn (fun t ↦ v (G.rayMap r t)) (Ici 0) :=
        (hv.1.comp (G.continuous_rayMap r)).continuousOn.mono (subset_univ _)
      let u_r := TauCeti.W1p.ofHalfLineFTC hv_cont hv_lp hg_lp'
        (fun a b ha hab ↦ hg_ftc a ha b (ha.trans hab))
      let w_R := TauCeti.W1p.ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp
        (fun a b ha hab ↦ rayCutoffFun_ftc hR ha hab)
      let uw := TauCeti.W1p.halfLineMul u_r w_R
      have huw_eq : ∀ t ≥ 0, χ (G.rayMap r t) * v (G.rayMap r t) =
          TauCeti.W1p.halfLineEval uw t := fun t ht ↦ by
        rw [TauCeti.W1p.halfLineEval_halfLineMul,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hv_cont hv_lp hg_lp' _ ht,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp _ ht,
          hχR r t ht, mul_comm]
      have hval_ae : (fun t ↦ χ (G.rayMap r t) * v (G.rayMap r t)) =ᵐ[volume.restrict (Ioi 0)]
          (TauCeti.W1p.value uw : ℝ → ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          TauCeti.W1p.value_ae_eq_halfLineEval uw] with t ht hvt
        rw [hvt, huw_eq t (mem_Ioi.mp ht).le]
      refine ⟨(Lp.memLp (TauCeti.W1p.value uw)).ae_eq hval_ae.symm,
        (TauCeti.W1p.gradient uw : ℝ → ℝ), Lp.memLp _, fun x hx y hy ↦ ?_⟩
      dsimp only
      rw [huw_eq x hx, huw_eq y hy]
      exact TauCeti.W1p.halfLineEval_sub_eq_integral_gradient uw hx hy
  have hcomp : HasCompactSupport (fun x ↦ χ x * v x) :=
    hasCompactSupport_of_vanish_ray G (R + 1) fun r t ht ↦ by
      rw [hχR r t (by linarith), rayCutoffFun_eq_zero ht, zero_mul]
  refine ⟨⟨hχ_H1, hcomp⟩, hχE, hχR, fun r ↦ ?_⟩
  obtain ⟨hv_lp, g, hg_lp', hg_ftc⟩ := hv.2.2 r
  have hv_cont : ContinuousOn (fun t ↦ v (G.rayMap r t)) (Ici 0) :=
    (hv.1.comp (G.continuous_rayMap r)).continuousOn.mono (subset_univ _)
  let u_r := TauCeti.W1p.ofHalfLineFTC hv_cont hv_lp hg_lp'
    (fun a b ha hab ↦ hg_ftc a ha b (ha.trans hab))
  let w_R := TauCeti.W1p.ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp
    (fun a b ha hab ↦ rayCutoffFun_ftc hR ha hab)
  let uw := TauCeti.W1p.halfLineMul u_r w_R
  have hdrv_ae : deriv (fun s ↦ χ (G.rayMap r s) * v (G.rayMap r s)) =ᵐ[volume.restrict (Ioi 0)]
      (TauCeti.W1p.gradient uw : ℝ → ℝ) := by
    have hftc_uw : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ),
        χ (G.rayMap r y) * v (G.rayMap r y) - χ (G.rayMap r x) * v (G.rayMap r x) =
          ∫ t in x..y, (TauCeti.W1p.gradient uw : ℝ → ℝ) t := fun x hx y hy ↦ by
      have heval_x : χ (G.rayMap r x) * v (G.rayMap r x) = TauCeti.W1p.halfLineEval uw x := by
        rw [TauCeti.W1p.halfLineEval_halfLineMul,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hv_cont hv_lp hg_lp' _ hx,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp _ hx,
          hχR r x hx, mul_comm]
      have heval_y : χ (G.rayMap r y) * v (G.rayMap r y) = TauCeti.W1p.halfLineEval uw y := by
        rw [TauCeti.W1p.halfLineEval_halfLineMul,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hv_cont hv_lp hg_lp' _ hy,
          TauCeti.W1p.halfLineEval_ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp _ hy,
          hχR r y hy, mul_comm]
      rw [heval_x, heval_y]
      exact TauCeti.W1p.halfLineEval_sub_eq_integral_gradient uw hx hy
    exact (ae_hasDerivAt_of_ftc_Ioi
      (fun R' _ ↦ (Lp.memLp (TauCeti.W1p.gradient uw)).mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R') ↦ ht.1) le_rfl))
      hftc_uw).mono fun _ h ↦ h.deriv
  have hg_ae : g =ᵐ[volume.restrict (Ioi 0)] deriv (fun s ↦ v (G.rayMap r s)) := by
    filter_upwards [ae_hasDerivAt_of_ftc_Ioi
      (fun R' _ ↦ hg_lp'.mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ Ioo 0 R') ↦ ht.1) le_rfl)) hg_ftc]
      with t ht
    exact ht.deriv.symm
  filter_upwards [hdrv_ae, TauCeti.W1p.gradient_halfLineMul_ae u_r w_R,
    TauCeti.W1p.gradient_ofHalfLineFTC_ae hv_cont hv_lp hg_lp' _,
    TauCeti.W1p.gradient_ofHalfLineFTC_ae hcut_cont.continuousOn hw_lp hg_lp _,
    ae_restrict_mem measurableSet_Ioi, hg_ae] with t ht1 ht2 ht3 ht4 ht0 htg
  rw [ht1, ht2, ht3, ht4,
    TauCeti.W1p.halfLineEval_ofHalfLineFTC hv_cont hv_lp hg_lp' _ (mem_Ioi.mp ht0).le,
    TauCeti.W1p.halfLineEval_ofHalfLineFTC hcut_cont.continuousOn hw_lp hg_lp _ (mem_Ioi.mp ht0).le,
    ← htg]
  ring

/-- Ray-cutoff approximation from `IsGraphH1` to `IsGraphH1Compact` under explicit ray-potential
integrability: if `v ∈ IsGraphH1` has `G.nlsQuadForm p lam rho u v < 0` and integrable potential
along every ray, there exists `φ ∈ G.graphH1CompactSubmodule` with
`G.nlsQuadForm p lam rho u φ < 0`. -/
theorem exists_graphH1Compact_nlsQuadForm_neg_of_integrable [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {p lam rho : ℝ} {u v : G.Point → ℝ} (hv : G.IsGraphH1 v)
    (hint : ∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.rayMap r t)| ^ (p - 2)) * (v (G.rayMap r t)) ^ 2) (Ioi 0) volume)
    (hQ : G.nlsQuadForm p lam rho u v < 0) :
    ∃ φ ∈ G.graphH1CompactSubmodule, G.nlsQuadForm p lam rho u φ < 0 := by
  let φ_n (n : ℕ) : G.Point → ℝ := fun x ↦
    G.mkFun (fun _ ↦ 1) (fun _ _ ↦ 1) (fun _ t ↦ rayCutoffFun ((n : ℝ) + 1) t) x * v x
  have hcut (n : ℕ) := rayCutoff_graphH1Compact G hv (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hedge_eq (n : ℕ) (e : BEdge) :
      (∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ φ_n n (G.edgeMap e s)) t) ^ 2) =
        (∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ v (G.edgeMap e s)) t) ^ 2) ∧
      (∫ t in Ioo 0 (G.edgeLen e), (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) *
        (φ_n n (G.edgeMap e t)) ^ 2) =
        ∫ t in Ioo 0 (G.edgeLen e), (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) *
          (v (G.edgeMap e t)) ^ 2 := by
    have hE := (hcut n).2.1 e
    constructor
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have heq : (fun s ↦ φ_n n (G.edgeMap e s)) =ᶠ[𝓝 t] fun s ↦ v (G.edgeMap e s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        simp only [φ_n, hE s (Ioo_subset_Icc_self hs), one_mul]
      exact congrArg (· ^ 2) heq.deriv_eq
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [φ_n, hE t (Ioo_subset_Icc_self ht), one_mul]
  have hlim_drv (r : Ray) : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        (deriv (fun s ↦ φ_n n (G.rayMap r s)) t) ^ 2) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ v (G.rayMap r s)) t) ^ 2)) := by
    let F : ℕ → ℝ → ℝ := fun n t ↦ (deriv (fun s ↦ φ_n n (G.rayMap r s)) t) ^ 2
    let bound : ℝ → ℝ := fun t ↦ 2 * (deriv (fun s ↦ v (G.rayMap r s)) t) ^ 2 +
      2 * (v (G.rayMap r t)) ^ 2
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun n ↦
      (((hcut n).1.1.memLp_deriv_ray r).integrable_sq).aestronglyMeasurable
    have hbd_int : Integrable bound (volume.restrict (Ioi 0)) :=
      ((hv.memLp_deriv_ray r).integrable_sq.const_mul 2).add
        ((hv.2.2 r).1.integrable_sq.const_mul 2)
    refine tendsto_integral_of_dominated_convergence bound hmeas hbd_int (fun n ↦ ?_) ?_
    · filter_upwards [(hcut n).2.2.2 r, ae_restrict_mem measurableSet_Ioi] with t ht _
      have htF : deriv (fun s ↦ φ_n n (G.rayMap r s)) t =
          rayCutoffFun ((n : ℝ) + 1) t * deriv (fun s ↦ v (G.rayMap r s)) t +
            Set.indicator (Ioo ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)) (fun _ ↦ (-1 : ℝ)) t *
              v (G.rayMap r t) := ht
      change ‖(deriv (fun s ↦ φ_n n (G.rayMap r s)) t) ^ 2‖ ≤ bound t
      rw [htF, Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : (rayCutoffFun ((n : ℝ) + 1) t) ^ 2 ≤ 1 := by
        nlinarith [rayCutoffFun_nonneg ((n : ℝ) + 1) t, rayCutoffFun_le_one ((n : ℝ) + 1) t]
      have h2 : (Set.indicator (Ioo ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)) (fun _ ↦ (-1 : ℝ)) t) ^ 2 ≤
          1 := by
        by_cases hm : t ∈ Ioo ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)
        · simp [Set.indicator_of_mem hm]
        · simp [Set.indicator_of_notMem hm]
      have hsq_sum : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y ↦ by
        nlinarith [sq_nonneg (x - y)]
      refine (hsq_sum _ _).trans ?_
      dsimp only [bound]
      rw [mul_pow, mul_pow]
      nlinarith [sq_nonneg (deriv (fun s ↦ v (G.rayMap r s)) t), sq_nonneg (v (G.rayMap r t))]
    · have hae_all : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ n : ℕ,
          F n t = (rayCutoffFun ((n : ℝ) + 1) t * deriv (fun s ↦ v (G.rayMap r s)) t +
            Set.indicator (Ioo ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)) (fun _ ↦ (-1 : ℝ)) t *
              v (G.rayMap r t)) ^ 2 :=
        ae_all_iff.mpr fun n ↦ ((hcut n).2.2.2 r).mono fun t ht ↦ congrArg (· ^ 2) ht
      filter_upwards [hae_all] with t ht
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle : t ≤ (n : ℝ) + 1 := le_trans hN.le (by exact_mod_cast (by omega : N ≤ n + 1))
      have hlt : t < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
      change (deriv (fun s ↦ v (G.rayMap r s)) t) ^ 2 = F n t
      rw [ht n, rayCutoffFun_eq_one hle,
        Set.indicator_of_notMem
          (fun (h : t ∈ Ioo ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)) ↦ hlt.not_ge h.1.le) _,
        one_mul, zero_mul, add_zero]
  have hlim_pot (r : Ray) : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ_n n (G.rayMap r t)) ^ 2) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (v (G.rayMap r t)) ^ 2)) := by
    let F : ℕ → ℝ → ℝ := fun n t ↦
      (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (φ_n n (G.rayMap r t)) ^ 2
    let f : ℝ → ℝ := fun t ↦
      (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (v (G.rayMap r t)) ^ 2
    refine tendsto_integral_of_dominated_convergence (fun t ↦ |f t|) (fun n ↦ ?_) (hint r).norm
      (fun n ↦ ?_) ?_
    · have hEq : F n =ᵐ[volume.restrict (Ioi 0)] fun t ↦ (rayCutoffFun ((n : ℝ) + 1) t) ^ 2 * f t :=
        (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          simp only [F, f, φ_n, (hcut n).2.2.1 r t (mem_Ioi.mp ht).le, mul_pow]; ring
      have hcut_m : AEStronglyMeasurable (fun t ↦ (rayCutoffFun ((n : ℝ) + 1) t) ^ 2)
          (volume.restrict (Ioi 0)) :=
        ((continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))).pow
          2).aestronglyMeasurable
      exact (hcut_m.mul (hint r).aestronglyMeasurable).congr hEq.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hFn : F n t = (rayCutoffFun ((n : ℝ) + 1) t) ^ 2 * f t := by
        simp only [F, f, φ_n, (hcut n).2.2.1 r t (mem_Ioi.mp ht).le, mul_pow]; ring
      change ‖F n t‖ ≤ |f t|
      rw [hFn, Real.norm_eq_abs, abs_mul, abs_sq]
      have hsq_le : (rayCutoffFun ((n : ℝ) + 1) t) ^ 2 ≤ 1 := by
        nlinarith [rayCutoffFun_nonneg ((n : ℝ) + 1) t, rayCutoffFun_le_one ((n : ℝ) + 1) t]
      exact mul_le_of_le_one_left (abs_nonneg (f t)) hsq_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      obtain ⟨N, hN⟩ := exists_nat_gt t
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      have hle : t ≤ (n : ℝ) + 1 := le_trans hN.le (by exact_mod_cast (by omega : N ≤ n + 1))
      change f t = F n t
      simp only [F, f, φ_n, (hcut n).2.2.1 r t (mem_Ioi.mp ht).le, rayCutoffFun_eq_one hle, one_mul]
  have hsum_tendsto : ∀ {s : Finset Ray} {F : Ray → ℕ → ℝ} {L : Ray → ℝ},
      (∀ r ∈ s, Tendsto (F r) atTop (𝓝 (L r))) →
        Tendsto (fun n ↦ ∑ r ∈ s, F r n) atTop (𝓝 (∑ r ∈ s, L r)) := by
    classical
    intro s F L hFL
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hFL a (Finset.mem_insert_self a s')).add
          (ih fun r hr ↦ hFL r (Finset.mem_insert_of_mem hr))
  have hlim_Q : Tendsto (fun n : ℕ ↦ G.nlsQuadForm p lam rho u (φ_n n)) atTop
      (𝓝 (G.nlsQuadForm p lam rho u v)) := by
    simp only [nlsQuadForm_def, graphDerivL2Sq_def, graphIntegralFn_def]
    have hE1 : ∀ n, (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (deriv (fun s ↦ φ_n n (G.edgeMap e s)) t) ^ 2) =
        ∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e), (deriv (fun s ↦ v (G.edgeMap e s)) t) ^ 2 :=
      fun n ↦ Finset.sum_congr rfl fun e _ ↦ (hedge_eq n e).1
    have hE2 : ∀ n, (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ_n n (G.edgeMap e t)) ^ 2) =
        ∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
          (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (v (G.edgeMap e t)) ^ 2 :=
      fun n ↦ Finset.sum_congr rfl fun e _ ↦ (hedge_eq n e).2
    simp_rw [hE1, hE2]
    exact ((tendsto_const_nhds.add (hsum_tendsto fun r _ ↦ hlim_drv r)).add
      (tendsto_const_nhds.add (hsum_tendsto fun r _ ↦ hlim_pot r)))
  obtain ⟨N, hN⟩ := (hlim_Q.eventually (Iio_mem_nhds hQ)).exists
  exact ⟨φ_n N, (hcut N).1, hN⟩

/-- Ray-cutoff approximation from `IsGraphH1` to `IsGraphH1Compact` when `u ∈ IsGraphH1` and
`2 ≤ p`. -/
theorem exists_graphH1Compact_nlsQuadForm_neg_of_isGraphH1 [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {p lam rho : ℝ} (hp : 2 ≤ p) {u v : G.Point → ℝ} (hu : G.IsGraphH1 u) (hv : G.IsGraphH1 v)
    (hQ : G.nlsQuadForm p lam rho u v < 0) :
    ∃ φ ∈ G.graphH1CompactSubmodule, G.nlsQuadForm p lam rho u φ < 0 := by
  refine exists_graphH1Compact_nlsQuadForm_neg_of_integrable G hv (fun r ↦ ?_) hQ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((hu.tendsto_ray_zero r).eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.1.comp (G.continuous_rayMap r)).continuousOn (s := Icc 0 (max T₀ 0)))
  let M : ℝ := max M₀ 1
  have hbd : ∀ t ≥ 0, |u (G.rayMap r t)| ≤ M := fun t ht ↦ by
    rcases le_or_gt t (max T₀ 0) with htT | hTt
    · exact (hM₀ t ⟨ht, htT⟩).trans (le_max_left M₀ 1)
    · have h1 := hT₀ t ((le_max_left T₀ 0).trans hTt.le)
      rw [Real.dist_eq, sub_zero] at h1; exact h1.le.trans (le_max_right M₀ 1)
  let C : ℝ := |lam| + |(p - 1) * rho| * M ^ (p - 2)
  have hpot_cont : Continuous (fun t ↦ lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) :=
    continuous_const.sub (continuous_const.mul
      ((continuous_abs.comp (hu.1.comp (G.continuous_rayMap r))).rpow_const fun _ ↦
        Or.inr (sub_nonneg.mpr hp)))
  have hmeas : AEStronglyMeasurable (fun t ↦ (lam - (p - 1) * rho *
      |u (G.rayMap r t)| ^ (p - 2)) * (v (G.rayMap r t)) ^ 2) (volume.restrict (Ioi 0)) :=
    (hpot_cont.mul ((hv.1.comp (G.continuous_rayMap r)).pow 2)).aestronglyMeasurable
  refine ((hv.2.2 r).1.integrable_sq.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc |lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)|
      ≤ |lam| + |(p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)| := abs_sub _ _
    _ = |lam| + |(p - 1) * rho| * |u (G.rayMap r t)| ^ (p - 2) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    _ ≤ C := by
        dsimp only [C]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) (hbd t (mem_Ioi.mp ht).le) (sub_nonneg.mpr hp))
          (abs_nonneg _)) |lam|

private lemma exists_single_ray_neg_of_outside [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {p lam rho : ℝ} {u φ : G.Point → ℝ} {R : ℝ}
    (hR : (∑ e : BEdge, G.edgeLen e) + 1 ≤ R)
    (hφ : φ ∈ G.graphH1CompactSubmodule)
    (hsupp : Function.support φ ⊆ {x : G.Point | ∀ v : V, R < dist x (.vertex v)})
    (hQ : G.nlsQuadForm p lam rho u φ < 0) :
    ∃ (r₀ : Ray) (R' : ℝ) (ψ : G.Point → ℝ), R < R' ∧ ψ ∈ G.graphH1CompactSubmodule ∧
      Function.support ψ ⊆ {x : G.Point | ∃ t : Ioi (0 : ℝ), x = .ray r₀ t ∧ t.1 ∈ Ioo R R'} ∧
      G.nlsQuadForm p lam rho u ψ < 0 ∧
      IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) *
        (ψ (G.rayMap r₀ t)) ^ 2) (Ioi 0) volume := by
  classical
  rw [mem_graphH1CompactSubmodule_iff] at hφ
  have hvan_V : ∀ v : V, φ (.vertex v) = 0 := fun v ↦ by
    by_contra hne
    have hlt := hsupp hne v; rw [dist_self] at hlt
    have hpos : (0 : ℝ) < R := lt_of_lt_of_le
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e) zero_lt_one) hR
    linarith
  have hvan_E : ∀ e : BEdge, ∀ t ∈ Icc 0 (G.edgeLen e), φ (G.edgeMap e t) = 0 := fun e t ht ↦ by
    by_contra hne
    have hlt := hsupp hne (G.src e)
    have hd : dist (G.edgeMap e t) (.vertex (G.src e)) ≤ G.edgeLen e := by
      have := G.dist_edgeMap_le e t 0
      rw [G.edgeMap_zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
      exact this.trans ht.2
    have hle : G.edgeLen e ≤ ∑ e' : BEdge, G.edgeLen e' :=
      Finset.single_le_sum (fun e' _ ↦ G.edgeLen_nonneg e') (Finset.mem_univ e)
    linarith
  have hedge_zero : (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
      (deriv (fun s ↦ φ (G.edgeMap e s)) t) ^ 2) = 0 ∧
      (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (φ (G.edgeMap e t)) ^ 2) = 0 := by
    constructor <;> refine Finset.sum_eq_zero fun e _ ↦ ?_
    · refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      have heq : (fun s ↦ φ (G.edgeMap e s)) =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hvan_E e s (Ioo_subset_Icc_self hs)
      simp [heq.deriv_eq]
    · refine integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      simp [hvan_E e t (Ioo_subset_Icc_self ht)]
  let q_ray : Ray → ℝ := fun r ↦
    (∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ φ (G.rayMap r s)) t) ^ 2) +
      ∫ t in Ioi (0 : ℝ), (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) *
        (φ (G.rayMap r t)) ^ 2
  have hQ_eq : G.nlsQuadForm p lam rho u φ = ∑ r : Ray, q_ray r := by
    rw [nlsQuadForm_def, graphDerivL2Sq_def, graphIntegralFn_def, hedge_zero.1, hedge_zero.2,
      zero_add, zero_add, ← Finset.sum_add_distrib]
  rw [hQ_eq] at hQ
  have hex : ∃ r₀ : Ray, q_ray r₀ < 0 := by
    by_contra hge; push Not at hge
    exact hQ.not_ge (Finset.sum_nonneg fun r _ ↦ hge r)
  obtain ⟨r₀, hr₀⟩ := hex
  let ψ : G.Point → ℝ := fun x ↦ match x with
    | .ray r t => if r = r₀ then φ (.ray r t) else 0
    | _ => 0
  have hψR : ∀ r : Ray, ∀ t ≥ 0, ψ (G.rayMap r t) = if r = r₀ then φ (G.rayMap r t) else 0 :=
    fun r t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | ht0
      · rw [G.rayMap_zero, hvan_V]; split_ifs <;> rfl
      · simp [ψ, G.rayMap_coe_Ioi r ⟨t, ht0⟩]
  have hψE : ∀ e : BEdge, ∀ t ∈ Icc 0 (G.edgeLen e), ψ (G.edgeMap e t) = 0 := fun e t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [ψ, G.edgeMap_zero]
    · rcases eq_or_lt_of_le ht.2 with rfl | htl
      · simp [ψ, G.edgeMap_edgeLen]
      · simp [ψ, G.edgeMap_coe_Ioo e ⟨t, ht0, htl⟩]
  have hψ_cont : Continuous ψ := continuous_of_continuousOn_edge_ray G
    (fun e ↦ continuousOn_const.congr fun t ht ↦ hψE e t ht)
    (fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; exact (hφ.1.1.comp (G.continuous_rayMap r)).continuousOn.congr fun t ht ↦ by
          simp [hψR r t ht]
      · exact (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ by simp [hψR r t ht, hr])
  have hψ_H1 : G.IsGraphH1 ψ := by
    refine ⟨hψ_cont, fun e ↦ ⟨0, MemLp.zero, fun x hx y hy ↦ by
      simp [hψE e x hx, hψE e y hy]⟩, fun r ↦ ?_⟩
    by_cases hr : r = r₀
    · subst hr
      obtain ⟨hφ_lp, g, hg_lp, hg_ftc⟩ := hφ.1.2.2 r
      refine ⟨hφ_lp.ae_eq ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simp [hψR r t (mem_Ioi.mp ht).le]), g, hg_lp, fun x hx y hy ↦ ?_⟩
      rw [hψR r x hx, hψR r y hy]; simp [hg_ftc x hx y hy]
    · refine ⟨MemLp.zero.ae_eq ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simp [hψR r t (mem_Ioi.mp ht).le, hr]), 0, MemLp.zero, fun x hx y hy ↦ by
        simp [hψR r x hx, hψR r y hy, hr]⟩
  obtain ⟨R₀, hR₀, hvan_r₀⟩ := exists_ray_vanish_of_hasCompactSupport G hφ.2 r₀
  let R' : ℝ := max R₀ (R + 1)
  have hRR' : R < R' := lt_of_lt_of_le (by linarith) (le_max_right R₀ (R + 1))
  have hψ_comp : HasCompactSupport ψ := hasCompactSupport_of_vanish_ray G R' fun r t ht ↦ by
    have hpos : (0 : ℝ) ≤ t := le_trans (le_of_lt (lt_of_lt_of_le
      (add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e) zero_lt_one)
      (hR.trans hRR'.le))) ht
    rw [hψR r t hpos]; split_ifs with hr
    · subst hr; exact hvan_r₀ t (le_trans (le_max_left _ _) ht)
    · rfl
  have hψ_supp : Function.support ψ ⊆
      {x : G.Point | ∃ t : Ioi (0 : ℝ), x = .ray r₀ t ∧ t.1 ∈ Ioo R R'} := fun x hx ↦ by
    cases x with
    | vertex v => simp [ψ] at hx
    | edge e t => simp [ψ] at hx
    | ray r t =>
        have hr : r = r₀ := by by_contra hne; simp [ψ, hne] at hx
        subst hr
        have hφ_ne : φ (.ray r t) ≠ 0 := by simpa [ψ] using hx
        have htR : R < t.1 := by
          have h1 := hsupp hφ_ne (G.rayOrigin r)
          rw [← G.rayMap_coe_Ioi r t, ← G.rayMap_zero r,
            G.dist_rayMap_eq_abs_sub r t.2.le le_rfl, zero_sub, abs_neg, abs_of_pos t.2] at h1
          exact h1
        have htR' : t.1 < R' := by
          by_contra hle; push Not at hle
          exact hφ_ne (by
            simpa [G.rayMap_coe_Ioi r t] using hvan_r₀ t.1 (le_trans (le_max_left _ _) hle))
        exact ⟨t, rfl, htR, htR'⟩
  have hsame1 : ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ ψ (G.rayMap r₀ s)) t) ^ 2 =
      ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ φ (G.rayMap r₀ s)) t) ^ 2 := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have heq : (fun s ↦ ψ (G.rayMap r₀ s)) =ᶠ[𝓝 t] fun s ↦ φ (G.rayMap r₀ s) := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht)] with s hs; simp [hψR r₀ s hs.le]
    exact congrArg (· ^ 2) heq.deriv_eq
  have hsame2 : ∫ t in Ioi (0 : ℝ),
      (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) * (ψ (G.rayMap r₀ t)) ^ 2 =
      ∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) * (φ (G.rayMap r₀ t)) ^ 2 := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    dsimp only; simp [hψR r₀ t (mem_Ioi.mp ht).le]
  have hψ_Q : G.nlsQuadForm p lam rho u ψ = q_ray r₀ := by
    rw [nlsQuadForm_def, graphDerivL2Sq_def, graphIntegralFn_def]
    have he1 : (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (deriv (fun s ↦ ψ (G.edgeMap e s)) t) ^ 2) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ by
          have heq : (fun s ↦ ψ (G.edgeMap e s)) =ᶠ[𝓝 t] 0 := by
            filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
            exact hψE e s (Ioo_subset_Icc_self hs)
          simp [heq.deriv_eq])
    have he2 : (∑ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
        (lam - (p - 1) * rho * |u (G.edgeMap e t)| ^ (p - 2)) * (ψ (G.edgeMap e t)) ^ 2) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono
        fun t ht ↦ by simp [hψE e t (Ioo_subset_Icc_self ht)])
    have hr1 : ∀ r ≠ r₀, ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ ψ (G.rayMap r s)) t) ^ 2 = 0 :=
      fun r hr ↦ integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have heq : (fun s ↦ ψ (G.rayMap r s)) =ᶠ[𝓝 t] 0 := by
          filter_upwards [Ioi_mem_nhds (mem_Ioi.mp ht)] with s hs
          simp [hψR r s hs.le, hr]
        simp [heq.deriv_eq])
    have hr2 : ∀ r ≠ r₀, ∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) * (ψ (G.rayMap r t)) ^ 2 = 0 :=
      fun r hr ↦ integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        simp [hψR r t (mem_Ioi.mp ht).le, hr])
    rw [he1, he2, zero_add, zero_add,
      Finset.sum_eq_single r₀ (fun r _ hr ↦ hr1 r hr) (fun h ↦ absurd (Finset.mem_univ r₀) h),
      Finset.sum_eq_single r₀ (fun r _ hr ↦ hr2 r hr) (fun h ↦ absurd (Finset.mem_univ r₀) h),
      hsame1, hsame2]
  have hint_pot : IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) *
      (ψ (G.rayMap r₀ t)) ^ 2) (Ioi 0) volume := by
    have hneg_int : ∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) * (ψ (G.rayMap r₀ t)) ^ 2 < 0 := by
      have hnonneg : 0 ≤ ∫ t in Ioi (0 : ℝ), (deriv (fun s ↦ φ (G.rayMap r₀ s)) t) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      linarith [hr₀]
    by_contra hnot
    have hzero : ∫ t in Ioi (0 : ℝ),
        (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) * (ψ (G.rayMap r₀ t)) ^ 2 = 0 :=
      integral_undef hnot
    linarith
  exact ⟨r₀, R', ψ, hRR', ⟨hψ_H1, hψ_comp⟩, hψ_supp, by linarith [hψ_Q, hr₀], hint_pot⟩

private lemma exists_disjoint_neg_chain [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected]
    {p lam rho : ℝ} {u : G.Point → ℝ} {R₀ : ℝ}
    (hstep : ∀ R ≥ R₀, ∃ (r₀ : Ray) (R' : ℝ) (ψ : G.Point → ℝ), R < R' ∧
      ψ ∈ G.graphH1CompactSubmodule ∧
      Function.support ψ ⊆ {x : G.Point | ∃ t : Ioi (0 : ℝ), x = .ray r₀ t ∧ t.1 ∈ Ioo R R'} ∧
      G.nlsQuadForm p lam rho u ψ < 0 ∧
      IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) *
        (ψ (G.rayMap r₀ t)) ^ 2) (Ioi 0) volume)
    (n : ℕ) :
    ∃ (R : ℕ → ℝ) (ray_of : ℕ → Ray) (ψ : ℕ → G.Point → ℝ),
      R 0 = R₀ ∧ ∀ i < n, R i < R (i + 1) ∧ ψ i ∈ G.graphH1CompactSubmodule ∧
        Function.support (ψ i) ⊆ {x : G.Point | ∃ t : Ioi (0 : ℝ),
          x = .ray (ray_of i) t ∧ t.1 ∈ Ioo (R i) (R (i + 1))} ∧
        G.nlsQuadForm p lam rho u (ψ i) < 0 ∧
        IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap (ray_of i) t)| ^ (p - 2)) *
          ((ψ i) (G.rayMap (ray_of i) t)) ^ 2) (Ioi 0) volume := by
  induction n with
  | zero =>
      obtain ⟨r_init, _⟩ := hstep R₀ le_rfl
      exact ⟨fun _ ↦ R₀, fun _ ↦ r_init, fun _ ↦ 0, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
      obtain ⟨R, ray_of, ψ, hR0, hm⟩ := ih
      have hRm : R₀ ≤ R m := by
        clear hstep
        induction m with
        | zero => exact hR0.ge
        | succ j ihj =>
            exact le_trans (ihj fun i hi ↦ hm i (Nat.lt_succ_of_lt hi))
              (hm j (Nat.lt_succ_self j)).1.le
      obtain ⟨r₀, R_next, ψ_m, hRR', hψ_mem, hψ_supp, hψ_Q, hψ_int⟩ := hstep (R m) hRm
      refine ⟨fun i ↦ if i ≤ m then R i else R_next,
        fun i ↦ if i = m then r₀ else ray_of i,
        fun i ↦ if i = m then ψ_m else ψ i, by simp [hR0], fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with him | rfl
      · have hne : i ≠ m := him.ne
        have him1 : i + 1 ≤ m := him
        simp only [him.le, ↓reduceIte, him1, hne]
        exact hm i him
      · have hnot : ¬ (i + 1 ≤ i) := by omega
        simp only [le_refl, ↓reduceIte, hnot]
        exact ⟨hRR', hψ_mem, hψ_supp, hψ_Q, hψ_int⟩

private lemma nlsQuadForm_finset_sum_of_pairwise_disjoint [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] {p lam rho : ℝ} {u : G.Point → ℝ}
    {ι : Type*} (s : Finset ι) (f : ι → G.Point → ℝ)
    (hmem : ∀ i ∈ s, f i ∈ G.graphH1CompactSubmodule)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Function.support (f i)) (Function.support (f j)))
    (he : ∀ i ∈ s, ∀ e : BEdge, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.edgeMap e t)| ^ (p - 2)) * (f i (G.edgeMap e t)) ^ 2) (Ioo 0 (G.edgeLen e)) volume)
    (hr : ∀ i ∈ s, ∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
      |u (G.rayMap r t)| ^ (p - 2)) * (f i (G.rayMap r t)) ^ 2) (Ioi 0) volume) :
    G.nlsQuadForm p lam rho u (∑ i ∈ s, f i) = ∑ i ∈ s, G.nlsQuadForm p lam rho u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nlsQuadForm_zero]
  | @insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      have hsum_mem : (∑ j ∈ t, f j) ∈ G.graphH1CompactSubmodule :=
        Submodule.sum_mem _ fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj)
      have hsupp_sub : Function.support (∑ j ∈ t, f j) ⊆ ⋃ j ∈ t, Function.support (f j) := by
        intro x hx; simp only [Finset.sum_apply, Function.mem_support] at hx
        by_contra hall; simp only [mem_iUnion, Function.mem_support, not_exists, not_not] at hall
        exact hx (Finset.sum_eq_zero fun j hj ↦ hall j hj)
      have hdisj_at : Disjoint (Function.support (f a)) (Function.support (∑ j ∈ t, f j)) :=
        Disjoint.mono_right hsupp_sub (Set.disjoint_iUnion₂_right.mpr fun j hj ↦
          hdisj a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
            (fun h ↦ hat (h ▸ hj)))
      have hpt_t : ∀ j ∈ t, ∀ j' ∈ t, j ≠ j' → ∀ x, f j x = 0 ∨ f j' x = 0 :=
        fun j hj j' hj' hne x ↦ by
          by_contra h; push Not at h
          exact Set.disjoint_left.mp (hdisj j (Finset.mem_insert_of_mem hj)
            j' (Finset.mem_insert_of_mem hj') hne) h.1 h.2
      have hsq_t : ∀ x, ((∑ j ∈ t, f j) x) ^ 2 = ∑ j ∈ t, (f j x) ^ 2 := fun x ↦ by
        simp only [Finset.sum_apply, sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.sum_eq_single_of_mem j hj fun j' hj' hne ↦ ?_]
        rcases hpt_t j hj j' hj' hne.symm x with h1 | h2
        · simp [h1]
        · simp [h2]
      have hint_sum : ∀ {s' : Finset ι} {μ : Measure ℝ} {g : ι → ℝ → ℝ},
          (∀ j ∈ s', Integrable (g j) μ) → Integrable (fun x ↦ ∑ j ∈ s', g j x) μ := by
        intro s' μ g hg
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert b s'' hb ihs =>
            simp_rw [Finset.sum_insert hb]
            exact (hg b (Finset.mem_insert_self b s'')).add
              (ihs fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
      have he_sum : ∀ e : BEdge, IntegrableOn (fun x ↦ (lam - (p - 1) * rho *
          |u (G.edgeMap e x)| ^ (p - 2)) * ((∑ j ∈ t, f j) (G.edgeMap e x)) ^ 2)
          (Ioo 0 (G.edgeLen e)) volume := fun e ↦ by
        have hcongr : (fun x ↦ (lam - (p - 1) * rho * |u (G.edgeMap e x)| ^ (p - 2)) *
            ((∑ j ∈ t, f j) (G.edgeMap e x)) ^ 2) = fun x ↦ ∑ j ∈ t,
              (lam - (p - 1) * rho * |u (G.edgeMap e x)| ^ (p - 2)) *
                (f j (G.edgeMap e x)) ^ 2 := by
          ext x; rw [hsq_t, Finset.mul_sum]
        rw [hcongr]
        exact hint_sum fun j hj ↦ he j (Finset.mem_insert_of_mem hj) e
      have hr_sum : ∀ r : Ray, IntegrableOn (fun x ↦ (lam - (p - 1) * rho *
          |u (G.rayMap r x)| ^ (p - 2)) * ((∑ j ∈ t, f j) (G.rayMap r x)) ^ 2)
          (Ioi 0) volume := fun r ↦ by
        have hcongr : (fun x ↦ (lam - (p - 1) * rho * |u (G.rayMap r x)| ^ (p - 2)) *
            ((∑ j ∈ t, f j) (G.rayMap r x)) ^ 2) = fun x ↦ ∑ j ∈ t,
              (lam - (p - 1) * rho * |u (G.rayMap r x)| ^ (p - 2)) * (f j (G.rayMap r x)) ^ 2 := by
          ext x; rw [hsq_t, Finset.mul_sum]
        rw [hcongr]
        exact hint_sum fun j hj ↦ hr j (Finset.mem_insert_of_mem hj) r
      rw [nlsQuadForm_add_of_disjoint_support_of_integrable G (hmem a (Finset.mem_insert_self a t))
        hsum_mem hdisj_at (he a (Finset.mem_insert_self a t)) he_sum
        (hr a (Finset.mem_insert_self a t)) hr_sum,
        ih (fun j hj ↦ hmem j (Finset.mem_insert_of_mem hj))
          (fun i hi j hj hne ↦ hdisj i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hne)
          (fun j hj ↦ he j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hr j (Finset.mem_insert_of_mem hj))]

/-- If `G.nlsMorseIndex p lam rho u ≤ k`, then there exists `R₀ > 0` such that `G.nlsQuadForm` is
nonnegative on every `φ ∈ G.graphH1CompactSubmodule` supported outside radius `R₀` from all
vertices. -/
theorem exists_stable_outside_of_nlsMorseIndex_le [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    {p lam rho : ℝ} {u : G.Point → ℝ} {k : ℕ} (hm : G.nlsMorseIndex p lam rho u ≤ k) :
    ∃ R₀ > 0, ∀ φ ∈ G.graphH1CompactSubmodule,
      Function.support φ ⊆ {x : G.Point | ∀ v : V, R₀ < dist x (.vertex v)} →
        0 ≤ G.nlsQuadForm p lam rho u φ := by
  by_contra hbad; push Not at hbad
  let R₀ : ℝ := (∑ e : BEdge, G.edgeLen e) + 1
  have hR₀ : 0 < R₀ :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun e _ ↦ G.edgeLen_nonneg e) zero_lt_one
  have hstep : ∀ R ≥ R₀,
      ∃ (r₀ : Ray) (R' : ℝ) (ψ : G.Point → ℝ), R < R' ∧ ψ ∈ G.graphH1CompactSubmodule ∧
        Function.support ψ ⊆ {x : G.Point | ∃ t : Ioi (0 : ℝ), x = .ray r₀ t ∧ t.1 ∈ Ioo R R'} ∧
        G.nlsQuadForm p lam rho u ψ < 0 ∧
        IntegrableOn (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r₀ t)| ^ (p - 2)) *
          (ψ (G.rayMap r₀ t)) ^ 2) (Ioi 0) volume := fun R hR ↦ by
    obtain ⟨φ, hφ_mem, hφ_supp, hφ_Q⟩ := hbad R (lt_of_lt_of_le hR₀ hR)
    exact exists_single_ray_neg_of_outside G hR hφ_mem hφ_supp hφ_Q
  obtain ⟨R, ray_of, ψ, _, hchain⟩ := exists_disjoint_neg_chain G hstep (k + 1)
  have hR_mono : ∀ i j : ℕ, i ≤ j → j ≤ k + 1 → R i ≤ R j := by
    intro i j hij hj
    induction j with
    | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; rfl
    | succ m ihm =>
        rcases hij.eq_or_lt with rfl | hlt
        · rfl
        · exact (ihm (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hj)).trans
            (hchain m (Nat.lt_of_succ_le hj)).1.le
  have hdisj : ∀ i j : Fin (k + 1), i ≠ j →
      Disjoint (Function.support (ψ i.1)) (Function.support (ψ j.1)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨ti, rfl, hti⟩ := (hchain i.1 i.2).2.2.1 hxi
    obtain ⟨tj, heq, htj⟩ := (hchain j.1 j.2).2.2.1 hxj
    obtain ⟨_, hteq⟩ := Point.ray.inj heq
    have hti_eq : ti.1 = tj.1 := congrArg Subtype.val hteq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hle := hR_mono (i.1 + 1) j.1 hlt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt j.2))
      linarith [hti.2, htj.1]
    · have hle := hR_mono (j.1 + 1) i.1 hgt (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2))
      linarith [hti.1, htj.2]
  let v : Fin (k + 1) → G.graphH1CompactSubmodule :=
    fun i ↦ ⟨ψ i.1, (hchain i.1 i.2).2.1⟩
  have hψ_ne : ∀ i : Fin (k + 1), ∃ x : G.Point, ψ i.1 x ≠ 0 := fun i ↦ by
    by_contra hall; push Not at hall
    have h0 : ψ i.1 = 0 := funext hall
    have hQ := (hchain i.1 i.2).2.2.2.1
    rw [h0, nlsQuadForm_zero] at hQ
    exact lt_irrefl 0 hQ
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨xi, hxi⟩ := hψ_ne i
    have hsum_xi := congrArg (fun f : G.graphH1CompactSubmodule ↦ f.1 xi) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hsum_xi
    have hkill : ∀ j ∈ Finset.univ, j ≠ i → c j * (v j).1 xi = 0 := fun j _ hji ↦ by
      have hnot : xi ∉ Function.support (ψ j.1) :=
        Set.disjoint_left.mp (hdisj i j hji.symm) hxi
      simp only [Function.mem_support, not_not] at hnot
      change c j * ψ j.1 xi = 0; rw [hnot, mul_zero]
    rw [Finset.sum_eq_single i hkill (fun h ↦ absurd (Finset.mem_univ i) h)] at hsum_xi
    exact (mul_eq_zero.mp hsum_xi).resolve_right hxi
  have hQ_comb : ∀ c : Fin (k + 1) → ℝ,
      G.nlsQuadForm p lam rho u (∑ i : Fin (k + 1), c i • ψ i.1) =
        ∑ i : Fin (k + 1), (c i) ^ 2 * G.nlsQuadForm p lam rho u (ψ i.1) := by
    intro c
    have he_i : ∀ i : Fin (k + 1), ∀ e : BEdge, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
        |u (G.edgeMap e t)| ^ (p - 2)) * ((c i • ψ i.1) (G.edgeMap e t)) ^ 2)
        (Ioo 0 (G.edgeLen e)) volume := fun i e ↦ by
      refine integrableOn_zero.congr_fun_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      have h0 : ψ i.1 (G.edgeMap e t) = 0 := by
        by_contra hne
        obtain ⟨_, heq, _⟩ := (hchain i.1 i.2).2.2.1 hne
        simp [G.edgeMap_coe_Ioo e ⟨t, ht⟩] at heq
      simp [Pi.smul_apply, h0]
    have hr_i : ∀ i : Fin (k + 1), ∀ r : Ray, IntegrableOn (fun t ↦ (lam - (p - 1) * rho *
        |u (G.rayMap r t)| ^ (p - 2)) * ((c i • ψ i.1) (G.rayMap r t)) ^ 2)
        (Ioi 0) volume := fun i r ↦ by
      have hcongr : (fun t ↦ (lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) *
          ((c i • ψ i.1) (G.rayMap r t)) ^ 2) = fun t ↦ (c i) ^ 2 *
            ((lam - (p - 1) * rho * |u (G.rayMap r t)| ^ (p - 2)) *
              (ψ i.1 (G.rayMap r t)) ^ 2) := by
        ext t; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hcongr]
      by_cases hr : ray_of i.1 = r
      · subst hr; exact (hchain i.1 i.2).2.2.2.2.const_mul _
      · refine integrableOn_zero.congr_fun_ae
          ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
        have h0 : ψ i.1 (G.rayMap r t) = 0 := by
          by_contra hne
          obtain ⟨_, heq, _⟩ := (hchain i.1 i.2).2.2.1 hne
          rw [G.rayMap_coe_Ioi r ⟨t, mem_Ioi.mp ht⟩] at heq
          exact hr (Point.ray.inj heq).1.symm
        simp [h0]
    rw [nlsQuadForm_finset_sum_of_pairwise_disjoint G Finset.univ (fun i ↦ c i • ψ i.1)
      (fun i _ ↦ G.graphH1CompactSubmodule.smul_mem (c i) (hchain i.1 i.2).2.1)
      (fun i _ j _ hne ↦ Disjoint.mono (Function.support_smul_subset_right _ _)
        (Function.support_smul_subset_right _ _) (hdisj i j hne))
      (fun i _ ↦ he_i i) (fun i _ ↦ hr_i i)]
    exact Finset.sum_congr rfl fun i _ ↦ G.nlsQuadForm_smul p lam rho u (ψ i.1) (c i)
  let Y : Submodule ℝ G.graphH1CompactSubmodule := Submodule.span ℝ (Set.range v)
  have hY_neg : Y.IsNegDefOn
      (fun φ : G.graphH1CompactSubmodule ↦ G.nlsQuadForm p lam rho u φ.1) := by
    rw [Submodule.isNegDefOn_iff]
    intro y hy hy_ne
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
    have hc_ne : ∃ i₀ : Fin (k + 1), c i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy_ne (Finset.sum_eq_zero fun i _ ↦ by simp [hall i])
    obtain ⟨i₀, hi₀⟩ := hc_ne
    have hsum_val : (∑ i : Fin (k + 1), c i • v i).1 = ∑ i : Fin (k + 1), c i • ψ i.1 := by
      simp only [Submodule.coe_sum, Submodule.coe_smul]; rfl
    rw [hsum_val, hQ_comb c]
    have hlt_i₀ : (c i₀) ^ 2 * G.nlsQuadForm p lam rho u (ψ i₀.1) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi₀) (hchain i₀.1 i₀.2).2.2.2.1
    have hle_all : ∀ i ∈ Finset.univ, i ≠ i₀ →
        (c i) ^ 2 * G.nlsQuadForm p lam rho u (ψ i.1) ≤ 0 := fun i _ _ ↦
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hchain i.1 i.2).2.2.2.1.le
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 * G.nlsQuadForm p lam rho u (ψ i.1) ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hle_all i (Finset.mem_univ i) (Finset.ne_of_mem_erase hi)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    linarith
  have hY_fd : FiniteDimensional ℝ Y := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hY_rank : Module.finrank ℝ Y = k + 1 := by
    simpa using finrank_span_eq_card hv_li
  have hle := Submodule.finrank_le_enatMorseIndex_of_isNegDefOn hY_neg
  rw [hY_rank] at hle
  have hle_k : ((k + 1 : ℕ) : ℕ∞) ≤ k := hle.trans hm
  exact Nat.not_succ_le_self k (ENat.natCast_le_natCast.mp hle_k)

private lemma setIntegral_pos_of_continuousOn_Ioo {f : ℝ → ℝ} {S I : Set ℝ}
    (hIS : I ⊆ S) (hf_cont : ContinuousOn f S) (hf_nonneg : ∀ s, 0 ≤ f s)
    (hf_int : IntegrableOn f I volume) {t : ℝ} (ht : t ∈ S) (hpos : 0 < f t)
    {a b : ℝ} (hab : a < b) (hsub_I : Ioo a b ⊆ I)
    (hdist : ∀ s ∈ Ioo a b, dist s t < Classical.choose
      (Metric.continuousOn_iff.mp hf_cont t ht (f t / 2) (half_pos hpos))) :
    0 < ∫ s in I, f s := by
  let δ := Classical.choose (Metric.continuousOn_iff.mp hf_cont t ht (f t / 2) (half_pos hpos))
  obtain ⟨_, hsub⟩ := Classical.choose_spec
    (Metric.continuousOn_iff.mp hf_cont t ht (f t / 2) (half_pos hpos))
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f t / 2) (Ioo a b) volume := by
    have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
    exact integrableOn_const (hs := by simp) (hC := by simp)
  have hmin : (f t / 2) * (b - a) ≤ ∫ s in Ioo a b, f s := by
    have hconst : (f t / 2) * (b - a) = ∫ _ in Ioo a b, f t / 2 := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]; ring
    rw [hconst]
    refine setIntegral_mono_on hconst_int (hf_int.mono_set hsub_I) measurableSet_Ioo fun s hs ↦ ?_
    have h1 := hsub s (hIS (hsub_I hs)) (hdist s hs)
    rw [Real.dist_eq, abs_sub_lt_iff] at h1; linarith [h1.2]
  have hmono := setIntegral_mono_set hf_int (Eventually.of_forall hf_nonneg) hsub_I.eventuallySubset
  exact lt_of_lt_of_le (mul_pos (half_pos hpos) (sub_pos.mpr hab)) (hmin.trans hmono)

private lemma graphIntegralFn_abs_rpow_pos_of_ne_zero [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Nonempty (BEdge ⊕ Ray)]
    {p : ℝ} (hp : 2 ≤ p) {u : G.Point → ℝ} (hu : G.IsGraphH1 u) (hne : ∃ x, u x ≠ 0) :
    0 < G.graphIntegralFn (fun x ↦ |u x| ^ p) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcov := G.univ_eq_compactCore_union Fact.out ‹Nonempty (BEdge ⊕ Ray)›
  have hx₀_mem : x₀ ∈ G.compactCore ∪ ⋃ r : Ray, G.closedRaySet r := by rw [← hcov]; trivial
  rcases hx₀_mem with hcore | hray
  · obtain ⟨e, t, ht, rfl⟩ := G.mem_compactCore_iff.mp hcore
    let f : ℝ → ℝ := fun s ↦ |u (G.edgeMap e s)| ^ p
    have hcont : ContinuousOn f (Icc 0 (G.edgeLen e)) :=
      ((continuous_abs.comp (hu.1.comp (G.continuous_edgeMap e))).rpow_const fun _ ↦
        Or.inr (by linarith)).continuousOn
    have hpos_at : 0 < f t := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) _
    let δ := Classical.choose (Metric.continuousOn_iff.mp hcont t ht (f t / 2) (half_pos hpos_at))
    have hδ : 0 < δ := (Classical.choose_spec
      (Metric.continuousOn_iff.mp hcont t ht (f t / 2) (half_pos hpos_at))).1
    let a : ℝ := max 0 (t - δ / 2)
    let b : ℝ := min (G.edgeLen e) (t + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨G.edgeLen_pos e, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have he_pos : 0 < ∫ s in Ioo 0 (G.edgeLen e), f s :=
      setIntegral_pos_of_continuousOn_Ioo Ioo_subset_Icc_self hcont
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ht hpos_at hab
        (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)) fun s hs ↦ by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1, le_max_right (0 : ℝ) (t - δ / 2)],
            by linarith [hs.2, min_le_right (G.edgeLen e) (t + δ / 2)]⟩
    rw [graphIntegralFn_def]
    exact add_pos_of_pos_of_nonneg
      (Finset.single_le_sum (fun _ _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ e) |>.trans_lt' he_pos)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hray
    obtain ⟨t, ht, rfl⟩ := hr
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    let f : ℝ → ℝ := fun s ↦ |u (G.rayMap r s)| ^ p
    have hcont : ContinuousOn f (Ici 0) :=
      ((continuous_abs.comp (hu.1.comp (G.continuous_rayMap r))).rpow_const fun _ ↦
        Or.inr (by linarith)).continuousOn
    have hpos_at : 0 < f t := Real.rpow_pos_of_pos (abs_pos.mpr hx₀) _
    let δ := Classical.choose (Metric.continuousOn_iff.mp hcont t ht (f t / 2) (half_pos hpos_at))
    have hδ : 0 < δ := (Classical.choose_spec
      (Metric.continuousOn_iff.mp hcont t ht (f t / 2) (half_pos hpos_at))).1
    let a : ℝ := max 0 (t - δ / 2)
    let b : ℝ := t + δ / 2
    have hab : a < b := max_lt (by dsimp [b]; linarith) (by dsimp [b]; linarith)
    have hr_pos : 0 < ∫ s in Ioi (0 : ℝ), f s :=
      setIntegral_pos_of_continuousOn_Ioo Ioi_subset_Ici_self hcont
        (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (integrableOn_Ioi_of_continuousOn_tendsto_zero
          (hu.1.comp (G.continuous_rayMap r)).continuousOn (hu.tendsto_ray_zero r)
          (hu.2.2 r).1 hp)
        ht hpos_at hab (fun _ hs ↦ (le_max_left 0 (t - δ / 2)).trans_lt hs.1) fun s hs ↦ by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1, le_max_right (0 : ℝ) (t - δ / 2)],
            by dsimp [b] at hs; linarith [hs.2]⟩
    rw [graphIntegralFn_def]
    exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.single_le_sum (fun _ _ ↦ integral_nonneg fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ r) |>.trans_lt' hr_pos)

private lemma nlsQuadForm_self_eq [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] {p lam rho : ℝ} (hp : 2 ≤ p)
    {u : G.Point → ℝ} (hu : G.IsGraphH1 u)
    (hibp : G.graphDerivL2Sq u + lam * G.graphIntegralFn (fun x ↦ (u x) ^ 2) =
      rho * G.graphIntegralFn (fun x ↦ |u x| ^ p)) :
    G.nlsQuadForm p lam rho u u = (2 - p) * rho * G.graphIntegralFn (fun x ↦ |u x| ^ p) := by
  have hpow_eq : ∀ x : G.Point, (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (u x) ^ 2 =
      lam * (u x) ^ 2 - (p - 1) * rho * |u x| ^ p := fun x ↦ by
    by_cases hux : u x = 0
    · simp [hux, Real.zero_rpow (by linarith : p ≠ 0)]
    · have h1 : |u x| ^ (p - 2) * (u x) ^ 2 = |u x| ^ p := by
        rw [← sq_abs (u x), ← Real.rpow_natCast |u x| 2, Nat.cast_ofNat,
          ← Real.rpow_add (abs_pos.mpr hux), sub_add_cancel]
      calc (lam - (p - 1) * rho * |u x| ^ (p - 2)) * (u x) ^ 2
          = lam * (u x) ^ 2 - (p - 1) * rho * (|u x| ^ (p - 2) * (u x) ^ 2) := by ring
        _ = lam * (u x) ^ 2 - (p - 1) * rho * |u x| ^ p := by rw [h1]
  have he_sq : ∀ e : BEdge, IntegrableOn (fun t ↦ (u (G.edgeMap e t)) ^ 2)
      (Ioo 0 (G.edgeLen e)) volume := fun e ↦
    (((hu.1.comp (G.continuous_edgeMap e)).pow 2).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have he_p : ∀ e : BEdge, IntegrableOn (fun t ↦ |u (G.edgeMap e t)| ^ p)
      (Ioo 0 (G.edgeLen e)) volume := fun e ↦
    ((((continuous_abs.comp (hu.1.comp (G.continuous_edgeMap e))).rpow_const fun _ ↦
      Or.inr (by linarith)).continuousOn).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hr_sq : ∀ r : Ray, IntegrableOn (fun t ↦ (u (G.rayMap r t)) ^ 2) (Ioi 0) volume :=
    fun r ↦ (hu.2.2 r).1.integrable_sq
  have hr_p : ∀ r : Ray, IntegrableOn (fun t ↦ |u (G.rayMap r t)| ^ p) (Ioi 0) volume :=
    fun r ↦ integrableOn_Ioi_of_continuousOn_tendsto_zero
      (hu.1.comp (G.continuous_rayMap r)).continuousOn (hu.tendsto_ray_zero r) (hu.2.2 r).1 hp
  have he_int : ∀ e : BEdge, ∫ t in Ioo 0 (G.edgeLen e),
      (lam * (u (G.edgeMap e t)) ^ 2 - (p - 1) * rho * |u (G.edgeMap e t)| ^ p) =
      lam * (∫ t in Ioo 0 (G.edgeLen e), (u (G.edgeMap e t)) ^ 2) -
        (p - 1) * rho * ∫ t in Ioo 0 (G.edgeLen e), |u (G.edgeMap e t)| ^ p := fun e ↦ by
    rw [integral_sub ((he_sq e).const_mul lam) ((he_p e).const_mul ((p - 1) * rho)),
      integral_const_mul, integral_const_mul]
  have hr_int : ∀ r : Ray, ∫ t in Ioi (0 : ℝ),
      (lam * (u (G.rayMap r t)) ^ 2 - (p - 1) * rho * |u (G.rayMap r t)| ^ p) =
      lam * (∫ t in Ioi (0 : ℝ), (u (G.rayMap r t)) ^ 2) -
        (p - 1) * rho * ∫ t in Ioi (0 : ℝ), |u (G.rayMap r t)| ^ p := fun r ↦ by
    rw [integral_sub ((hr_sq r).const_mul lam) ((hr_p r).const_mul ((p - 1) * rho)),
      integral_const_mul, integral_const_mul]
  rw [nlsQuadForm_def, graphIntegralFn_def, graphIntegralFn_def]
  simp_rw [hpow_eq, he_int, hr_int, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [graphIntegralFn_def, graphIntegralFn_def] at hibp
  nlinarith [hibp]

/-- Every nontrivial `IsGraphH1` classical $C^2$ Kirchhoff NLS solution with `2 < p` and `0 < rho`
has variational Morse index at least `1`. -/
theorem one_le_nlsMorseIndex_of_isKirchhoffNLSSolution [Finite V] [Fintype BEdge] [Fintype Ray]
    (G : MetricGraph V BEdge Ray) [Fact G.IsPreconnected] [Fact G.HasPosInfEdgeLen]
    [Nonempty (BEdge ⊕ Ray)] {p lam rho : ℝ} (hp : 2 < p) (hrho : 0 < rho) {u : G.Point → ℝ}
    (hu : G.IsGraphH1 u) (hsol : G.IsKirchhoffNLSSolution p lam rho u) (hne : ∃ x, u x ≠ 0) :
    1 ≤ G.nlsMorseIndex p lam rho u := by
  have hQ_eq := nlsQuadForm_self_eq G hp.le hu (hsol.ibp_self hp.le hu)
  have hQu_neg : G.nlsQuadForm p lam rho u u < 0 := by
    rw [hQ_eq]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hrho)
      (graphIntegralFn_abs_rpow_pos_of_ne_zero G hp.le hu hne)
  obtain ⟨φ, hφ_mem, hφ_neg⟩ :=
    exists_graphH1Compact_nlsQuadForm_neg_of_isGraphH1 G hp.le hu hu hQu_neg
  let φ_sub : G.graphH1CompactSubmodule := ⟨φ, hφ_mem⟩
  have hφ_ne : φ_sub ≠ 0 := fun h0 ↦ by
    have h0' : φ = 0 := congrArg Subtype.val h0
    rw [h0', nlsQuadForm_zero] at hφ_neg
    exact lt_irrefl 0 hφ_neg
  exact Submodule.one_le_enatMorseIndex_of_neg
    (Q := fun ψ : G.graphH1CompactSubmodule ↦ G.nlsQuadForm p lam rho u ψ.1)
    (u := φ_sub) (fun r _ ↦ G.nlsQuadForm_smul p lam rho u φ r) hφ_ne hφ_neg

end QuadFormMorse

/-! ### 2. Concrete nontrivial witnesses on `starGraph 3` and `segmentGraph 1 zero_lt_one` -/

section Witnesses

/-- Explicit positive `C^∞` Kirchhoff cubic-NLS soliton `sech (dist () x)` on `starGraph 3`,
solving `-u'' + u = 2 u^3` (`p = 4`, `lam = 1`, `rho = 2`) with `u'(0) = 0` on all 3 rays. -/
noncomputable def starGraphSoliton : (starGraph 3).Point → ℝ :=
  (starGraph 3).mkFun (fun _ ↦ 1) (fun e ↦ e.elim) (fun _ t ↦ (Real.cosh t)⁻¹)

private lemma starGraphSoliton_rayMap (i : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    starGraphSoliton ((starGraph 3).rayMap i t) = (Real.cosh t)⁻¹ :=
  (starGraph 3).mkFun_rayMap _ _ _ i (by simp) ht

private lemma hasDerivAt_inv_cosh (t : ℝ) :
    HasDerivAt (fun s ↦ (Real.cosh s)⁻¹) (-Real.sinh t / (Real.cosh t) ^ 2) t :=
  (Real.hasDerivAt_cosh t).fun_inv (Real.cosh_pos t).ne'

private lemma hasDerivAt_neg_sinh_div_cosh_sq (t : ℝ) :
    HasDerivAt (fun s ↦ -Real.sinh s / (Real.cosh s) ^ 2)
      ((Real.cosh t)⁻¹ - 2 * ((Real.cosh t)⁻¹) ^ 3) t := by
  have hnum : HasDerivAt (fun s ↦ -Real.sinh s) (-Real.cosh t) t := (Real.hasDerivAt_sinh t).neg
  have hden : HasDerivAt (fun s ↦ (Real.cosh s) ^ 2) (2 * Real.cosh t * Real.sinh t) t := by
    have hp := (Real.hasDerivAt_cosh t).mul (Real.hasDerivAt_cosh t)
    convert hp using 1
    · ext s; exact sq (Real.cosh s)
    · ring
  have hdiv := hnum.div hden (pow_ne_zero 2 (Real.cosh_pos t).ne')
  convert hdiv using 1
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp
  linear_combination 2 * Real.cosh_sq_sub_sinh_sq t

private lemma continuous_deriv_inv_cosh :
    Continuous (fun t ↦ -Real.sinh t / (Real.cosh t) ^ 2) :=
  Real.continuous_sinh.neg.div (Real.continuous_cosh.pow 2)
    fun t ↦ pow_ne_zero 2 (Real.cosh_pos t).ne'

private lemma memLp_inv_cosh_Ioi :
    MemLp (fun t ↦ (Real.cosh t)⁻¹) 2 (volume.restrict (Ioi 0)) := by
  have hexp_sq : (fun x : ℝ ↦ (2 * Real.exp (-x)) ^ 2) = fun x ↦ 4 * Real.exp (-2 * x) := by
    ext x; rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, sq, ← Real.exp_add]; ring_nf
  have h2e : MemLp (fun t ↦ 2 * Real.exp (-t)) 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop), hexp_sq]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 4
  refine h2e.of_le ((Real.continuous_cosh.inv₀ fun t ↦
      (Real.cosh_pos t).ne').aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le),
    Real.norm_of_nonneg (by positivity)]
  have hcosh_ge : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  have h1 := inv_anti₀ (half_pos (Real.exp_pos t)) hcosh_ge
  rwa [inv_div, div_eq_mul_inv, ← Real.exp_neg] at h1

private lemma memLp_deriv_inv_cosh_Ioi :
    MemLp (fun t ↦ -Real.sinh t / (Real.cosh t) ^ 2) 2 (volume.restrict (Ioi 0)) := by
  refine memLp_inv_cosh_Ioi.of_le continuous_deriv_inv_cosh.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow,
    abs_of_pos (Real.cosh_pos t), Real.norm_of_nonneg (inv_nonneg.mpr (Real.cosh_pos t).le)]
  have hsinh_le : |Real.sinh t| ≤ Real.cosh t := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.cosh_pos t).le, sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq t]
  rw [div_le_iff₀ (pow_pos (Real.cosh_pos t) 2), inv_mul_eq_div, le_div_iff₀ (Real.cosh_pos t)]
  nlinarith [Real.cosh_pos t]

/-- Positive and negative NLS/Sobolev/Morse-index witnesses on `starGraph 3`, including
`starGraphSoliton` (`IsGraphH1`, `IsKirchhoffNLSSolution 4 1 2`, `1 ≤ nlsMorseIndex`) and
the constant `1` separation between `IsGraphH1Loc` and `IsGraphH1`. -/
theorem exists_starGraph_nls_witnesses :
    ((starGraph 3).IsGraphH1 starGraphSoliton ∧
      (starGraph 3).IsKirchhoffNLSSolution 4 1 2 starGraphSoliton ∧
      starGraphSoliton (.vertex ()) = 1 ∧
      1 ≤ (starGraph 3).nlsMorseIndex 4 1 2 starGraphSoliton) ∧
    ((starGraph 3).IsGraphH1Loc (fun _ ↦ 1) ∧
      ¬ (starGraph 3).IsGraphH1 (fun _ ↦ 1) ∧
      ¬ (starGraph 3).IsKirchhoffNLSSolution 4 1 2 (fun _ ↦ 1)) := by
  have hcont : Continuous starGraphSoliton := continuous_of_continuousOn_edge_ray (starGraph 3)
    (fun e ↦ e.elim) (fun i ↦ ((Real.continuous_cosh.inv₀ fun t ↦
      (Real.cosh_pos t).ne').continuousOn).congr fun t ht ↦ starGraphSoliton_rayMap i ht)
  have hH1 : (starGraph 3).IsGraphH1 starGraphSoliton := by
    refine ⟨hcont, fun e ↦ e.elim, fun i ↦ ?_⟩
    have hv_ae : (fun t ↦ starGraphSoliton ((starGraph 3).rayMap i t)) =ᵐ[
        volume.restrict (Ioi 0)] fun t ↦ (Real.cosh t)⁻¹ :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        starGraphSoliton_rayMap i (mem_Ioi.mp ht).le
    refine ⟨memLp_inv_cosh_Ioi.ae_eq hv_ae.symm, fun t ↦ -Real.sinh t / (Real.cosh t) ^ 2,
      memLp_deriv_inv_cosh_Ioi, fun x hx y hy ↦ ?_⟩
    rw [starGraphSoliton_rayMap i hx, starGraphSoliton_rayMap i hy]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_inv_cosh t)
      (continuous_deriv_inv_cosh.intervalIntegrable x y)).symm
  have hsol : (starGraph 3).IsKirchhoffNLSSolution 4 1 2 starGraphSoliton := by
    refine ⟨hcont, fun e ↦ e.elim, fun i ↦ ?_, fun e ↦ e.elim, fun i t ht ↦ ?_, fun v ↦ ?_⟩
    · have hC : ContDiff ℝ ⊤ (fun t ↦ (Real.cosh t)⁻¹) :=
        Real.contDiff_cosh.inv fun t ↦ (Real.cosh_pos t).ne'
      exact (hC.contDiffOn (s := Ici 0)).of_le (by simp) |>.congr fun t ht ↦
        starGraphSoliton_rayMap i ht
    · have h1_eq : ∀ s ∈ Ici (0 : ℝ),
          starGraphSoliton ((starGraph 3).rayMap i s) = (Real.cosh s)⁻¹ :=
        fun s hs ↦ starGraphSoliton_rayMap i hs
      have hd1 : ∀ s ∈ Ici (0 : ℝ),
          derivWithin (fun τ ↦ starGraphSoliton ((starGraph 3).rayMap i τ))
            (Ici 0) s = -Real.sinh s / (Real.cosh s) ^ 2 := fun s hs ↦ by
        rw [derivWithin_congr (fun _ hτ ↦ h1_eq _ hτ) (h1_eq s hs)]
        exact (hasDerivAt_inv_cosh s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)
      have hd2 : derivWithin (derivWithin (fun τ ↦ starGraphSoliton ((starGraph 3).rayMap i τ))
          (Ici 0)) (Ici 0) t = (Real.cosh t)⁻¹ - 2 * ((Real.cosh t)⁻¹) ^ 3 := by
        rw [derivWithin_congr (fun _ hτ ↦ hd1 _ hτ) (hd1 t ht)]
        exact (hasDerivAt_neg_sinh_div_cosh_sq t).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici 0 t ht)
      rw [hd2, starGraphSoliton_rayMap i ht, abs_of_pos (inv_pos.mpr (Real.cosh_pos t))]
      have hp2 : ((Real.cosh t)⁻¹) ^ ((4 : ℝ) - 2) = ((Real.cosh t)⁻¹) ^ 2 := by
        norm_num
      rw [hp2]; ring
    · cases v
      have hd0 (i : Fin 3) : (starGraph 3).outgoingDeriv starGraphSoliton (.ray i rfl) = 0 := by
        rw [outgoingDeriv_ray]
        have h1_eq : ∀ s ∈ Ici (0 : ℝ),
            starGraphSoliton ((starGraph 3).rayMap i s) = (Real.cosh s)⁻¹ :=
          fun s hs ↦ starGraphSoliton_rayMap i hs
        rw [derivWithin_congr (fun _ hτ ↦ h1_eq _ hτ) (h1_eq 0 le_rfl),
          (hasDerivAt_inv_cosh 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
        simp
      let _ : Fintype ((starGraph 3).IncidHalfEdge ()) := Fintype.ofFinite _
      rw [← Equiv.sum_comp ((starGraph 3).incidHalfEdgeEquivSum ()).symm, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      simp only [Fintype.sum_empty, zero_add]
      exact Finset.sum_eq_zero fun r _ ↦ by
        simpa [incidHalfEdgeEquivSum_symm_inr_inr] using hd0 r.1
  have : Nonempty (Empty ⊕ Fin 3) := ⟨.inr 0⟩
  have hmi := one_le_nlsMorseIndex_of_isKirchhoffNLSSolution (starGraph 3)
    (by norm_num : (2 : ℝ) < 4) (by norm_num : (0 : ℝ) < 2) hH1 hsol
    ⟨.vertex (), by simp [starGraphSoliton]⟩
  have h1_loc : (starGraph 3).IsGraphH1Loc (fun _ ↦ 1) :=
    ⟨continuous_const, fun e ↦ e.elim, fun _ ↦ ⟨0, fun _ _ ↦ MemLp.zero, fun _ _ _ _ ↦ by simp⟩⟩
  have h1_not_H1 : ¬ (starGraph 3).IsGraphH1 (fun _ ↦ 1) := fun h ↦ by
    have hlim := h.tendsto_ray_zero 0
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
    norm_num at heq
  have h1_not_sol : ¬ (starGraph 3).IsKirchhoffNLSSolution 4 1 2 (fun _ ↦ 1) := fun h ↦ by
    have hode := h.ode_ray 0 0 le_rfl
    have hz : Set.EqOn (derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Ici 0)) (fun _ ↦ (0 : ℝ)) (Ici 0) :=
      fun s hs ↦ (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 s hs)
    rw [derivWithin_congr hz (hz (le_rfl : (0 : ℝ) ∈ Ici 0)),
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici 0 0 le_rfl)] at hode
    norm_num at hode
  exact ⟨⟨hH1, hsol, rfl, hmi⟩, ⟨h1_loc, h1_not_H1, h1_not_sol⟩⟩

/-- Positive and negative witnesses on the compact graph `segmentGraph 1 zero_lt_one`:
1. The constant `1` belongs to `IsGraphSmoothCompact`, `IsGraphH1Compact`, and
   `IsKirchhoffNLSSolution 4 1 1`, with `1 ≤ nlsMorseIndex 4 1 1`.
2. The coordinate function `FormDomain.toPointFun u₀` (from `TauCeti.W1p.intervalCoord`)
   belongs to `IsGraphH1Compact` with matching $L^2$ and $H^1$ seminorms, yet fails
   `IsKirchhoffNLSSolution 4 1 1` because its Kirchhoff boundary condition at `false` fails. -/
theorem exists_segmentGraph_nls_witnesses :
    let G := segmentGraph 1 zero_lt_one
    (G.IsGraphSmoothCompact (fun _ ↦ 1) ∧ G.IsGraphH1Compact (fun _ ↦ 1) ∧
      G.IsKirchhoffNLSSolution 4 1 1 (fun _ ↦ 1) ∧
      1 ≤ G.nlsMorseIndex 4 1 1 (fun _ ↦ 1)) ∧
    (∃ u₀ : G.FormDomain ∅,
      G.IsGraphH1Compact (FormDomain.toPointFun u₀) ∧
      G.graphIntegralFn (fun x ↦ (FormDomain.toPointFun u₀ x) ^ 2) =
        ‖FormDomain.toL2 u₀‖ ^ 2 ∧
      G.graphDerivL2Sq (FormDomain.toPointFun u₀) = ‖FormDomain.toDerivL2 u₀‖ ^ 2 ∧
      ¬ G.IsKirchhoffNLSSolution 4 1 1 (FormDomain.toPointFun u₀)) := by
  let G := segmentGraph 1 zero_lt_one
  have : Fact G.IsConnected := ⟨⟨⟨false⟩, Fact.out⟩⟩
  have : Fact G.IsCompactGraph := ⟨⟨inferInstance, inferInstance⟩⟩
  have : CompactSpace G.Point := compactSpace_of_isCompactGraph G
  have h1_smooth : G.IsGraphSmoothCompact (fun _ ↦ 1) :=
    ⟨continuous_const, HasCompactSupport.of_compactSpace _, fun _ ↦ contDiffOn_const,
      fun r ↦ r.elim⟩
  have h1_H1c : G.IsGraphH1Compact (fun _ ↦ 1) := h1_smooth.isGraphH1Compact
  have h1_sol : G.IsKirchhoffNLSSolution 4 1 1 (fun _ ↦ 1) := by
    refine ⟨continuous_const, fun _ ↦ contDiffOn_const, fun r ↦ r.elim, fun e t ht ↦ ?_,
      fun r ↦ r.elim, fun v ↦ ?_⟩
    · have hz : Set.EqOn (derivWithin (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (G.edgeLen e)))
          (fun _ ↦ (0 : ℝ)) (Icc 0 (G.edgeLen e)) := fun s hs ↦
        (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (G.edgeLen_pos e) s hs)
      rw [derivWithin_congr hz (hz ht),
        (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (G.edgeLen_pos e) t ht)]
      norm_num
    · refine Finset.sum_eq_zero fun h _ ↦ ?_
      cases h with
      | outEdge e _ =>
          rw [outgoingDeriv_outEdge]
          exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (G.edgeLen_pos e) 0 (left_mem_Icc.mpr (G.edgeLen_nonneg e)))
      | inEdge e _ =>
          rw [outgoingDeriv_inEdge,
            (hasDerivAt_const (G.edgeLen e) (1 : ℝ)).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc (G.edgeLen_pos e) (G.edgeLen e)
                (right_mem_Icc.mpr (G.edgeLen_nonneg e))),
            neg_zero]
      | ray r _ => exact r.elim
  have : Nonempty (Unit ⊕ Empty) := ⟨.inl ()⟩
  have h1_mi : 1 ≤ G.nlsMorseIndex 4 1 1 (fun _ ↦ 1) :=
    one_le_nlsMorseIndex_of_isKirchhoffNLSSolution G (by norm_num : (2 : ℝ) < 4)
      zero_lt_one h1_H1c.1 h1_sol ⟨.vertex false, by norm_num⟩
  have huniq : ∀ (v : Bool) (h₁ h₂ : G.IncidHalfEdge v), h₁ = h₂ := by
    rintro v (⟨⟨⟩, he₁⟩ | ⟨⟨⟩, he₁⟩ | ⟨r, _⟩) (⟨⟨⟩, he₂⟩ | ⟨⟨⟩, he₂⟩ | ⟨r, _⟩)
    · rfl
    · exact absurd (he₁.trans he₂.symm) (by decide)
    · exact r.elim
    · exact absurd (he₁.trans he₂.symm) (by decide)
    · rfl
    · exact r.elim
    · exact r.elim
    · exact r.elim
    · exact r.elim
  have : IsFiniteMeasure (volume.restrict
      ((⟨Ioo 0 (G.edgeLen ()), isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 (G.edgeLen ())
  let u0_H1 : G.GraphH1 := WithLp.toLp 2 fun _ ↦
    TauCeti.W1p.intervalCoord (a := 0) (b := G.edgeLen ()) (p := 2)
  have hu0_mem : u0_H1 ∈ G.formDomainSubmodule ∅ :=
    mem_formDomainSubmodule_iff.mpr ⟨fun v h₁ h₂ ↦ by rw [huniq v h₁ h₂], fun _ hv ↦ hv.elim⟩
  let u₀ : G.FormDomain ∅ := ⟨u0_H1, hu0_mem⟩
  have hu0_not_sol : ¬ G.IsKirchhoffNLSSolution 4 1 1 (FormDomain.toPointFun u₀) := fun h ↦ by
    have hkir := h.kirchhoff false
    let _ : Fintype (G.IncidHalfEdge false) := Fintype.ofFinite _
    have hsrc : G.src () = false := rfl
    have hsum : (∑ h' : G.IncidHalfEdge false,
        G.outgoingDeriv (FormDomain.toPointFun u₀) h') =
        G.outgoingDeriv (FormDomain.toPointFun u₀) (.outEdge () hsrc) :=
      Finset.sum_eq_single (.outEdge () hsrc) (fun h' _ hne ↦ absurd (huniq false h' _) hne)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
    rw [hsum, outgoingDeriv_outEdge] at hkir
    have hfun : Set.EqOn (fun t ↦ FormDomain.toPointFun u₀ (G.edgeMap () t)) id
        (Icc 0 (G.edgeLen ())) := fun t ht ↦ by
      dsimp only [id]
      rw [FormDomain.toPointFun_edgeMap u₀ () ht, FormDomain.edgeRep_def,
        FormDomain.edgeRepMap_apply, edgeH1RepMap_def, projIcc_of_mem (G.edgeLen_nonneg ()) ht]
      exact TauCeti.W1p.intervalRepresentativeL_intervalCoord (p := 2) (G.edgeLen_pos ()) ⟨t, ht⟩
    have hderiv : derivWithin (fun t ↦ FormDomain.toPointFun u₀ (G.edgeMap () t))
        (Icc 0 (G.edgeLen ())) 0 = 1 := by
      rw [derivWithin_congr hfun (hfun (left_mem_Icc.mpr (G.edgeLen_nonneg ())))]
      exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (G.edgeLen_pos ()) 0 (left_mem_Icc.mpr (G.edgeLen_nonneg ())))
    linarith
  exact ⟨⟨h1_smooth, h1_H1c, h1_sol, h1_mi⟩, ⟨u₀, FormDomain.isGraphH1Compact_toPointFun u₀,
    FormDomain.graphIntegralFn_sq_toPointFun u₀, FormDomain.graphDerivL2Sq_toPointFun u₀,
    hu0_not_sol⟩⟩

end Witnesses

end MetricGraph
